import Mathlib

namespace OnlineMerkle

inductive Schedule where
  | leaf (atBatch : Nat)
  | fork (left right : Schedule)

def first : Schedule → Nat
  | .leaf n => n
  | .fork l r => min (first l) (first r)

-- A helper may be a leaf, an internal digest or even the root.
abbrev Plan := BinaryTree Bool

def unitCost (b : Bool) : Nat := if b then 1 else 0

def cost : Plan → Nat
  | .nil => 0
  | .node b x y => cost x + cost y + unitCost b

-- Giving every selected helper up front only helps the competitor.
-- A future free leaf is unavailable before its first batch. No inverse hash rule.
def known : Schedule → Plan → Nat → Prop
  | .leaf n, .node b .nil .nil, t => b = true ∨ n ≤ t
  | .fork l r, .node b x y, t => b = true ∨ (known l x t ∧ known r y t)
  | _, _, _ => False

-- By the first query under a parent, both child digests must be available.
-- Later queries retain them; subtree conditions still apply below a cached digest.
def valid (last : Nat) : Schedule → Plan → Prop
  | .leaf _, .node _ .nil .nil => True
  | .fork l r, .node _ x y => valid last l x ∧ valid last r y ∧
      (min (first l) (first r) ≤ last →
        known l x (min (first l) (first r)) ∧ known r y (min (first l) (first r)))
  | _, _ => False

def toll (last a b : Nat) : Nat := if min a b ≤ last ∧ a ≠ b then 1 else 0

def optimum (last : Nat) : Schedule → Nat
  | .leaf _ => 0
  | .fork l r => optimum last l + optimum last r + toll last (first l) (first r)

-- If a subtree's root is needed strictly before its first free leaf, at least
-- one additional helper must be paid for even with unrestricted prefetch.
theorem lower (last : Nat) (s : Schedule) (p : Plan) :
    valid last s p → optimum last s ≤ cost p ∧
      ∀ t, t < first s → known s p t → optimum last s < cost p := by
  induction s generalizing p with
  | leaf n =>
    cases p with
    | nil => simp [valid]
    | node b x y =>
      cases x with
      | node _ _ _ => simp [valid]
      | nil =>
        cases y with
        | node _ _ _ => simp [valid]
        | nil => cases b <;> simp [optimum, cost, unitCost, first, known]
  | fork l r hl' hr' =>
    cases p with
    | nil => simp [valid]
    | node b x y =>
      intro h
      obtain ⟨hl, hr, cover⟩ := h
      obtain ⟨lx, ex⟩ := hl' x hl
      obtain ⟨ly, ey⟩ := hr' y hr
      have children : optimum last l + optimum last r + toll last (first l) (first r) ≤
          cost x + cost y := by
        unfold toll
        split
        · rename_i h
          obtain ⟨kl, kr⟩ := cover h.1
          have ne := h.2
          by_cases lt : first l < first r
          · have e := ey _ (show min (first l) (first r) < first r by omega) kr
            omega
          · have e := ex _ (show min (first l) (first r) < first l by omega) kl
            omega
        · omega
      constructor
      · simp only [optimum, cost]
        omega
      · intro t early knows
        simp only [first] at early
        simp only [optimum, cost]
        cases b with
        | true => simp only [unitCost, ite_true]; omega
        | false =>
          have ks : known l x t ∧ known r y t := by simpa [known] using knows
          have a := ex t (by omega) ks.1
          have b := ey t (by omega) ks.2
          unfold toll
          split <;> simp [unitCost] <;> omega

def later (last a b : Nat) : Bool := decide (min a b ≤ last ∧ b < a)

def build (last : Nat) : Schedule → Bool → Plan
  | .leaf _, flagged => .node flagged .nil .nil
  | .fork l r, flagged => .node flagged (build last l (later last (first l) (first r)))
      (build last r (later last (first r) (first l)))

private theorem splitCost (last a b : Nat) :
    unitCost (later last a b) + unitCost (later last b a) = toll last a b := by
  simp only [unitCost, later, decide_eq_true_eq, toll]
  split <;> split <;> split <;> omega

private theorem built_at (last : Nat) (s : Schedule) (flagged : Bool) (t : Nat)
    (needed : t ≤ last) (h : flagged = true ∨ first s ≤ t) :
    known s (build last s flagged) t := by
  induction s generalizing flagged with
  | leaf n => simpa [build, known, first] using h
  | fork l r hl hr =>
    show flagged = true ∨ _
    rcases h with yes | seen
    · exact Or.inl yes
    · simp only [first] at seen
      right
      constructor
      · apply hl
        by_cases a : first l ≤ t
        · exact Or.inr a
        · left; simp only [later, decide_eq_true_eq]; omega
      · apply hr
        by_cases a : first r ≤ t
        · exact Or.inr a
        · left; simp only [later, decide_eq_true_eq]; omega

theorem upper (last : Nat) (s : Schedule) (flagged : Bool) :
    valid last s (build last s flagged) ∧ cost (build last s flagged) = optimum last s + unitCost flagged := by
  induction s generalizing flagged with
  | leaf n => simp [valid, build, cost, optimum]
  | fork l r hl hr =>
    obtain ⟨vl,cl⟩ := hl (later last (first l) (first r))
    obtain ⟨vr,cr⟩ := hr (later last (first r) (first l))
    constructor
    · refine ⟨vl, vr, ?_⟩
      intro hit
      constructor
      · apply built_at _ _ _ _ hit
        by_cases a : first l ≤ first r
        · right; omega
        · left; simp only [later, decide_eq_true_eq]; omega
      · apply built_at _ _ _ _ hit
        by_cases a : first r ≤ first l
        · right; omega
        · left; simp only [later, decide_eq_true_eq]; omega
    · simp only [build, cost, optimum, cl, cr]
      have k := splitCost last (first l) (first r)
      omega

theorem online_minimum (last : Nat) (s : Schedule) :
    valid last s (build last s false) ∧ cost (build last s false) = optimum last s ∧
    ∀ p : Plan, valid last s p → optimum last s ≤ cost p := by
  obtain ⟨v,c⟩ := upper last s false
  exact ⟨v, by simpa [unitCost] using c, fun p h => (lower last s p h).1⟩

-- A genuine online witness: a later child is transmitted when its parent
-- is first visited. Equality of child first times needs no transmission.
def arrival (last a b : Nat) : Option Nat :=
  if later last a b then some (min a b) else none

def arrived (atTime : Option Nat) (t : Nat) : Prop :=
  match atTime with | some n => n ≤ t | none => False

def available (last : Nat) : Schedule → Option Nat → Nat → Prop
  | .leaf n, release, t => arrived release t ∨ n ≤ t
  | .fork l r, release, t => arrived release t ∨
      (available last l (arrival last (first l) (first r)) t ∧
       available last r (arrival last (first r) (first l)) t)

private theorem child_ready (last a b t : Nat) (seen : min a b ≤ t) (cutoff : t ≤ last) :
    arrived (arrival last a b) t ∨ a ≤ t := by
  by_cases h : a ≤ t
  · exact Or.inr h
  · left
    have test : later last a b = true := by simp only [later, decide_eq_true_eq]; omega
    simpa [arrival, test, arrived] using seen

theorem available_by (last : Nat) (s : Schedule) (release : Option Nat) (t : Nat)
    (cutoff : t ≤ last) (h : arrived release t ∨ first s ≤ t) :
    available last s release t := by
  induction s generalizing release with
  | leaf n => exact h
  | fork l r hl hr =>
    rcases h with yes | seen
    · exact Or.inl yes
    · exact Or.inr ⟨hl _ (child_ready _ _ _ _ seen cutoff),
        hr _ (child_ready _ _ _ _ (by simpa only [first, Nat.min_comm] using seen) cutoff)⟩

-- All touched parents have both digests by every relevant deadline, using
-- only helpers whose scheduled send time is at or before that deadline.
def onTime (last : Nat) : Schedule → Prop
  | .leaf _ => True
  | .fork l r => onTime last l ∧ onTime last r ∧
      ∀ t, min (first l) (first r) ≤ t → t ≤ last →
        available last l (arrival last (first l) (first r)) t ∧
        available last r (arrival last (first r) (first l)) t

theorem delivered (last : Nat) (s : Schedule) : onTime last s := by
  induction s with
  | leaf _ => trivial
  | fork l r hl hr =>
    refine ⟨hl,hr,?_⟩
    intro t h cutoff
    exact ⟨available_by _ _ _ _ cutoff (child_ready _ _ _ _ h cutoff),
      available_by _ _ _ _ cutoff (child_ready _ _ _ _ (by simpa only [Nat.min_comm] using h) cutoff)⟩

-- A joint one-batch witness pays only at unary touched parents. Sequential
-- processing adds one digest at a bifurcation reached in different batches.
def joint (last : Nat) : Schedule → Nat
  | .leaf _ => 0
  | .fork l r => joint last l + joint last r +
      (if min (first l) (first r) ≤ last ∧ last < max (first l) (first r) then 1 else 0)

def splitForks (last : Nat) : Schedule → Nat
  | .leaf _ => 0
  | .fork l r => splitForks last l + splitForks last r +
      (if max (first l) (first r) ≤ last ∧ first l ≠ first r then 1 else 0)

theorem decomposition (last : Nat) (s : Schedule) :
    optimum last s = joint last s + splitForks last s := by
  induction s with
  | leaf _ => rfl
  | fork l r hl hr =>
    simp only [optimum, joint, splitForks, toll, hl, hr]
    split <;> split <;> split <;> omega

theorem minimum_with_deadlines (last : Nat) (s : Schedule) :
    onTime last s ∧ valid last s (build last s false) ∧
    cost (build last s false) = joint last s + splitForks last s ∧
    ∀ p : Plan, valid last s p → cost (build last s false) ≤ cost p := by
  obtain ⟨v,c,minimal⟩ := online_minimum last s
  exact ⟨delivered last s, v, c.trans (decomposition last s), fun p h => c ▸ minimal p h⟩

-- Each wallet contributes a separate address space. Slots can have different
-- heights or tree shapes and the global batch numbering can interleave them.
def forestCost (ps : List Plan) : Nat := (ps.map cost).sum

def forestValid (last : Nat) (ss : List Schedule) (ps : List Plan) : Prop :=
  List.Forall₂ (valid last) ss ps

def forestBuild (last : Nat) (ss : List Schedule) : List Plan :=
  ss.map (fun s => build last s false)

def forestCount (last : Nat) (ss : List Schedule) : Nat :=
  (ss.map (fun s => joint last s + splitForks last s)).sum

theorem forest_minimum (last : Nat) (ss : List Schedule) :
    (∀ s ∈ ss, onTime last s) ∧ forestValid last ss (forestBuild last ss) ∧
    forestCost (forestBuild last ss) = forestCount last ss ∧
    ∀ q : List Plan, forestValid last ss q → forestCost (forestBuild last ss) ≤ forestCost q := by
  induction ss with
  | nil =>
    refine ⟨by simp, by simp [forestValid, forestBuild], by simp [forestCost, forestBuild, forestCount], ?_⟩
    intro q h; cases q with
    | nil => simp [forestBuild, forestCost]
    | cons _ _ => cases h
  | cons s ss ih =>
    obtain ⟨ds,v,c,m⟩ := minimum_with_deadlines last s
    obtain ⟨ds',v',c',m'⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with e | e
      · simpa only [e] using ds
      · exact ds' a e
    · simpa only [forestValid, forestBuild, List.map_cons, List.forall₂_cons] using And.intro v v'
    · calc
        forestCost (forestBuild last (s :: ss)) =
            cost (build last s false) + forestCost (forestBuild last ss) := by rfl
        _ = joint last s + splitForks last s + forestCount last ss := by rw [c, c']
        _ = forestCount last (s :: ss) := by rfl
    · intro q h
      cases q with
      | nil => cases h
      | cons p rest =>
        cases h with
        | cons hp hrest =>
          simpa [forestCost, forestBuild] using Nat.add_le_add (m p hp) (m' rest hrest)

end OnlineMerkle

