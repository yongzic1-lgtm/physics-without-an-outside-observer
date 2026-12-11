import Mathlib
import Problem.Graph
import Problem.Returns
import Problem.System
import ClosedDescription.History.ReturnTables

/-!
# Repeated first returns: the condition at the join

A path of the walk from the origin is a word of lines in which no line is taken twice in succession:
by the definition of the transfer matrix `B` of `Problem.Graph`, two successive arrivals follow one
another exactly when their lines differ (`follows_arrivals_iff`). A first return is a path that is
back at the origin after its last step and not before (`IsFirstReturn`).

**The join.** A first return `w` traversed twice in succession, `w w`, is again a path of the walk
exactly when the last line of `w` differs from its first (`follows_twice_iff`; for every number of
traversals, `follows_traversed_iff`). A first return whose last line is its first line cannot be
traversed again.

**The counts.** The transfer matrix counts the first returns by their first and their last line
(`retLines`, `retLines_eq_ncard`); the count depends only on whether the two lines are equal
(`retLines_symm`). The generating functions of the two classes, without the signs (`Feq`, `Fne`) and
with the signs of the words (`Phieq`, `Phine`), are rational (`Feq_identity`, `Fne_identity`,
`Phieq_identity`, `Phine_identity`) and add up to `F` and `Φ` of `Problem.Returns`.

**The sum over the legal traversals.** One traversal of a first return of `l` steps with the sign `s`
has the amplitude `Y = s (i q)^l` at the weight `q` of a step, and `j` traversals in succession carry
`(-Y)^j`. The sum over all consecutive traversals that are paths of the walk (`weight`) is

`-Φ(z₁) + Σ_{j ≥ 2} [ Fne(z_j) for even j, -Φne(z_j) for odd j ]`,  `z_j = 4 (i q)^j`

(`weight_eq`). The sum that takes every first return for every `j` is not the sum over paths of the
walk; it differs from `weight` in the twelfth decimal place of the strength below.

**A value.** With the weight of a step taken at the overlap of the ten pairs of lines (`overlap`), the
weight of the repeated returns is enclosed in `repeatedReturns_enclosure` and the inverse strength of
the law between two sources at rest in `inverseStrength_enclosure`:
`137.035999177079 < 1/g₂ < 137.035999177080`.

**Proofs.** The walk with a fixed first line lumps on eleven classes of flags with one matrix for every
first line, and the signed walk on the words is carried into itself by the five-cycle of the lines and by
a transposition of two lines; the finite facts are in `ClosedDescription.ReturnTables`.

Thing: a change of line and the next; all changes together.
Unknown: the weight of a step and the pattern that is itself again after every step.
Uses: `B`, `F`, `Phi`; the finite facts of `ReturnTables`.
Gives: `RepeatedReturns.follows_twice_iff` (the last line differs from the first); `RepeatedReturns.weight_eq`; `RepeatedReturns.inverseStrength_enclosure`.
-/

namespace ClosedDescription.RepeatedReturns

open Problem.Graph Problem.Words Problem.Returns PowerSeries
open scoped Matrix

/-! ## Paths of the walk as words of lines -/

/-- The arrivals along a word of lines from the vertex `S`: after each line, the vertex reached together
with that line. -/
def arrivals (S : Vtx) : List (Fin 5) → List Flag
  | [] => []
  | s :: w => (step S s, s) :: arrivals (step S s) w

/-- Successive arrivals follow one another in the walk: each two neighbours of the list are an entry `1`
of the transfer matrix `B`. -/
def Follows : List Flag → Prop
  | [] => True
  | [_] => True
  | y :: x :: p => B x y = 1 ∧ Follows (x :: p)

/-- No line is taken twice in succession. -/
def NoRepeat : List (Fin 5) → Prop
  | [] => True
  | [_] => True
  | s :: t :: w => s ≠ t ∧ NoRepeat (t :: w)

/-- The entry of the transfer matrix between two successive arrivals is `1` exactly when the two lines
differ. -/
theorem B_arrival (S : Vtx) (s t : Fin 5) :
    B (step (step S s) t, t) (step S s, s) = 1 ↔ t ≠ s := by
  revert S s t
  decide +kernel

theorem follows_arrivals_aux : ∀ (w : List (Fin 5)) (S : Vtx), Follows (arrivals S w) ↔ NoRepeat w
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | s :: t :: w, S => by
      have ih := follows_arrivals_aux (t :: w) (step S s)
      have key : Follows (arrivals S (s :: t :: w)) ↔
          (B (step (step S s) t, t) (step S s, s) = 1 ∧ Follows (arrivals (step S s) (t :: w))) :=
        Iff.rfl
      rw [key, B_arrival, ih]
      show (t ≠ s ∧ NoRepeat (t :: w)) ↔ (s ≠ t ∧ NoRepeat (t :: w))
      exact ⟨fun h => ⟨Ne.symm h.1, h.2⟩, fun h => ⟨Ne.symm h.1, h.2⟩⟩

/-- The arrivals along a word follow one another in the walk exactly when no line is taken twice in
succession. -/
theorem follows_arrivals_iff (S : Vtx) (w : List (Fin 5)) :
    Follows (arrivals S w) ↔ NoRepeat w :=
  follows_arrivals_aux w S

/-- The vertex reached from `S` along a word of lines. -/
def endpoint (S : Vtx) (w : List (Fin 5)) : Vtx :=
  w.foldl step S

/-- A first return to the origin: a path of the walk that is back at the origin after its last step and
not before. -/
def IsFirstReturn (w : List (Fin 5)) : Prop :=
  w ≠ [] ∧ NoRepeat w ∧ endpoint vEmpty w = vEmpty ∧
    ∀ k : ℕ, 0 < k → k < w.length → endpoint vEmpty (w.take k) ≠ vEmpty

/-- The word `w` traversed `j` times in succession. -/
def traversed (w : List (Fin 5)) : ℕ → List (Fin 5)
  | 0 => []
  | j + 1 => w ++ traversed w j

/-- A word can be traversed again when its last line differs from its first. -/
def Repeatable (w : List (Fin 5)) : Prop :=
  w.getLast? ≠ w.head?

/-! ## The join -/

/-- Two words without a line twice in succession join to such a word exactly when the last line of the
first differs from the first line of the second. -/
theorem noRepeat_append : ∀ (a b : List (Fin 5)),
    NoRepeat (a ++ b) ↔ NoRepeat a ∧ NoRepeat b ∧ ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, x ≠ y
  | [], b => by
      show NoRepeat b ↔ (True ∧ NoRepeat b ∧ ∀ x ∈ (none : Option (Fin 5)), ∀ y ∈ b.head?, x ≠ y)
      refine ⟨fun h => ⟨trivial, h, fun x hx => ?_⟩, fun h => h.2.1⟩
      have hx' : (none : Option (Fin 5)) = some x := hx
      exact absurd hx' (by simp)
  | [x], [] => by
      show True ↔ (True ∧ True ∧ ∀ x' ∈ some x, ∀ y ∈ (none : Option (Fin 5)), x' ≠ y)
      refine ⟨fun _ => ⟨trivial, trivial, fun x' _ y hy => ?_⟩, fun _ => trivial⟩
      have hy' : (none : Option (Fin 5)) = some y := hy
      exact absurd hy' (by simp)
  | [x], y :: b => by
      show (x ≠ y ∧ NoRepeat (y :: b)) ↔
        (True ∧ NoRepeat (y :: b) ∧ ∀ x' ∈ some x, ∀ y' ∈ some y, x' ≠ y')
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨trivial, h2, fun x' hx' y' hy' => ?_⟩
        have hx'' : some x = some x' := hx'
        have hy'' : some y = some y' := hy'
        rw [← Option.some.inj hx'', ← Option.some.inj hy'']
        exact h1
      · rintro ⟨-, h2, h3⟩
        exact ⟨h3 x rfl y rfl, h2⟩
  | x :: y :: a, b => by
      have ih := noRepeat_append (y :: a) b
      have e1 : (x :: y :: a) ++ b = x :: y :: (a ++ b) := rfl
      have e2 : (x :: y :: a).getLast? = (y :: a).getLast? := by
        first
        | rfl
        | exact List.getLast?_cons_cons
      rw [e1, e2]
      show (x ≠ y ∧ NoRepeat ((y :: a) ++ b)) ↔
        ((x ≠ y ∧ NoRepeat (y :: a)) ∧ NoRepeat b ∧ ∀ x' ∈ (y :: a).getLast?, ∀ y' ∈ b.head?, x' ≠ y')
      rw [ih]
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem join_iff (a : Fin 5) (v : List (Fin 5)) :
    (∀ x ∈ (a :: v).getLast?, ∀ y ∈ (a :: v).head?, x ≠ y) ↔ Repeatable (a :: v) := by
  obtain ⟨l, hl⟩ : ∃ l, (a :: v).getLast? = some l := ⟨_, rfl⟩
  have h2 : (a :: v).head? = some a := rfl
  rw [Repeatable, hl, h2]
  constructor
  · intro h e
    exact h l rfl a rfl (Option.some.inj e)
  · intro h x hx y hy e
    apply h
    have hx' : some l = some x := hx
    have hy' : some a = some y := hy
    rw [hx', hy', e]

theorem traversed_succ (w : List (Fin 5)) (j : ℕ) : traversed w (j + 1) = w ++ traversed w j := rfl

theorem head?_traversed (a : Fin 5) (v : List (Fin 5)) (j : ℕ) :
    (traversed (a :: v) (j + 1)).head? = (a :: v).head? := rfl

theorem noRepeat_cons_append_traversed (a : Fin 5) (v : List (Fin 5)) (hw : NoRepeat (a :: v))
    (j : ℕ) :
    NoRepeat ((a :: v) ++ traversed (a :: v) (j + 1)) ↔
      NoRepeat (traversed (a :: v) (j + 1)) ∧ Repeatable (a :: v) := by
  rw [noRepeat_append, head?_traversed, join_iff]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hw, h.1, h.2⟩⟩

/-- A path traversed twice or more in succession is a path exactly when its last line differs from its
first. -/
theorem noRepeat_traversed_iff {w : List (Fin 5)} (hne : w ≠ []) (hw : NoRepeat w) (j : ℕ)
    (hj : 2 ≤ j) : NoRepeat (traversed w j) ↔ Repeatable w := by
  obtain ⟨a, v, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  clear hj hne
  induction k with
  | zero =>
    show NoRepeat ((a :: v) ++ traversed (a :: v) (0 + 1)) ↔ Repeatable (a :: v)
    rw [noRepeat_cons_append_traversed a v hw 0]
    have h1 : NoRepeat (traversed (a :: v) (0 + 1)) := by
      show NoRepeat ((a :: v) ++ [])
      rw [List.append_nil]
      exact hw
    exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
  | succ k ih =>
    show NoRepeat ((a :: v) ++ traversed (a :: v) (k + 1 + 1)) ↔ Repeatable (a :: v)
    have ih' : NoRepeat (traversed (a :: v) (k + 1 + 1)) ↔ Repeatable (a :: v) := ih
    rw [noRepeat_cons_append_traversed a v hw (k + 1), ih']
    exact ⟨fun h => h.2, fun h => ⟨h, h⟩⟩

/-- **The join.** A first return traversed twice in succession is a path of the walk exactly when its
last line differs from its first. -/
theorem follows_twice_iff {w : List (Fin 5)} (hw : IsFirstReturn w) :
    Follows (arrivals vEmpty (w ++ w)) ↔ Repeatable w := by
  rw [follows_arrivals_iff]
  have h : w ++ w = traversed w 2 := by
    show w ++ w = w ++ (w ++ [])
    rw [List.append_nil]
  rw [h]
  exact noRepeat_traversed_iff hw.1 hw.2.1 2 le_rfl

/-- The same for every number of traversals from two on. -/
theorem follows_traversed_iff {w : List (Fin 5)} (hw : IsFirstReturn w) (j : ℕ) (hj : 2 ≤ j) :
    Follows (arrivals vEmpty (traversed w j)) ↔ Repeatable w := by
  rw [follows_arrivals_iff]
  exact noRepeat_traversed_iff hw.1 hw.2.1 j hj

theorem endpoint_append (S : Vtx) (a b : List (Fin 5)) :
    endpoint S (a ++ b) = endpoint (endpoint S a) b := by
  simp [endpoint, List.foldl_append]

/-- Every traversal of a first return ends at the origin. -/
theorem endpoint_traversed {w : List (Fin 5)} (hw : IsFirstReturn w) (j : ℕ) :
    endpoint vEmpty (traversed w j) = vEmpty := by
  induction j with
  | zero => rfl
  | succ j ih => rw [traversed_succ, endpoint_append, hw.2.2.1, ih]

/-! ## The first returns by their first and their last line -/

/-- One path after its first step, along the line `p`. -/
def startLine (p : Fin 5) (x : Flag) : ℤ :=
  if x = (step vEmpty p, p) then 1 else 0

/-- The number of first returns of `n + 2` steps that leave the origin along `p` and arrive along `q`,
from the transfer matrix: the walk of `B` with the paths at the origin removed. -/
def retLines (p q : Fin 5) (n : ℕ) : ℤ :=
  walkB (killB^[n] (startLine p)) (vEmpty, q)

theorem startLine_eq (p : Fin 5) : startLine p = ReturnTables.Ep p *ᵥ ReturnTables.Kv 0 :=
  ReturnTables.D_start p

/-- The count read on the eleven classes. -/
theorem retLines_eq_Rd (p q : Fin 5) (n : ℕ) :
    retLines p q n = ∑ i, ReturnTables.Rd p q i * ReturnTables.Kv n i := by
  rw [retLines, startLine_eq, ReturnTables.killB_iter_Ep, ReturnTables.walkB_Ep]

theorem retLines_pp (p : Fin 5) (n : ℕ) : retLines p p n = ReturnTables.ceq n := by
  rw [retLines_eq_Rd, ReturnTables.Rd_congr (show p = p ↔ (0 : Fin 5) = 0 from by simp)]
  try rfl

/-! ### Counting the paths of a walk by their words -/

/-- The words of `n` lines. -/
def words : ℕ → Finset (List (Fin 5))
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ words n).image fun x => x.1 :: x.2

theorem mem_words : ∀ {n : ℕ} {w : List (Fin 5)}, w ∈ words n ↔ w.length = n
  | 0, w => by
      rw [words, Finset.mem_singleton]
      exact ⟨fun h => by rw [h]; rfl, fun h => List.eq_nil_of_length_eq_zero h⟩
  | n + 1, w => by
      rw [words, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Finset.mem_product] at hx
        rw [List.length_cons, mem_words.1 hx.2]
      · intro h
        cases w with
        | nil => exact absurd h (by simp)
        | cons s v =>
          refine ⟨(s, v), Finset.mem_product.2 ⟨Finset.mem_univ _, mem_words.2 ?_⟩, rfl⟩
          rw [List.length_cons] at h
          show v.length = n
          omega

theorem ite_sum_zero {α : Type*} (s : Finset α) (c : Prop) [Decidable c] (f : α → ℤ) :
    (if c then ∑ a ∈ s, f a else 0) = ∑ a ∈ s, if c then f a else 0 := by
  split_ifs <;> simp

theorem sum_words_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List (Fin 5) → M) :
    ∑ w ∈ words (n + 1), f w = ∑ s : Fin 5, ∑ w ∈ words n, f (s :: w) := by
  rw [words, Finset.sum_image, Finset.sum_product]
  intro x _ y _ h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

section Walk

variable {P : Type*}

/-- One step of a walk on positions `P`, in the pull form: the paths at `(y, s)` are those at
`(pre y s, t)` with `t ≠ s`, followed by the line `s`; the paths at a removed position are dropped. -/
def pullK (pre : P → Fin 5 → P) (bad : P → Prop) [DecidablePred bad] (v : P × Fin 5 → ℤ)
    (x : P × Fin 5) : ℤ :=
  if bad x.1 then 0 else ∑ t : Fin 5, if t = x.2 then 0 else v (pre x.1 x.2, t)

/-- The path along a word from `y` avoids the removed positions after each of its steps. -/
def Avoid (mv : P → Fin 5 → P) (bad : P → Prop) : P → List (Fin 5) → Prop
  | _, [] => True
  | y, s :: w => ¬ bad (mv y s) ∧ Avoid mv bad (mv y s) w

/-- The position and the line after a word, from the position and the line `x`. -/
def final (mv : P → Fin 5 → P) : P × Fin 5 → List (Fin 5) → P × Fin 5
  | x, [] => x
  | x, s :: w => final mv (mv x.1 s, s) w

theorem final_eq (mv : P → Fin 5 → P) : ∀ (w : List (Fin 5)) (y : P) (t : Fin 5),
    final mv (y, t) w = (w.foldl mv y, (t :: w).getLast (List.cons_ne_nil t w))
  | [], _, _ => rfl
  | s :: w, y, t => by
      rw [show final mv (y, t) (s :: w) = final mv (mv y s, s) w from rfl, final_eq mv w (mv y s) s]
      rfl

theorem pullK_add (pre : P → Fin 5 → P) (bad : P → Prop) [DecidablePred bad]
    (v w : P × Fin 5 → ℤ) : pullK pre bad (v + w) = pullK pre bad v + pullK pre bad w := by
  funext x
  simp only [pullK, Pi.add_apply]
  split_ifs
  · simp
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp

theorem pullK_zero (pre : P → Fin 5 → P) (bad : P → Prop) [DecidablePred bad] :
    pullK pre bad 0 = 0 := by
  funext x
  simp [pullK]

theorem pullK_iter_add (pre : P → Fin 5 → P) (bad : P → Prop) [DecidablePred bad] (n : ℕ)
    (v w : P × Fin 5 → ℤ) :
    (pullK pre bad)^[n] (v + w) = (pullK pre bad)^[n] v + (pullK pre bad)^[n] w := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      pullK_add, ih]

theorem pullK_iter_zero (pre : P → Fin 5 → P) (bad : P → Prop) [DecidablePred bad] (n : ℕ) :
    (pullK pre bad)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, pullK_zero, ih]

theorem pullK_iter_sum (pre : P → Fin 5 → P) (bad : P → Prop) [DecidablePred bad] (n : ℕ)
    (F : Fin 5 → P × Fin 5 → ℤ) :
    (pullK pre bad)^[n] (∑ s, F s) = ∑ s, (pullK pre bad)^[n] (F s) := by
  simp only [Fin.sum_univ_five, pullK_iter_add]

theorem pullK_iter_ite (pre : P → Fin 5 → P) (bad : P → Prop) [DecidablePred bad] (n : ℕ)
    (c : Prop) [Decidable c] (v : P × Fin 5 → ℤ) :
    (pullK pre bad)^[n] (if c then v else 0) = if c then (pullK pre bad)^[n] v else 0 := by
  split_ifs
  · rfl
  · exact pullK_iter_zero pre bad n

/-- One step from one path. -/
theorem pullK_delta [DecidableEq P] (pre mv : P → Fin 5 → P) (bad : P → Prop) [DecidablePred bad]
    (h1 : ∀ y s, pre (mv y s) s = y) (h2 : ∀ y s, mv (pre y s) s = y) (x0 : P × Fin 5) :
    pullK pre bad (fun x => if x = x0 then 1 else 0) =
      ∑ s : Fin 5, if s ≠ x0.2 ∧ ¬ bad (mv x0.1 s) then
        (fun x => if x = (mv x0.1 s, s) then (1 : ℤ) else 0) else 0 := by
  funext x
  obtain ⟨y, s⟩ := x
  have lhs : pullK pre bad (fun x => if x = x0 then 1 else 0) (y, s) =
      if ¬ bad y ∧ x0.2 ≠ s ∧ pre y s = x0.1 then 1 else 0 := by
    simp only [pullK]
    rw [Finset.sum_eq_single x0.2]
    · by_cases hb : bad y
      · simp [hb]
      · by_cases hs : x0.2 = s
        · simp [hb, hs]
        · by_cases hp : pre y s = x0.1
          · have hx : (pre y s, x0.2) = x0 := Prod.ext hp rfl
            simp [hb, hs, hp, hx]
          · have hx : (pre y s, x0.2) ≠ x0 := fun h => hp (congrArg Prod.fst h)
            simp [hb, hs, hp, hx]
    · intro t _ ht
      have hx : (pre y s, t) ≠ x0 := fun h => ht (congrArg Prod.snd h)
      simp [hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have rhs : (∑ s' : Fin 5, if s' ≠ x0.2 ∧ ¬ bad (mv x0.1 s') then
        (fun x => if x = (mv x0.1 s', s') then (1 : ℤ) else 0) else 0) (y, s) =
      if s ≠ x0.2 ∧ ¬ bad (mv x0.1 s) ∧ y = mv x0.1 s then 1 else 0 := by
    rw [Finset.sum_apply, Finset.sum_eq_single s]
    · by_cases hc : s ≠ x0.2 ∧ ¬ bad (mv x0.1 s)
      · rw [if_pos hc]
        by_cases hy : y = mv x0.1 s
        · have hx : (y, s) = (mv x0.1 s, s) := by rw [hy]
          simp [hc.1, hc.2, hy]
        · have hx : (y, s) ≠ (mv x0.1 s, s) := fun h => hy (congrArg Prod.fst h)
          simp [hx, hy]
      · rw [if_neg hc]
        have hn : ¬ (s ≠ x0.2 ∧ ¬ bad (mv x0.1 s) ∧ y = mv x0.1 s) := fun h => hc ⟨h.1, h.2.1⟩
        simp [hn]
    · intro t _ ht
      have hx : (y, s) ≠ (mv x0.1 t, t) := fun h => ht (congrArg Prod.snd h).symm
      split_ifs <;> simp [hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [lhs, rhs]
  have key : (¬ bad y ∧ x0.2 ≠ s ∧ pre y s = x0.1) ↔
      (s ≠ x0.2 ∧ ¬ bad (mv x0.1 s) ∧ y = mv x0.1 s) := by
    constructor
    · rintro ⟨hb, hs, hp⟩
      have hy : y = mv x0.1 s := by rw [← hp, h2]
      refine ⟨Ne.symm hs, ?_, hy⟩
      rw [← hy]
      exact hb
    · rintro ⟨hs, hb, hy⟩
      subst hy
      exact ⟨hb, Ne.symm hs, h1 x0.1 s⟩
  simp only [key]

open Classical in
/-- **The walk counts the words.** After `n` steps from one path at `x0`, the paths at `x` are the words
of `n` lines with no line twice in succession (after the line of `x0`), avoiding the removed positions,
and ending at `x`. -/
theorem pullK_iter_delta [DecidableEq P] (pre mv : P → Fin 5 → P) (bad : P → Prop)
    [DecidablePred bad] (h1 : ∀ y s, pre (mv y s) s = y) (h2 : ∀ y s, mv (pre y s) s = y) (n : ℕ) :
    ∀ (x0 x : P × Fin 5),
      (pullK pre bad)^[n] (fun x' => if x' = x0 then 1 else 0) x =
        ∑ w ∈ words n,
          if NoRepeat (x0.2 :: w) ∧ Avoid mv bad x0.1 w ∧ final mv x0 w = x then 1 else 0 := by
  induction n with
  | zero =>
    intro x0 x
    rw [Function.iterate_zero, id_eq, words, Finset.sum_singleton]
    by_cases h : x = x0
    · subst h
      have hc : NoRepeat [x.2] ∧ Avoid mv bad x.1 [] ∧ final mv x [] = x := ⟨trivial, trivial, rfl⟩
      rw [if_pos rfl, if_pos hc]
    · have hc : ¬ (NoRepeat [x0.2] ∧ Avoid mv bad x0.1 [] ∧ final mv x0 [] = x) :=
        fun hc => h hc.2.2.symm
      rw [if_neg h, if_neg hc]
  | succ n ih =>
    intro x0 x
    rw [Function.iterate_succ_apply, pullK_delta pre mv bad h1 h2, pullK_iter_sum, Finset.sum_apply,
      sum_words_succ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pullK_iter_ite]
    by_cases hc : s ≠ x0.2 ∧ ¬ bad (mv x0.1 s)
    · rw [if_pos hc, ih]
      refine Finset.sum_congr rfl fun w _ => ?_
      have e : (NoRepeat (x0.2 :: s :: w) ∧ Avoid mv bad x0.1 (s :: w) ∧ final mv x0 (s :: w) = x) ↔
          (NoRepeat (s :: w) ∧ Avoid mv bad (mv x0.1 s) w ∧ final mv (mv x0.1 s, s) w = x) := by
        show ((x0.2 ≠ s ∧ NoRepeat (s :: w)) ∧ (¬ bad (mv x0.1 s) ∧ Avoid mv bad (mv x0.1 s) w) ∧
          final mv (mv x0.1 s, s) w = x) ↔ _
        exact ⟨fun h => ⟨h.1.2, h.2.1.2, h.2.2⟩,
          fun h => ⟨⟨Ne.symm hc.1, h.1⟩, ⟨hc.2, h.2.1⟩, h.2.2⟩⟩
      simp only [e]
    · rw [if_neg hc, Pi.zero_apply]
      symm
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]
      rintro ⟨h1', h2', -⟩
      exact hc ⟨Ne.symm h1'.1, h2'.1⟩

open Classical in
/-- The readout of a walk in the pull form: one more step along `q` into the positions weighted by
`R`. -/
theorem pullK_read [DecidableEq P] [Fintype P] (pre mv : P → Fin 5 → P) (bad : P → Prop)
    [DecidablePred bad] (h1 : ∀ y s, pre (mv y s) s = y) (h2 : ∀ y s, mv (pre y s) s = y) (n : ℕ)
    (x0 : P × Fin 5) (q : Fin 5) (R : P → ℤ) :
    ∑ x : P, R x * ∑ t : Fin 5,
        (if t = q then 0 else (pullK pre bad)^[n] (fun x' => if x' = x0 then 1 else 0) (pre x q, t)) =
      ∑ w ∈ words n, if NoRepeat (x0.2 :: w) ∧ Avoid mv bad x0.1 w ∧ (final mv x0 w).2 ≠ q then
        R (mv (final mv x0 w).1 q) else 0 := by
  simp only [pullK_iter_delta pre mv bad h1 h2 n]
  have hx : ∀ x : P, R x * ∑ t : Fin 5, (if t = q then 0 else ∑ w ∈ words n,
      (if NoRepeat (x0.2 :: w) ∧ Avoid mv bad x0.1 w ∧ final mv x0 w = (pre x q, t) then (1 : ℤ)
        else 0)) =
      ∑ w ∈ words n, ∑ t : Fin 5,
        (if t ≠ q ∧ (NoRepeat (x0.2 :: w) ∧ Avoid mv bad x0.1 w) ∧ final mv x0 w = (pre x q, t) then
          R x else 0) := by
    intro x
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = q
    · simp [ht]
    · rw [if_neg ht, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> first | (exfalso; tauto) | simp
  rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  set f := final mv x0 w with hf
  rw [Finset.sum_eq_single (mv f.1 q)]
  · rw [Finset.sum_eq_single f.2]
    · have hpre : f = (pre (mv f.1 q) q, f.2) := Prod.ext (h1 f.1 q).symm rfl
      split_ifs <;> first | rfl | (exfalso; tauto)
    · intro t _ ht
      rw [if_neg]
      rintro ⟨-, -, h⟩
      exact ht (congrArg Prod.snd h).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx'
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]
    rintro ⟨-, -, h⟩
    have hf1 : f.1 = pre x q := congrArg Prod.fst h
    apply hx'
    rw [← h2 x q, hf1]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Walk

/-! ### The walk of `B` counts the first returns -/

theorem killB_eq_pullK : killB = pullK step (fun S => S = vEmpty) := by
  funext v x
  simp only [killB, pullK, walkB]
  split_ifs with h
  · rfl
  · rw [Problem.Det80.sum_B_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = x.2
    · simp [ht]
    · simp [ht]

theorem avoid_iff (y : Vtx) (u : List (Fin 5)) :
    Avoid step (fun S => S = vEmpty) y u ↔
      ∀ k, 0 < k → k ≤ u.length → endpoint y (u.take k) ≠ vEmpty := by
  induction u generalizing y with
  | nil =>
    exact ⟨fun _ k hk hk' => absurd (lt_of_lt_of_le hk hk') (lt_irrefl 0), fun _ => trivial⟩
  | cons s u ih =>
    show (¬ step y s = vEmpty ∧ Avoid step (fun S => S = vEmpty) (step y s) u) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h0, h⟩ k hk hk'
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        exact h0
      · have hle : j ≤ u.length := by simp at hk'; omega
        exact h j hj hle
    · intro h
      refine ⟨h 1 (by norm_num) (by simp), fun k hk hk' => ?_⟩
      have := h (k + 1) (by omega) (by simp; omega)
      exact this

theorem step_eq_vEmpty_iff (E : Vtx) (q : Fin 5) : step E q = vEmpty ↔ E = step vEmpty q := by
  constructor
  · intro h
    rw [← h, step_step]
  · intro h
    rw [h, step_step]

theorem step_vEmpty_ne : ∀ p : Fin 5, step vEmpty p ≠ vEmpty := by decide +kernel

theorem getLast?_cons_eq (p : Fin 5) (w : List (Fin 5)) :
    (p :: w).getLast? = some ((p :: w).getLast (List.cons_ne_nil p w)) := rfl

theorem getLast?_snoc : ∀ (p : Fin 5) (w : List (Fin 5)) (q : Fin 5), (p :: w ++ [q]).getLast? = some q
  | _, [], _ => rfl
  | p, a :: w, q => by
      show (p :: a :: (w ++ [q])).getLast? = some q
      rw [List.getLast?_cons_cons]
      exact getLast?_snoc a w q

/-- A word `p w q` is a first return exactly when the walk counts it: the path `p w` has no line twice in
succession, avoids the origin after its first step, and arrives next to the origin along a line other
than `q`. -/
theorem isFirstReturn_iff (p q : Fin 5) (w : List (Fin 5)) :
    IsFirstReturn (p :: w ++ [q]) ↔
      NoRepeat (p :: w) ∧ Avoid step (fun S => S = vEmpty) (step vEmpty p) w ∧
        (final step (step vEmpty p, p) w).1 = step vEmpty q ∧
        (final step (step vEmpty p, p) w).2 ≠ q := by
  rw [final_eq]
  simp only
  have hnr : NoRepeat (p :: w ++ [q]) ↔
      NoRepeat (p :: w) ∧ (p :: w).getLast (List.cons_ne_nil p w) ≠ q := by
    rw [noRepeat_append, getLast?_cons_eq]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3 _ rfl q rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, trivial, fun x hx y hy => ?_⟩
      have hx' : some ((p :: w).getLast (List.cons_ne_nil p w)) = some x := hx
      have hy' : some q = some y := hy
      rw [← Option.some.inj hx', ← Option.some.inj hy']
      exact h2
  have hend : endpoint vEmpty (p :: w ++ [q]) = vEmpty ↔
      w.foldl step (step vEmpty p) = step vEmpty q := by
    rw [endpoint_append]
    exact step_eq_vEmpty_iff _ q
  have htake : (∀ k : ℕ, 0 < k → k < (p :: w ++ [q]).length →
      endpoint vEmpty ((p :: w ++ [q]).take k) ≠ vEmpty) ↔
      Avoid step (fun S => S = vEmpty) (step vEmpty p) w := by
    have hav : Avoid step (fun S => S = vEmpty) vEmpty (p :: w) ↔
        Avoid step (fun S => S = vEmpty) (step vEmpty p) w := by
      show (¬ step vEmpty p = vEmpty ∧ Avoid step (fun S => S = vEmpty) (step vEmpty p) w) ↔ _
      exact ⟨fun h => h.2, fun h => ⟨step_vEmpty_ne p, h⟩⟩
    rw [← hav, avoid_iff]
    have hl : (p :: w ++ [q]).length = (p :: w).length + 1 := by simp
    rw [hl]
    constructor
    · intro h k hk hk'
      have := h k hk (by omega)
      rwa [List.take_append_of_le_length hk'] at this
    · intro h k hk hk'
      rw [List.take_append_of_le_length (by omega)]
      exact h k hk (by omega)
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    rw [hnr] at h2
    rw [hend] at h3
    rw [htake] at h4
    exact ⟨h2.1, h4, h3, h2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by simp, hnr.2 ⟨h1, h4⟩, hend.2 h3, htake.2 h2⟩

open Classical in
/-- The walk counts the first returns by their words. -/
theorem retLines_eq_sum_words (p q : Fin 5) (n : ℕ) :
    retLines p q n = ∑ w ∈ words n, if IsFirstReturn (p :: w ++ [q]) then 1 else 0 := by
  have hstart : startLine p = fun x => if x = (step vEmpty p, p) then 1 else 0 := rfl
  have hw : retLines p q n = ∑ t : Fin 5, if t ≠ q then
      (killB^[n] (startLine p)) (step vEmpty q, t) else 0 :=
    Problem.Det80.sum_B_mul (vEmpty, q) (killB^[n] (startLine p))
  rw [hw, hstart, killB_eq_pullK]
  simp only [pullK_iter_delta step step (fun S => S = vEmpty) step_step step_step n, ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [isFirstReturn_iff]
  rw [Finset.sum_eq_single (final step (step vEmpty p, p) w).2]
  · by_cases hA : NoRepeat (p :: w) ∧ Avoid step (fun S => S = vEmpty) (step vEmpty p) w ∧
        (final step (step vEmpty p, p) w).1 = step vEmpty q ∧ (final step (step vEmpty p, p) w).2 ≠ q
    · rw [if_pos hA.2.2.2, if_pos ⟨hA.1, hA.2.1, Prod.ext hA.2.2.1 rfl⟩, if_pos hA]
    · rw [if_neg hA]
      split_ifs with h1 h2
      · exact absurd ⟨h2.1, h2.2.1, congrArg Prod.fst h2.2.2, h1⟩ hA
      · rfl
      · rfl
  · intro t _ ht
    split_ifs with h1 h2
    · exact absurd (congrArg Prod.snd h2.2.2).symm ht
    · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
/-- The first returns of `n + 2` steps with the first line `p` and the last line `q` are the words
`p w q` with `w` of `n` lines. -/
theorem ncard_firstReturns (p q : Fin 5) (n : ℕ) :
    Set.ncard {w : List (Fin 5) | IsFirstReturn w ∧ w.length = n + 2 ∧ w.head? = some p ∧
        w.getLast? = some q} =
      ((words n).filter fun w => IsFirstReturn (p :: w ++ [q])).card := by
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun w _ => p :: w ++ [q])
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter, mem_words] at hw
    rw [Set.mem_setOf_eq]
    refine ⟨hw.2, ?_, rfl, getLast?_snoc p w q⟩
    simp [hw.1]
  · intro a b _ _ h
    simpa using h
  · intro u hu
    rw [Set.mem_setOf_eq] at hu
    obtain ⟨hfr, hlen, hhead, hlast⟩ := hu
    cases u with
    | nil => simp at hlen
    | cons a rest =>
      have ha : a = p := by simpa using hhead
      have hrest : rest ≠ [] := by
        rintro rfl
        simp at hlen
      have hq : rest.getLast hrest = q := by
        obtain ⟨b, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest
        have e1 : (a :: b :: rest').getLast? = some ((b :: rest').getLast hrest) := rfl
        rw [e1] at hlast
        exact Option.some.inj hlast
      have hu : p :: rest.dropLast ++ [q] = a :: rest := by
        rw [ha, List.cons_append, ← hq, List.dropLast_append_getLast hrest]
      refine ⟨rest.dropLast, ?_, hu⟩
      rw [Finset.mem_coe, Finset.mem_filter, mem_words]
      refine ⟨?_, ?_⟩
      · rw [List.length_dropLast]
        simp at hlen
        omega
      · rw [hu]
        exact hfr

/-- The transfer matrix counts the first returns. -/
theorem retLines_eq_ncard (p q : Fin 5) (n : ℕ) :
    retLines p q n =
      (Set.ncard {w : List (Fin 5) | IsFirstReturn w ∧ w.length = n + 2 ∧ w.head? = some p ∧
        w.getLast? = some q} : ℤ) := by
  classical
  rw [ncard_firstReturns, retLines_eq_sum_words, Finset.card_filter]
  push_cast
  rfl

/-- The count depends only on whether the first and the last line are equal. -/
theorem retLines_symm (p q p' q' : Fin 5) (h : p = q ↔ p' = q') (n : ℕ) :
    retLines p q n = retLines p' q' n := by
  rw [retLines_eq_Rd, retLines_eq_Rd, ReturnTables.Rd_congr h]

theorem killB_iter_eq (n : ℕ) (v : Flag → ℤ) : killB^[n] v = (Kmat ^ n) *ᵥ v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, killB_eq, Matrix.mulVec_mulVec, pow_succ']

theorem killB_startB : killB startB = (4 : ℤ) • ∑ p : Fin 5, startLine p := by
  funext x
  rw [ReturnTables.D_killB_startB x]
  simp [startLine, Finset.sum_apply]

theorem sum_origin (f : Flag → ℤ) :
    (∑ x : Flag, if x.1 = vEmpty then f x else 0) = ∑ q : Fin 5, f (vEmpty, q) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single vEmpty]
  · simp
  · intro S _ hS
    simp [hS]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem rr_dot (w : Flag → ℤ) : rr ⬝ᵥ w = ∑ q : Fin 5, walkB w (vEmpty, q) := by
  rw [← sum_origin (walkB w)]
  simp only [dotProduct, rr, walkB, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The walk of `Problem.Returns` from the origin is four times the walks after the first step. -/
theorem retB_eq_sum_retLines (n : ℕ) :
    retB (n + 1) = 4 * ∑ p : Fin 5, ∑ q : Fin 5, retLines p q n := by
  rw [retB_eq, survB, Function.iterate_succ_apply, killB_startB, killB_iter_eq, Matrix.mulVec_smul,
    Matrix.mulVec_sum, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  refine congrArg (fun z => 4 * z) (Finset.sum_congr rfl fun p _ => ?_)
  rw [rr_dot, ← killB_iter_eq]
  exact Finset.sum_congr rfl fun q _ => rfl

/-- The first returns whose last line is their first line: `1/5` on the first step and `1/4` on each
later one. -/
noncomputable def Feq : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if k < 2 then 0 else (4 / 5 : ℚ) * (∑ p : Fin 5, (retLines p p (k - 2) : ℚ)) / 4 ^ k

/-- The first returns whose last line differs from their first line. -/
noncomputable def Fne : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if k < 2 then 0
    else (4 / 5 : ℚ) * (∑ p : Fin 5, ∑ q : Fin 5, if p = q then 0 else (retLines p q (k - 2) : ℚ)) /
      4 ^ k

theorem sum_split (f : Fin 5 → Fin 5 → ℚ) (p : Fin 5) :
    ∑ q, f p q = f p p + ∑ q, (if p = q then 0 else f p q) := by
  have h : ∀ q, f p q = (if p = q then f p q else 0) + (if p = q then 0 else f p q) := by
    intro q
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun q _ => h q), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem Feq_add_Fne : Feq + Fne = F := by
  ext k
  rw [map_add]
  rcases (show k < 2 ∨ 2 ≤ k by omega) with hk | hk
  · interval_cases k <;> simp [Feq, Fne, F, coeff_mk, D_ret0]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [Feq, Fne, F, coeff_mk, if_neg (show ¬ j + 2 < 2 by omega),
      if_neg (show j + 2 ≠ 0 by omega), show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
    rw [retB_eq_sum_retLines j]
    push_cast
    have hs : ∀ p : Fin 5, ∑ q : Fin 5, (retLines p q j : ℚ) =
        (retLines p p j : ℚ) + ∑ q : Fin 5, (if p = q then 0 else (retLines p q j : ℚ)) :=
      fun p => sum_split (fun p q => (retLines p q j : ℚ)) p
    rw [Finset.sum_congr rfl (fun p _ => hs p), Finset.sum_add_distrib]
    ring

theorem coeff_Feq (j : ℕ) : coeff (j + 2) Feq = 4 * (ReturnTables.ceq j : ℚ) / 4 ^ (j + 2) := by
  rw [Feq, coeff_mk, if_neg (show ¬ j + 2 < 2 by omega), show j + 2 - 2 = j by omega]
  simp only [retLines_pp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem coeff_Feq_all (k : ℕ) :
    coeff k Feq = if k < 2 then 0 else 4 * (ReturnTables.ceq (k - 2) : ℚ) / 4 ^ k := by
  rcases (show k < 2 ∨ 2 ≤ k by omega) with hk | hk
  · rw [if_pos hk, Feq, coeff_mk, if_pos hk]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [if_neg (show ¬ j + 2 < 2 by omega), coeff_Feq, show j + 2 - 2 = j by omega]

theorem coeff_mul_D7 (G : PowerSeries ℚ) (k : ℕ) :
    coeff k (G * ((16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3) *
        (64 + 32 * X + 16 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4))) =
      1024 * coeff k G - 192 * (if 2 ≤ k then coeff (k - 2) G else 0) -
        320 * (if 3 ≤ k then coeff (k - 3) G else 0) - 144 * (if 4 ≤ k then coeff (k - 4) G else 0) -
        90 * (if 5 ≤ k then coeff (k - 5) G else 0) - 27 * (if 6 ≤ k then coeff (k - 6) G else 0) -
        9 * (if 7 ≤ k then coeff (k - 7) G else 0) := by
  have h : G * ((16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3) *
      (64 + 32 * X + 16 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4)) =
      C (1024 : ℚ) * G - C (192 : ℚ) * (G * X ^ 2) - C (320 : ℚ) * (G * X ^ 3) -
        C (144 : ℚ) * (G * X ^ 4) - C (90 : ℚ) * (G * X ^ 5) - C (27 : ℚ) * (G * X ^ 6) -
        C (9 : ℚ) * (G * X ^ 7) := by
    simp only [map_ofNat]
    ring
  rw [h, map_sub, map_sub, map_sub, map_sub, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X_pow',
    coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_X_pow']

/-- `Feq(ζ) (16 − 8ζ − 3ζ² − 3ζ³)(64 + 32ζ + 16ζ² + 6ζ³ + 3ζ⁴) = 3ζ⁶ (1 + ζ)(4 + 2ζ + ζ²)`. -/
theorem Feq_identity :
    Feq * ((16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3) *
        (64 + 32 * X + 16 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4)) =
      3 * X ^ 6 * (1 + X) * (4 + 2 * X + X ^ 2) := by
  ext k
  rw [coeff_mul_D7, show (3 * X ^ 6 * (1 + X) * (4 + 2 * X + X ^ 2) : PowerSeries ℚ) =
      C (12 : ℚ) * X ^ 6 + C (18 : ℚ) * X ^ 7 + C (9 : ℚ) * X ^ 8 + C (3 : ℚ) * X ^ 9 by
    simp only [map_ofNat]; ring]
  rw [map_add, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow,
    coeff_X_pow, coeff_X_pow, coeff_X_pow]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := ReturnTables.D_ceq
  rcases (show k ≤ 9 ∨ 10 ≤ k by omega) with hk | hk
  · interval_cases k <;> norm_num [coeff_Feq_all, c0, c1, c2, c3, c4, c5, c6, c7]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 10 := ⟨k - 10, by omega⟩
    rw [if_pos (by omega : 2 ≤ m + 10), if_pos (by omega : 3 ≤ m + 10), if_pos (by omega : 4 ≤ m + 10),
      if_pos (by omega : 5 ≤ m + 10), if_pos (by omega : 6 ≤ m + 10), if_pos (by omega : 7 ≤ m + 10),
      if_neg (by omega : m + 10 ≠ 6), if_neg (by omega : m + 10 ≠ 7), if_neg (by omega : m + 10 ≠ 8),
      if_neg (by omega : m + 10 ≠ 9),
      show m + 10 - 2 = m + 6 + 2 by omega, show m + 10 - 3 = m + 5 + 2 by omega,
      show m + 10 - 4 = m + 4 + 2 by omega, show m + 10 - 5 = m + 3 + 2 by omega,
      show m + 10 - 6 = m + 2 + 2 by omega, show m + 10 - 7 = m + 1 + 2 by omega,
      show m + 10 = m + 8 + 2 by omega,
      coeff_Feq, coeff_Feq, coeff_Feq, coeff_Feq, coeff_Feq, coeff_Feq, coeff_Feq]
    have hq : (ReturnTables.ceq (m + 8) : ℚ) = 3 * ReturnTables.ceq (m + 6) +
        20 * ReturnTables.ceq (m + 5) + 36 * ReturnTables.ceq (m + 4) + 90 * ReturnTables.ceq (m + 3) +
        108 * ReturnTables.ceq (m + 2) + 144 * ReturnTables.ceq (m + 1) := by
      exact_mod_cast ReturnTables.ceq_rec m
    rw [hq]
    field_simp
    ring

/-- `Fne(ζ) (16 − 8ζ − 3ζ² − 3ζ³)(64 + 32ζ + 16ζ² + 6ζ³ + 3ζ⁴) = 4ζ⁴ (1 + ζ)(4 + ζ)²`. -/
theorem Fne_identity :
    Fne * ((16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3) *
        (64 + 32 * X + 16 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4)) =
      4 * X ^ 4 * (1 + X) * (4 + X) ^ 2 := by
  have h1 : Fne = F - Feq := by
    rw [← Feq_add_Fne]
    ring
  have h2 : F * ((16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3) *
      (64 + 32 * X + 16 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4)) =
      X ^ 4 * (1 + X) * (64 + 32 * X + 16 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4) := by
    rw [← mul_assoc, F_identity]
  rw [h1, sub_mul, h2, Feq_identity]
  ring

/-! ## The same with the signs of the words -/

/-- One path after its first step along the line `p`, on the words. -/
def startLineW (p : Fin 5) (y : U 5 × Fin 5) : ℤ :=
  if y = (gU p, p) then 1 else 0

/-- The first returns of `n + 2` steps with the first line `p` and the last line `q`, each counted with
the sign of its word. -/
def sretLines (e : ZMod 2) (p q : Fin 5) (n : ℕ) : ℤ :=
  ∑ x : U 5, if OmegaW e x then sgnW e x * walkW ((killW e)^[n] (startLineW p)) (x, q) else 0

/-- The signed count as the walk combined over the four words of a point. -/
theorem sretLines_C (e : ZMod 2) (p q : Fin 5) (n : ℕ) :
    sretLines e p q n = walkC (killC^[n] (PzC e (startLineW p))) (1, q) := by
  have h1 : sretLines e p q n = Pz e (walkW ((killW e)^[n] (startLineW p))) (1, q) := by
    have h2 := sum_Omega e (fun x => walkW ((killW e)^[n] (startLineW p)) (x, q))
    try dsimp only at h2
    rw [sretLines, h2]
    simp only [Pz, mul_one]
  rw [h1, Pz_eq, walkW_eq, killW_eq, PzC_walk, PzC_iter]

/-- A permutation of the lines together with a map of the words that intertwines the steps, keeps the
words of the origin and carries the signs of one quotient to those of another, keeps the signed counts. -/
theorem sretLines_perm (φ ψ : U 5 → U 5) (σ : Equiv.Perm (Fin 5)) (e e' : ZMod 2)
    (hl : ∀ s x, φ (lmul s x) = lmul (σ s) (φ x)) (ho : ∀ x, omC (φ x) ↔ omC x)
    (hinv1 : ∀ x, ψ (φ x) = x) (hinv2 : ∀ x, φ (ψ x) = x)
    (hg : ∀ s, φ (gU s) = gU (σ s)) (hs : ∀ x, sgnW e' (φ x) = sgnW e x) (p q : Fin 5) (n : ℕ) :
    sretLines e' (σ p) (σ q) n = sretLines e p q n := by
  have hφ : Function.Injective φ := Function.LeftInverse.injective hinv1
  have hstart : (fun z : U 5 × Fin 5 => startLineW (σ p) (φ z.1, σ z.2)) = startLineW p := by
    funext z
    obtain ⟨x, t⟩ := z
    simp only [startLineW]
    by_cases h : (x, t) = (gU p, p)
    · rw [if_pos h]
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hg]
    · rw [if_neg h, if_neg]
      intro h'
      rw [Prod.mk.injEq, ← hg p] at h'
      exact h (Prod.ext (hφ h'.1) (σ.injective h'.2))
  have hW : ∀ x, walkC (killC^[n] (startLineW (σ p))) (φ x, σ q) =
      walkC (killC^[n] (startLineW p)) (x, q) := by
    intro x
    rw [ReturnTables.walkC_comp φ σ hl]
    congr 1
    funext y
    rw [ReturnTables.killC_iter_comp φ σ hl ho n, hstart]
  let Φ : U 5 ≃ U 5 := ⟨φ, ψ, hinv1, hinv2⟩
  simp only [sretLines, walkW_eq, killW_eq]
  rw [← Equiv.sum_comp Φ]
  refine Finset.sum_congr rfl fun x _ => ?_
  show (if OmegaW e' (φ x) then sgnW e' (φ x) * walkC (killC^[n] (startLineW (σ p))) (φ x, σ q)
    else 0) = _
  rw [hW x, hs x]
  have hO : OmegaW e' (φ x) ↔ OmegaW e x := by rw [D_om, D_om, ho]
  simp only [hO]

theorem sretLines_cycle (e : ZMod 2) (p q : Fin 5) (n : ℕ) :
    sretLines e (p + 1) (q + 1) n = sretLines e p q n :=
  sretLines_perm ReturnTables.phiC ReturnTables.psiC (Equiv.addRight 1) e e
    ReturnTables.D_phiC_lmul ReturnTables.D_phiC_om (fun x => (ReturnTables.D_phiC_inv x).1)
    (fun x => (ReturnTables.D_phiC_inv x).2) ReturnTables.D_phiC_g (ReturnTables.D_phiC_sgn e) p q n

theorem sretLines_swap (e : ZMod 2) (p q : Fin 5) (n : ℕ) :
    sretLines (e + 1) (Equiv.swap 3 4 p) (Equiv.swap 3 4 q) n = sretLines e p q n :=
  sretLines_perm ReturnTables.phiT ReturnTables.phiT (Equiv.swap 3 4) e (e + 1)
    ReturnTables.D_phiT_lmul ReturnTables.D_phiT_om ReturnTables.D_phiT_inv ReturnTables.D_phiT_inv
    ReturnTables.D_phiT_g (ReturnTables.D_phiT_sgn e) p q n

theorem sretLines_iter (e : ZMod 2) (k : ℕ) (p q : Fin 5) (n : ℕ) :
    sretLines e ((fun x : Fin 5 => x + 1)^[k] p) ((fun x : Fin 5 => x + 1)^[k] q) n =
      sretLines e p q n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    show sretLines e ((fun x : Fin 5 => x + 1)^[k] p + 1) ((fun x : Fin 5 => x + 1)^[k] q + 1) n = _
    rw [sretLines_cycle, ih]

theorem D_shift : ∀ p q : Fin 5, (fun x : Fin 5 => x + 1)^[p.val] 0 = p ∧
    (fun x : Fin 5 => x + 1)^[p.val] (q - p) = q := by
  decide +kernel

theorem sretLines_zero_first (e : ZMod 2) (p q : Fin 5) (n : ℕ) :
    sretLines e p q n = sretLines e 0 (q - p) n := by
  have h := sretLines_iter e p.val 0 (q - p) n
  rw [(D_shift p q).1, (D_shift p q).2] at h
  exact h

theorem sretLines_00 (q : Fin 5) (n : ℕ) : sretLines 0 0 q n = ReturnTables.sr q n := by
  rw [sretLines_C]
  try rfl

theorem swap34_zero : Equiv.swap (3 : Fin 5) 4 0 = 0 := by decide

theorem sretLines_one (q : Fin 5) (n : ℕ) :
    sretLines 1 0 q n = sretLines 0 0 (Equiv.swap 3 4 q) n := by
  have h := sretLines_swap 0 0 (Equiv.swap 3 4 q) n
  rw [Equiv.swap_apply_self, swap34_zero, zero_add] at h
  exact h

/-- The signed counts of either quotient, by whether the first and the last line are equal. -/
theorem sretLines_eq_sr (e : ZMod 2) (p q : Fin 5) (n : ℕ) :
    sretLines e p q n = if p = q then ReturnTables.sr 0 n else ReturnTables.sr 1 n := by
  have key : ∀ q' : Fin 5,
      sretLines e 0 q' n = if q' = 0 then ReturnTables.sr 0 n else ReturnTables.sr 1 n := by
    intro q'
    rcases zmod2_cases e with rfl | rfl
    · rw [sretLines_00]
      split_ifs with h
      · rw [h]
      · exact ReturnTables.sr_ne q' h n
    · rw [sretLines_one, sretLines_00]
      split_ifs with h
      · rw [h, swap34_zero]
      · exact ReturnTables.sr_ne _
          (fun h' => h ((Equiv.swap 3 4).injective (h'.trans swap34_zero.symm))) n
  rw [sretLines_zero_first, key (q - p)]
  by_cases h : p = q
  · rw [if_pos (sub_eq_zero.mpr h.symm), if_pos h]
  · rw [if_neg (fun h' => h (sub_eq_zero.mp h').symm), if_neg h]

/-- The signed count depends only on whether the first and the last line are equal. -/
theorem sretLines_symm (e : ZMod 2) (p q p' q' : Fin 5) (h : p = q ↔ p' = q') (n : ℕ) :
    sretLines e p q n = sretLines e p' q' n := by
  rw [sretLines_eq_sr, sretLines_eq_sr]
  by_cases hpq : p = q
  · rw [if_pos hpq, if_pos (h.1 hpq)]
  · rw [if_neg hpq, if_neg (fun h' => hpq (h.2 h'))]

/-- The signed readout over the words of the origin. -/
def sgnRead (e : ZMod 2) (v : U 5 × Fin 5 → ℤ) : ℤ :=
  ∑ y : U 5 × Fin 5, if OmegaW e y.1 then sgnW e y.1 * walkC v y else 0

theorem sgnRead_add (e : ZMod 2) (v w : U 5 × Fin 5 → ℤ) :
    sgnRead e (v + w) = sgnRead e v + sgnRead e w := by
  simp only [sgnRead, ReturnTables.walkC_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem sgnRead_smul (e : ZMod 2) (c : ℤ) (v : U 5 × Fin 5 → ℤ) :
    sgnRead e (c • v) = c * sgnRead e v := by
  simp only [sgnRead, walkC_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem sgnRead_lines (e : ZMod 2) (p : Fin 5) (n : ℕ) :
    sgnRead e (killC^[n] (startLineW p)) = ∑ q : Fin 5, sretLines e p q n := by
  simp only [sgnRead, sretLines, walkW_eq, killW_eq]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem killC_iter_add (n : ℕ) (v w : U 5 × Fin 5 → ℤ) :
    killC^[n] (v + w) = killC^[n] v + killC^[n] w := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ReturnTables.killC_add]

theorem sgnRead_sum (e : ZMod 2) (n : ℕ) (f : Fin 5 → U 5 × Fin 5 → ℤ) :
    sgnRead e (killC^[n] (∑ p, f p)) = ∑ p, sgnRead e (killC^[n] (f p)) := by
  simp only [Fin.sum_univ_five, killC_iter_add, sgnRead_add]

theorem sretW_eq_sum_sretLines (e : ZMod 2) (n : ℕ) :
    sretW e (n + 1) = 4 * ∑ p : Fin 5, ∑ q : Fin 5, sretLines e p q n := by
  have hstart : killC startW = (4 : ℤ) • ∑ p : Fin 5, startLineW p := by
    funext y
    rw [ReturnTables.D_killC_startW y]
    simp [startLineW, Finset.sum_apply]
  have h1 : sretW e (n + 1) = sgnRead e (killC^[n] (killC startW)) := by
    simp only [sretW, sgnRead, survW, walkW_eq, killW_eq]
    rw [Function.iterate_succ_apply]
  rw [h1, hstart, killC_iter_smul, sgnRead_smul, sgnRead_sum]
  simp only [sgnRead_lines]

/-- The signed first returns whose last line is their first line. -/
noncomputable def Phieq (e : ZMod 2) : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if k < 2 then 0 else (4 / 5 : ℚ) * (∑ p : Fin 5, (sretLines e p p (k - 2) : ℚ)) / 4 ^ k

/-- The signed first returns whose last line differs from their first line. -/
noncomputable def Phine (e : ZMod 2) : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if k < 2 then 0
    else (4 / 5 : ℚ) *
      (∑ p : Fin 5, ∑ q : Fin 5, if p = q then 0 else (sretLines e p q (k - 2) : ℚ)) / 4 ^ k

theorem Phieq_add_Phine (e : ZMod 2) : Phieq e + Phine e = Phi e := by
  ext k
  rw [map_add]
  rcases (show k < 2 ∨ 2 ≤ k by omega) with hk | hk
  · have v0 : sretW e 0 = 0 := by rw [sretW_eq]; exact (D_s e).1
    interval_cases k <;> simp [Phieq, Phine, Phi, coeff_mk, v0]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [Phieq, Phine, Phi, coeff_mk, if_neg (show ¬ j + 2 < 2 by omega),
      if_neg (show j + 2 ≠ 0 by omega), show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
    rw [sretW_eq_sum_sretLines e j]
    push_cast
    have hs : ∀ p : Fin 5, ∑ q : Fin 5, (sretLines e p q j : ℚ) =
        (sretLines e p p j : ℚ) + ∑ q : Fin 5, (if p = q then 0 else (sretLines e p q j : ℚ)) :=
      fun p => sum_split (fun p q => (sretLines e p q j : ℚ)) p
    rw [Finset.sum_congr rfl (fun p _ => hs p), Finset.sum_add_distrib]
    ring

theorem coeff_Phieq (e : ZMod 2) (j : ℕ) :
    coeff (j + 2) (Phieq e) = 4 * (ReturnTables.sr 0 j : ℚ) / 4 ^ (j + 2) := by
  rw [Phieq, coeff_mk, if_neg (show ¬ j + 2 < 2 by omega), show j + 2 - 2 = j by omega]
  have h : ∀ p : Fin 5, sretLines e p p j = ReturnTables.sr 0 j := fun p => by
    rw [sretLines_eq_sr, if_pos rfl]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem coeff_Phieq_all (e : ZMod 2) (k : ℕ) :
    coeff k (Phieq e) = if k < 2 then 0 else 4 * (ReturnTables.sr 0 (k - 2) : ℚ) / 4 ^ k := by
  rcases (show k < 2 ∨ 2 ≤ k by omega) with hk | hk
  · rw [if_pos hk, Phieq, coeff_mk, if_pos hk]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [if_neg (show ¬ j + 2 < 2 by omega), coeff_Phieq, show j + 2 - 2 = j by omega]

theorem coeff_mul_Ds (G : PowerSeries ℚ) (k : ℕ) :
    coeff k (G * ((16 + 3 * X ^ 2) * (64 + 8 * X ^ 2 + 3 * X ^ 4))) =
      1024 * coeff k G + 320 * (if 2 ≤ k then coeff (k - 2) G else 0) +
        72 * (if 4 ≤ k then coeff (k - 4) G else 0) + 9 * (if 6 ≤ k then coeff (k - 6) G else 0) := by
  have h : G * ((16 + 3 * X ^ 2) * (64 + 8 * X ^ 2 + 3 * X ^ 4)) =
      C (1024 : ℚ) * G + C (320 : ℚ) * (G * X ^ 2) + C (72 : ℚ) * (G * X ^ 4) +
        C (9 : ℚ) * (G * X ^ 6) := by
    simp only [map_ofNat]
    ring
  rw [h, map_add, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_X_pow']

/-- `Φeq(ζ) (16 + 3ζ²)(64 + 8ζ² + 3ζ⁴) = −3ζ⁶ (4 + ζ²)`, for each of the two quotients. -/
theorem Phieq_identity (e : ZMod 2) :
    Phieq e * ((16 + 3 * X ^ 2) * (64 + 8 * X ^ 2 + 3 * X ^ 4)) = -(3 * X ^ 6 * (4 + X ^ 2)) := by
  ext k
  rw [coeff_mul_Ds, show (-(3 * X ^ 6 * (4 + X ^ 2)) : PowerSeries ℚ) =
      C (-12 : ℚ) * X ^ 6 + C (-3 : ℚ) * X ^ 8 by
    simp only [map_neg, map_ofNat]; ring]
  rw [map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := ReturnTables.sr_vals 0
  rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hk | hk
  · interval_cases k <;> norm_num [coeff_Phieq_all, s0, s1, s2, s3, s4, s5, s6]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 9 := ⟨k - 9, by omega⟩
    rw [if_pos (by omega : 2 ≤ m + 9), if_pos (by omega : 4 ≤ m + 9), if_pos (by omega : 6 ≤ m + 9),
      if_neg (by omega : m + 9 ≠ 6), if_neg (by omega : m + 9 ≠ 8),
      show m + 9 - 2 = m + 5 + 2 by omega, show m + 9 - 4 = m + 3 + 2 by omega,
      show m + 9 - 6 = m + 1 + 2 by omega, show m + 9 = m + 7 + 2 by omega,
      coeff_Phieq, coeff_Phieq, coeff_Phieq, coeff_Phieq]
    have hq : (ReturnTables.sr 0 (m + 7) : ℚ) = -5 * ReturnTables.sr 0 (m + 5) -
        18 * ReturnTables.sr 0 (m + 3) - 36 * ReturnTables.sr 0 (m + 1) := by
      exact_mod_cast ReturnTables.sr_rec 0 m
    rw [hq]
    field_simp
    ring

/-- `Φne(ζ) (16 + 3ζ²)(64 + 8ζ² + 3ζ⁴) = 4ζ⁴ (ζ² − 16)`, for each of the two quotients. -/
theorem Phine_identity (e : ZMod 2) :
    Phine e * ((16 + 3 * X ^ 2) * (64 + 8 * X ^ 2 + 3 * X ^ 4)) = 4 * X ^ 4 * (X ^ 2 - 16) := by
  have h1 : Phine e = Phi e - Phieq e := by
    rw [← Phieq_add_Phine]
    ring
  have h2 : Phi e * ((16 + 3 * X ^ 2) * (64 + 8 * X ^ 2 + 3 * X ^ 4)) =
      -X ^ 4 * (64 + 8 * X ^ 2 + 3 * X ^ 4) := by
    rw [← mul_assoc, Phi_identity]
  rw [h1, sub_mul, h2, Phieq_identity]
  ring

/-! ## The sum over the legal traversals -/

/-- The word of the group that a word of lines spells: each line multiplies from the left. -/
def spell (w : List (Fin 5)) : U 5 :=
  w.foldl (fun x s => gU s * x) 1

theorem SU_foldl : ∀ (w : List (Fin 5)) (x : U 5) (S : Vtx), SU x = S.1 →
    SU (w.foldl (fun x s => gU s * x) x) = (w.foldl step S).1
  | [], _, _, h => h
  | s :: w, x, S, h => SU_foldl w (gU s * x) (step S s) (by rw [D_SU_step, h]; try rfl)

/-- The point of the word spelled by a path is the vertex the path reaches. -/
theorem SU_spell (w : List (Fin 5)) : SU (spell w) = (endpoint vEmpty w).1 :=
  SU_foldl w 1 vEmpty (by decide)

theorem D_omega_SU : ∀ (e : ZMod 2) (x : U 5), OmegaW e x ↔ SU x = ∅ := by decide +kernel

/-- A first return spells one of the four words of the origin. -/
theorem omegaW_spell (e : ZMod 2) {w : List (Fin 5)} (hw : IsFirstReturn w) : OmegaW e (spell w) := by
  rw [D_omega_SU, SU_spell, hw.2.2.1]
  try rfl

/-! ### The walk on the words counts the first returns with their signs -/

theorem killW_eq_pullK (e : ZMod 2) : killW e = pullK (fun y s => (gU s)⁻¹ * y) (OmegaW e) := rfl

theorem avoidW_iff (e : ZMod 2) : ∀ (w : List (Fin 5)) (x : U 5) (S : Vtx), SU x = S.1 →
    (Avoid (fun y s => gU s * y) (OmegaW e) x w ↔ Avoid step (fun S => S = vEmpty) S w)
  | [], _, _, _ => Iff.rfl
  | s :: w, x, S, h => by
      have hstep : SU (gU s * x) = (step S s).1 := by
        rw [D_SU_step, h]
        try rfl
      show (¬ OmegaW e (gU s * x) ∧ Avoid (fun y s => gU s * y) (OmegaW e) (gU s * x) w) ↔
        (¬ step S s = vEmpty ∧ Avoid step (fun S => S = vEmpty) (step S s) w)
      rw [avoidW_iff e w (gU s * x) (step S s) hstep, D_omega_SU, hstep]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun h' => h1 ?_, h2⟩
        rw [h']
        rfl
      · rintro ⟨h1, h2⟩
        exact ⟨fun h' => h1 (Subtype.ext h'), h2⟩

theorem D_SU_letter : ∀ p : Fin 5, SU (gU p) = (step vEmpty p).1 := by decide +kernel

theorem spell_cons_snoc (p q : Fin 5) (w : List (Fin 5)) :
    spell (p :: w ++ [q]) = gU q * w.foldl (fun x s => gU s * x) (gU p) := by
  rw [spell, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, mul_one]

open Classical in
/-- The signed walk on the words counts the first returns with the signs of their words. -/
theorem sretLines_eq_sum_words (e : ZMod 2) (p q : Fin 5) (n : ℕ) :
    sretLines e p q n = ∑ w ∈ words n,
      if IsFirstReturn (p :: w ++ [q]) then sgnW e (spell (p :: w ++ [q])) else 0 := by
  have hstart : startLineW p = fun y => if y = (gU p, p) then 1 else 0 := rfl
  have hR : sretLines e p q n = ∑ x : U 5, (if OmegaW e x then sgnW e x else 0) *
      ∑ t : Fin 5, (if t = q then 0 else
        (pullK (fun y s => (gU s)⁻¹ * y) (OmegaW e))^[n] (fun y => if y = (gU p, p) then 1 else 0)
          ((gU q)⁻¹ * x, t)) := by
    rw [sretLines, ← hstart, ← killW_eq_pullK]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [hR, pullK_read (fun y s => (gU s)⁻¹ * y) (fun y s => gU s * y) (OmegaW e)
    (fun y s => inv_mul_cancel_left (gU s) y) (fun y s => mul_inv_cancel_left (gU s) y) n (gU p, p) q
    (fun x => if OmegaW e x then sgnW e x else 0)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [final_eq]
  have hav := avoidW_iff e w (gU p) (step vEmpty p) (D_SU_letter p)
  have hSU : SU (w.foldl (fun x s => gU s * x) (gU p)) = (w.foldl step (step vEmpty p)).1 :=
    SU_foldl w (gU p) (step vEmpty p) (D_SU_letter p)
  have hom : OmegaW e (gU q * w.foldl (fun x s => gU s * x) (gU p)) ↔
      w.foldl step (step vEmpty p) = step vEmpty q := by
    rw [D_omega_SU, D_SU_step, hSU, ← step_eq_vEmpty_iff]
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      rw [show symmDiff (w.foldl step (step vEmpty p)).1 (Problem.Graph.g q) =
        (step (w.foldl step (step vEmpty p)) q).1 from rfl, h]
      rfl
  have hfr := isFirstReturn_iff p q w
  rw [final_eq] at hfr
  simp only at hfr
  have hc_iff : IsFirstReturn (p :: w ++ [q]) ↔
      (NoRepeat (p :: w) ∧ Avoid (fun y s => gU s * y) (OmegaW e) (gU p) w ∧
        (p :: w).getLast (List.cons_ne_nil p w) ≠ q) ∧
        OmegaW e (gU q * w.foldl (fun x s => gU s * x) (gU p)) := by
    rw [hfr, hav, hom]
    tauto
  rw [spell_cons_snoc]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- The amplitude of one traversal of a first return at the weight `q` of a step: the sign of its word
and the factor `i q` for each of its steps. -/
noncomputable def amplitude (e : ZMod 2) (q : ℝ) (w : List (Fin 5)) : ℂ :=
  (sgnW e (spell w) : ℂ) * (Complex.I * (q : ℂ)) ^ w.length

/-- The consecutive traversals of the first returns that are paths of the walk: a first return with a
number `j ≥ 1` of traversals, where `j ≥ 2` requires that it can be traversed again
(`follows_traversed_iff`). -/
abbrev Traversal : Type :=
  {x : List (Fin 5) × ℕ // IsFirstReturn x.1 ∧ 1 ≤ x.2 ∧ (x.2 = 1 ∨ Repeatable x.1)}

/-- The term of a traversal: `j` traversals of `w` carry `(-Y_w)^j`, with the factor `4/5` of the first
step (`1/5` on the first step and `1/4` on each later one, the quarters standing in `q`). -/
noncomputable def traversalTerm (e : ZMod 2) (q : ℝ) (x : Traversal) : ℂ :=
  (4 / 5 : ℂ) * (-(amplitude e q x.1.1)) ^ x.1.2

/-! ## The first returns of a given number of steps -/

open Classical in
/-- The first returns of `l` steps. -/
noncomputable def FRset (l : ℕ) : Finset (List (Fin 5)) := (words l).filter IsFirstReturn

open Classical in
theorem mem_FRset {l : ℕ} {w : List (Fin 5)} : w ∈ FRset l ↔ w.length = l ∧ IsFirstReturn w := by
  rw [FRset, Finset.mem_filter, mem_words]

theorem sum_words_snoc {M : Type*} [AddCommMonoid M] : ∀ (n : ℕ) (f : List (Fin 5) → M),
    ∑ w ∈ words (n + 1), f w = ∑ q : Fin 5, ∑ w ∈ words n, f (w ++ [q])
  | 0, f => by
      rw [sum_words_succ]
      simp [words]
  | n + 1, f => by
      have h1 : ∑ w ∈ words (n + 1 + 1), f w =
          ∑ s : Fin 5, ∑ q : Fin 5, ∑ w ∈ words n, f (s :: (w ++ [q])) := by
        rw [sum_words_succ]
        refine Finset.sum_congr rfl fun s _ => ?_
        exact sum_words_snoc n (fun w => f (s :: w))
      have h2 : ∑ q : Fin 5, ∑ w ∈ words (n + 1), f (w ++ [q]) =
          ∑ q : Fin 5, ∑ s : Fin 5, ∑ w ∈ words n, f (s :: (w ++ [q])) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [sum_words_succ]
        rfl
      rw [h1, h2, Finset.sum_comm]

theorem sum_words_cons_snoc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List (Fin 5) → M) :
    ∑ u ∈ words (n + 2), f u = ∑ p : Fin 5, ∑ q : Fin 5, ∑ w ∈ words n, f (p :: w ++ [q]) := by
  rw [show n + 2 = n + 1 + 1 from rfl, sum_words_succ]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact sum_words_snoc n (fun w => f (p :: w))

open Classical in
theorem sum_FRset (n : ℕ) {M : Type*} [AddCommMonoid M] (G : List (Fin 5) → M) :
    ∑ u ∈ FRset (n + 2), G u = ∑ p : Fin 5, ∑ q : Fin 5, ∑ w ∈ words n,
      if IsFirstReturn (p :: w ++ [q]) then G (p :: w ++ [q]) else 0 := by
  rw [FRset, Finset.sum_filter, sum_words_cons_snoc]

theorem FRset_zero : FRset 0 = ∅ := by
  ext w
  rw [mem_FRset]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro h hw
  exact hw.1 (List.eq_nil_of_length_eq_zero h)

theorem FRset_one : FRset 1 = ∅ := by
  ext w
  rw [mem_FRset]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro h hw
  cases w with
  | nil => simp at h
  | cons p rest =>
    cases rest with
    | nil => exact step_vEmpty_ne p hw.2.2.1
    | cons _ _ => simp at h

theorem repeatable_cons_snoc (p q : Fin 5) (w : List (Fin 5)) :
    Repeatable (p :: w ++ [q]) ↔ p ≠ q := by
  have h1 : (p :: w ++ [q]).getLast? = some q := getLast?_snoc p w q
  have h2 : (p :: w ++ [q]).head? = some p := rfl
  rw [Repeatable, h1, h2]
  constructor
  · intro h e
    apply h
    rw [e]
  · intro h e
    exact h (Option.some.inj e).symm

open Classical in
theorem sum_rep_FRset (n : ℕ) {M : Type*} [AddCommMonoid M] (G : List (Fin 5) → M) :
    ∑ u ∈ FRset (n + 2), (if Repeatable u then G u else 0) = ∑ p : Fin 5, ∑ q : Fin 5,
      if p = q then 0 else ∑ w ∈ words n,
        if IsFirstReturn (p :: w ++ [q]) then G (p :: w ++ [q]) else 0 := by
  rw [sum_FRset]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p = q
  · rw [if_pos hpq]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hr : ¬ Repeatable (p :: w ++ [q]) := fun h => (repeatable_cons_snoc p q w).1 h hpq
    rw [if_neg hr, ite_self]
  · rw [if_neg hpq]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hr : Repeatable (p :: w ++ [q]) := (repeatable_cons_snoc p q w).2 hpq
    rw [if_pos hr]

open Classical in
theorem card_FRset (n : ℕ) :
    ((FRset (n + 2)).card : ℤ) = ∑ p : Fin 5, ∑ q : Fin 5, retLines p q n := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_FRset]
  simp only [retLines_eq_sum_words, Nat.cast_one]

open Classical in
theorem sum_sgn_FRset (e : ZMod 2) (n : ℕ) :
    ∑ u ∈ FRset (n + 2), sgnW e (spell u) = ∑ p : Fin 5, ∑ q : Fin 5, sretLines e p q n := by
  rw [sum_FRset]
  simp only [sretLines_eq_sum_words]

open Classical in
theorem card_rep_FRset (n : ℕ) :
    ∑ u ∈ FRset (n + 2), (if Repeatable u then (1 : ℤ) else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, if p = q then 0 else retLines p q n := by
  rw [sum_rep_FRset]
  simp only [retLines_eq_sum_words]

open Classical in
theorem sum_sgn_rep_FRset (e : ZMod 2) (n : ℕ) :
    ∑ u ∈ FRset (n + 2), (if Repeatable u then sgnW e (spell u) else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, if p = q then 0 else sretLines e p q n := by
  rw [sum_rep_FRset]
  simp only [sretLines_eq_sum_words]

/-! ## The total weight of the paths: the first returns at the weight `1/4` of a step -/

theorem survB_nonneg (n : ℕ) (x : Flag) : 0 ≤ survB n x := by
  induction n generalizing x with
  | zero =>
    simp only [survB, Function.iterate_zero, id_eq, startB]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [survB, Function.iterate_succ_apply', ← survB]
    simp only [killB, walkB]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (ih y)

theorem mass_step (v : Flag → ℤ) :
    ∑ x, killB v x + ∑ x, (if x.1 = vEmpty then walkB v x else 0) = 4 * ∑ y, v y := by
  rw [← Finset.sum_add_distrib]
  have h : ∀ x : Flag, killB v x + (if x.1 = vEmpty then walkB v x else 0) =
      ∑ y, (B x y : ℤ) * v y := by
    intro x
    show (if x.1 = vEmpty then 0 else walkB v x) + (if x.1 = vEmpty then walkB v x else 0) = walkB v x
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have hc : (∑ x : Flag, (B x y : ℤ)) = 4 := by exact_mod_cast column_sums y
  rw [hc]

/-- The number of paths of `n` steps that have not come back. -/
def total (n : ℕ) : ℤ := ∑ x, survB n x

theorem total_zero : total 0 = 5 := by decide +kernel

theorem total_succ (n : ℕ) : total (n + 1) + retB n = 4 * total n := by
  have h := mass_step (survB n)
  have e : ∑ x, killB (survB n) x = total (n + 1) := by
    simp only [total, survB, Function.iterate_succ_apply']
  rw [e] at h
  exact h

theorem retB_nonneg (n : ℕ) : 0 ≤ retB n := by
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (survB_nonneg n y)
  · exact le_rfl

/-- The paths that come back and the paths that have not: `Σ_{k<N} retB k / 4^(k+1) + total N / 4^N = 5`. -/
theorem retB_partial (N : ℕ) :
    (∑ k ∈ Finset.range N, (retB k : ℝ) / 4 ^ (k + 1)) + (total N : ℝ) / 4 ^ N = 5 := by
  induction N with
  | zero => simp [total_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h' : (total (N + 1) : ℝ) = 4 * total N - retB N := by
      have : (total (N + 1) : ℝ) + retB N = 4 * total N := by exact_mod_cast total_succ N
      linarith
    rw [h', ← ih]
    field_simp
    ring

theorem retB_partial_le (N : ℕ) : (∑ k ∈ Finset.range N, (retB k : ℝ) / 4 ^ (k + 1)) ≤ 5 := by
  have h := retB_partial N
  have h0 : (0 : ℝ) ≤ (total N : ℝ) / 4 ^ N := by
    have : (0 : ℤ) ≤ total N := Finset.sum_nonneg fun x _ => survB_nonneg N x
    positivity
  linarith

theorem card_FRset_le (l : ℕ) :
    ((FRset (l + 1)).card : ℝ) * (1 / 4) ^ (l + 1) ≤ (1 / 4) * ((retB l : ℝ) / 4 ^ (l + 1)) := by
  rcases l with _ | n
  · rw [FRset_one, Finset.card_empty]
    have : (0 : ℝ) ≤ (retB 0 : ℝ) := by exact_mod_cast retB_nonneg 0
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hc : ((FRset (n + 2)).card : ℝ) = (retB (n + 1) : ℝ) / 4 := by
      have h1 := card_FRset n
      have h2 := retB_eq_sum_retLines n
      have : ((FRset (n + 2)).card : ℤ) * 4 = retB (n + 1) := by rw [h1, h2]; ring
      have : ((FRset (n + 2)).card : ℝ) * 4 = (retB (n + 1) : ℝ) := by exact_mod_cast this
      linarith
    rw [show n + 1 + 1 = n + 2 from rfl, hc, div_pow, one_pow]
    apply le_of_eq
    ring

open Classical in
/-- The first returns at the weight `1/4` of a step, counted by their number of steps. -/
theorem sum_FRset_le (M : ℕ) :
    ∑ l ∈ Finset.range M, ((FRset l).card : ℝ) * (1 / 4) ^ l ≤ 5 / 4 := by
  rcases M with _ | M
  · norm_num
  · rw [Finset.sum_range_succ']
    rw [FRset_zero, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    calc ∑ l ∈ Finset.range M, ((FRset (l + 1)).card : ℝ) * (1 / 4) ^ (l + 1)
        ≤ ∑ l ∈ Finset.range M, (1 / 4) * ((retB l : ℝ) / 4 ^ (l + 1)) :=
          Finset.sum_le_sum fun l _ => card_FRset_le l
      _ = (1 / 4) * ∑ l ∈ Finset.range M, (retB l : ℝ) / 4 ^ (l + 1) := by rw [Finset.mul_sum]
      _ ≤ (1 / 4) * 5 := by
          have := retB_partial_le M
          linarith
      _ = 5 / 4 := by norm_num

open Classical in
/-- The first returns are summable at the weight `1/4` of a step. -/
theorem summable_firstReturns :
    Summable (fun w : List (Fin 5) => if IsFirstReturn w then (1 / 4 : ℝ) ^ w.length else 0) := by
  refine summable_of_sum_le (c := 5 / 4) (fun w => ?_) (fun u => ?_)
  · split_ifs <;> positivity
  · set L := u.sup List.length with hL
    have hsub : u ⊆ (Finset.range (L + 1)).biUnion words := by
      intro w hw
      rw [Finset.mem_biUnion]
      refine ⟨w.length, ?_, mem_words.2 rfl⟩
      rw [Finset.mem_range]
      have : w.length ≤ L := Finset.le_sup (f := List.length) hw
      omega
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (L + 1)) : Set ℕ) words := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwa hwb
      exact hab ((mem_words.1 hwa).symm.trans (mem_words.1 hwb))
    calc ∑ w ∈ u, (if IsFirstReturn w then (1 / 4 : ℝ) ^ w.length else 0)
        ≤ ∑ w ∈ (Finset.range (L + 1)).biUnion words,
            (if IsFirstReturn w then (1 / 4 : ℝ) ^ w.length else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => by split_ifs <;> positivity)
      _ = ∑ l ∈ Finset.range (L + 1), ∑ w ∈ words l,
            (if IsFirstReturn w then (1 / 4 : ℝ) ^ w.length else 0) := Finset.sum_biUnion hdisj
      _ = ∑ l ∈ Finset.range (L + 1), ((FRset l).card : ℝ) * (1 / 4) ^ l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [FRset, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [mem_words.1 hw]
          split_ifs <;> simp
      _ ≤ 5 / 4 := sum_FRset_le (L + 1)

/-! ## Bounds on the counts -/

theorem Lm_abs : ∀ i : Fin 11, ∑ j, |ReturnTables.Lm i j| = ∑ j, ReturnTables.Lm i j := by
  decide +kernel

theorem Lm_nonneg (i j : Fin 11) : 0 ≤ ReturnTables.Lm i j := by
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin 11)), ReturnTables.Lm i k ≤ |ReturnTables.Lm i k| :=
    fun k _ => le_abs_self _
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (Lm_abs i).symm
  rw [heq j (Finset.mem_univ j)]
  exact abs_nonneg _

theorem Lm_row : ∀ i : Fin 11, ∑ j, ReturnTables.Lm i j ≤ 4 := by decide +kernel

theorem Rd_nonneg : ∀ (p q : Fin 5) (i : Fin 11), 0 ≤ ReturnTables.Rd p q i := by decide +kernel

theorem Rd_sum : ∀ p q : Fin 5, ∑ i, ReturnTables.Rd p q i = 4 := by decide +kernel

theorem Kv_bound (n : ℕ) (i : Fin 11) :
    0 ≤ ReturnTables.Kv n i ∧ ReturnTables.Kv n i ≤ 4 ^ n := by
  induction n generalizing i with
  | zero =>
    revert i
    decide +kernel
  | succ n ih =>
    have e : ReturnTables.Kv (n + 1) i = ∑ j, ReturnTables.Lm i j * ReturnTables.Kv n j := rfl
    rw [e]
    constructor
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (Lm_nonneg i j) (ih j).1
    · calc ∑ j, ReturnTables.Lm i j * ReturnTables.Kv n j
          ≤ ∑ j, ReturnTables.Lm i j * 4 ^ n :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (Lm_nonneg i j)
        _ = (∑ j, ReturnTables.Lm i j) * 4 ^ n := by rw [Finset.sum_mul]
        _ ≤ 4 * 4 ^ n := mul_le_mul_of_nonneg_right (Lm_row i) (by positivity)
        _ = 4 ^ (n + 1) := by ring

theorem retLines_nonneg (p q : Fin 5) (n : ℕ) : 0 ≤ retLines p q n := by
  rw [retLines_eq_Rd]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Rd_nonneg p q i) (Kv_bound n i).1

theorem retLines_le (p q : Fin 5) (n : ℕ) : retLines p q n ≤ 4 ^ (n + 1) := by
  rw [retLines_eq_Rd]
  calc ∑ i, ReturnTables.Rd p q i * ReturnTables.Kv n i
      ≤ ∑ i, ReturnTables.Rd p q i * 4 ^ n :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Kv_bound n i).2 (Rd_nonneg p q i)
    _ = (∑ i, ReturnTables.Rd p q i) * 4 ^ n := by rw [Finset.sum_mul]
    _ = 4 ^ (n + 1) := by rw [Rd_sum]; ring

theorem abs_sgnW (e : ZMod 2) (x : U 5) : |sgnW e x| = 1 := by
  unfold sgnW
  split_ifs <;> simp

theorem abs_sretLines_le (e : ZMod 2) (p q : Fin 5) (n : ℕ) :
    |sretLines e p q n| ≤ retLines p q n := by
  classical
  rw [sretLines_eq_sum_words, retLines_eq_sum_words]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  split_ifs
  · exact (abs_sgnW e _).le
  · simp

theorem coeff_Fne_abs (l : ℕ) : |coeff l Fne| ≤ 5 := by
  rw [Fne, coeff_mk]
  split_ifs with hl
  · norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, l = n + 2 := ⟨l - 2, by omega⟩
    rw [show n + 2 - 2 = n by omega]
    have hterm : ∀ p q : Fin 5,
        |(if p = q then (0 : ℚ) else (retLines p q n : ℚ))| ≤ 4 ^ (n + 1) := by
      intro p q
      split_ifs
      · rw [abs_zero]
        positivity
      · rw [abs_of_nonneg (show (0 : ℚ) ≤ (retLines p q n : ℚ) by
          exact_mod_cast retLines_nonneg p q n)]
        exact_mod_cast retLines_le p q n
    have hsum : |∑ p : Fin 5, ∑ q : Fin 5, (if p = q then (0 : ℚ) else (retLines p q n : ℚ))| ≤
        25 * 4 ^ (n + 1) := by
      calc _ ≤ ∑ p : Fin 5, ∑ q : Fin 5, |(if p = q then (0 : ℚ) else (retLines p q n : ℚ))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin 5, ∑ q : Fin 5, (4 : ℚ) ^ (n + 1) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
        _ = 25 * 4 ^ (n + 1) := by
            first
            | (simp; ring1)
            | simp
            | (norm_num; ring1)
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4 / 5),
      abs_of_pos (by positivity : (0 : ℚ) < 4 ^ (n + 2))]
    calc 4 / 5 * |∑ p : Fin 5, ∑ q : Fin 5, (if p = q then (0 : ℚ) else (retLines p q n : ℚ))| /
          4 ^ (n + 2) ≤ 4 / 5 * (25 * 4 ^ (n + 1)) / 4 ^ (n + 2) := by
          gcongr
          try exact hsum
      _ = 5 := by
          rw [div_eq_iff (by positivity : (4 : ℚ) ^ (n + 2) ≠ 0)]
          ring1

theorem coeff_Phine_abs (e : ZMod 2) (l : ℕ) : |coeff l (Phine e)| ≤ 5 := by
  rw [Phine, coeff_mk]
  split_ifs with hl
  · norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, l = n + 2 := ⟨l - 2, by omega⟩
    rw [show n + 2 - 2 = n by omega]
    have hterm : ∀ p q : Fin 5,
        |(if p = q then (0 : ℚ) else (sretLines e p q n : ℚ))| ≤ 4 ^ (n + 1) := by
      intro p q
      split_ifs
      · rw [abs_zero]
        positivity
      · have h1 : |(sretLines e p q n : ℚ)| ≤ (retLines p q n : ℚ) := by
          exact_mod_cast abs_sretLines_le e p q n
        have h2 : (retLines p q n : ℚ) ≤ 4 ^ (n + 1) := by exact_mod_cast retLines_le p q n
        exact h1.trans h2
    have hsum : |∑ p : Fin 5, ∑ q : Fin 5, (if p = q then (0 : ℚ) else (sretLines e p q n : ℚ))| ≤
        25 * 4 ^ (n + 1) := by
      calc _ ≤ ∑ p : Fin 5, ∑ q : Fin 5,
            |(if p = q then (0 : ℚ) else (sretLines e p q n : ℚ))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin 5, ∑ q : Fin 5, (4 : ℚ) ^ (n + 1) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
        _ = 25 * 4 ^ (n + 1) := by
            first
            | (simp; ring1)
            | simp
            | (norm_num; ring1)
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4 / 5),
      abs_of_pos (by positivity : (0 : ℚ) < 4 ^ (n + 2))]
    calc 4 / 5 *
          |∑ p : Fin 5, ∑ q : Fin 5, (if p = q then (0 : ℚ) else (sretLines e p q n : ℚ))| /
          4 ^ (n + 2) ≤ 4 / 5 * (25 * 4 ^ (n + 1)) / 4 ^ (n + 2) := by
          gcongr
          try exact hsum
      _ = 5 := by
          rw [div_eq_iff (by positivity : (4 : ℚ) ^ (n + 2) ≠ 0)]
          ring1

theorem norm_ratCast_eq (a : ℚ) : ‖((a : ℚ) : ℂ)‖ = |((a : ℚ) : ℝ)| := by
  rw [← Complex.ofReal_ratCast]
  first
  | exact Complex.norm_real _
  | rw [Complex.norm_real, Real.norm_eq_abs]
  | simp

theorem hasSum_coeff_of_abs_le (a : ℕ → ℚ) (ha : ∀ l, |a l| ≤ 5) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    HasSum (fun l => ((a l : ℚ) : ℂ) * z ^ l) (∑' l, ((a l : ℚ) : ℂ) * z ^ l) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (g := fun l => 5 * (1 / 4 : ℝ) ^ l)
    ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 5)
    (fun l => ?_)
  rw [norm_mul, norm_pow, norm_ratCast_eq]
  have h2 : |((a l : ℚ) : ℝ)| ≤ 5 := by exact_mod_cast ha l
  have h3 : ‖z‖ ^ l ≤ (1 / 4 : ℝ) ^ l := by gcongr
  exact mul_le_mul h2 h3 (by positivity) (by norm_num)

theorem ne_zero_of_norm_lt {a b : ℂ} (h : ‖b‖ < ‖a‖) : a + b ≠ 0 := by
  intro h0
  have : a = -b := by linear_combination h0
  rw [this, norm_neg] at h
  exact lt_irrefl _ h

theorem D7_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) * (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4) ≠ 0 := by
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hz2 : ‖z‖ ^ 2 ≤ 1 / 16 := by nlinarith
  have hz3 : ‖z‖ ^ 3 ≤ 1 / 64 := by nlinarith
  have hz4 : ‖z‖ ^ 4 ≤ 1 / 256 := by nlinarith
  apply mul_ne_zero
  · rw [show (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3 : ℂ) = 16 + (-(8 * z) - 3 * z ^ 2 - 3 * z ^ 3) by ring]
    apply ne_zero_of_norm_lt
    calc ‖-(8 * z) - 3 * z ^ 2 - 3 * z ^ 3‖ ≤ ‖-(8 * z)‖ + ‖3 * z ^ 2‖ + ‖3 * z ^ 3‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = 8 * ‖z‖ + 3 * ‖z‖ ^ 2 + 3 * ‖z‖ ^ 3 := by simp [norm_mul, norm_pow]
      _ < 16 := by nlinarith
      _ = ‖(16 : ℂ)‖ := by simp
  · rw [show (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4 : ℂ) =
        64 + (32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4) by ring]
    apply ne_zero_of_norm_lt
    calc ‖32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4‖ ≤
          ‖32 * z‖ + ‖16 * z ^ 2‖ + ‖6 * z ^ 3‖ + ‖3 * z ^ 4‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ = 32 * ‖z‖ + 16 * ‖z‖ ^ 2 + 6 * ‖z‖ ^ 3 + 3 * ‖z‖ ^ 4 := by simp [norm_mul, norm_pow]
      _ < 64 := by nlinarith
      _ = ‖(64 : ℂ)‖ := by simp

theorem Ds_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    (16 + 3 * z ^ 2) * (64 + 8 * z ^ 2 + 3 * z ^ 4) ≠ 0 := by
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hz2 : ‖z‖ ^ 2 ≤ 1 / 16 := by nlinarith
  have hz4 : ‖z‖ ^ 4 ≤ 1 / 256 := by nlinarith
  apply mul_ne_zero
  · apply ne_zero_of_norm_lt
    calc ‖3 * z ^ 2‖ = 3 * ‖z‖ ^ 2 := by simp [norm_mul, norm_pow]
      _ < 16 := by nlinarith
      _ = ‖(16 : ℂ)‖ := by simp
  · rw [show (64 + 8 * z ^ 2 + 3 * z ^ 4 : ℂ) = 64 + (8 * z ^ 2 + 3 * z ^ 4) by ring]
    apply ne_zero_of_norm_lt
    calc ‖8 * z ^ 2 + 3 * z ^ 4‖ ≤ ‖8 * z ^ 2‖ + ‖3 * z ^ 4‖ := norm_add_le _ _
      _ = 8 * ‖z‖ ^ 2 + 3 * ‖z‖ ^ 4 := by simp [norm_mul, norm_pow]
      _ < 64 := by nlinarith
      _ = ‖(64 : ℂ)‖ := by simp

/-! ## The traversals as pairs of a number and a word -/

open Classical in
/-- The term of `j` traversals of the word `w`: zero unless they are consecutive traversals of a first
return that are a path of the walk. -/
noncomputable def travTerm (e : ZMod 2) (q : ℝ) (x : ℕ × List (Fin 5)) : ℂ :=
  if IsFirstReturn x.2 ∧ 1 ≤ x.1 ∧ (x.1 = 1 ∨ Repeatable x.2) then
    (4 / 5 : ℂ) * (-(amplitude e q x.2)) ^ x.1 else 0

theorem norm_sgnW (e : ZMod 2) (x : U 5) : ‖((sgnW e x : ℤ) : ℂ)‖ = 1 := by
  unfold sgnW
  split_ifs <;> simp

theorem norm_Iq {q : ℝ} (hq0 : 0 ≤ q) : ‖Complex.I * (q : ℂ)‖ = q := by
  rw [norm_mul]
  have h1 : ‖Complex.I‖ = 1 := by simp
  have h2 : ‖(q : ℂ)‖ = q := by
    first
    | exact Complex.norm_of_nonneg hq0
    | (rw [Complex.norm_real, Real.norm_of_nonneg hq0])
    | simp [abs_of_nonneg hq0]
  rw [h1, h2, one_mul]

theorem norm_amplitude (e : ZMod 2) {q : ℝ} (hq0 : 0 ≤ q) (w : List (Fin 5)) :
    ‖amplitude e q w‖ = q ^ w.length := by
  rw [amplitude, norm_mul, norm_sgnW, one_mul, norm_pow, norm_Iq hq0]

theorem quarter_pow_le {m n : ℕ} (h : m ≤ n) : (1 / 4 : ℝ) ^ n ≤ (1 / 4) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ]
    have h0 : (0 : ℝ) ≤ (1 / 4) ^ (m + k) := by positivity
    linarith

theorem pow_pow_le_quarter (L j : ℕ) (hL : 1 ≤ L) (hj : 1 ≤ j) :
    ((1 / 4 : ℝ) ^ L) ^ j ≤ 4 * (1 / 4 : ℝ) ^ j * (1 / 4) ^ L := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hL
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← pow_mul]
  have h1 : (1 / 4 : ℝ) ^ ((1 + a) * (1 + b)) ≤ (1 / 4) ^ (1 + a + b) := by
    apply quarter_pow_le
    rw [show (1 + a) * (1 + b) = 1 + a + b + a * b by ring]
    exact Nat.le_add_right _ _
  have h2 : (4 : ℝ) * (1 / 4) ^ (1 + b) * (1 / 4) ^ (1 + a) = (1 / 4) ^ (1 + a + b) := by
    first
    | ring1
    | (simp only [pow_add]; ring1)
  rw [h2]
  exact h1

open Classical in
theorem norm_travTerm_le (e : ZMod 2) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4)
    (x : ℕ × List (Fin 5)) :
    ‖travTerm e q x‖ ≤ (16 / 5 * (1 / 4 : ℝ) ^ x.1) *
      (if IsFirstReturn x.2 then (1 / 4 : ℝ) ^ x.2.length else 0) := by
  obtain ⟨j, w⟩ := x
  show ‖(if IsFirstReturn w ∧ 1 ≤ j ∧ (j = 1 ∨ Repeatable w) then
      (4 / 5 : ℂ) * (-(amplitude e q w)) ^ j else 0)‖ ≤ (16 / 5 * (1 / 4 : ℝ) ^ j) *
      (if IsFirstReturn w then (1 / 4 : ℝ) ^ w.length else 0)
  by_cases hc : IsFirstReturn w ∧ 1 ≤ j ∧ (j = 1 ∨ Repeatable w)
  · rw [if_pos hc, if_pos hc.1, norm_mul, norm_pow, norm_neg, norm_amplitude e hq0]
    have hl : 1 ≤ w.length := by
      rcases w with _ | ⟨a, w'⟩
      · exact absurd rfl hc.1.1
      · simp
    have hj : 1 ≤ j := hc.2.1
    have h45 : ‖(4 / 5 : ℂ)‖ = 4 / 5 := by
      first
      | norm_num
      | simp
      | (rw [norm_div]; simp)
    rw [h45]
    have h1 : (q ^ w.length) ^ j ≤ ((1 / 4 : ℝ) ^ w.length) ^ j := by gcongr
    have h2 := pow_pow_le_quarter w.length j hl hj
    calc 4 / 5 * (q ^ w.length) ^ j ≤ 4 / 5 * (4 * (1 / 4 : ℝ) ^ j * (1 / 4) ^ w.length) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
      _ = 16 / 5 * (1 / 4 : ℝ) ^ j * (1 / 4) ^ w.length := by ring
  · rw [if_neg hc, norm_zero]
    split_ifs <;> positivity

open Classical in
theorem summable_bound :
    Summable (fun x : ℕ × List (Fin 5) => (16 / 5 * (1 / 4 : ℝ) ^ x.1) *
      (if IsFirstReturn x.2 then (1 / 4 : ℝ) ^ x.2.length else 0)) := by
  have hf : Summable (fun j : ℕ => ‖16 / 5 * (1 / 4 : ℝ) ^ j‖) := by
    refine ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (16 / 5)).congr fun j => ?_
    have h0 : (0 : ℝ) ≤ 16 / 5 * (1 / 4 : ℝ) ^ j := by positivity
    rw [Real.norm_of_nonneg h0]
  have hg : Summable (fun w : List (Fin 5) =>
      ‖if IsFirstReturn w then (1 / 4 : ℝ) ^ w.length else 0‖) := by
    refine summable_firstReturns.congr fun w => ?_
    have h0 : (0 : ℝ) ≤ if IsFirstReturn w then (1 / 4 : ℝ) ^ w.length else 0 := by
      split_ifs <;> positivity
    rw [Real.norm_of_nonneg h0]
  exact summable_mul_of_summable_norm hf hg

theorem summable_travTerm (e : ZMod 2) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) :
    Summable (travTerm e q) :=
  Summable.of_norm_bounded summable_bound (norm_travTerm_le e hq0 hq)

/-- A traversal as the pair of its number of traversals and its word. -/
def travPair (x : Traversal) : ℕ × List (Fin 5) := (x.1.2, x.1.1)

theorem travPair_injective : Function.Injective travPair := by
  rintro ⟨⟨w, j⟩, hx⟩ ⟨⟨w', j'⟩, hx'⟩ h
  simp only [travPair, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

open Classical in
theorem travTerm_travPair (e : ZMod 2) (q : ℝ) (x : Traversal) :
    travTerm e q (travPair x) = traversalTerm e q x := by
  obtain ⟨⟨w, j⟩, hx⟩ := x
  show (if IsFirstReturn w ∧ 1 ≤ j ∧ (j = 1 ∨ Repeatable w) then
    (4 / 5 : ℂ) * (-(amplitude e q w)) ^ j else 0) = (4 / 5 : ℂ) * (-(amplitude e q w)) ^ j
  rw [if_pos hx]

open Classical in
theorem travTerm_off (e : ZMod 2) (q : ℝ) (y : ℕ × List (Fin 5)) (hy : y ∉ Set.range travPair) :
    travTerm e q y = 0 := by
  obtain ⟨j, w⟩ := y
  show (if IsFirstReturn w ∧ 1 ≤ j ∧ (j = 1 ∨ Repeatable w) then
    (4 / 5 : ℂ) * (-(amplitude e q w)) ^ j else 0) = 0
  rw [if_neg]
  intro hc
  exact hy ⟨⟨(w, j), hc⟩, rfl⟩

/-- The traversals are summable up to the weight `1/4` of a step. -/
theorem summable_traversalTerm (e : ZMod 2) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) :
    Summable (traversalTerm e q) := by
  have h := (summable_travTerm e hq0 hq).comp_injective travPair_injective
  refine h.congr fun x => ?_
  exact travTerm_travPair e q x

/-- The weight of the repeated returns at the weight `q` of a step: the sum over the legal consecutive
traversals. -/
noncomputable def weight (e : ZMod 2) (q : ℝ) : ℂ :=
  ∑' x : Traversal, traversalTerm e q x

/-- `Fne` as a function. -/
noncomputable def FneC (z : ℂ) : ℂ :=
  4 * z ^ 4 * (1 + z) * (4 + z) ^ 2 /
    ((16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) * (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4))

/-- `Φne` as a function. -/
noncomputable def PhineC (z : ℂ) : ℂ :=
  4 * z ^ 4 * (z ^ 2 - 16) / ((16 + 3 * z ^ 2) * (64 + 8 * z ^ 2 + 3 * z ^ 4))

/-! ## Values of the generating functions -/

/-- A series multiplied by `ζ^i`: the coefficients shifted by `i`. -/
theorem hasSum_shift (a : ℕ → ℚ) {z A : ℂ} (h : HasSum (fun k => (a k : ℂ) * z ^ k) A) (i : ℕ) :
    HasSum (fun k => ((if i ≤ k then a (k - i) else 0 : ℚ) : ℂ) * z ^ k) (z ^ i * A) := by
  have hinj : Function.Injective (fun j : ℕ => j + i) := fun x y hxy => by simpa using hxy
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro k hk
    have hik : ¬ i ≤ k := fun hik => hk ⟨k - i, Nat.sub_add_cancel hik⟩
    simp [hik]
  · have e : ((fun k => ((if i ≤ k then a (k - i) else 0 : ℚ) : ℂ) * z ^ k) ∘ fun j => j + i) =
        fun j => z ^ i * ((a j : ℂ) * z ^ j) := by
      funext j
      simp only [Function.comp_apply, Nat.le_add_left, if_true, Nat.add_sub_cancel]
      ring
    rw [e]
    exact h.mul_left (z ^ i)

/-- The value of `Fne` where its series converges: `FneC`. -/
theorem Fne_value {z A : ℂ} (h : HasSum (fun k => ((coeff k Fne : ℚ) : ℂ) * z ^ k) A)
    (hD : (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) *
      (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4) ≠ 0) :
    A = FneC z := by
  have hpoly : HasSum (fun k => ((coeff k (Fne * ((16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3) *
      (64 + 32 * X + 16 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4))) : ℚ) : ℂ) * z ^ k)
      (1024 * A - 192 * (z ^ 2 * A) - 320 * (z ^ 3 * A) - 144 * (z ^ 4 * A) - 90 * (z ^ 5 * A) -
        27 * (z ^ 6 * A) - 9 * (z ^ 7 * A)) := by
    have e : (fun k => ((coeff k (Fne * ((16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3) *
        (64 + 32 * X + 16 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4))) : ℚ) : ℂ) * z ^ k) = fun k =>
        1024 * (((coeff k Fne : ℚ) : ℂ) * z ^ k) -
          192 * (((if 2 ≤ k then coeff (k - 2) Fne else 0 : ℚ) : ℂ) * z ^ k) -
          320 * (((if 3 ≤ k then coeff (k - 3) Fne else 0 : ℚ) : ℂ) * z ^ k) -
          144 * (((if 4 ≤ k then coeff (k - 4) Fne else 0 : ℚ) : ℂ) * z ^ k) -
          90 * (((if 5 ≤ k then coeff (k - 5) Fne else 0 : ℚ) : ℂ) * z ^ k) -
          27 * (((if 6 ≤ k then coeff (k - 6) Fne else 0 : ℚ) : ℂ) * z ^ k) -
          9 * (((if 7 ≤ k then coeff (k - 7) Fne else 0 : ℚ) : ℂ) * z ^ k) := by
      funext k
      rw [coeff_mul_D7]
      push_cast
      ring
    rw [e]
    have hs := fun i => hasSum_shift (fun k => coeff k Fne) h i
    exact ((((((h.mul_left 1024).sub ((hs 2).mul_left 192)).sub ((hs 3).mul_left 320)).sub
      ((hs 4).mul_left 144)).sub ((hs 5).mul_left 90)).sub ((hs 6).mul_left 27)).sub
      ((hs 7).mul_left 9)
  rw [Fne_identity] at hpoly
  have hN : HasSum (fun k => ((coeff k (4 * X ^ 4 * (1 + X) * (4 + X) ^ 2 : PowerSeries ℚ) : ℚ) : ℂ) *
      z ^ k) (64 * z ^ 4 + 96 * z ^ 5 + 36 * z ^ 6 + 4 * z ^ 7) := by
    have e : (fun k => ((coeff k (4 * X ^ 4 * (1 + X) * (4 + X) ^ 2 : PowerSeries ℚ) : ℚ) : ℂ) * z ^ k) =
        fun k => (if k = 4 then 64 * z ^ 4 else 0) + (if k = 5 then 96 * z ^ 5 else 0) +
          (if k = 6 then 36 * z ^ 6 else 0) + (if k = 7 then 4 * z ^ 7 else 0) := by
      funext k
      rw [show (4 * X ^ 4 * (1 + X) * (4 + X) ^ 2 : PowerSeries ℚ) =
          C (64 : ℚ) * X ^ 4 + C (96 : ℚ) * X ^ 5 + C (36 : ℚ) * X ^ 6 + C (4 : ℚ) * X ^ 7 by
        simp only [map_ofNat]; ring]
      rw [map_add, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X_pow]
      split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast; ring1) | (push_cast; ring1)
    rw [e]
    exact (((hasSum_ite_eq 4 _).add (hasSum_ite_eq 5 _)).add (hasSum_ite_eq 6 _)).add
      (hasSum_ite_eq 7 _)
  have hval := hpoly.unique hN
  rw [FneC, eq_div_iff hD]
  linear_combination hval

/-- The value of `Φne` where its series converges: `PhineC`. -/
theorem Phine_value (e : ZMod 2) {z A : ℂ} (h : HasSum (fun k => ((coeff k (Phine e) : ℚ) : ℂ) * z ^ k) A)
    (hD : (16 + 3 * z ^ 2) * (64 + 8 * z ^ 2 + 3 * z ^ 4) ≠ 0) :
    A = PhineC z := by
  have hpoly : HasSum (fun k => ((coeff k (Phine e * ((16 + 3 * X ^ 2) *
      (64 + 8 * X ^ 2 + 3 * X ^ 4))) : ℚ) : ℂ) * z ^ k)
      (1024 * A + 320 * (z ^ 2 * A) + 72 * (z ^ 4 * A) + 9 * (z ^ 6 * A)) := by
    have e' : (fun k => ((coeff k (Phine e * ((16 + 3 * X ^ 2) *
        (64 + 8 * X ^ 2 + 3 * X ^ 4))) : ℚ) : ℂ) * z ^ k) = fun k =>
        1024 * (((coeff k (Phine e) : ℚ) : ℂ) * z ^ k) +
          320 * (((if 2 ≤ k then coeff (k - 2) (Phine e) else 0 : ℚ) : ℂ) * z ^ k) +
          72 * (((if 4 ≤ k then coeff (k - 4) (Phine e) else 0 : ℚ) : ℂ) * z ^ k) +
          9 * (((if 6 ≤ k then coeff (k - 6) (Phine e) else 0 : ℚ) : ℂ) * z ^ k) := by
      funext k
      rw [coeff_mul_Ds]
      push_cast
      ring
    rw [e']
    have hs := fun i => hasSum_shift (fun k => coeff k (Phine e)) h i
    exact (((h.mul_left 1024).add ((hs 2).mul_left 320)).add ((hs 4).mul_left 72)).add
      ((hs 6).mul_left 9)
  rw [Phine_identity] at hpoly
  have hN : HasSum (fun k => ((coeff k (4 * X ^ 4 * (X ^ 2 - 16) : PowerSeries ℚ) : ℚ) : ℂ) * z ^ k)
      (-64 * z ^ 4 + 4 * z ^ 6) := by
    have e' : (fun k => ((coeff k (4 * X ^ 4 * (X ^ 2 - 16) : PowerSeries ℚ) : ℚ) : ℂ) * z ^ k) =
        fun k => (if k = 4 then -64 * z ^ 4 else 0) + (if k = 6 then 4 * z ^ 6 else 0) := by
      funext k
      rw [show (4 * X ^ 4 * (X ^ 2 - 16) : PowerSeries ℚ) =
          C (-64 : ℚ) * X ^ 4 + C (4 : ℚ) * X ^ 6 by
        simp only [map_neg, map_ofNat]; ring]
      rw [map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
      split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast; ring1) | (push_cast; ring1)
    rw [e']
    exact (hasSum_ite_eq 4 _).add (hasSum_ite_eq 6 _)
  have hval := hpoly.unique hN
  rw [PhineC, eq_div_iff hD]
  linear_combination hval

/-! ## `Φ` in closed form -/

theorem coeff_Phi_low (e : ZMod 2) : coeff 0 (Phi e) = 0 ∧ coeff 1 (Phi e) = 0 ∧
    coeff 2 (Phi e) = 0 ∧ coeff 3 (Phi e) = 0 := by
  have v0 : sretW e 0 = 0 := by rw [sretW_eq]; exact (D_s e).1
  have v1 : sretW e 1 = 0 := by rw [sretW_eq]; exact (D_s e).2.1
  have v2 : sretW e 2 = 0 := by rw [sretW_eq]; exact (D_s e).2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Phi, coeff_mk, v0, v1, v2]

/-- The coefficients of `Φ`: `−(1/16) (−3/16)^m` at `ζ^(2m+4)`, zero at the odd powers. -/
theorem coeff_Phi_closed (e : ZMod 2) (m : ℕ) :
    coeff (2 * m + 4) (Phi e) = -(1 / 16) * (-3 / 16) ^ m ∧ coeff (2 * m + 5) (Phi e) = 0 := by
  have hrel : ∀ k, 16 * coeff k (Phi e) + 3 * (if 2 ≤ k then coeff (k - 2) (Phi e) else 0) =
      if k = 4 then -1 else 0 := by
    intro k
    have h := congrArg (coeff k) (Phi_identity e)
    rw [coeff_mul_Q2, map_neg, coeff_X_pow] at h
    rw [h]
    split_ifs <;> simp
  obtain ⟨c0, c1, c2, c3⟩ := coeff_Phi_low e
  induction m with
  | zero =>
    have h4 := hrel 4
    have h5 := hrel 5
    simp only [show (2 : ℕ) ≤ 4 from by norm_num, show (2 : ℕ) ≤ 5 from by norm_num, if_true,
      show (4 : ℕ) - 2 = 2 from rfl, show (5 : ℕ) - 2 = 3 from rfl, c2, c3] at h4 h5
    norm_num at h4 h5 ⊢
    constructor <;> linarith
  | succ m ih =>
    have h6 := hrel (2 * m + 6)
    have h7 := hrel (2 * m + 7)
    rw [if_pos (show 2 ≤ 2 * m + 6 by omega), show 2 * m + 6 - 2 = 2 * m + 4 by omega, ih.1,
      if_neg (show ¬ (2 * m + 6 = 4) by omega)] at h6
    rw [if_pos (show 2 ≤ 2 * m + 7 by omega), show 2 * m + 7 - 2 = 2 * m + 5 by omega, ih.2,
      if_neg (show ¬ (2 * m + 7 = 4) by omega)] at h7
    rw [show 2 * (m + 1) + 4 = 2 * m + 6 by ring, show 2 * (m + 1) + 5 = 2 * m + 7 by ring]
    constructor
    · rw [pow_succ]
      linarith
    · linarith

theorem coeff_Phi_zero (e : ZMod 2) (k : ℕ) (hk : ∀ m, k ≠ 2 * m + 4) : coeff k (Phi e) = 0 := by
  obtain ⟨c0, c1, c2, c3⟩ := coeff_Phi_low e
  rcases (show k < 4 ∨ 4 ≤ k by omega) with h | h
  · interval_cases k <;> assumption
  · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 5 := by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact absurd (show k = 2 * (r - 2) + 4 by omega) (hk (r - 2))
      · exact ⟨r - 2, by omega⟩
    rw [hm]
    exact (coeff_Phi_closed e m).2

/-- The value of `Φ` on the closed unit disc: `Φ(ζ) = −ζ⁴/(16 + 3ζ²)`. -/
theorem Phi_value (e : ZMod 2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => ((coeff k (Phi e) : ℚ) : ℂ) * z ^ k) (Problem.System.PhiC z) := by
  have hr : ‖-3 * z ^ 2 / 16‖ < 1 := by
    rw [norm_div, norm_mul, norm_neg, norm_pow]
    have h3 : ‖(3 : ℂ)‖ = 3 := by simp
    have h16 : ‖(16 : ℂ)‖ = 16 := by simp
    rw [h3, h16]
    have : ‖z‖ ^ 2 ≤ 1 := by
      have h0 : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
    rw [div_lt_one (by norm_num : (0 : ℝ) < 16)]
    nlinarith
  have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left (-(z ^ 4) / 16)
  have hinj : Function.Injective (fun m : ℕ => 2 * m + 4) := fun x y hxy => by simp at hxy; omega
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro k hk
    have : coeff k (Phi e) = 0 := coeff_Phi_zero e k (fun m hm => hk ⟨m, hm.symm⟩)
    simp [this]
  · have h16 : (16 : ℂ) + 3 * z ^ 2 ≠ 0 := by
      intro h0
      have : ‖(16 : ℂ)‖ = ‖-(3 * z ^ 2)‖ := by rw [show (16 : ℂ) = -(3 * z ^ 2) by linear_combination h0]
      rw [norm_neg, norm_mul, norm_pow] at this
      have h3 : ‖(3 : ℂ)‖ = 3 := by simp
      have h16' : ‖(16 : ℂ)‖ = 16 := by simp
      rw [h3, h16'] at this
      have h0 : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
    have e' : ((fun k => ((coeff k (Phi e) : ℚ) : ℂ) * z ^ k) ∘ fun m => 2 * m + 4) =
        fun m => -(z ^ 4) / 16 * (-3 * z ^ 2 / 16) ^ m := by
      funext m
      simp only [Function.comp_apply, (coeff_Phi_closed e m).1]
      push_cast
      ring
    rw [e']
    convert hg using 1
    rw [Problem.System.PhiC]
    have h1 : (1 : ℂ) - -3 * z ^ 2 / 16 ≠ 0 := by
      intro h0
      apply h16
      linear_combination 16 * h0
    field_simp
    ring

/-! ## The sum over the traversals by their number -/

theorem hasSum_travTerm (e : ZMod 2) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) :
    HasSum (travTerm e q) (weight e q) := by
  have hcomp : (travTerm e q ∘ travPair) = traversalTerm e q := funext (travTerm_travPair e q)
  rw [← travPair_injective.hasSum_iff (travTerm_off e q), hcomp]
  exact (summable_traversalTerm e hq0 hq).hasSum

/-- The words of the paths, by their number of lines. -/
theorem hasSum_lists {f : List (Fin 5) → ℂ} (hf : Summable f) {a : ℂ}
    (ha : HasSum (fun l => ∑ w ∈ words l, f w) a) : HasSum f a := by
  let E : (Σ l : ℕ, ((words l : Set (List (Fin 5))))) ≃ List (Fin 5) :=
    { toFun := fun x => x.2.1
      invFun := fun w => ⟨w.length, ⟨w, Finset.mem_coe.2 (mem_words.2 rfl)⟩⟩
      left_inv := fun x => by
        obtain ⟨l, w, hw⟩ := x
        have : w.length = l := mem_words.1 (Finset.mem_coe.1 hw)
        subst this
        rfl
      right_inv := fun w => rfl }
  have h1 : HasSum (f ∘ E) (∑' w, f w) := E.hasSum_iff.2 hf.hasSum
  have h2 := fun l => (words l).hasSum f
  have h3 := h1.sigma h2
  rw [← h3.unique ha]
  exact hf.hasSum

theorem scale_pow (c z : ℂ) (k : ℕ) : c / 4 ^ k * (4 * z) ^ k = c * z ^ k := by
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_mul_eq_mul_div, mul_pow, div_eq_iff h4]
  ring

theorem scale_pow5 (c z : ℂ) (k : ℕ) : c / (5 * 4 ^ k) * (4 * z) ^ k = c / 5 * z ^ k := by
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_mul_eq_mul_div, mul_pow, div_eq_iff (mul_ne_zero (by norm_num) h4)]
  ring

open Classical in
theorem travTerm_zero (e : ZMod 2) (q : ℝ) (w : List (Fin 5)) : travTerm e q (0, w) = 0 := by
  show (if IsFirstReturn w ∧ 1 ≤ 0 ∧ (0 = 1 ∨ Repeatable w) then
      (4 / 5 : ℂ) * (-(amplitude e q w)) ^ 0 else 0) = 0
  rw [if_neg (show ¬ (IsFirstReturn w ∧ 1 ≤ 0 ∧ (0 = 1 ∨ Repeatable w)) from
    fun h => absurd h.2.1 (by norm_num))]

open Classical in
theorem travTerm_one (e : ZMod 2) (q : ℝ) (w : List (Fin 5)) :
    travTerm e q (1, w) = if IsFirstReturn w then (4 / 5 : ℂ) * (-(amplitude e q w)) ^ 1 else 0 := by
  show (if IsFirstReturn w ∧ 1 ≤ 1 ∧ (1 = 1 ∨ Repeatable w) then
      (4 / 5 : ℂ) * (-(amplitude e q w)) ^ 1 else 0) = _
  by_cases ha : IsFirstReturn w
  · rw [if_pos (show IsFirstReturn w ∧ 1 ≤ 1 ∧ (1 = 1 ∨ Repeatable w) from
      ⟨ha, le_refl 1, Or.inl rfl⟩), if_pos ha]
  · rw [if_neg (show ¬ (IsFirstReturn w ∧ 1 ≤ 1 ∧ (1 = 1 ∨ Repeatable w)) from
      fun h => ha h.1), if_neg ha]

open Classical in
theorem travTerm_two (e : ZMod 2) (q : ℝ) (m : ℕ) (w : List (Fin 5)) :
    travTerm e q (m + 2, w) = if IsFirstReturn w ∧ Repeatable w then
      (4 / 5 : ℂ) * (-(amplitude e q w)) ^ (m + 2) else 0 := by
  show (if IsFirstReturn w ∧ 1 ≤ m + 2 ∧ (m + 2 = 1 ∨ Repeatable w) then
      (4 / 5 : ℂ) * (-(amplitude e q w)) ^ (m + 2) else 0) = _
  by_cases ha : IsFirstReturn w ∧ 1 ≤ m + 2 ∧ (m + 2 = 1 ∨ Repeatable w)
  · have hb : IsFirstReturn w ∧ Repeatable w := by
      obtain ⟨h1, -, h3 | h3⟩ := ha
      · omega
      · exact ⟨h1, h3⟩
    rw [if_pos ha, if_pos hb]
  · have hb : ¬ (IsFirstReturn w ∧ Repeatable w) := fun hb => ha ⟨hb.1, by omega, Or.inr hb.2⟩
    rw [if_neg ha, if_neg hb]

/-- `(−s)^(m + 2)` for a sign `s`. -/
theorem neg_sgn_pow (e : ZMod 2) (x : U 5) (m : ℕ) :
    (-((sgnW e x : ℤ) : ℂ)) ^ (m + 2) = if Even m then 1 else -((sgnW e x : ℤ) : ℂ) := by
  have hs : ((sgnW e x : ℤ) : ℂ) ^ 2 = 1 := by
    unfold sgnW
    split_ifs <;> simp
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [if_pos (show Even m from ⟨k, hk⟩), hk, show k + k + 2 = 2 * (k + 1) by ring, pow_mul,
      neg_sq, hs, one_pow]
  · rw [if_neg (show ¬ Even m by rintro ⟨r, hr⟩; omega), hk,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul, neg_sq, hs, one_pow, one_mul]

theorem neg_amp_pow (e : ZMod 2) (q : ℝ) (w : List (Fin 5)) (m : ℕ) :
    (-(amplitude e q w)) ^ (m + 2) =
      (if Even m then 1 else -((sgnW e (spell w) : ℤ) : ℂ)) *
        ((Complex.I * (q : ℂ)) ^ w.length) ^ (m + 2) := by
  rw [amplitude, ← neg_mul, mul_pow, neg_sgn_pow]

open Classical in
theorem sum_travTerm_one (e : ZMod 2) (q : ℝ) (l : ℕ) :
    ∑ w ∈ words l, travTerm e q (1, w) =
      -(4 / 5 : ℂ) * (Complex.I * (q : ℂ)) ^ l *
        (((∑ u ∈ FRset l, sgnW e (spell u) : ℤ)) : ℂ) := by
  rw [FRset, Finset.sum_filter, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hl : w.length = l := mem_words.1 hw
  rw [travTerm_one]
  by_cases h : IsFirstReturn w
  · rw [if_pos h, if_pos h, amplitude, hl]
    ring1
  · rw [if_neg h, if_neg h]
    simp

open Classical in
theorem fiber_one (e : ZMod 2) (q : ℝ) (l : ℕ) :
    ∑ w ∈ words l, travTerm e q (1, w) =
      -(((coeff l (Phi e) : ℚ) : ℂ) * (4 * (Complex.I * (q : ℂ))) ^ l) := by
  rw [sum_travTerm_one]
  obtain ⟨c0, c1, -, -⟩ := coeff_Phi_low e
  match l with
  | 0 =>
    rw [FRset_zero, c0]
    simp
  | 1 =>
    rw [FRset_one, c1]
    simp
  | n + 2 =>
    have hc : coeff (n + 2) (Phi e) = (sretW e (n + 1) : ℚ) / (5 * 4 ^ (n + 2)) :=
      coeff_Phi_succ e (n + 1)
    rw [sum_sgn_FRset, hc, sretW_eq_sum_sretLines]
    push_cast
    first
    | (rw [scale_pow5]; ring1)
    | (field_simp; ring1)

open Classical in
theorem sum_travTerm_rep (e : ZMod 2) (q : ℝ) (m l : ℕ) :
    ∑ w ∈ words l, travTerm e q (m + 2, w) =
      (4 / 5 : ℂ) * ((Complex.I * (q : ℂ)) ^ l) ^ (m + 2) *
        (((∑ u ∈ FRset l, if Repeatable u then (if Even m then 1 else -sgnW e (spell u)) else 0 : ℤ))
          : ℂ) := by
  rw [FRset, Finset.sum_filter, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hl : w.length = l := mem_words.1 hw
  rw [travTerm_two, neg_amp_pow, hl]
  by_cases h1 : IsFirstReturn w
  · by_cases h2 : Repeatable w
    · rw [if_pos (show IsFirstReturn w ∧ Repeatable w from ⟨h1, h2⟩), if_pos h1, if_pos h2]
      split_ifs <;> push_cast <;> ring1
    · rw [if_neg (show ¬ (IsFirstReturn w ∧ Repeatable w) from fun h => h2 h.2), if_pos h1,
        if_neg h2]
      simp
  · rw [if_neg (show ¬ (IsFirstReturn w ∧ Repeatable w) from fun h => h1 h.1), if_neg h1]
    simp

open Classical in
theorem fiber_even (e : ZMod 2) (q : ℝ) (m l : ℕ) (hm : Even m) :
    ∑ w ∈ words l, travTerm e q (m + 2, w) =
      ((coeff l Fne : ℚ) : ℂ) * (4 * (Complex.I * (q : ℂ)) ^ (m + 2)) ^ l := by
  rw [sum_travTerm_rep]
  simp only [if_pos hm]
  match l with
  | 0 =>
    rw [FRset_zero]
    simp [Fne, coeff_mk]
  | 1 =>
    rw [FRset_one]
    simp [Fne, coeff_mk]
  | n + 2 =>
    rw [card_rep_FRset, Fne, coeff_mk, if_neg (show ¬ n + 2 < 2 by omega),
      show n + 2 - 2 = n by omega]
    push_cast [apply_ite (Rat.cast : ℚ → ℂ)]
    first
    | (rw [scale_pow]; ring1)
    | (rw [scale_pow, ← pow_mul, ← pow_mul, mul_comm (n + 2) (m + 2)]; ring1)
    | (field_simp; ring1)

open Classical in
theorem fiber_odd (e : ZMod 2) (q : ℝ) (m l : ℕ) (hm : ¬ Even m) :
    ∑ w ∈ words l, travTerm e q (m + 2, w) =
      -(((coeff l (Phine e) : ℚ) : ℂ) * (4 * (Complex.I * (q : ℂ)) ^ (m + 2)) ^ l) := by
  rw [sum_travTerm_rep]
  simp only [if_neg hm]
  have hneg : ∀ s : Finset (List (Fin 5)),
      (∑ u ∈ s, if Repeatable u then -sgnW e (spell u) else 0 : ℤ) =
        -(∑ u ∈ s, if Repeatable u then sgnW e (spell u) else 0) := by
    intro s
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  rw [hneg]
  match l with
  | 0 =>
    rw [FRset_zero]
    simp [Phine, coeff_mk]
  | 1 =>
    rw [FRset_one]
    simp [Phine, coeff_mk]
  | n + 2 =>
    rw [sum_sgn_rep_FRset, Phine, coeff_mk, if_neg (show ¬ n + 2 < 2 by omega),
      show n + 2 - 2 = n by omega]
    push_cast [apply_ite (Rat.cast : ℚ → ℂ)]
    first
    | (rw [scale_pow]; ring1)
    | (rw [scale_pow, ← pow_mul, ← pow_mul, mul_comm (n + 2) (m + 2)]; ring1)
    | (field_simp; ring1)

/-- The sum over the traversals by their number: no traversal, one, and `m + 2`. -/
noncomputable def gTrav (q : ℝ) : ℕ → ℂ
  | 0 => 0
  | 1 => -Problem.System.PhiC (4 * (Complex.I * (q : ℂ)))
  | m + 2 => if Even m then FneC (4 * (Complex.I * (q : ℂ)) ^ (m + 2))
      else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (m + 2))

theorem norm_four_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) (m : ℕ) :
    ‖4 * (Complex.I * (q : ℂ)) ^ (m + 2)‖ ≤ 1 / 4 := by
  rw [norm_mul, norm_pow, norm_Iq hq0]
  have h4 : ‖(4 : ℂ)‖ = 4 := by
    first
    | norm_num
    | simp
  rw [h4]
  have h1 : q ^ (m + 2) ≤ (1 / 4 : ℝ) ^ (m + 2) := by gcongr
  have h2 : (1 / 4 : ℝ) ^ (m + 2) ≤ (1 / 4) ^ 2 := quarter_pow_le (by omega)
  have h3 : ((1 / 4 : ℝ) ^ 2) = 1 / 16 := by norm_num
  rw [h3] at h2
  linarith

theorem hasSum_fiber (e : ZMod 2) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) (j : ℕ) :
    HasSum (fun w => travTerm e q (j, w)) (gTrav q j) := by
  have hs : Summable (fun w => travTerm e q (j, w)) := (summable_travTerm e hq0 hq).prod_factor j
  apply hasSum_lists hs
  clear hs
  match j with
  | 0 =>
    have h0 : (fun l => ∑ w ∈ words l, travTerm e q (0, w)) = fun _ => 0 := by
      funext l
      exact Finset.sum_eq_zero fun w _ => travTerm_zero e q w
    rw [h0]
    exact hasSum_zero
  | 1 =>
    have h1 : (fun l => ∑ w ∈ words l, travTerm e q (1, w)) =
        fun l => -(((coeff l (Phi e) : ℚ) : ℂ) * (4 * (Complex.I * (q : ℂ))) ^ l) :=
      funext (fiber_one e q)
    rw [h1]
    have hz : ‖4 * (Complex.I * (q : ℂ))‖ ≤ 1 := by
      rw [norm_mul, norm_Iq hq0]
      have h4 : ‖(4 : ℂ)‖ = 4 := by
        first
        | norm_num
        | simp
      rw [h4]
      linarith
    exact (Phi_value e hz).neg
  | m + 2 =>
    have hz := norm_four_pow_le hq0 hq m
    show HasSum (fun l => ∑ w ∈ words l, travTerm e q (m + 2, w))
      (if Even m then FneC (4 * (Complex.I * (q : ℂ)) ^ (m + 2))
        else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (m + 2)))
    by_cases hm : Even m
    · rw [if_pos hm]
      have h2 : (fun l => ∑ w ∈ words l, travTerm e q (m + 2, w)) =
          fun l => ((coeff l Fne : ℚ) : ℂ) * (4 * (Complex.I * (q : ℂ)) ^ (m + 2)) ^ l :=
        funext fun l => fiber_even e q m l hm
      rw [h2]
      have hA := hasSum_coeff_of_abs_le (fun l => coeff l Fne) coeff_Fne_abs hz
      rw [← Fne_value hA (D7_ne_zero hz)]
      exact hA
    · rw [if_neg hm]
      have h2 : (fun l => ∑ w ∈ words l, travTerm e q (m + 2, w)) =
          fun l => -(((coeff l (Phine e) : ℚ) : ℂ) * (4 * (Complex.I * (q : ℂ)) ^ (m + 2)) ^ l) :=
        funext fun l => fiber_odd e q m l hm
      rw [h2]
      have hA := hasSum_coeff_of_abs_le (fun l => coeff l (Phine e)) (coeff_Phine_abs e) hz
      rw [← Phine_value e hA (Ds_ne_zero hz)]
      exact hA.neg

theorem hasSum_gTrav (e : ZMod 2) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) :
    HasSum (gTrav q) (weight e q) :=
  (hasSum_travTerm e hq0 hq).prod_fiberwise (hasSum_fiber e hq0 hq)

theorem hasSum_two_add {g : ℕ → ℂ} {T : ℂ} (h : HasSum g T) :
    HasSum (fun m => g (m + 2)) (T - g 0 - g 1) := by
  have hf : HasSum (fun k => if 2 ≤ k then g k else 0) (T - g 0 - g 1) := by
    have e : (fun k => if 2 ≤ k then g k else 0) =
        fun k => g k - (if k = 0 then g 0 else 0) - (if k = 1 then g 1 else 0) := by
      funext k
      by_cases h0 : k = 0
      · subst h0
        simp
      · by_cases h1 : k = 1
        · subst h1
          simp
        · rw [if_pos (show 2 ≤ k by omega), if_neg h0, if_neg h1]
          ring
    rw [e]
    exact (h.sub (hasSum_ite_eq 0 (g 0))).sub (hasSum_ite_eq 1 (g 1))
  have hinj : Function.Injective (fun m : ℕ => m + 2) := fun x y hxy => by simpa using hxy
  have hzero : ∀ k ∉ Set.range (fun m : ℕ => m + 2),
      (fun k => if 2 ≤ k then g k else 0) k = 0 := by
    intro k hk
    have h2 : ¬ 2 ≤ k := fun h2 => hk ⟨k - 2, Nat.sub_add_cancel h2⟩
    show (if 2 ≤ k then g k else 0) = 0
    rw [if_neg h2]
  have h2 := (hinj.hasSum_iff hzero).mpr hf
  have e2 : ((fun k => if 2 ≤ k then g k else 0) ∘ fun m : ℕ => m + 2) = fun m => g (m + 2) := by
    funext m
    show (if 2 ≤ m + 2 then g (m + 2) else 0) = g (m + 2)
    rw [if_pos (show 2 ≤ m + 2 by omega)]
  rw [e2] at h2
  exact h2

/-- **The sum over the legal traversals in closed form.** One traversal: all first returns with their
signs. Two or more: only the first returns whose last line differs from their first. -/
theorem weight_eq (e : ZMod 2) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) :
    weight e q =
      -Problem.System.PhiC (4 * (Complex.I * (q : ℂ))) +
        ∑' j : ℕ, (if Even j then FneC (4 * (Complex.I * (q : ℂ)) ^ (j + 2))
          else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (j + 2))) := by
  have h := hasSum_two_add (hasSum_gTrav e hq0 hq)
  have ht : ∑' j : ℕ, (if Even j then FneC (4 * (Complex.I * (q : ℂ)) ^ (j + 2))
      else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (j + 2))) = weight e q - gTrav q 0 - gTrav q 1 :=
    h.tsum_eq
  have h0 : gTrav q 0 = 0 := rfl
  have h1 : gTrav q 1 = -Problem.System.PhiC (4 * (Complex.I * (q : ℂ))) := rfl
  rw [ht, h0, h1]
  ring

theorem PhiC_im {z : ℂ} {r : ℝ} (h : z ^ 2 = (r : ℂ)) : (Problem.System.PhiC z).im = 0 := by
  have hv : Problem.System.PhiC z = ((-(r ^ 2) / (16 + 3 * r) : ℝ) : ℂ) := by
    rw [Problem.System.PhiC, show z ^ 4 = (z ^ 2) ^ 2 by ring, h]
    push_cast
    try ring
  rw [hv]
  exact Complex.ofReal_im _

theorem PhineC_im {z : ℂ} {r : ℝ} (h : z ^ 2 = (r : ℂ)) : (PhineC z).im = 0 := by
  have hv : PhineC z =
      ((4 * r ^ 2 * (r - 16) / ((16 + 3 * r) * (64 + 8 * r + 3 * r ^ 2)) : ℝ) : ℂ) := by
    rw [PhineC, show z ^ 4 = (z ^ 2) ^ 2 by ring, h]
    push_cast
    try ring
  rw [hv]
  exact Complex.ofReal_im _

theorem FneC_im (r : ℝ) : (FneC (r : ℂ)).im = 0 := by
  have hv : FneC (r : ℂ) = ((4 * r ^ 4 * (1 + r) * (4 + r) ^ 2 /
      ((16 - 8 * r - 3 * r ^ 2 - 3 * r ^ 3) * (64 + 32 * r + 16 * r ^ 2 + 6 * r ^ 3 + 3 * r ^ 4)) :
        ℝ) : ℂ) := by
    rw [FneC]
    push_cast
    try ring
  rw [hv]
  exact Complex.ofReal_im _

theorem Iq_sq (q : ℝ) : (Complex.I * (q : ℂ)) ^ 2 = ((-(q ^ 2) : ℝ) : ℂ) := by
  rw [mul_pow, Complex.I_sq]
  push_cast
  try ring

theorem gTrav_im (q : ℝ) (j : ℕ) : (gTrav q j).im = 0 := by
  match j with
  | 0 =>
    show (0 : ℂ).im = 0
    exact Complex.zero_im
  | 1 =>
    show (-Problem.System.PhiC (4 * (Complex.I * (q : ℂ)))).im = 0
    have h2 : (4 * (Complex.I * (q : ℂ))) ^ 2 = ((-(16 * q ^ 2) : ℝ) : ℂ) := by
      rw [mul_pow, Iq_sq]
      push_cast
      try ring
    rw [Complex.neg_im, PhiC_im h2, neg_zero]
  | m + 2 =>
    show (if Even m then FneC (4 * (Complex.I * (q : ℂ)) ^ (m + 2))
      else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (m + 2))).im = 0
    by_cases hm : Even m
    · rw [if_pos hm]
      obtain ⟨k, hk⟩ := hm
      have hz : 4 * (Complex.I * (q : ℂ)) ^ (m + 2) = ((4 * (-(q ^ 2)) ^ (k + 1) : ℝ) : ℂ) := by
        rw [hk, show k + k + 2 = 2 * (k + 1) by ring, pow_mul, Iq_sq]
        push_cast
        try ring
      rw [hz]
      exact FneC_im _
    · rw [if_neg hm]
      have h2 : (4 * (Complex.I * (q : ℂ)) ^ (m + 2)) ^ 2 =
          ((16 * (-(q ^ 2)) ^ (m + 2) : ℝ) : ℂ) := by
        rw [mul_pow, ← pow_mul, mul_comm (m + 2) 2, pow_mul, Iq_sq]
        push_cast
        try ring
      rw [Complex.neg_im, PhineC_im h2, neg_zero]

/-- The weight is real, and it is the same for the two quotients. -/
theorem weight_im (e : ZMod 2) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) : (weight e q).im = 0 := by
  have him := Complex.hasSum_im (hasSum_gTrav e hq0 hq)
  have hz : (fun j => (gTrav q j).im) = fun _ => 0 := funext fun j => gTrav_im q j
  rw [hz] at him
  exact him.unique hasSum_zero

theorem weight_quotient {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) : weight 0 q = weight 1 q := by
  rw [weight_eq 0 hq0 hq, weight_eq 1 hq0 hq]

/-! ## A value -/

/-- The weight of a detection on one step of a return, `(9/250)/16`. -/
def stepWeight : ℚ := 9 / 4000

/-- The spans of the ten pairs of lines in quarters of a turn: the differences of the marks
`0, 1, 2, 3, 19`. -/
def spans : List ℕ := [1, 1, 1, 2, 2, 3, 16, 17, 18, 19]

/-- The overlap of the detected and the detecting pattern on the ten pairs of lines, for a step out
and back. -/
noncomputable def overlap : ℝ :=
  (10 / Real.sqrt ((spans.map fun t : ℕ => Real.exp (-((stepWeight : ℝ) * t / 4))).sum *
    (spans.map fun t : ℕ => Real.exp ((stepWeight : ℝ) * t / 4)).sum)) ^ 3

/-! ### The enclosure of the overlap -/

/-- The ten pair weights at the factor `v` per quarter of a turn. -/
noncomputable def spanSum (v : ℝ) : ℝ :=
  3 * v + 2 * v ^ 2 + v ^ 3 + v ^ 16 + v ^ 17 + v ^ 18 + v ^ 19

theorem exp_span (t : ℕ) : Real.exp ((stepWeight : ℝ) * t / 4) = Real.exp (9 / 16000) ^ t := by
  rw [← Real.exp_nat_mul]
  congr 1
  rw [stepWeight]
  push_cast
  ring

theorem exp_neg_span (t : ℕ) :
    Real.exp (-((stepWeight : ℝ) * t / 4)) = (Real.exp (9 / 16000))⁻¹ ^ t := by
  rw [Real.exp_neg, exp_span, inv_pow]

theorem sum_minus_eq : (spans.map fun t : ℕ => Real.exp (-((stepWeight : ℝ) * t / 4))).sum =
    spanSum (Real.exp (9 / 16000))⁻¹ := by
  simp only [exp_neg_span, spans, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    spanSum]
  ring

theorem sum_plus_eq : (spans.map fun t : ℕ => Real.exp ((stepWeight : ℝ) * t / 4)).sum =
    spanSum (Real.exp (9 / 16000)) := by
  simp only [exp_span, spans, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, spanSum]
  ring

theorem overlap_eq : overlap = (10 / Real.sqrt (spanSum (Real.exp (9 / 16000))⁻¹ *
    spanSum (Real.exp (9 / 16000)))) ^ 3 := by
  rw [overlap, sum_minus_eq, sum_plus_eq]

theorem exp_step_lower :
    (100056265823279225777 / 100000000000000000000 : ℝ) ≤ Real.exp (9 / 16000) := by
  have h := Real.sum_le_exp_of_nonneg (x := (9 / 16000 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_step_upper :
    Real.exp (9 / 16000) ≤ (100056265823279225788 / 100000000000000000000 : ℝ) := by
  have h := Real.exp_bound' (x := (9 / 16000 : ℝ)) (by norm_num) (by norm_num) (n := 5)
    (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_step_inv_bounds :
    (99943765817346608486 / 100000000000000000000 : ℝ) ≤ (Real.exp (9 / 16000))⁻¹ ∧
      (Real.exp (9 / 16000))⁻¹ ≤ (99943765817346608498 / 100000000000000000000 : ℝ) := by
  have h1 := exp_step_lower
  have h2 := exp_step_upper
  have hpos : (0 : ℝ) < Real.exp (9 / 16000) := Real.exp_pos _
  rw [inv_eq_one_div]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

theorem spanSum_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : spanSum a ≤ spanSum b := by
  unfold spanSum
  gcongr

theorem spanSum_plus_bounds :
    (1004519840056669660244 / 100000000000000000000 : ℝ) ≤ spanSum (Real.exp (9 / 16000)) ∧
      spanSum (Real.exp (9 / 16000)) ≤ (1004519840056669661132 / 100000000000000000000 : ℝ) := by
  constructor
  · calc (1004519840056669660244 / 100000000000000000000 : ℝ)
        ≤ spanSum (100056265823279225777 / 100000000000000000000) := by norm_num [spanSum]
      _ ≤ spanSum (Real.exp (9 / 16000)) := spanSum_mono (by norm_num) exp_step_lower
  · calc spanSum (Real.exp (9 / 16000))
        ≤ spanSum (100056265823279225788 / 100000000000000000000) :=
          spanSum_mono (Real.exp_pos _).le exp_step_upper
      _ ≤ (1004519840056669661132 / 100000000000000000000 : ℝ) := by norm_num [spanSum]

theorem spanSum_minus_bounds :
    (995519711045334849147 / 100000000000000000000 : ℝ) ≤ spanSum (Real.exp (9 / 16000))⁻¹ ∧
      spanSum (Real.exp (9 / 16000))⁻¹ ≤ (995519711045334850100 / 100000000000000000000 : ℝ) := by
  obtain ⟨h1, h2⟩ := exp_step_inv_bounds
  constructor
  · calc (995519711045334849147 / 100000000000000000000 : ℝ)
        ≤ spanSum (99943765817346608486 / 100000000000000000000) := by norm_num [spanSum]
      _ ≤ spanSum (Real.exp (9 / 16000))⁻¹ := spanSum_mono (by norm_num) h1
  · calc spanSum (Real.exp (9 / 16000))⁻¹
        ≤ spanSum (99943765817346608498 / 100000000000000000000) :=
          spanSum_mono (inv_nonneg.2 (Real.exp_pos _).le) h2
      _ ≤ (995519711045334850100 / 100000000000000000000 : ℝ) := by norm_num [spanSum]

/-- The lower end of the enclosure of the overlap. -/
noncomputable def Hlo : ℝ := 99997104932968642579 / 100000000000000000000

/-- The upper end of the enclosure of the overlap. -/
noncomputable def Hhi : ℝ := 99997104932968642857 / 100000000000000000000

theorem overlap_tight : Hlo < overlap ∧ overlap ≤ Hhi := by
  obtain ⟨hu1, hu2⟩ := spanSum_plus_bounds
  obtain ⟨hv1, hv2⟩ := spanSum_minus_bounds
  obtain ⟨P, hP⟩ : ∃ P : ℝ,
      P = spanSum (Real.exp (9 / 16000))⁻¹ * spanSum (Real.exp (9 / 16000)) := ⟨_, rfl⟩
  have hP1 : (995519711045334849147 / 100000000000000000000 : ℝ) *
      (1004519840056669660244 / 100000000000000000000) ≤ P := by
    rw [hP]
    exact mul_le_mul hv1 hu1 (by norm_num) (le_trans (by norm_num) hv1)
  have hP2 : P ≤ (995519711045334850100 / 100000000000000000000 : ℝ) *
      (1004519840056669661132 / 100000000000000000000) := by
    rw [hP]
    exact mul_le_mul hv2 hu2 (le_trans (by norm_num) hu1) (by norm_num)
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP1
  have hs1 : (1000009650409695675954 / 100000000000000000000 : ℝ) ≤ Real.sqrt P := by
    rw [Real.le_sqrt (by norm_num) hP0.le]
    exact le_trans (by norm_num) hP1
  have hs2 : Real.sqrt P < (1000009650409695676875 / 100000000000000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact lt_of_le_of_lt hP2 (by norm_num)
  have hsp : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  rw [overlap_eq, ← hP, Hlo, Hhi]
  constructor
  · calc (99997104932968642579 / 100000000000000000000 : ℝ)
        < (10 / (1000009650409695676875 / 100000000000000000000)) ^ 3 := by norm_num
      _ < (10 / Real.sqrt P) ^ 3 := by gcongr
  · calc (10 / Real.sqrt P) ^ 3 ≤ (10 / (1000009650409695675954 / 100000000000000000000)) ^ 3 := by
          gcongr
      _ ≤ (99997104932968642857 / 100000000000000000000 : ℝ) := by norm_num

theorem overlap_enclosure : (0.99997104932 : ℝ) < overlap ∧ overlap < 0.99997104934 := by
  obtain ⟨h1, h2⟩ := overlap_tight
  rw [Hlo] at h1
  rw [Hhi] at h2
  constructor
  · exact lt_trans (by norm_num) h1
  · exact lt_of_le_of_lt h2 (by norm_num)

theorem overlap_le_one : overlap ≤ 1 :=
  le_of_lt (lt_trans overlap_enclosure.2 (by norm_num))

/-- The weight of the repeated returns of a source at rest: one step, one way, carries the square root
of the overlap. -/
noncomputable def repeatedReturns (e : ZMod 2) : ℝ :=
  (weight e (Real.sqrt overlap / 4)).re

/-! ### The enclosure of the weight of the repeated returns -/

theorem hasSum_drop_one {g : ℕ → ℝ} {X : ℝ} (h : HasSum g X) :
    HasSum (fun m => g (m + 1)) (X - g 0) := by
  have hf : HasSum (fun k => if 1 ≤ k then g k else 0) (X - g 0) := by
    have e : (fun k => if 1 ≤ k then g k else 0) = fun k => g k - (if k = 0 then g 0 else 0) := by
      funext k
      by_cases h0 : k = 0
      · subst h0
        simp
      · rw [if_pos (show 1 ≤ k by omega), if_neg h0]
        ring
    rw [e]
    exact h.sub (hasSum_ite_eq 0 (g 0))
  have hinj : Function.Injective (fun m : ℕ => m + 1) := fun x y hxy => by simpa using hxy
  have hzero : ∀ k ∉ Set.range (fun m : ℕ => m + 1),
      (fun k => if 1 ≤ k then g k else 0) k = 0 := by
    intro k hk
    have h1 : ¬ 1 ≤ k := fun h1 => hk ⟨k - 1, Nat.sub_add_cancel h1⟩
    show (if 1 ≤ k then g k else 0) = 0
    rw [if_neg h1]
  have h2 := (hinj.hasSum_iff hzero).mpr hf
  have e2 : ((fun k => if 1 ≤ k then g k else 0) ∘ fun m : ℕ => m + 1) = fun m => g (m + 1) := by
    funext m
    show (if 1 ≤ m + 1 then g (m + 1) else 0) = g (m + 1)
    rw [if_pos (show 1 ≤ m + 1 by omega)]
  rw [e2] at h2
  exact h2

theorem PhiC_eq_ofReal {z : ℂ} {r : ℝ} (h : z ^ 2 = (r : ℂ)) :
    Problem.System.PhiC z = ((-(r ^ 2) / (16 + 3 * r) : ℝ) : ℂ) := by
  rw [Problem.System.PhiC, show z ^ 4 = (z ^ 2) ^ 2 by ring, h]
  push_cast
  try ring

theorem PhineC_eq_ofReal {z : ℂ} {r : ℝ} (h : z ^ 2 = (r : ℂ)) :
    PhineC z = ((4 * r ^ 2 * (r - 16) / ((16 + 3 * r) * (64 + 8 * r + 3 * r ^ 2)) : ℝ) : ℂ) := by
  rw [PhineC, show z ^ 4 = (z ^ 2) ^ 2 by ring, h]
  push_cast
  try ring

/-- One traversal as a function of `H = 16 q²`. -/
noncomputable def R1form (H : ℝ) : ℝ := H ^ 2 / (16 - 3 * H)

/-- Two traversals as a function of `H = 16 q²`. -/
noncomputable def R2form (H : ℝ) : ℝ :=
  H ^ 4 / 64 * (1 - H / 4) * (4 - H / 4) ^ 2 /
    ((16 + 2 * H - 3 * H ^ 2 / 16 + 3 * H ^ 3 / 64) *
      (64 - 8 * H + H ^ 2 - 3 * H ^ 3 / 32 + 3 * H ^ 4 / 256))

/-- Three traversals as a function of `H = 16 q²`. -/
noncomputable def R3form (H : ℝ) : ℝ :=
  H ^ 6 / 16384 * (16 + H ^ 3 / 256) /
    ((16 - 3 * H ^ 3 / 256) * (64 - H ^ 3 / 32 + 3 * H ^ 6 / 65536))

/-- Four traversals as a function of `H = 16 q²`. -/
noncomputable def R4form (H : ℝ) : ℝ :=
  H ^ 8 / 4194304 * (1 + H ^ 2 / 64) * (4 + H ^ 2 / 64) ^ 2 /
    ((16 - H ^ 2 / 8 - 3 * H ^ 4 / 4096 - 3 * H ^ 6 / 262144) *
      (64 + H ^ 2 / 2 + H ^ 4 / 256 + 3 * H ^ 6 / 131072 + 3 * H ^ 8 / 16777216))

/-- Five traversals as a function of `H = 16 q²`. -/
noncomputable def R5form (H : ℝ) : ℝ :=
  H ^ 10 / 1073741824 * (16 + H ^ 5 / 65536) /
    ((16 - 3 * H ^ 5 / 65536) * (64 - H ^ 5 / 8192 + 3 * H ^ 10 / 4294967296))

theorem gTrav_one_eq (q : ℝ) : gTrav q 1 = ((R1form (16 * q ^ 2) : ℝ) : ℂ) := by
  show -Problem.System.PhiC (4 * (Complex.I * (q : ℂ))) = _
  have h2 : (4 * (Complex.I * (q : ℂ))) ^ 2 = ((-(16 * q ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, Iq_sq]
    push_cast
    try ring
  rw [PhiC_eq_ofReal h2, R1form]
  push_cast
  ring

theorem gTrav_two_eq (q : ℝ) : gTrav q 2 = ((R2form (16 * q ^ 2) : ℝ) : ℂ) := by
  show (if Even 0 then FneC (4 * (Complex.I * (q : ℂ)) ^ (0 + 2))
    else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (0 + 2))) = _
  rw [if_pos (show Even (0 : ℕ) by decide), show (0 : ℕ) + 2 = 2 from rfl, Iq_sq, FneC, R2form]
  push_cast
  ring

theorem gTrav_three_eq (q : ℝ) : gTrav q 3 = ((R3form (16 * q ^ 2) : ℝ) : ℂ) := by
  show (if Even 1 then FneC (4 * (Complex.I * (q : ℂ)) ^ (1 + 2))
    else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (1 + 2))) = _
  have h2 : (4 * (Complex.I * (q : ℂ)) ^ (1 + 2)) ^ 2 = ((-(16 * q ^ 6) : ℝ) : ℂ) := by
    rw [mul_pow, ← pow_mul, show (1 + 2) * 2 = 2 * 3 from rfl, pow_mul, Iq_sq]
    push_cast
    ring
  rw [if_neg (show ¬ Even (1 : ℕ) by decide), PhineC_eq_ofReal h2, R3form]
  push_cast
  ring

theorem gTrav_four_eq (q : ℝ) : gTrav q 4 = ((R4form (16 * q ^ 2) : ℝ) : ℂ) := by
  show (if Even 2 then FneC (4 * (Complex.I * (q : ℂ)) ^ (2 + 2))
    else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (2 + 2))) = _
  rw [if_pos (show Even (2 : ℕ) by decide), show (2 : ℕ) + 2 = 2 * 2 from rfl, pow_mul, Iq_sq,
    FneC, R4form]
  push_cast
  ring

theorem gTrav_five_eq (q : ℝ) : gTrav q 5 = ((R5form (16 * q ^ 2) : ℝ) : ℂ) := by
  show (if Even 3 then FneC (4 * (Complex.I * (q : ℂ)) ^ (3 + 2))
    else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (3 + 2))) = _
  have h2 : (4 * (Complex.I * (q : ℂ)) ^ (3 + 2)) ^ 2 = ((-(16 * q ^ 10) : ℝ) : ℂ) := by
    rw [mul_pow, ← pow_mul, show (3 + 2) * 2 = 2 * 5 from rfl, pow_mul, Iq_sq]
    push_cast
    ring
  rw [if_neg (show ¬ Even (3 : ℕ) by decide), PhineC_eq_ofReal h2, R5form]
  push_cast
  ring

theorem norm_FneC_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 1024) : ‖FneC w‖ ≤ ‖w‖ ^ 4 / 8 := by
  have h0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hw2 : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
  have hw3 : ‖w‖ ^ 3 ≤ ‖w‖ := by nlinarith
  have hw4 : ‖w‖ ^ 4 ≤ ‖w‖ := by nlinarith
  have hD1 : 15 ≤ ‖16 - 8 * w - 3 * w ^ 2 - 3 * w ^ 3‖ := by
    have hb : ‖8 * w + 3 * w ^ 2 + 3 * w ^ 3‖ ≤ 8 * ‖w‖ + 3 * ‖w‖ ^ 2 + 3 * ‖w‖ ^ 3 := by
      calc ‖8 * w + 3 * w ^ 2 + 3 * w ^ 3‖ ≤ ‖8 * w‖ + ‖3 * w ^ 2‖ + ‖3 * w ^ 3‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = 8 * ‖w‖ + 3 * ‖w‖ ^ 2 + 3 * ‖w‖ ^ 3 := by simp [norm_mul, norm_pow]
    have he : (16 - 8 * w - 3 * w ^ 2 - 3 * w ^ 3 : ℂ) = 16 - (8 * w + 3 * w ^ 2 + 3 * w ^ 3) := by
      ring
    rw [he]
    have h := norm_add_le (16 - (8 * w + 3 * w ^ 2 + 3 * w ^ 3)) (8 * w + 3 * w ^ 2 + 3 * w ^ 3)
    rw [sub_add_cancel] at h
    have h16 : ‖(16 : ℂ)‖ = 16 := by simp
    rw [h16] at h
    linarith
  have hD2 : 63 ≤ ‖64 + 32 * w + 16 * w ^ 2 + 6 * w ^ 3 + 3 * w ^ 4‖ := by
    have hb : ‖32 * w + 16 * w ^ 2 + 6 * w ^ 3 + 3 * w ^ 4‖ ≤
        32 * ‖w‖ + 16 * ‖w‖ ^ 2 + 6 * ‖w‖ ^ 3 + 3 * ‖w‖ ^ 4 := by
      calc ‖32 * w + 16 * w ^ 2 + 6 * w ^ 3 + 3 * w ^ 4‖ ≤
            ‖32 * w‖ + ‖16 * w ^ 2‖ + ‖6 * w ^ 3‖ + ‖3 * w ^ 4‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        _ = 32 * ‖w‖ + 16 * ‖w‖ ^ 2 + 6 * ‖w‖ ^ 3 + 3 * ‖w‖ ^ 4 := by simp [norm_mul, norm_pow]
    have he : (64 + 32 * w + 16 * w ^ 2 + 6 * w ^ 3 + 3 * w ^ 4 : ℂ) =
        64 + (32 * w + 16 * w ^ 2 + 6 * w ^ 3 + 3 * w ^ 4) := by ring
    rw [he]
    have h := norm_add_le (64 + (32 * w + 16 * w ^ 2 + 6 * w ^ 3 + 3 * w ^ 4))
      (-(32 * w + 16 * w ^ 2 + 6 * w ^ 3 + 3 * w ^ 4))
    rw [add_neg_cancel_right, norm_neg] at h
    have h64 : ‖(64 : ℂ)‖ = 64 := by simp
    rw [h64] at h
    linarith
  have hnum : ‖4 * w ^ 4 * (1 + w) * (4 + w) ^ 2‖ ≤ 4 * ‖w‖ ^ 4 * (1 + ‖w‖) * (4 + ‖w‖) ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have ha : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le _ _).trans (by simp)
    have hb : ‖4 + w‖ ≤ 4 + ‖w‖ := (norm_add_le _ _).trans (by simp)
    gcongr
  have hden : 15 * 63 ≤ ‖(16 - 8 * w - 3 * w ^ 2 - 3 * w ^ 3) *
      (64 + 32 * w + 16 * w ^ 2 + 6 * w ^ 3 + 3 * w ^ 4)‖ := by
    rw [norm_mul]
    exact mul_le_mul hD1 hD2 (by norm_num) (by positivity)
  have hpoly : 4 * ‖w‖ ^ 4 * (1 + ‖w‖) * (4 + ‖w‖) ^ 2 ≤ ‖w‖ ^ 4 / 8 * (15 * 63) := by
    have hx : (1 + ‖w‖) * (4 + ‖w‖) ^ 2 ≤ 17 := by nlinarith
    have h4 : 0 ≤ ‖w‖ ^ 4 := by positivity
    calc 4 * ‖w‖ ^ 4 * (1 + ‖w‖) * (4 + ‖w‖) ^ 2 = 4 * ‖w‖ ^ 4 * ((1 + ‖w‖) * (4 + ‖w‖) ^ 2) := by
          ring
      _ ≤ 4 * ‖w‖ ^ 4 * 17 := by gcongr
      _ ≤ ‖w‖ ^ 4 / 8 * (15 * 63) := by nlinarith
  rw [FneC, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 15 * 63) hden)]
  calc ‖4 * w ^ 4 * (1 + w) * (4 + w) ^ 2‖ ≤ 4 * ‖w‖ ^ 4 * (1 + ‖w‖) * (4 + ‖w‖) ^ 2 := hnum
    _ ≤ ‖w‖ ^ 4 / 8 * (15 * 63) := hpoly
    _ ≤ ‖w‖ ^ 4 / 8 * ‖(16 - 8 * w - 3 * w ^ 2 - 3 * w ^ 3) *
          (64 + 32 * w + 16 * w ^ 2 + 6 * w ^ 3 + 3 * w ^ 4)‖ := by gcongr

theorem norm_PhineC_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 1024) : ‖PhineC w‖ ≤ ‖w‖ ^ 4 / 8 := by
  have h0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hw2 : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
  have hw4 : ‖w‖ ^ 4 ≤ ‖w‖ := by nlinarith
  have hD1 : 15 ≤ ‖16 + 3 * w ^ 2‖ := by
    have hb : ‖3 * w ^ 2‖ = 3 * ‖w‖ ^ 2 := by simp [norm_mul, norm_pow]
    have h := norm_add_le (16 + 3 * w ^ 2) (-(3 * w ^ 2))
    rw [add_neg_cancel_right, norm_neg, hb] at h
    have h16 : ‖(16 : ℂ)‖ = 16 := by simp
    rw [h16] at h
    linarith
  have hD2 : 63 ≤ ‖64 + 8 * w ^ 2 + 3 * w ^ 4‖ := by
    have hb : ‖8 * w ^ 2 + 3 * w ^ 4‖ ≤ 8 * ‖w‖ ^ 2 + 3 * ‖w‖ ^ 4 := by
      calc ‖8 * w ^ 2 + 3 * w ^ 4‖ ≤ ‖8 * w ^ 2‖ + ‖3 * w ^ 4‖ := norm_add_le _ _
        _ = 8 * ‖w‖ ^ 2 + 3 * ‖w‖ ^ 4 := by simp [norm_mul, norm_pow]
    have he : (64 + 8 * w ^ 2 + 3 * w ^ 4 : ℂ) = 64 + (8 * w ^ 2 + 3 * w ^ 4) := by ring
    rw [he]
    have h := norm_add_le (64 + (8 * w ^ 2 + 3 * w ^ 4)) (-(8 * w ^ 2 + 3 * w ^ 4))
    rw [add_neg_cancel_right, norm_neg] at h
    have h64 : ‖(64 : ℂ)‖ = 64 := by simp
    rw [h64] at h
    linarith
  have hnum : ‖4 * w ^ 4 * (w ^ 2 - 16)‖ ≤ 4 * ‖w‖ ^ 4 * (‖w‖ ^ 2 + 16) := by
    rw [norm_mul, norm_mul, norm_pow]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have ha : ‖w ^ 2 - 16‖ ≤ ‖w‖ ^ 2 + 16 := by
      calc ‖w ^ 2 - 16‖ ≤ ‖w ^ 2‖ + ‖(16 : ℂ)‖ := norm_sub_le _ _
        _ = ‖w‖ ^ 2 + 16 := by simp [norm_pow]
    gcongr
  have hden : 15 * 63 ≤ ‖(16 + 3 * w ^ 2) * (64 + 8 * w ^ 2 + 3 * w ^ 4)‖ := by
    rw [norm_mul]
    exact mul_le_mul hD1 hD2 (by norm_num) (by positivity)
  have hpoly : 4 * ‖w‖ ^ 4 * (‖w‖ ^ 2 + 16) ≤ ‖w‖ ^ 4 / 8 * (15 * 63) := by
    have hx : ‖w‖ ^ 2 + 16 ≤ 17 := by nlinarith
    have h4 : 0 ≤ ‖w‖ ^ 4 := by positivity
    calc 4 * ‖w‖ ^ 4 * (‖w‖ ^ 2 + 16) ≤ 4 * ‖w‖ ^ 4 * 17 := by gcongr
      _ ≤ ‖w‖ ^ 4 / 8 * (15 * 63) := by nlinarith
  rw [PhineC, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 15 * 63) hden)]
  calc ‖4 * w ^ 4 * (w ^ 2 - 16)‖ ≤ 4 * ‖w‖ ^ 4 * (‖w‖ ^ 2 + 16) := hnum
    _ ≤ ‖w‖ ^ 4 / 8 * (15 * 63) := hpoly
    _ ≤ ‖w‖ ^ 4 / 8 * ‖(16 + 3 * w ^ 2) * (64 + 8 * w ^ 2 + 3 * w ^ 4)‖ := by gcongr

theorem norm_gTrav_tail {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) (m : ℕ) :
    ‖gTrav q (m + 6)‖ ≤ 32 * (1 / 256 : ℝ) ^ (m + 6) := by
  have hw : ‖4 * (Complex.I * (q : ℂ)) ^ (m + 6)‖ = 4 * q ^ (m + 6) := by
    rw [norm_mul, norm_pow, norm_Iq hq0]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
  have hqm : q ^ (m + 6) ≤ (1 / 4 : ℝ) ^ (m + 6) := by gcongr
  have hsmall : 4 * q ^ (m + 6) ≤ 1 / 1024 := by
    have h6 : (1 / 4 : ℝ) ^ (m + 6) ≤ (1 / 4) ^ 6 := quarter_pow_le (by omega)
    have h6' : ((1 / 4 : ℝ) ^ 6) = 1 / 4096 := by norm_num
    linarith
  have hfin : (4 * q ^ (m + 6)) ^ 4 / 8 ≤ 32 * (1 / 256 : ℝ) ^ (m + 6) := by
    have h1 : (4 * q ^ (m + 6)) ^ 4 ≤ (4 * (1 / 4 : ℝ) ^ (m + 6)) ^ 4 := by gcongr
    have h2 : (4 * (1 / 4 : ℝ) ^ (m + 6)) ^ 4 = 256 * (1 / 256 : ℝ) ^ (m + 6) := by
      rw [mul_pow, ← pow_mul, show (m + 6) * 4 = 4 * (m + 6) by ring, pow_mul]
      norm_num
    linarith
  show ‖(if Even (m + 4) then FneC (4 * (Complex.I * (q : ℂ)) ^ (m + 4 + 2))
    else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (m + 4 + 2)))‖ ≤ _
  rw [show m + 4 + 2 = m + 6 by ring]
  split_ifs
  · calc ‖FneC (4 * (Complex.I * (q : ℂ)) ^ (m + 6))‖
        ≤ ‖4 * (Complex.I * (q : ℂ)) ^ (m + 6)‖ ^ 4 / 8 := norm_FneC_le (by rw [hw]; exact hsmall)
      _ = (4 * q ^ (m + 6)) ^ 4 / 8 := by rw [hw]
      _ ≤ _ := hfin
  · rw [norm_neg]
    calc ‖PhineC (4 * (Complex.I * (q : ℂ)) ^ (m + 6))‖
        ≤ ‖4 * (Complex.I * (q : ℂ)) ^ (m + 6)‖ ^ 4 / 8 :=
          norm_PhineC_le (by rw [hw]; exact hsmall)
      _ = (4 * q ^ (m + 6)) ^ 4 / 8 := by rw [hw]
      _ ≤ _ := hfin

theorem pow_bounds {x a b : ℝ} (ha : 0 ≤ a) (h1 : a ≤ x) (h2 : x ≤ b) (n : ℕ) :
    a ^ n ≤ x ^ n ∧ x ^ n ≤ b ^ n :=
  ⟨pow_le_pow_left₀ ha h1 n, pow_le_pow_left₀ (ha.trans h1) h2 n⟩

theorem mul2_bounds {x y x1 x2 y1 y2 : ℝ} (hx : x1 ≤ x ∧ x ≤ x2) (hy : y1 ≤ y ∧ y ≤ y2)
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) : x1 * y1 ≤ x * y ∧ x * y ≤ x2 * y2 := by
  have hx0 : 0 ≤ x := hx1.trans hx.1
  have hy0 : 0 ≤ y := hy1.trans hy.1
  exact ⟨mul_le_mul hx.1 hy.1 hy1 hx0, mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)⟩

theorem mul3_bounds {x y z x1 x2 y1 y2 z1 z2 : ℝ} (hx : x1 ≤ x ∧ x ≤ x2) (hy : y1 ≤ y ∧ y ≤ y2)
    (hz : z1 ≤ z ∧ z ≤ z2) (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) (hz1 : 0 ≤ z1) :
    x1 * y1 * z1 ≤ x * y * z ∧ x * y * z ≤ x2 * y2 * z2 :=
  mul2_bounds (mul2_bounds hx hy hx1 hy1) hz (mul_nonneg hx1 hy1) hz1

theorem quot_bounds {n d n1 n2 d1 d2 : ℝ} (hn : n1 ≤ n ∧ n ≤ n2) (hd : d1 ≤ d ∧ d ≤ d2)
    (hn1 : 0 ≤ n1) (hd1 : 0 < d1) : n1 / d2 ≤ n / d ∧ n / d ≤ n2 / d1 := by
  have hd0 : 0 < d := lt_of_lt_of_le hd1 hd.1
  have hd2 : 0 < d2 := lt_of_lt_of_le hd0 hd.2
  have hn0 : 0 ≤ n := hn1.trans hn.1
  constructor
  · calc n1 / d2 ≤ n / d2 := div_le_div_of_nonneg_right hn.1 hd2.le
      _ ≤ n / d := div_le_div_of_nonneg_left hn0 hd0 hd.2
  · calc n / d ≤ n / d1 := div_le_div_of_nonneg_left hn0 hd1 hd.1
      _ ≤ n2 / d1 := div_le_div_of_nonneg_right hn.2 hd1.le

theorem Hlo_nonneg : 0 ≤ Hlo := by norm_num [Hlo]

theorem Hhi_le_one : Hhi ≤ 1 := by norm_num [Hhi]

theorem R1_bounds {H : ℝ} (h1 : Hlo ≤ H) (h2 : H ≤ Hhi) :
    (7691810915423510460465241 / 100000000000000000000000000 : ℝ) ≤ R1form H ∧
      R1form H ≤ 7691810915423510508167508 / 100000000000000000000000000 := by
  have hHlo := Hlo_nonneg
  have hHhi := Hhi_le_one
  have hq := quot_bounds (pow_bounds Hlo_nonneg h1 h2 2)
    (show 16 - 3 * Hhi ≤ 16 - 3 * H ∧ 16 - 3 * H ≤ 16 - 3 * Hlo from ⟨by linarith, by linarith⟩)
    (by positivity) (by linarith)
  unfold R1form
  exact ⟨le_trans (by norm_num [Hlo, Hhi]) hq.1, le_trans hq.2 (by norm_num [Hlo, Hhi])⟩

theorem R2_bounds {H : ℝ} (h1 : Hlo ≤ H) (h2 : H ≤ Hhi) :
    (16210022425053728858733 / 100000000000000000000000000 : ℝ) ≤ R2form H ∧
      R2form H ≤ 16210022425053729074549 / 100000000000000000000000000 := by
  have hHlo := Hlo_nonneg
  have hHhi := Hhi_le_one
  obtain ⟨p2l, p2h⟩ := pow_bounds Hlo_nonneg h1 h2 2
  obtain ⟨p3l, p3h⟩ := pow_bounds Hlo_nonneg h1 h2 3
  obtain ⟨p4l, p4h⟩ := pow_bounds Hlo_nonneg h1 h2 4
  have hn := mul3_bounds
    (show Hlo ^ 4 / 64 ≤ H ^ 4 / 64 ∧ H ^ 4 / 64 ≤ Hhi ^ 4 / 64 from ⟨by linarith, by linarith⟩)
    (show 1 - Hhi / 4 ≤ 1 - H / 4 ∧ 1 - H / 4 ≤ 1 - Hlo / 4 from ⟨by linarith, by linarith⟩)
    (pow_bounds (show (0 : ℝ) ≤ 4 - Hhi / 4 by linarith)
      (show 4 - Hhi / 4 ≤ 4 - H / 4 by linarith) (show 4 - H / 4 ≤ 4 - Hlo / 4 by linarith) 2)
    (by positivity) (by linarith) (by positivity)
  have hd := mul2_bounds
    (show 16 + 2 * Hlo - 3 * Hhi ^ 2 / 16 + 3 * Hlo ^ 3 / 64 ≤
        16 + 2 * H - 3 * H ^ 2 / 16 + 3 * H ^ 3 / 64 ∧
      16 + 2 * H - 3 * H ^ 2 / 16 + 3 * H ^ 3 / 64 ≤
        16 + 2 * Hhi - 3 * Hlo ^ 2 / 16 + 3 * Hhi ^ 3 / 64 from
      ⟨by linarith [p2h, p3l], by linarith [p2l, p3h]⟩)
    (show 64 - 8 * Hhi + Hlo ^ 2 - 3 * Hhi ^ 3 / 32 + 3 * Hlo ^ 4 / 256 ≤
        64 - 8 * H + H ^ 2 - 3 * H ^ 3 / 32 + 3 * H ^ 4 / 256 ∧
      64 - 8 * H + H ^ 2 - 3 * H ^ 3 / 32 + 3 * H ^ 4 / 256 ≤
        64 - 8 * Hlo + Hhi ^ 2 - 3 * Hlo ^ 3 / 32 + 3 * Hhi ^ 4 / 256 from
      ⟨by linarith [p2l, p3h, p4l], by linarith [p2h, p3l, p4h]⟩)
    (by norm_num [Hlo, Hhi]) (by norm_num [Hlo, Hhi])
  have hq := quot_bounds hn hd (by norm_num [Hlo, Hhi]) (by norm_num [Hlo, Hhi])
  unfold R2form
  exact ⟨le_trans (by norm_num [Hlo, Hhi]) hq.1, le_trans hq.2 (by norm_num [Hlo, Hhi])⟩

theorem R3_bounds {H : ℝ} (h1 : Hlo ≤ H) (h2 : H ≤ Hhi) :
    (95490597296009442053 / 100000000000000000000000000 : ℝ) ≤ R3form H ∧
      R3form H ≤ 95490597296009443648 / 100000000000000000000000000 := by
  have hHlo := Hlo_nonneg
  obtain ⟨p3l, p3h⟩ := pow_bounds Hlo_nonneg h1 h2 3
  obtain ⟨p6l, p6h⟩ := pow_bounds Hlo_nonneg h1 h2 6
  have hn := mul2_bounds
    (show Hlo ^ 6 / 16384 ≤ H ^ 6 / 16384 ∧ H ^ 6 / 16384 ≤ Hhi ^ 6 / 16384 from
      ⟨by linarith, by linarith⟩)
    (show 16 + Hlo ^ 3 / 256 ≤ 16 + H ^ 3 / 256 ∧ 16 + H ^ 3 / 256 ≤ 16 + Hhi ^ 3 / 256 from
      ⟨by linarith, by linarith⟩)
    (by positivity) (by positivity)
  have hd := mul2_bounds
    (show 16 - 3 * Hhi ^ 3 / 256 ≤ 16 - 3 * H ^ 3 / 256 ∧
      16 - 3 * H ^ 3 / 256 ≤ 16 - 3 * Hlo ^ 3 / 256 from ⟨by linarith, by linarith⟩)
    (show 64 - Hhi ^ 3 / 32 + 3 * Hlo ^ 6 / 65536 ≤ 64 - H ^ 3 / 32 + 3 * H ^ 6 / 65536 ∧
      64 - H ^ 3 / 32 + 3 * H ^ 6 / 65536 ≤ 64 - Hlo ^ 3 / 32 + 3 * Hhi ^ 6 / 65536 from
      ⟨by linarith, by linarith⟩)
    (by norm_num [Hhi]) (by norm_num [Hlo, Hhi])
  have hq := quot_bounds hn hd (by positivity) (by norm_num [Hlo, Hhi])
  unfold R3form
  exact ⟨le_trans (by norm_num [Hlo, Hhi]) hq.1, le_trans hq.2 (by norm_num [Hlo, Hhi])⟩

theorem R4_bounds {H : ℝ} (h1 : Hlo ≤ H) (h2 : H ≤ Hhi) :
    (381240518102223477 / 100000000000000000000000000 : ℝ) ≤ R4form H ∧
      R4form H ≤ 381240518102223486 / 100000000000000000000000000 := by
  have hHlo := Hlo_nonneg
  obtain ⟨p2l, p2h⟩ := pow_bounds Hlo_nonneg h1 h2 2
  obtain ⟨p4l, p4h⟩ := pow_bounds Hlo_nonneg h1 h2 4
  obtain ⟨p6l, p6h⟩ := pow_bounds Hlo_nonneg h1 h2 6
  obtain ⟨p8l, p8h⟩ := pow_bounds Hlo_nonneg h1 h2 8
  have hn := mul3_bounds
    (show Hlo ^ 8 / 4194304 ≤ H ^ 8 / 4194304 ∧ H ^ 8 / 4194304 ≤ Hhi ^ 8 / 4194304 from
      ⟨by linarith, by linarith⟩)
    (show 1 + Hlo ^ 2 / 64 ≤ 1 + H ^ 2 / 64 ∧ 1 + H ^ 2 / 64 ≤ 1 + Hhi ^ 2 / 64 from
      ⟨by linarith, by linarith⟩)
    (pow_bounds (show (0 : ℝ) ≤ 4 + Hlo ^ 2 / 64 by positivity)
      (show 4 + Hlo ^ 2 / 64 ≤ 4 + H ^ 2 / 64 by linarith)
      (show 4 + H ^ 2 / 64 ≤ 4 + Hhi ^ 2 / 64 by linarith) 2)
    (by positivity) (by positivity) (by positivity)
  have hd := mul2_bounds
    (show 16 - Hhi ^ 2 / 8 - 3 * Hhi ^ 4 / 4096 - 3 * Hhi ^ 6 / 262144 ≤
        16 - H ^ 2 / 8 - 3 * H ^ 4 / 4096 - 3 * H ^ 6 / 262144 ∧
      16 - H ^ 2 / 8 - 3 * H ^ 4 / 4096 - 3 * H ^ 6 / 262144 ≤
        16 - Hlo ^ 2 / 8 - 3 * Hlo ^ 4 / 4096 - 3 * Hlo ^ 6 / 262144 from
      ⟨by linarith, by linarith⟩)
    (show 64 + Hlo ^ 2 / 2 + Hlo ^ 4 / 256 + 3 * Hlo ^ 6 / 131072 + 3 * Hlo ^ 8 / 16777216 ≤
        64 + H ^ 2 / 2 + H ^ 4 / 256 + 3 * H ^ 6 / 131072 + 3 * H ^ 8 / 16777216 ∧
      64 + H ^ 2 / 2 + H ^ 4 / 256 + 3 * H ^ 6 / 131072 + 3 * H ^ 8 / 16777216 ≤
        64 + Hhi ^ 2 / 2 + Hhi ^ 4 / 256 + 3 * Hhi ^ 6 / 131072 + 3 * Hhi ^ 8 / 16777216 from
      ⟨by linarith, by linarith⟩)
    (by norm_num [Hhi]) (by positivity)
  have hq := quot_bounds hn hd (by positivity) (by norm_num [Hlo, Hhi])
  unfold R4form
  exact ⟨le_trans (by norm_num [Hlo, Hhi]) hq.1, le_trans hq.2 (by norm_num [Hlo, Hhi])⟩

theorem R5_bounds {H : ℝ} (h1 : Hlo ≤ H) (h2 : H ≤ Hhi) :
    (1454778613090115 / 100000000000000000000000000 : ℝ) ≤ R5form H ∧
      R5form H ≤ 1454778613090116 / 100000000000000000000000000 := by
  have hHlo := Hlo_nonneg
  obtain ⟨p5l, p5h⟩ := pow_bounds Hlo_nonneg h1 h2 5
  obtain ⟨p10l, p10h⟩ := pow_bounds Hlo_nonneg h1 h2 10
  have hn := mul2_bounds
    (show Hlo ^ 10 / 1073741824 ≤ H ^ 10 / 1073741824 ∧
      H ^ 10 / 1073741824 ≤ Hhi ^ 10 / 1073741824 from ⟨by linarith, by linarith⟩)
    (show 16 + Hlo ^ 5 / 65536 ≤ 16 + H ^ 5 / 65536 ∧ 16 + H ^ 5 / 65536 ≤ 16 + Hhi ^ 5 / 65536 from
      ⟨by linarith, by linarith⟩)
    (by positivity) (by positivity)
  have hd := mul2_bounds
    (show 16 - 3 * Hhi ^ 5 / 65536 ≤ 16 - 3 * H ^ 5 / 65536 ∧
      16 - 3 * H ^ 5 / 65536 ≤ 16 - 3 * Hlo ^ 5 / 65536 from ⟨by linarith, by linarith⟩)
    (show 64 - Hhi ^ 5 / 8192 + 3 * Hlo ^ 10 / 4294967296 ≤
        64 - H ^ 5 / 8192 + 3 * H ^ 10 / 4294967296 ∧
      64 - H ^ 5 / 8192 + 3 * H ^ 10 / 4294967296 ≤
        64 - Hlo ^ 5 / 8192 + 3 * Hhi ^ 10 / 4294967296 from ⟨by linarith, by linarith⟩)
    (by norm_num [Hhi]) (by norm_num [Hlo, Hhi])
  have hq := quot_bounds hn hd (by positivity) (by norm_num [Hlo, Hhi])
  unfold R5form
  exact ⟨le_trans (by norm_num [Hlo, Hhi]) hq.1, le_trans hq.2 (by norm_num [Hlo, Hhi])⟩

/-- `0.07708116811 < N < 0.07708116812`. -/
theorem repeatedReturns_enclosure (e : ZMod 2) :
    (0.07708116811 : ℝ) < repeatedReturns e ∧ repeatedReturns e < 0.07708116812 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.sqrt overlap / 4 := ⟨_, rfl⟩
  have hov := overlap_tight
  have hpos : 0 < overlap := lt_of_le_of_lt Hlo_nonneg hov.1
  have hq0 : 0 ≤ q := by
    rw [hq]
    positivity
  have hq1 : q ≤ 1 / 4 := by
    rw [hq]
    have : Real.sqrt overlap ≤ 1 := Real.sqrt_le_one.2 overlap_le_one
    linarith
  have hH : 16 * q ^ 2 = overlap := by
    rw [hq, div_pow, Real.sq_sqrt hpos.le]
    ring
  rw [repeatedReturns, ← hq]
  have hg := Complex.hasSum_re (hasSum_gTrav e hq0 hq1)
  have h1 : HasSum (fun m => (gTrav q (m + 1)).re) ((weight e q).re - (gTrav q 0).re) :=
    hasSum_drop_one (g := fun j => (gTrav q j).re) hg
  have h2 : HasSum (fun m => (gTrav q (m + 2)).re)
      ((weight e q).re - (gTrav q 0).re - (gTrav q 1).re) :=
    hasSum_drop_one (g := fun j => (gTrav q (j + 1)).re) h1
  have h3 : HasSum (fun m => (gTrav q (m + 3)).re)
      ((weight e q).re - (gTrav q 0).re - (gTrav q 1).re - (gTrav q 2).re) :=
    hasSum_drop_one (g := fun j => (gTrav q (j + 2)).re) h2
  have h4 : HasSum (fun m => (gTrav q (m + 4)).re)
      ((weight e q).re - (gTrav q 0).re - (gTrav q 1).re - (gTrav q 2).re - (gTrav q 3).re) :=
    hasSum_drop_one (g := fun j => (gTrav q (j + 3)).re) h3
  have h5 : HasSum (fun m => (gTrav q (m + 5)).re)
      ((weight e q).re - (gTrav q 0).re - (gTrav q 1).re - (gTrav q 2).re - (gTrav q 3).re -
        (gTrav q 4).re) :=
    hasSum_drop_one (g := fun j => (gTrav q (j + 4)).re) h4
  have h6 : HasSum (fun m => (gTrav q (m + 6)).re)
      ((weight e q).re - (gTrav q 0).re - (gTrav q 1).re - (gTrav q 2).re - (gTrav q 3).re -
        (gTrav q 4).re - (gTrav q 5).re) :=
    hasSum_drop_one (g := fun j => (gTrav q (j + 5)).re) h5
  have hb := (hasSum_geometric_of_lt_one (r := (1 / 256 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (32 * (1 / 256) ^ 6)
  have hle : ∀ m : ℕ, |(gTrav q (m + 6)).re| ≤ 32 * (1 / 256 : ℝ) ^ 6 * (1 / 256) ^ m := by
    intro m
    have hm := (Complex.abs_re_le_norm (gTrav q (m + 6))).trans (norm_gTrav_tail hq0 hq1 m)
    have hp : (32 * (1 / 256 : ℝ) ^ (m + 6)) = 32 * (1 / 256) ^ 6 * (1 / 256) ^ m := by ring
    rw [hp] at hm
    exact hm
  have hT1 := hasSum_le (fun m => (abs_le.1 (hle m)).2) h6 hb
  have hT2 := hasSum_le (fun m => (abs_le.1 (hle m)).1) hb.neg h6
  have hBv : (32 * (1 / 256 : ℝ) ^ 6 * (1 - 1 / 256)⁻¹) = 1 / 8761733283840 := by norm_num
  rw [hBv] at hT1 hT2
  have e0 : (gTrav q 0).re = 0 := by
    show (0 : ℂ).re = 0
    simp
  have e1 : (gTrav q 1).re = R1form overlap := by rw [gTrav_one_eq, Complex.ofReal_re, hH]
  have e2 : (gTrav q 2).re = R2form overlap := by rw [gTrav_two_eq, Complex.ofReal_re, hH]
  have e3 : (gTrav q 3).re = R3form overlap := by rw [gTrav_three_eq, Complex.ofReal_re, hH]
  have e4 : (gTrav q 4).re = R4form overlap := by rw [gTrav_four_eq, Complex.ofReal_re, hH]
  have e5 : (gTrav q 5).re = R5form overlap := by rw [gTrav_five_eq, Complex.ofReal_re, hH]
  rw [e0, e1, e2, e3, e4, e5] at hT1 hT2
  have b1 := R1_bounds hov.1.le hov.2
  have b2 := R2_bounds hov.1.le hov.2
  have b3 := R3_bounds hov.1.le hov.2
  have b4 := R4_bounds hov.1.le hov.2
  have b5 := R5_bounds hov.1.le hov.2
  rw [show (0.07708116811 : ℝ) = 7708116811 / 100000000000 by norm_num,
    show (0.07708116812 : ℝ) = 7708116812 / 100000000000 by norm_num]
  constructor
  · linarith [b1.1, b2.1, b3.1, b4.1, b5.1]
  · linarith [b1.2, b2.2, b3.2, b4.2, b5.2]

/-- The inverse strength of the law between two sources at rest in terms of the weight of the repeated
returns: the `296` transitions of a source at rest, the `60` along its own line, the endpoint number
`9/250`, and the source's own history `1 + 296 + N`. -/
noncomputable def inverseStrength (e : ZMod 2) : ℝ :=
  296 / (60 * (9 / 250)) * (1 - (stepWeight : ℝ) * overlap / (1 + 296 + repeatedReturns e))

/-- `137.035999177079 < 1/g₂ < 137.035999177080`. -/
theorem inverseStrength_enclosure (e : ZMod 2) :
    (137.035999177079 : ℝ) < inverseStrength e ∧ inverseStrength e < 137.035999177080 := by
  obtain ⟨hH1, hH2⟩ := overlap_enclosure
  obtain ⟨hN1, hN2⟩ := repeatedReturns_enclosure e
  rw [show (0.99997104932 : ℝ) = 99997104932 / 100000000000 by norm_num] at hH1
  rw [show (0.99997104934 : ℝ) = 99997104934 / 100000000000 by norm_num] at hH2
  rw [show (0.07708116811 : ℝ) = 7708116811 / 100000000000 by norm_num] at hN1
  rw [show (0.07708116812 : ℝ) = 7708116812 / 100000000000 by norm_num] at hN2
  have hsw : (stepWeight : ℝ) = 9 / 4000 := by
    rw [stepWeight]
    norm_num
  have hD : (0 : ℝ) < 1 + 296 + repeatedReturns e := by linarith
  have hX1 : 9 / 4000 * overlap / (1 + 296 + repeatedReturns e) <
      7573572663930297266744310 / 1000000000000000000000000000000 := by
    rw [div_lt_iff₀ hD]
    linarith
  have hX2 : (7573572663778566491857873 / 1000000000000000000000000000000 : ℝ) <
      9 / 4000 * overlap / (1 + 296 + repeatedReturns e) := by
    rw [lt_div_iff₀ hD]
    linarith
  unfold inverseStrength
  rw [hsw, show (296 : ℝ) / (60 * (9 / 250)) = 3700 / 27 by norm_num,
    show (137.035999177079 : ℝ) = 137035999177079 / 1000000000000 by norm_num,
    show (137.035999177080 : ℝ) = 137035999177080 / 1000000000000 by norm_num]
  constructor
  · linarith
  · linarith

end ClosedDescription.RepeatedReturns
