import Mathlib
import ClosedDescription.History.HistoryGram

/-!
# The closed loops through one pattern, as one inverse of a finite matrix

A loop of the walk on the sixteen patterns of `Problem.Graph` leaves the pattern `∅` along a line, takes a line at
every step, never the same line twice in succession, and closes when it is back at `∅`. Followed from `∅`, a
loop is described at every moment by the set `U` of lines used an odd number of times and by the last line `t`:
the pattern reached is the one of `U` and its complement that has an even number of lines, and the loop is back
exactly when `U` is empty or all five lines. The pairs `(U, t)` with `U` neither empty nor all five are the 150
states `St`. From `(U, t)` a line `s ≠ t` leads to `(U ∆ {s}, s)` with the weight `z/4` (`T`), times the sign
`sgn U s = (-1)^#{u ∈ U | u < s}` on the signed walk, or closes the loop when `U ∆ {s}` is empty or all five
lines (`close`). The loops from the first line `s` to the last line `s'` are one entry of one inverse,
`loop z σ s s' = (z/5) ((1 - T z σ)⁻¹ close_{s'}) ({s}, s)`: no word is followed and no series is summed.

* **The loops** (`loops_unsigned`, `loops_signed`, `loops_ne`). Wherever `1 - T z σ` is invertible, which it is
  for `‖z‖ < 1` and at `z = 1` (`isUnit_of_norm_lt`, `isUnit_one`), the loops add up to
  `z⁴(1 + z)/(16 − 8z − 3z² − 3z³)` (unsigned) and `−z⁴/(16 + 3z²)` (signed); those whose last line differs from
  their first to `4z⁴(1 + z)(4 + z)²/((16 − 8z − 3z² − 3z³)(64 + 32z + 16z² + 6z³ + 3z⁴))` and
  `4z⁴(z² − 16)/((16 + 3z²)(64 + 8z² + 3z⁴))`. At `z = 1` the unsigned loops add up to one.
* **The solution** of `(1 - T) x = D close_r` is written on thirteen classes of pairs: the smaller of `U` and its
  complement, whether it holds `t` and the closing line `r`, whether `t = r`, and the two classes of the closed
  loops; on the signed walk each state carries a sign. The rows of the states are decided by the kernel, the
  class equations are polynomial identities (`solution_mulVec`); where the denominator `D` vanishes `1 - T` is
  not invertible (`denominator_ne_zero`).
* **Invertibility** (`isUnit_of_dominated`): the rows of `|T z σ|` add up to at most `‖z‖`; at `z = 1` the mean
  number of steps to the closing of the loop is a weight with which every row adds up to one step less. The
  condition is needed (`not_isUnit_four`, `loops_four`): at `z = 4` the matrix `1 - T z σ` is not invertible on
  either walk, its inverse in `Matrix` is `0` and the unsigned loops give `0`, while the rational form is `−5`.
* **Loops wound several times** (`wound`): the entries of `T z true` and of its closing vectors to the power
  `j ≥ 1` are those at the weight `4 (z/4)^j`, of the signed figure for odd `j`, of the unsigned one for even `j`.
* **The join** (`join`, `join_history`): the `j`-th term `RepeatedReturns.gTrav (√H/4) j` of the repeated returns
  at the overlap `H` is `(-1)^j` times the loops at `4 (i √H/4)^j`: all loops of the signed figure for `j = 1`,
  from `j = 2` on those whose last line differs from their first, signed for odd `j`. With the unsigned loops at
  `z = 1`, which add up to one, as the term of `j = 0`, the terms add up to `1 + N`, and the squared length
  `1 + 296 + N` of the history is `296` plus their sum.
* **A share** (`share`, `share_control`): for `0 ≤ m < Z`, `x = π + (m/Z) x` has the one solution `π/(1 - m/Z)`,
  the sum of `π (m/Z)^n`; for `m = Z` and `π ≠ 0` it has none.

`closed_loops` collects the loops and the wound loops.

Thing: the figure of the sixteen patterns with its lines, and the closed loops through one pattern.
Unknown: the weight of the loops, and of the loops wound several times, as entries of one inverse.
Uses: `RepeatedReturns` (`gTrav`, `hasSum_gTrav`, `weight`, `weight_im`, `repeatedReturns`, `overlap`, `overlap_enclosure`, `overlap_le_one`, `norm_Iq`, `FneC`, `PhineC`); `HistoryGram` (`Flag`, `historyVector`, `history_squared_length`); `Recurrence` (`historyLength`, `retainedTurns`); `RestEnergy` (`Turn`, `turnWalk`); `Problem.System.PhiC`; Mathlib (matrices and their inverses, `Matrix.exists_mulVec_eq_zero_iff`, the geometric series).
Gives: `ClosedLoops.St`, `ClosedLoops.T`, `ClosedLoops.close`, `ClosedLoops.loop`, `ClosedLoops.card_St` (1); `ClosedLoops.loops_unsigned`, `ClosedLoops.loops_four` (2); `ClosedLoops.loops_signed` (3); `ClosedLoops.loops_ne` (4); `ClosedLoops.wound` (5); `ClosedLoops.join`, `ClosedLoops.join_history` (6); `ClosedLoops.share`, `ClosedLoops.share_control` (7); `ClosedLoops.closed_loops` (8).
-/

namespace ClosedDescription.ClosedLoops

open Finset
open scoped Matrix

/-! ## The states, the matrix, the closing vectors -/

/-- A state of a loop through the pattern `∅`: the set `U` of lines used an odd number of times, neither
empty nor all five lines, and the last line `t` (150 states, `card_St`). -/
abbrev St : Type := {p : Finset (Fin 5) × Fin 5 // p.1 ≠ ∅ ∧ p.1 ≠ univ}

/-- The sign of the line `s` at the set `U`: `-1` to the number of lines of `U` below `s`. -/
def sgn (U : Finset (Fin 5)) (s : Fin 5) : ℤ := (-1) ^ (U.filter (· < s)).card

/-- One step: from `(U, t)` a line `s ≠ t` leads to `(U ∆ {s}, s)` with the weight `z/4`, times `sgn U s`
on the signed walk (`σ = true`). -/
noncomputable def T (z : ℂ) (σ : Bool) : Matrix St St ℂ :=
  Matrix.of fun p q => if q.1.2 ≠ p.1.2 ∧ q.1.1 = symmDiff p.1.1 {q.1.2} then
    z / 4 * (if σ then (sgn p.1.1 q.1.2 : ℂ) else 1) else 0

/-- The closing of a loop along the line `s'`: from `(U, t)` with `s' ≠ t` and `U ∆ {s'}` empty or all five
lines, the weight `z/4`, times `sgn U s'` on the signed walk. -/
noncomputable def close (z : ℂ) (σ : Bool) (s' : Fin 5) : St → ℂ := fun p =>
  if s' ≠ p.1.2 ∧ (symmDiff p.1.1 {s'} = ∅ ∨ symmDiff p.1.1 {s'} = univ) then
    z / 4 * (if σ then (sgn p.1.1 s' : ℂ) else 1) else 0

/-- One line is not all five. -/
theorem singleton_ne_univ (s : Fin 5) : ({s} : Finset (Fin 5)) ≠ univ := by
  intro h
  have h1 := congrArg Finset.card h
  rw [card_singleton, card_univ, Fintype.card_fin] at h1
  exact absurd h1 (by norm_num)

/-- The state after the first step of a loop, along the line `s`: `({s}, s)`. -/
def start (s : Fin 5) : St := ⟨({s}, s), singleton_ne_empty s, singleton_ne_univ s⟩

/-- The loops through the pattern `∅` with the first line `s` and the last line `s'`: `z/5` for the first
step times one entry of the inverse of `1 - T z σ` applied to the closing vector of `s'`. -/
noncomputable def loop (z : ℂ) (σ : Bool) (s s' : Fin 5) : ℂ :=
  z / 5 * ((1 - T z σ)⁻¹ *ᵥ close z σ s') (start s)

/-- There are 150 states. -/
theorem card_St : Fintype.card St = 150 := by decide +kernel

/-! ## One step as a sum over the lines -/

/-- The sign of a junction: `sgn U s` on the signed walk, `1` on the unsigned walk. -/
def junctionSign (σ : Bool) (U : Finset (Fin 5)) (s : Fin 5) : ℤ := if σ then sgn U s else 1

theorem junctionSign_cast (σ : Bool) (U : Finset (Fin 5)) (s : Fin 5) :
    ((junctionSign σ U s : ℤ) : ℂ) = if σ then (sgn U s : ℂ) else 1 := by
  cases σ <;> simp [junctionSign]

/-- A sum over the states that follow `p` is a sum over the lines `s ≠ t` whose exchange leaves a state. -/
theorem sum_following {M : Type*} [AddCommMonoid M] (p : St) (f : Finset (Fin 5) → Fin 5 → M) :
    (∑ q : St, if q.1.2 ≠ p.1.2 ∧ q.1.1 = symmDiff p.1.1 {q.1.2} then f q.1.1 q.1.2 else 0) =
      ∑ s : Fin 5, if s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ then
        f (symmDiff p.1.1 {s}) s else 0 := by
  have h1 : (∑ q : St, if q.1.2 ≠ p.1.2 ∧ q.1.1 = symmDiff p.1.1 {q.1.2} then f q.1.1 q.1.2 else 0) =
      ∑ a : Finset (Fin 5) × Fin 5, if a.1 ≠ ∅ ∧ a.1 ≠ univ then
        (if a.2 ≠ p.1.2 ∧ a.1 = symmDiff p.1.1 {a.2} then f a.1 a.2 else 0) else 0 :=
    calc (∑ q : St, if q.1.2 ≠ p.1.2 ∧ q.1.1 = symmDiff p.1.1 {q.1.2} then f q.1.1 q.1.2 else 0)
        = ∑ a ∈ univ.filter (fun a : Finset (Fin 5) × Fin 5 => a.1 ≠ ∅ ∧ a.1 ≠ univ),
            (if a.2 ≠ p.1.2 ∧ a.1 = symmDiff p.1.1 {a.2} then f a.1 a.2 else 0) :=
          (Finset.sum_subtype (p := fun a : Finset (Fin 5) × Fin 5 => a.1 ≠ ∅ ∧ a.1 ≠ univ)
            (univ.filter fun a : Finset (Fin 5) × Fin 5 => a.1 ≠ ∅ ∧ a.1 ≠ univ) (fun a => by simp)
            (fun a => if a.2 ≠ p.1.2 ∧ a.1 = symmDiff p.1.1 {a.2} then f a.1 a.2 else 0)).symm
      _ = _ := Finset.sum_filter _ _
  rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  rw [Finset.sum_eq_single_of_mem (symmDiff p.1.1 {s}) (mem_univ _)]
  · by_cases h : s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ
    · have e1 : symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ := ⟨h.2.1, h.2.2⟩
      have e2 : s ≠ p.1.2 ∧ symmDiff p.1.1 {s} = symmDiff p.1.1 {s} := ⟨h.1, rfl⟩
      rw [ite_eq_left e1, ite_eq_left e2, ite_eq_left h]
    · rw [ite_eq_right h]
      by_cases h' : symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ
      · have e2 : ¬(s ≠ p.1.2 ∧ symmDiff p.1.1 {s} = symmDiff p.1.1 {s}) := fun h'' => h ⟨h''.1, h'⟩
        rw [ite_eq_left h', ite_eq_right e2]
      · rw [ite_eq_right h']
  · intro V _ hV
    by_cases h' : V ≠ ∅ ∧ V ≠ univ
    · have e2 : ¬(s ≠ p.1.2 ∧ V = symmDiff p.1.1 {s}) := fun h'' => hV h''.2
      rw [ite_eq_left h', ite_eq_right e2]
    · rw [ite_eq_right h']

/-- One step applied to a function of the pairs `(U, t)`, as a sum over the lines. -/
theorem T_mulVec (z : ℂ) (σ : Bool) (f : Finset (Fin 5) → Fin 5 → ℂ) (p : St) :
    (T z σ *ᵥ fun q => f q.1.1 q.1.2) p = ∑ s : Fin 5,
      if s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ then
        z / 4 * (junctionSign σ p.1.1 s : ℂ) * f (symmDiff p.1.1 {s}) s else 0 := by
  refine Eq.trans ?_ (sum_following p (fun V s => z / 4 * (junctionSign σ p.1.1 s : ℂ) * f V s))
  show ∑ q, T z σ p q * f q.1.1 q.1.2 = _
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [T, Matrix.of_apply, junctionSign_cast]
  split_ifs <;> ring

/-- One step together with the closing vectors: a function `f` of all pairs that takes the value `b s` on
`(∅, s)` and on `(all five lines, s)` gives the closing steps their weight `b s`. -/
theorem one_step (z : ℂ) (σ : Bool) (f : Finset (Fin 5) → Fin 5 → ℂ) (b : Fin 5 → ℂ)
    (h0 : ∀ s, f ∅ s = b s) (h1 : ∀ s, f univ s = b s) (p : St) :
    (T z σ *ᵥ fun q => f q.1.1 q.1.2) p + ∑ s', b s' * close z σ s' p =
      ∑ s : Fin 5, if s ≠ p.1.2 then
        z / 4 * (junctionSign σ p.1.1 s : ℂ) * f (symmDiff p.1.1 {s}) s else 0 := by
  rw [T_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [close, junctionSign_cast]
  by_cases hs : s ≠ p.1.2
  · by_cases hW0 : symmDiff p.1.1 {s} = ∅
    · have e1 : ¬(s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ) := fun h => h.2.1 hW0
      have e2 : s ≠ p.1.2 ∧ (symmDiff p.1.1 {s} = ∅ ∨ symmDiff p.1.1 {s} = univ) := ⟨hs, Or.inl hW0⟩
      rw [ite_eq_right e1, ite_eq_left e2, ite_eq_left hs, hW0, h0]
      ring
    · by_cases hW1 : symmDiff p.1.1 {s} = univ
      · have e1 : ¬(s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ) :=
          fun h => h.2.2 hW1
        have e2 : s ≠ p.1.2 ∧ (symmDiff p.1.1 {s} = ∅ ∨ symmDiff p.1.1 {s} = univ) := ⟨hs, Or.inr hW1⟩
        rw [ite_eq_right e1, ite_eq_left e2, ite_eq_left hs, hW1, h1]
        ring
      · have e1 : s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ := ⟨hs, hW0, hW1⟩
        have e2 : ¬(s ≠ p.1.2 ∧ (symmDiff p.1.1 {s} = ∅ ∨ symmDiff p.1.1 {s} = univ)) :=
          fun h => h.2.elim hW0 hW1
        rw [ite_eq_left e1, ite_eq_right e2, ite_eq_left hs]
        ring
  · have e1 : ¬(s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ) := fun h => hs h.1
    have e2 : ¬(s ≠ p.1.2 ∧ (symmDiff p.1.1 {s} = ∅ ∨ symmDiff p.1.1 {s} = univ)) := fun h => hs h.1
    rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right hs]
    ring

/-! ## Lifting the class equations to the states -/

/-- **The class equations on the states.** If the row of the state `(U, t)` is its sign `θ` times the row
`M` of its class `κ`, and the values `P` of the classes solve the class equation of that class, then the
function `θ P(κ)` solves the equation of one step at `(U, t)`. -/
theorem lift_classes {R : Type*} [CommRing R] (σ : Bool) (θ : Finset (Fin 5) → Fin 5 → ℤ)
    (κ : Finset (Fin 5) → Fin 5 → Fin 13) (M : Matrix (Fin 13) (Fin 13) ℤ) (P : Fin 13 → R) (g w : R)
    (U : Finset (Fin 5)) (t : Fin 5)
    (hrow : ∀ k, (∑ s : Fin 5, if s ≠ t then junctionSign σ U s * θ (symmDiff U {s}) s *
        (if κ (symmDiff U {s}) s = k then 1 else 0) else 0) = θ U t * M (κ U t) k)
    (hcls : P (κ U t) = w * ∑ k, (M (κ U t) k : R) * P k + g) :
    (θ U t : R) * P (κ U t) = (∑ s : Fin 5, if s ≠ t then
        w * (junctionSign σ U s : R) * ((θ (symmDiff U {s}) s : R) * P (κ (symmDiff U {s}) s))
        else 0) + (θ U t : R) * g := by
  have e1 : ∀ s : Fin 5, (if s ≠ t then
      w * (junctionSign σ U s : R) * ((θ (symmDiff U {s}) s : R) * P (κ (symmDiff U {s}) s)) else 0) =
      w * ∑ k, (((if s ≠ t then junctionSign σ U s * θ (symmDiff U {s}) s *
        (if κ (symmDiff U {s}) s = k then 1 else 0) else 0 : ℤ)) : R) * P k := by
    intro s
    by_cases hs : s ≠ t
    · simp only [ite_eq_left hs]
      rw [Finset.sum_eq_single_of_mem (κ (symmDiff U {s}) s) (mem_univ _)]
      · rw [ite_eq_left rfl, mul_one]
        push_cast
        ring
      · intro k _ hk
        rw [ite_eq_right (Ne.symm hk)]
        simp
    · simp only [ite_eq_right hs]
      simp
  have e2 : ∀ k, ∑ s : Fin 5, (((if s ≠ t then junctionSign σ U s * θ (symmDiff U {s}) s *
      (if κ (symmDiff U {s}) s = k then 1 else 0) else 0 : ℤ)) : R) * P k =
      (θ U t : R) * ((M (κ U t) k : R) * P k) := by
    intro k
    rw [← Finset.sum_mul, ← Int.cast_sum, hrow k]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun s _ => e1 s, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun k _ => e2 k, ← Finset.mul_sum, hcls]
  ring

/-! ## The classes of states -/

/-- The sign that relates a set of lines to its complement in the signed words: `-1` to the sum of the
numbers of its lines. -/
def complementSign (U : Finset (Fin 5)) : ℤ := (-1) ^ (∑ u ∈ U, (u : ℕ))

/-- The sign of a state whose set has at most two lines, relative to the closing line `r`. -/
def smallSign (r : Fin 5) (V : Finset (Fin 5)) (t : Fin 5) : ℤ :=
  if V.card ≤ 1 then 1
  else if t ∈ V then sgn V t
  else if r ∈ V then sgn V r
  else if t = r then 0
  else complementSign V * (-1) ^ ((t : ℕ) + (r : ℕ)) * sgn V t * sgn V r * (if t < r then -1 else 1)

/-- The sign of the state `(U, t)` relative to its class, for the closing line `r`: `1` on the unsigned
walk; on the signed walk `smallSign` for at most two lines and through the complement otherwise. -/
def stateSign (σ : Bool) (r : Fin 5) (U : Finset (Fin 5)) (t : Fin 5) : ℤ :=
  if σ then (if U.card ≤ 2 then smallSign r U t else complementSign U * smallSign r (univ \ U) t)
  else 1

/-- The class of the pair `(U, t)` for the closing line `r`: the number of lines of the smaller of `U` and
its complement `V`, whether `t` and `r` lie in `V`, and whether `t = r` (11 classes of states, `0` to `10`);
the two classes of the closed loops, `11` (closed along a line other than `r`) and `12` (along `r`). -/
def stateClass (r : Fin 5) (U : Finset (Fin 5)) (t : Fin 5) : Fin 13 :=
  if U.card ≤ 2 then
    (if U.card = 0 then (if t = r then 12 else 11)
    else if U.card = 1 then
      (if t = r then (if t ∈ U then 4 else 1) else if t ∈ U then 3 else if r ∈ U then 2 else 0)
    else
      (if t = r then (if t ∈ U then 10 else 6)
      else if t ∈ U then (if r ∈ U then 9 else 8) else if r ∈ U then 7 else 5))
  else
    (if U.card = 5 then (if t = r then 12 else 11)
    else if U.card = 4 then
      (if t = r then (if t ∈ U then 1 else 4) else if t ∉ U then 3 else if r ∉ U then 2 else 0)
    else
      (if t = r then (if t ∈ U then 6 else 10)
      else if t ∉ U then (if r ∉ U then 9 else 8) else if r ∉ U then 7 else 5))

/-- The class matrix: the row of a class is the row of each of its states divided by the state's sign. -/
def classMatrix (σ : Bool) : Matrix (Fin 13) (Fin 13) ℤ :=
  if σ then
    !![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1;
       0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 1, -1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
       -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, -1, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0;
       0, 0, -1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  else
    !![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1;
       0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0;
       2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0;
       2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
       0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
       1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The rows of the unsigned walk, decided by the kernel. -/
theorem rows_unsigned : ∀ (r : Fin 5) (U : Finset (Fin 5)) (t : Fin 5), U ≠ ∅ → U ≠ univ →
    ∀ k : Fin 13, (∑ s : Fin 5, if s ≠ t then junctionSign false U s *
      stateSign false r (symmDiff U {s}) s * (if stateClass r (symmDiff U {s}) s = k then 1 else 0)
      else 0) = stateSign false r U t * classMatrix false (stateClass r U t) k := by
  decide +kernel

/-- The rows of the signed walk, decided by the kernel. -/
theorem rows_signed : ∀ (r : Fin 5) (U : Finset (Fin 5)) (t : Fin 5), U ≠ ∅ → U ≠ univ →
    ∀ k : Fin 13, (∑ s : Fin 5, if s ≠ t then junctionSign true U s *
      stateSign true r (symmDiff U {s}) s * (if stateClass r (symmDiff U {s}) s = k then 1 else 0)
      else 0) = stateSign true r U t * classMatrix true (stateClass r U t) k := by
  decide +kernel

/-- The row of every state is its sign times the row of its class. -/
theorem rows (σ : Bool) (r : Fin 5) (U : Finset (Fin 5)) (t : Fin 5) (h0 : U ≠ ∅) (h1 : U ≠ univ)
    (k : Fin 13) : (∑ s : Fin 5, if s ≠ t then junctionSign σ U s *
      stateSign σ r (symmDiff U {s}) s * (if stateClass r (symmDiff U {s}) s = k then 1 else 0)
      else 0) = stateSign σ r U t * classMatrix σ (stateClass r U t) k := by
  cases σ
  · exact rows_unsigned r U t h0 h1 k
  · exact rows_signed r U t h0 h1 k

/-- The closed loops: the sets `∅` and all five lines have the sign `1` and the classes `11`, `12`. -/
theorem boundary_facts : ∀ (σ : Bool) (r s : Fin 5), stateSign σ r ∅ s = 1 ∧
    stateSign σ r univ s = 1 ∧ stateClass r ∅ s = (if s = r then 12 else 11) ∧
    stateClass r univ s = (if s = r then 12 else 11) := by
  decide +kernel

/-- The state after the first step along `s` has the sign `1` and the class `4` (if `s = r`) or `3`. -/
theorem start_facts : ∀ (σ : Bool) (r s : Fin 5), stateSign σ r {s} s = 1 ∧
    stateClass r {s} s = (if s = r then 4 else 3) := by
  decide +kernel

/-- Every state lies in one of the eleven classes of states. -/
theorem inner_facts : ∀ (r : Fin 5) (U : Finset (Fin 5)) (t : Fin 5), U ≠ ∅ → U ≠ univ →
    (stateClass r U t : ℕ) < 11 := by
  decide +kernel

/-! ## The solution on the classes -/

/-- The denominator of the solution: `(16 − 8z − 3z² − 3z³)(64 + 32z + 16z² + 6z³ + 3z⁴)` on the unsigned
walk, `(16 + 3z²)(64 + 8z² + 3z⁴)` on the signed walk. -/
noncomputable def denominator (σ : Bool) (z : ℂ) : ℂ :=
  if σ then (16 + 3 * z ^ 2) * (64 + 8 * z ^ 2 + 3 * z ^ 4)
  else (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) * (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4)

/-- The solution on the classes times the denominator: a polynomial in `z` for each class; the closed
loops have `0` and the denominator. -/
noncomputable def classValue (σ : Bool) (z : ℂ) : Fin 13 → ℂ :=
  if σ then
    ![-16 * z ^ 3, 3 * z ^ 5, z * (3 * z ^ 2 - 4 * z + 16) * (3 * z ^ 2 + 4 * z + 16),
      z ^ 3 * (z - 4) * (z + 4), -3 * z ^ 5 * (z ^ 2 + 4), z ^ 3 * (3 * z ^ 2 + 16), 0,
      -4 * z ^ 2 * (3 * z ^ 2 + 16), 4 * z ^ 4, -3 * z ^ 4 * (z ^ 2 + 4), -8 * z ^ 2 * (z ^ 2 + 8), 0,
      denominator true z]
  else
    ![2 * z ^ 3 * (3 * z ^ 2 + 8 * z + 8), 3 * z ^ 4 * (z ^ 2 + 3 * z + 8),
      -z * (3 * z ^ 2 + 4 * z + 16) * (3 * z ^ 3 + 5 * z ^ 2 + 4 * z - 16),
      z ^ 3 * (z + 1) * (z + 4) ^ 2, 3 * z ^ 5 * (z + 1) * (z ^ 2 + 2 * z + 4),
      z ^ 3 * (3 * z ^ 3 + 9 * z ^ 2 + 16 * z + 16), 2 * z ^ 3 * (3 * z ^ 2 + 4 * z + 16),
      -2 * z ^ 2 * (z - 2) * (3 * z ^ 2 + 8 * z + 16), 4 * z ^ 3 * (z ^ 2 + 3 * z + 8),
      3 * z ^ 4 * (z + 1) * (z ^ 2 + 2 * z + 4), -8 * z ^ 2 * (z - 2) * (z ^ 2 + 2 * z + 4), 0,
      denominator false z]

theorem denominator_false (z : ℂ) : denominator false z =
    (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) * (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4) := by
  simp [denominator]

theorem denominator_true (z : ℂ) : denominator true z =
    (16 + 3 * z ^ 2) * (64 + 8 * z ^ 2 + 3 * z ^ 4) := by
  simp [denominator]

theorem classValue_false_three (z : ℂ) : classValue false z 3 = z ^ 3 * (z + 1) * (z + 4) ^ 2 := by
  simp [classValue]

theorem classValue_false_four (z : ℂ) :
    classValue false z 4 = 3 * z ^ 5 * (z + 1) * (z ^ 2 + 2 * z + 4) := by
  simp [classValue]

theorem classValue_true_three (z : ℂ) : classValue true z 3 = z ^ 3 * (z - 4) * (z + 4) := by
  simp [classValue]

theorem classValue_true_four (z : ℂ) : classValue true z 4 = -3 * z ^ 5 * (z ^ 2 + 4) := by
  simp [classValue]

/-- The class equations: every class value is `z/4` times the class matrix applied to the class values. -/
theorem classValue_eq (σ : Bool) (z : ℂ) (i : Fin 13) (hi : (i : ℕ) < 11) :
    classValue σ z i = z / 4 * ∑ k, (classMatrix σ i k : ℂ) * classValue σ z k + 0 := by
  rw [add_zero]
  cases σ <;> fin_cases i <;> (try (simp at hi; done)) <;>
    simp [classValue, classMatrix, denominator, Fin.sum_univ_succ] <;> ring

/-- The solution on the pairs `(U, t)` for the closing line `r`: the sign times the class value. -/
noncomputable def solution (σ : Bool) (z : ℂ) (r : Fin 5) (U : Finset (Fin 5)) (t : Fin 5) : ℂ :=
  (stateSign σ r U t : ℂ) * classValue σ z (stateClass r U t)

theorem solution_boundary (σ : Bool) (z : ℂ) (r s : Fin 5) :
    solution σ z r ∅ s = (if s = r then denominator σ z else 0) ∧
      solution σ z r univ s = (if s = r then denominator σ z else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := boundary_facts σ r s
  rw [solution, solution, h1, h2, h3, h4]
  by_cases hs : s = r
  · simp only [ite_eq_left hs]
    cases σ <;> simp [classValue]
  · simp only [ite_eq_right hs]
    cases σ <;> simp [classValue]

/-- **The solution.** `(1 - T z σ) X = D close_r` for the function `X = θ P(κ)` on the states, for every
weight `z`, both walks and every closing line `r`. -/
theorem solution_mulVec (σ : Bool) (z : ℂ) (r : Fin 5) :
    (1 - T z σ) *ᵥ (fun p : St => solution σ z r p.1.1 p.1.2) = denominator σ z • close z σ r := by
  funext p
  have hstep := one_step z σ (solution σ z r) (fun s => if s = r then denominator σ z else 0)
    (fun s => (solution_boundary σ z r s).1) (fun s => (solution_boundary σ z r s).2) p
  have hsum : ∑ s', (if s' = r then denominator σ z else 0) * close z σ s' p =
      denominator σ z * close z σ r p := by
    simp [ite_mul]
  rw [hsum] at hstep
  have hlift := lift_classes σ (stateSign σ r) (stateClass r) (classMatrix σ) (classValue σ z) 0 (z / 4)
    p.1.1 p.1.2 (rows σ r p.1.1 p.1.2 p.2.1 p.2.2)
    (classValue_eq σ z _ (inner_facts r p.1.1 p.1.2 p.2.1 p.2.2))
  rw [mul_zero, add_zero] at hlift
  have hl : solution σ z r p.1.1 p.1.2 = ∑ s : Fin 5, if s ≠ p.1.2 then
      z / 4 * (junctionSign σ p.1.1 s : ℂ) * solution σ z r (symmDiff p.1.1 {s}) s else 0 := hlift
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hl - hstep

/-! ## The loops -/

/-- Where `1 - T z σ` is invertible, the loops from `s` to `r` times the denominator are `z/5` times the
class value of the start: class `4` when `s = r`, class `3` otherwise. -/
theorem loop_mul_denominator (σ : Bool) (z : ℂ) (hz : IsUnit (1 - T z σ)) (s r : Fin 5) :
    loop z σ s r * denominator σ z = z / 5 * classValue σ z (if s = r then 4 else 3) := by
  have hdet : IsUnit (1 - T z σ).det := (Matrix.isUnit_iff_isUnit_det _).1 hz
  have hX : (fun p : St => solution σ z r p.1.1 p.1.2) =
      denominator σ z • ((1 - T z σ)⁻¹ *ᵥ close z σ r) := by
    rw [← Matrix.mulVec_smul, ← solution_mulVec σ z r, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hs := congrFun hX (start s)
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  obtain ⟨h1, h2⟩ := start_facts σ r s
  have hstart : solution σ z r (start s).1.1 (start s).1.2 =
      classValue σ z (if s = r then 4 else 3) := by
    show (stateSign σ r {s} s : ℂ) * classValue σ z (stateClass r {s} s) = _
    rw [h1, h2]
    simp
  rw [hstart] at hs
  rw [loop, hs]
  ring

/-- Where `1 - T z σ` is invertible the denominator does not vanish: else the solution would vanish, and the
class value `3` vanishes only at `z = 0, -1, -4` (unsigned) or `z = 0, 4, -4` (signed), where the
denominator does not. -/
theorem denominator_ne_zero (σ : Bool) (z : ℂ) (hz : IsUnit (1 - T z σ)) : denominator σ z ≠ 0 := by
  intro hD
  have h := loop_mul_denominator σ z hz 0 1
  rw [hD, mul_zero, ite_eq_right (by decide : (0 : Fin 5) ≠ 1)] at h
  cases σ
  · rw [classValue_false_three] at h
    have h3 : z * (z ^ 3 * (z + 1) * (z + 4) ^ 2) = 0 := by linear_combination -5 * h
    have hz' : z = 0 ∨ z = -1 ∨ z = -4 := by
      rcases mul_eq_zero.1 h3 with h0 | h0
      · exact Or.inl h0
      · rcases mul_eq_zero.1 h0 with h4 | h4
        · rcases mul_eq_zero.1 h4 with h5 | h5
          · exact Or.inl ((pow_eq_zero_iff (by norm_num)).1 h5)
          · exact Or.inr (Or.inl (by linear_combination h5))
        · exact Or.inr (Or.inr (by linear_combination ((pow_eq_zero_iff (by norm_num)).1 h4)))
    rw [denominator_false] at hD
    rcases hz' with rfl | rfl | rfl <;> norm_num at hD
  · rw [classValue_true_three] at h
    have h3 : z * (z ^ 3 * (z - 4) * (z + 4)) = 0 := by linear_combination -5 * h
    have hz' : z = 0 ∨ z = 4 ∨ z = -4 := by
      rcases mul_eq_zero.1 h3 with h0 | h0
      · exact Or.inl h0
      · rcases mul_eq_zero.1 h0 with h4 | h4
        · rcases mul_eq_zero.1 h4 with h5 | h5
          · exact Or.inl ((pow_eq_zero_iff (by norm_num)).1 h5)
          · exact Or.inr (Or.inl (by linear_combination h5))
        · exact Or.inr (Or.inr (by linear_combination h4))
    rw [denominator_true] at hD
    rcases hz' with rfl | rfl | rfl <;> norm_num at hD

theorem sum_classValue (σ : Bool) (z : ℂ) (s : Fin 5) :
    ∑ s' : Fin 5, z / 5 * classValue σ z (if s = s' then 4 else 3) =
      z / 5 * (classValue σ z 4 + 4 * classValue σ z 3) := by
  rw [← Finset.mul_sum]
  congr 1
  fin_cases s <;> simp [Fin.sum_univ_five] <;> ring

/-- All loops times the denominator. -/
theorem sum_all (σ : Bool) (z : ℂ) (hz : IsUnit (1 - T z σ)) :
    (∑ s, ∑ s', loop z σ s s') * denominator σ z =
      z * (classValue σ z 4 + 4 * classValue σ z 3) := by
  have h : ∀ s : Fin 5, (∑ s', loop z σ s s') * denominator σ z =
      z / 5 * (classValue σ z 4 + 4 * classValue σ z 3) := by
    intro s
    rw [Finset.sum_mul, Finset.sum_congr rfl fun s' _ => loop_mul_denominator σ z hz s s',
      sum_classValue]
  rw [Finset.sum_mul, Finset.sum_congr rfl fun s _ => h s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The loops whose last line differs from their first line, times the denominator. -/
theorem sum_ne (σ : Bool) (z : ℂ) (hz : IsUnit (1 - T z σ)) :
    (∑ s, ∑ s' ∈ univ.erase s, loop z σ s s') * denominator σ z = 4 * z * classValue σ z 3 := by
  have h : ∀ s : Fin 5, (∑ s' ∈ univ.erase s, loop z σ s s') * denominator σ z =
      4 * (z / 5 * classValue σ z 3) := by
    intro s
    rw [Finset.sum_mul]
    have e : ∀ s' ∈ univ.erase s, loop z σ s s' * denominator σ z = z / 5 * classValue σ z 3 := by
      intro s' hs'
      rw [loop_mul_denominator σ z hz, ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hs'))]
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_erase_of_mem (mem_univ s),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_mul, Finset.sum_congr rfl fun s _ => h s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ## The four sums at every weight where the matrix is invertible -/

/-- The unsigned loops wherever `1 - T z false` is invertible. -/
theorem loops_unsigned_of_isUnit (z : ℂ) (hz : IsUnit (1 - T z false)) :
    ∑ s, ∑ s', loop z false s s' = z ^ 4 * (1 + z) / (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) := by
  have hD := denominator_ne_zero false z hz
  have h := sum_all false z hz
  rw [denominator_false] at hD h
  rw [classValue_false_three, classValue_false_four] at h
  have hD1 : (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) ≠ 0 := left_ne_zero_of_mul hD
  have hD2 : (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4) ≠ 0 := right_ne_zero_of_mul hD
  rw [eq_div_iff hD1]
  apply mul_right_cancel₀ hD2
  linear_combination h

/-- The signed loops wherever `1 - T z true` is invertible. -/
theorem loops_signed_of_isUnit (z : ℂ) (hz : IsUnit (1 - T z true)) :
    ∑ s, ∑ s', loop z true s s' = -z ^ 4 / (16 + 3 * z ^ 2) := by
  have hD := denominator_ne_zero true z hz
  have h := sum_all true z hz
  rw [denominator_true] at hD h
  rw [classValue_true_three, classValue_true_four] at h
  have hD1 : (16 + 3 * z ^ 2) ≠ 0 := left_ne_zero_of_mul hD
  have hD2 : (64 + 8 * z ^ 2 + 3 * z ^ 4) ≠ 0 := right_ne_zero_of_mul hD
  rw [eq_div_iff hD1]
  apply mul_right_cancel₀ hD2
  linear_combination h

/-- The unsigned loops whose last line differs from their first line. -/
theorem loops_ne_unsigned_of_isUnit (z : ℂ) (hz : IsUnit (1 - T z false)) :
    ∑ s, ∑ s' ∈ univ.erase s, loop z false s s' =
      4 * z ^ 4 * (1 + z) * (4 + z) ^ 2 / ((16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) *
        (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4)) := by
  have hD := denominator_ne_zero false z hz
  have h := sum_ne false z hz
  rw [denominator_false] at hD h
  rw [classValue_false_three] at h
  rw [eq_div_iff hD]
  linear_combination h

/-- The signed loops whose last line differs from their first line. -/
theorem loops_ne_signed_of_isUnit (z : ℂ) (hz : IsUnit (1 - T z true)) :
    ∑ s, ∑ s' ∈ univ.erase s, loop z true s s' =
      4 * z ^ 4 * (z ^ 2 - 16) / ((16 + 3 * z ^ 2) * (64 + 8 * z ^ 2 + 3 * z ^ 4)) := by
  have hD := denominator_ne_zero true z hz
  have h := sum_ne true z hz
  rw [denominator_true] at hD h
  rw [classValue_true_three] at h
  rw [eq_div_iff hD]
  linear_combination h

/-! ## Where the matrix is invertible -/

/-- A matrix `A` whose rows of absolute values, weighted by a positive `h`, add up to less than `h`: then
`1 - A` is invertible (a fixed vector of `A` is zero at the place where `|v|/h` is largest). -/
theorem isUnit_of_dominated {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) (hdom : ∀ i, ∑ j, ‖A i j‖ * h j < h i) : IsUnit (1 - A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hfix : ∀ i, v i = ∑ j, A i j * v j := by
    intro i
    have h1 := congrFun hv i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h1
    exact h1
  obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon
    exact hv0 (funext fun j => by_contra fun hj => hcon ⟨j, hj⟩)
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image univ (fun i => ‖v i‖ / h i) ⟨j0, mem_univ _⟩
  have hle : ∀ j, ‖v j‖ ≤ ‖v i0‖ / h i0 * h j := by
    intro j
    have h1 := hmax j (mem_univ _)
    rwa [div_le_iff₀ (hpos j)] at h1
  have hm : 0 < ‖v i0‖ / h i0 :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.2 hj0) (hpos j0)) (hmax j0 (mem_univ _))
  have h1 : ‖v i0‖ ≤ ∑ j, ‖A i0 j‖ * ‖v j‖ := by
    rw [hfix i0]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]
  have h2 : ∑ j, ‖A i0 j‖ * ‖v j‖ ≤ ‖v i0‖ / h i0 * ∑ j, ‖A i0 j‖ * h j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hle j) (norm_nonneg (A i0 j))
    linarith
  have h3 : ‖v i0‖ / h i0 * ∑ j, ‖A i0 j‖ * h j < ‖v i0‖ / h i0 * h i0 :=
    mul_lt_mul_of_pos_left (hdom i0) hm
  have h4 : ‖v i0‖ / h i0 * h i0 = ‖v i0‖ := div_mul_cancel₀ _ (hpos i0).ne'
  linarith

theorem norm_sgn (U : Finset (Fin 5)) (s : Fin 5) : ‖((sgn U s : ℤ) : ℂ)‖ = 1 := by
  simp [sgn]

theorem norm_T (z : ℂ) (σ : Bool) (p q : St) :
    ‖T z σ p q‖ = if q.1.2 ≠ p.1.2 ∧ q.1.1 = symmDiff p.1.1 {q.1.2} then ‖z‖ / 4 else 0 := by
  simp only [T, Matrix.of_apply]
  split_ifs
  · rw [norm_mul, norm_sgn, mul_one, norm_div]
    simp
  · rw [mul_one, norm_div]
    simp
  · simp

theorem sum_if_ne (t : Fin 5) (c : ℝ) : ∑ s : Fin 5, (if s ≠ t then c else 0) = 4 * c := by
  fin_cases t <;> simp [Fin.sum_univ_five] <;> ring

/-- **`1 - T z σ` is invertible for `‖z‖ < 1`**: each row of `|T|` adds up to at most `‖z‖`. -/
theorem isUnit_of_norm_lt (σ : Bool) {z : ℂ} (hz : ‖z‖ < 1) : IsUnit (1 - T z σ) := by
  refine isUnit_of_dominated (T z σ) (fun _ => 1) (fun _ => one_pos) fun p => ?_
  have e : ∑ q, ‖T z σ p q‖ * 1 = ∑ s : Fin 5, if s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧
      symmDiff p.1.1 {s} ≠ univ then ‖z‖ / 4 else 0 := by
    refine Eq.trans ?_ (sum_following p (fun _ _ => ‖z‖ / 4))
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [norm_T, mul_one]
  rw [e]
  have hle : ∀ s : Fin 5, (if s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ then
      ‖z‖ / 4 else 0) ≤ if s ≠ p.1.2 then ‖z‖ / 4 else 0 := by
    intro s
    by_cases h1 : s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ
    · rw [ite_eq_left h1, ite_eq_left h1.1]
    · rw [ite_eq_right h1]
      split_ifs
      · positivity
      · exact le_rfl
  calc _ ≤ ∑ s : Fin 5, (if s ≠ p.1.2 then ‖z‖ / 4 else 0) := Finset.sum_le_sum fun s _ => hle s
    _ = ‖z‖ := by rw [sum_if_ne]; ring
    _ < 1 := hz

/-- The mean number of steps of the unsigned walk at `z = 1` from a state to the closing of the loop, on
the classes (`0` on the closed loops). -/
noncomputable def meanSteps : Fin 13 → ℝ :=
  ![23 / 2, 23 / 2, 23 / 2, 15, 15, 27 / 2, 27 / 2, 27 / 2, 14, 14, 14, 0, 0]

/-- One step less: `h = (1/4) M h + 1` on the classes of states. -/
theorem meanSteps_eq (i : Fin 13) (hi : (i : ℕ) < 11) :
    meanSteps i = 1 / 4 * ∑ k, (classMatrix false i k : ℝ) * meanSteps k + 1 := by
  fin_cases i <;> (try (simp at hi; done)) <;>
    simp [meanSteps, classMatrix, Fin.sum_univ_succ] <;> norm_num

theorem meanSteps_pos (i : Fin 13) (hi : (i : ℕ) < 11) : 0 < meanSteps i := by
  fin_cases i <;> (try (simp at hi; done)) <;> simp [meanSteps]

/-- **`1 - T 1 σ` is invertible**: with the mean number of steps to closing as the weight, every row of
`|T 1 σ|` adds up to one step less. -/
theorem isUnit_one (σ : Bool) : IsUnit (1 - T 1 σ) := by
  refine isUnit_of_dominated (T 1 σ) (fun p => meanSteps (stateClass 0 p.1.1 p.1.2))
    (fun p => meanSteps_pos _ (inner_facts 0 p.1.1 p.1.2 p.2.1 p.2.2)) fun p => ?_
  have hlift := lift_classes false (stateSign false 0) (stateClass 0) (classMatrix false) meanSteps 1
    (1 / 4) p.1.1 p.1.2 (rows false 0 p.1.1 p.1.2 p.2.1 p.2.2)
    (meanSteps_eq _ (inner_facts 0 p.1.1 p.1.2 p.2.1 p.2.2))
  have hs1 : ∀ U t, (stateSign false 0 U t : ℝ) = 1 := fun U t => by simp [stateSign]
  have hs2 : ∀ U s, (junctionSign false U s : ℝ) = 1 := fun U s => by simp [junctionSign]
  simp only [hs1, hs2, one_mul, mul_one] at hlift
  have e : ∑ q, ‖T 1 σ p q‖ * meanSteps (stateClass 0 q.1.1 q.1.2) =
      ∑ s : Fin 5, if s ≠ p.1.2 then 1 / 4 * meanSteps (stateClass 0 (symmDiff p.1.1 {s}) s)
        else 0 := by
    refine Eq.trans ?_ (Eq.trans (sum_following p (fun V s => 1 / 4 * meanSteps (stateClass 0 V s))) ?_)
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [norm_T]
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ≠ p.1.2
      · by_cases hW : symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ
        · have e1 : s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ := ⟨hs, hW⟩
          rw [ite_eq_left e1, ite_eq_left hs]
        · have e1 : ¬(s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ) := fun h => hW h.2
          rw [ite_eq_right e1, ite_eq_left hs]
          have hb : symmDiff p.1.1 {s} = ∅ ∨ symmDiff p.1.1 {s} = univ := by tauto
          obtain ⟨-, -, h3, h4⟩ := boundary_facts false 0 s
          rcases hb with hb | hb
          · rw [hb, h3]
            split_ifs <;> simp [meanSteps]
          · rw [hb, h4]
            split_ifs <;> simp [meanSteps]
      · have e1 : ¬(s ≠ p.1.2 ∧ symmDiff p.1.1 {s} ≠ ∅ ∧ symmDiff p.1.1 {s} ≠ univ) := fun h => hs h.1
        rw [ite_eq_right e1, ite_eq_right hs]
  rw [e]
  linarith

/-! ## The loops wound several times -/

theorem sgn_pow (U : Finset (Fin 5)) (s : Fin 5) (j : ℕ) :
    ((sgn U s : ℤ) : ℂ) ^ j = ((-1) ^ j) ^ (U.filter (· < s)).card := by
  simp only [sgn]
  push_cast
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- **A loop wound an odd number `j` of times**: the entries of the signed matrix and closing vectors to the
power `j` are those of the signed figure at the weight `4 (z/4)^j`. -/
theorem wound_odd (z : ℂ) {j : ℕ} (hj : Odd j) :
    (T z true).map (· ^ j) = T (4 * (z / 4) ^ j) true ∧
      ∀ s', (fun p => close z true s' p ^ j) = close (4 * (z / 4) ^ j) true s' := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hj
  have hs : ∀ U s, ((sgn U s : ℤ) : ℂ) ^ j = (sgn U s : ℂ) := by
    intro U s
    rw [sgn_pow, hj.neg_one_pow]
    simp [sgn]
  constructor
  · ext p q
    simp only [Matrix.map_apply, T, Matrix.of_apply, ite_true]
    split_ifs
    · rw [mul_pow, hs]
      ring
    · exact zero_pow hj0
  · intro s'
    funext p
    simp only [close, ite_true]
    split_ifs
    · rw [mul_pow, hs]
      ring
    · exact zero_pow hj0

/-- **A loop wound an even number `j ≥ 2` of times**: the entries to the power `j` are those of the unsigned
figure at the weight `4 (z/4)^j`. -/
theorem wound_even (z : ℂ) {j : ℕ} (hj : Even j) (hj1 : 1 ≤ j) :
    (T z true).map (· ^ j) = T (4 * (z / 4) ^ j) false ∧
      ∀ s', (fun p => close z true s' p ^ j) = close (4 * (z / 4) ^ j) false s' := by
  have hj0 : j ≠ 0 := by omega
  have hs : ∀ U s, ((sgn U s : ℤ) : ℂ) ^ j = 1 := by
    intro U s
    rw [sgn_pow, hj.neg_one_pow, one_pow]
  constructor
  · ext p q
    simp only [Matrix.map_apply, T, Matrix.of_apply, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [mul_pow, hs]
      ring
    · exact zero_pow hj0
  · intro s'
    funext p
    simp only [close, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [mul_pow, hs]
      ring
    · exact zero_pow hj0

/-! ## One more registration as a share -/

/-- **One more registration as a share.** For `0 ≤ m < Z`, `x = π + (m/Z) x` has the one solution
`π/(1 - m/Z)`, and `π (m/Z)^n` sums to it. -/
theorem share {Z m : ℝ} (π : ℝ) (hZ : 0 < Z) (hm : 0 ≤ m) (hmZ : m < Z) :
    π / (1 - m / Z) = π + m / Z * (π / (1 - m / Z)) ∧
      (∀ x : ℝ, x = π + m / Z * x → x = π / (1 - m / Z)) ∧
      HasSum (fun n : ℕ => π * (m / Z) ^ n) (π / (1 - m / Z)) := by
  have hq0 : 0 ≤ m / Z := div_nonneg hm hZ.le
  have hq1 : m / Z < 1 := (div_lt_one hZ).2 hmZ
  have hne : (1 : ℝ) - m / Z ≠ 0 := (sub_pos.2 hq1).ne'
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · intro x hx
    rw [eq_div_iff hne]
    linear_combination hx
  · have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left π
    have h2 : π / (1 - m / Z) = π * (1 - m / Z)⁻¹ := div_eq_mul_inv _ _
    rw [h2]
    exact h

/-- The control: for `m = Z` and `π ≠ 0` the equation has no solution. -/
theorem share_control {Z m : ℝ} (π : ℝ) (hZ : 0 < Z) (hmZ : m = Z) (hπ : π ≠ 0) :
    ¬ ∃ x : ℝ, x = π + m / Z * x := by
  rintro ⟨x, hx⟩
  rw [hmZ, div_self hZ.ne', one_mul] at hx
  exact hπ (by linarith)

/-! ## Where the matrix is not invertible: a control -/

/-- The class equations for any values `P` of the classes with the closed loops `0` and `b`: the function
`θ P(κ)` on the states solves `(1 - T z σ) x = b close_r`. -/
theorem classes_mulVec (σ : Bool) (z : ℂ) (r : Fin 5) (P : Fin 13 → ℂ) (b : ℂ) (h11 : P 11 = 0)
    (h12 : P 12 = b)
    (hcls : ∀ i : Fin 13, (i : ℕ) < 11 → P i = z / 4 * ∑ k, (classMatrix σ i k : ℂ) * P k + 0) :
    (1 - T z σ) *ᵥ (fun p : St => (stateSign σ r p.1.1 p.1.2 : ℂ) * P (stateClass r p.1.1 p.1.2)) =
      b • close z σ r := by
  funext p
  have hbd : ∀ s, (stateSign σ r ∅ s : ℂ) * P (stateClass r ∅ s) = (if s = r then b else 0) ∧
      (stateSign σ r univ s : ℂ) * P (stateClass r univ s) = (if s = r then b else 0) := by
    intro s
    obtain ⟨g1, g2, g3, g4⟩ := boundary_facts σ r s
    rw [g1, g2, g3, g4]
    by_cases hs : s = r
    · rw [ite_eq_left hs, ite_eq_left hs, h12, Int.cast_one, one_mul]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hs, ite_eq_right hs, h11, Int.cast_one, one_mul]
      exact ⟨rfl, rfl⟩
  have hstep := one_step z σ (fun U t => (stateSign σ r U t : ℂ) * P (stateClass r U t))
    (fun s => if s = r then b else 0) (fun s => (hbd s).1) (fun s => (hbd s).2) p
  have hsum : ∑ s', (if s' = r then b else 0) * close z σ s' p = b * close z σ r p := by
    simp [ite_mul]
  rw [hsum] at hstep
  have hlift := lift_classes σ (stateSign σ r) (stateClass r) (classMatrix σ) P 0 (z / 4)
    p.1.1 p.1.2 (rows σ r p.1.1 p.1.2 p.2.1 p.2.2) (hcls _ (inner_facts r p.1.1 p.1.2 p.2.1 p.2.2))
  rw [mul_zero, add_zero] at hlift
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hlift - hstep

/-- Values of the classes that solve the class equations at `z = 4` with nothing on the closed loops. -/
noncomputable def nullClasses : Fin 13 → ℂ := ![1, -3, 0, 0, 0, 1, 0, -1, -1, 0, 3, 0, 0]

theorem nullClasses_eq (σ : Bool) (i : Fin 13) (hi : (i : ℕ) < 11) :
    nullClasses i = 4 / 4 * ∑ k, (classMatrix σ i k : ℂ) * nullClasses k + 0 := by
  cases σ <;> fin_cases i <;> (try (simp at hi; done)) <;>
    norm_num [nullClasses, classMatrix, Fin.sum_univ_succ]

/-- The state `({1}, 2)` for the closing line `0`: sign `1`, class `0`. -/
theorem null_state_facts : ∀ σ : Bool, stateSign σ 0 {1} 2 = 1 ∧ stateClass 0 {1} 2 = 0 := by
  decide +kernel

/-- **At `z = 4` the matrix `1 - T z σ` is not invertible**, on both walks: the class values `nullClasses`
give a vector that it sends to zero. -/
theorem not_isUnit_four (σ : Bool) : ¬ IsUnit (1 - T 4 σ) := by
  intro hU
  have hdet : IsUnit (1 - T 4 σ).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have h := classes_mulVec σ 4 0 nullClasses 0 (by simp [nullClasses]) (by simp [nullClasses])
    (nullClasses_eq σ)
  rw [zero_smul] at h
  have hy : (fun p : St => (stateSign σ 0 p.1.1 p.1.2 : ℂ) * nullClasses (stateClass 0 p.1.1 p.1.2)) =
      0 := by
    have h2 := congrArg (fun v => (1 - T 4 σ)⁻¹ *ᵥ v) h
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    exact h2
  have hp := congrFun hy ⟨({1}, 2), singleton_ne_empty 1, singleton_ne_univ 1⟩
  have hs : stateSign σ 0 {1} 2 = 1 ∧ stateClass 0 {1} 2 = 0 := null_state_facts σ
  simp only [Pi.zero_apply] at hp
  have hp' : (stateSign σ 0 {1} 2 : ℂ) * nullClasses (stateClass 0 {1} 2) = 0 := hp
  rw [hs.1, hs.2] at hp'
  simp [nullClasses] at hp'

/-- **The hypothesis of invertibility cannot be dropped.** At `z = 4` the matrix is not invertible, its
inverse in `Matrix` is `0`, and the unsigned loops add up to `0`, while the rational form has the value `-5`. -/
theorem loops_four :
    ¬ IsUnit (1 - T 4 false) ∧ ∑ s, ∑ s', loop 4 false s s' = 0 ∧
      (4 : ℂ) ^ 4 * (1 + 4) / (16 - 8 * 4 - 3 * 4 ^ 2 - 3 * 4 ^ 3) = -5 := by
  have hn := not_isUnit_four false
  refine ⟨hn, ?_, by norm_num⟩
  have hinv : (1 - T 4 false)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (fun h => hn ((Matrix.isUnit_iff_isUnit_det _).2 h))
  simp [loop, hinv]

/-! ## The loops -/

/-- **The unsigned loops.** Wherever `1 - T z false` is invertible, all loops add up to
`z⁴(1 + z)/(16 − 8z − 3z² − 3z³)`; it is invertible for `‖z‖ < 1` and at `z = 1`, where the loops add up to
one. -/
theorem loops_unsigned :
    (∀ z : ℂ, IsUnit (1 - T z false) →
      ∑ s, ∑ s', loop z false s s' = z ^ 4 * (1 + z) / (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3)) ∧
    (∀ z : ℂ, ‖z‖ < 1 → IsUnit (1 - T z false)) ∧ IsUnit (1 - T 1 false) ∧
    ∑ s, ∑ s', loop 1 false s s' = 1 := by
  refine ⟨loops_unsigned_of_isUnit, fun z hz => isUnit_of_norm_lt false hz, isUnit_one false, ?_⟩
  rw [loops_unsigned_of_isUnit 1 (isUnit_one false)]
  norm_num

/-- **The signed loops.** Wherever `1 - T z true` is invertible, all loops add up to `−z⁴/(16 + 3z²)`; it is
invertible for `‖z‖ < 1` and at `z = 1`. -/
theorem loops_signed :
    (∀ z : ℂ, IsUnit (1 - T z true) → ∑ s, ∑ s', loop z true s s' = -z ^ 4 / (16 + 3 * z ^ 2)) ∧
    (∀ z : ℂ, ‖z‖ < 1 → IsUnit (1 - T z true)) ∧ IsUnit (1 - T 1 true) :=
  ⟨loops_signed_of_isUnit, fun _ hz => isUnit_of_norm_lt true hz, isUnit_one true⟩

/-- **The loops whose last line differs from their first line**, unsigned and signed, wherever the matrix is
invertible. -/
theorem loops_ne :
    (∀ z : ℂ, IsUnit (1 - T z false) → ∑ s, ∑ s' ∈ univ.erase s, loop z false s s' =
      4 * z ^ 4 * (1 + z) * (4 + z) ^ 2 / ((16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) *
        (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4))) ∧
    (∀ z : ℂ, IsUnit (1 - T z true) → ∑ s, ∑ s' ∈ univ.erase s, loop z true s s' =
      4 * z ^ 4 * (z ^ 2 - 16) / ((16 + 3 * z ^ 2) * (64 + 8 * z ^ 2 + 3 * z ^ 4))) :=
  ⟨loops_ne_unsigned_of_isUnit, loops_ne_signed_of_isUnit⟩

/-- **Loops wound `j ≥ 1` times.** The entries of the signed matrix and of its closing vectors to the power
`j` are those at the weight `4 (z/4)^j`: of the signed figure for odd `j`, of the unsigned figure for even
`j`. -/
theorem wound (z : ℂ) (j : ℕ) (hj : 1 ≤ j) :
    (Odd j → (T z true).map (· ^ j) = T (4 * (z / 4) ^ j) true ∧
      ∀ s', (fun p => close z true s' p ^ j) = close (4 * (z / 4) ^ j) true s') ∧
    (Even j → (T z true).map (· ^ j) = T (4 * (z / 4) ^ j) false ∧
      ∀ s', (fun p => close z true s' p ^ j) = close (4 * (z / 4) ^ j) false s') :=
  ⟨fun h => wound_odd z h, fun h => wound_even z h hj⟩

/-! ## The join with the repeated returns -/

/-- The weight of a junction of a loop wound `j` times at the overlap `H`: `4 (i √H/4)^j`. -/
noncomputable def windingWeight (j : ℕ) : ℂ :=
  4 * (Complex.I * ((Real.sqrt RepeatedReturns.overlap / 4 : ℝ) : ℂ)) ^ j

/-- The loops wound `j` times: all loops of the signed figure for `j = 1`; from `j = 2` on the loops whose last
line differs from their first, of the signed figure for odd `j` and of the unsigned one for even `j`. -/
noncomputable def woundLoops (j : ℕ) : ℂ :=
  if j = 1 then ∑ s, ∑ s', loop (windingWeight 1) true s s'
  else ∑ s, ∑ s' ∈ univ.erase s, loop (windingWeight j) (decide (Odd j)) s s'

/-- The term of `j` windings: the unsigned loops at `z = 1` for `j = 0`, `(-1)^j` times the loops wound `j`
times for `j ≥ 1`. -/
noncomputable def windingTerm (j : ℕ) : ℂ :=
  if j = 0 then ∑ s, ∑ s', loop 1 false s s' else (-1) ^ j * woundLoops j

/-- The weight of a junction of a wound loop has modulus below one: `4 (√H/4)^j ≤ √H < 1`. -/
theorem norm_windingWeight_lt {j : ℕ} (hj : 1 ≤ j) : ‖windingWeight j‖ < 1 := by
  obtain ⟨hH0, hH1⟩ := RepeatedReturns.overlap_enclosure
  have hH1' : RepeatedReturns.overlap < 1 := lt_trans hH1 (by norm_num)
  have hs : Real.sqrt RepeatedReturns.overlap < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hq0 : (0 : ℝ) ≤ Real.sqrt RepeatedReturns.overlap / 4 := by positivity
  have hq1 : Real.sqrt RepeatedReturns.overlap / 4 ≤ 1 := by
    linarith [Real.sqrt_nonneg RepeatedReturns.overlap]
  rw [windingWeight, norm_mul, norm_pow, RepeatedReturns.norm_Iq hq0]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  have hp : (Real.sqrt RepeatedReturns.overlap / 4) ^ j ≤ Real.sqrt RepeatedReturns.overlap / 4 :=
    pow_le_of_le_one hq0 hq1 (by omega)
  linarith

/-- **The `j`-th term of the repeated returns** at the overlap `H` is `(-1)^j` times the loops wound `j`
times. -/
theorem gTrav_eq : ∀ j : ℕ, 1 ≤ j →
    RepeatedReturns.gTrav (Real.sqrt RepeatedReturns.overlap / 4) j = (-1) ^ j * woundLoops j
  | 0, h => absurd h (by norm_num)
  | 1, _ => by
      have hz := isUnit_of_norm_lt true (norm_windingWeight_lt (le_refl 1))
      have h1 : RepeatedReturns.gTrav (Real.sqrt RepeatedReturns.overlap / 4) 1 =
          -Problem.System.PhiC (windingWeight 1) := by
        show -Problem.System.PhiC (4 * (Complex.I * ((Real.sqrt RepeatedReturns.overlap / 4 : ℝ) : ℂ))) = _
        rw [windingWeight, pow_one]
      have h2 : woundLoops 1 = ∑ s, ∑ s', loop (windingWeight 1) true s s' := by
        rw [woundLoops, ite_eq_left rfl]
      rw [h1, h2, loops_signed_of_isUnit _ hz, Problem.System.PhiC]
      ring
  | m + 2, _ => by
      have hz : ∀ σ, IsUnit (1 - T (windingWeight (m + 2)) σ) := fun σ =>
        isUnit_of_norm_lt σ (norm_windingWeight_lt (by omega))
      have h1 : RepeatedReturns.gTrav (Real.sqrt RepeatedReturns.overlap / 4) (m + 2) =
          if Even m then RepeatedReturns.FneC (windingWeight (m + 2))
          else -RepeatedReturns.PhineC (windingWeight (m + 2)) := rfl
      have h2 : woundLoops (m + 2) =
          ∑ s, ∑ s' ∈ univ.erase s, loop (windingWeight (m + 2)) (decide (Odd (m + 2))) s s' := by
        rw [woundLoops, ite_eq_right (show ¬(m + 2 = 1) by omega)]
      rw [h1, h2]
      by_cases hm : Even m
      · have he : Even (m + 2) := hm.add even_two
        have ho : decide (Odd (m + 2)) = false := decide_eq_false (Nat.not_odd_iff_even.2 he)
        rw [ite_eq_left hm, ho, loops_ne_unsigned_of_isUnit _ (hz false), RepeatedReturns.FneC,
          he.neg_one_pow, one_mul]
      · have hodd : Odd (m + 2) := (Nat.not_even_iff_odd.1 hm).add_even even_two
        have ho : decide (Odd (m + 2)) = true := decide_eq_true hodd
        rw [ite_eq_right hm, ho, loops_ne_signed_of_isUnit _ (hz true), RepeatedReturns.PhineC,
          hodd.neg_one_pow]
        ring

/-- The term of no winding: the unsigned loops at `z = 1` add up to one. -/
theorem windingTerm_zero : windingTerm 0 = 1 := by
  rw [windingTerm, ite_eq_left rfl]
  exact loops_unsigned.2.2.2

/-- The terms of the windings add up to `1 + N`, `N` the weight of the repeated returns. -/
theorem hasSum_windingTerm (e : ZMod 2) :
    HasSum windingTerm ((1 + RepeatedReturns.repeatedReturns e : ℝ) : ℂ) := by
  have hq0 : 0 ≤ Real.sqrt RepeatedReturns.overlap / 4 := by positivity
  have hq1 : Real.sqrt RepeatedReturns.overlap / 4 ≤ 1 / 4 := by
    have h1 : Real.sqrt RepeatedReturns.overlap ≤ 1 := Real.sqrt_le_one.2 RepeatedReturns.overlap_le_one
    linarith
  have hg := RepeatedReturns.hasSum_gTrav e hq0 hq1
  have hw : RepeatedReturns.weight e (Real.sqrt RepeatedReturns.overlap / 4) =
      ((RepeatedReturns.repeatedReturns e : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, RepeatedReturns.repeatedReturns]
    · rw [Complex.ofReal_im, RepeatedReturns.weight_im e hq0 hq1]
  have hfun : windingTerm = fun j => (if j = 0 then (1 : ℂ) else 0) +
      RepeatedReturns.gTrav (Real.sqrt RepeatedReturns.overlap / 4) j := by
    funext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [windingTerm_zero, ite_eq_left rfl]
      show (1 : ℂ) = 1 + 0
      ring
    · have hj0 : ¬(j = 0) := by omega
      rw [windingTerm, ite_eq_right hj0, ite_eq_right hj0, zero_add, gTrav_eq j hj]
  rw [hfun]
  have h := (hasSum_ite_eq 0 (1 : ℂ)).add hg
  rw [hw] at h
  convert h using 1
  push_cast
  ring

/-- **The join with the library.** The `j`-th term of the repeated returns at the overlap is `(-1)^j` times the
loops wound `j` times; with the unsigned loops at `z = 1`, which add up to one, for `j = 0`, the terms add up to
`1 + N`, and the length `1 + 296 + N` of the history is `296` plus their sum. -/
theorem join (e : ZMod 2) :
    (∀ j : ℕ, 1 ≤ j →
      RepeatedReturns.gTrav (Real.sqrt RepeatedReturns.overlap / 4) j = (-1) ^ j * woundLoops j) ∧
    windingTerm 0 = 1 ∧
    HasSum windingTerm ((1 + RepeatedReturns.repeatedReturns e : ℝ) : ℂ) ∧
    (Recurrence.historyLength e : ℂ) = 296 + ∑' j, windingTerm j := by
  refine ⟨gTrav_eq, windingTerm_zero, hasSum_windingTerm e, ?_⟩
  have hL : Recurrence.historyLength e = 1 + 296 + RepeatedReturns.repeatedReturns e := rfl
  rw [(hasSum_windingTerm e).tsum_eq, hL]
  push_cast
  ring

set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
/-- **The squared length of the history** (`HistoryGram.history_squared_length`) is `296` plus the sum over
the windings of the loops. -/
theorem join_history (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ)
    (hα : α ∈ Recurrence.retainedTurns h) :
    HasSum (fun f : HistoryGram.Flag h => HistoryGram.historyVector h α v e f ^ 2)
      (296 + (∑' j, windingTerm j).re) := by
  have h1 := (HistoryGram.history_squared_length h α v e hv hα).2.1
  rw [(hasSum_windingTerm e).tsum_eq, Complex.ofReal_re]
  convert h1 using 1
  ring

/-! ## The chapter in one statement -/

/-- **The closed loops through one pattern as one inverse**: the unsigned and the signed loops, the loops whose
last line differs from their first, and the loops wound several times. -/
theorem closed_loops :
    ((∀ z : ℂ, IsUnit (1 - T z false) →
        ∑ s, ∑ s', loop z false s s' = z ^ 4 * (1 + z) / (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3)) ∧
      (∀ z : ℂ, ‖z‖ < 1 → IsUnit (1 - T z false)) ∧ IsUnit (1 - T 1 false) ∧
      ∑ s, ∑ s', loop 1 false s s' = 1) ∧
    ((∀ z : ℂ, IsUnit (1 - T z true) → ∑ s, ∑ s', loop z true s s' = -z ^ 4 / (16 + 3 * z ^ 2)) ∧
      (∀ z : ℂ, ‖z‖ < 1 → IsUnit (1 - T z true)) ∧ IsUnit (1 - T 1 true)) ∧
    ((∀ z : ℂ, IsUnit (1 - T z false) → ∑ s, ∑ s' ∈ univ.erase s, loop z false s s' =
        4 * z ^ 4 * (1 + z) * (4 + z) ^ 2 / ((16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) *
          (64 + 32 * z + 16 * z ^ 2 + 6 * z ^ 3 + 3 * z ^ 4))) ∧
      (∀ z : ℂ, IsUnit (1 - T z true) → ∑ s, ∑ s' ∈ univ.erase s, loop z true s s' =
        4 * z ^ 4 * (z ^ 2 - 16) / ((16 + 3 * z ^ 2) * (64 + 8 * z ^ 2 + 3 * z ^ 4)))) ∧
    (∀ (z : ℂ) (j : ℕ), 1 ≤ j →
      (Odd j → (T z true).map (· ^ j) = T (4 * (z / 4) ^ j) true ∧
        ∀ s', (fun p => close z true s' p ^ j) = close (4 * (z / 4) ^ j) true s') ∧
      (Even j → (T z true).map (· ^ j) = T (4 * (z / 4) ^ j) false ∧
        ∀ s', (fun p => close z true s' p ^ j) = close (4 * (z / 4) ^ j) false s')) :=
  ⟨loops_unsigned, loops_signed, loops_ne, wound⟩

end ClosedDescription.ClosedLoops
