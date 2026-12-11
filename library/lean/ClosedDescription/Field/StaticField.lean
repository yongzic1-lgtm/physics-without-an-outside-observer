import Mathlib
import ClosedDescription.Field.Propagation
import ClosedDescription.Field.TransverseSymbol

/-!
# The static field of a unit source on the transverse graph

Two sources at relative rest are joined by the walk on the transverse graph: a vertex is a lattice point `y`
(three integers, in units of half the step) and a sheet; each of the five steps changes the sheet and moves by
`0` or by one of `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)`. A unit source sits at the origin.
This file computes its static field, the sum over all paths, each step weighted by `1/5`.

The five phases `e^{i θ · t}` of the steps have the squared modulus of their sum `25 (1 - D(θ))`, with `D` the
symbol of two steps; hence `D ≤ 1` (`symbol_steps`). The number of paths of `m` steps between a vertex and the
origin obeys the recursion of the walk and vanishes off the lattice of one parity and off the sheet `m mod 2`
(`paths_succ`, `paths_two`, `paths_eq_zero`). On the domain `box j` of the angles the plane waves of the lattice
points of one parity are orthogonal (`integral_cos_box`), so the number of paths of `2k` steps to `(y, 0)` is
`(2π³)⁻¹ ∫_{box j} (25 (1 - D))^k cos(y · θ) dθ` (`paths_eq_integral`).

Under a lower bound `c |θ|² ≤ D(θ)` on the domains, `1/D` is integrable on them (`integrableOn_inv_symbolD`),
the geometric series of `1 - D` may be summed under the integral (`hasSum_paths`), and the sum over the paths
converges at every vertex (`summable_paths`). On the sheet `0` the static field is
`(1/5) (2π³)⁻¹ ∫_{box j} cos(y · θ)/D(θ) dθ`, on the sheet `1` it is one fifth of the sum over the five
neighbours on the sheet `0`, it vanishes off the lattice of one parity, and it is not negative
(`staticField_sheet_zero`, `staticField_sheet_one`, `staticField_eq_zero`, `staticField_nonneg`). It solves
the static equation `5 φ - Σ_s φ(step s) = unit source` (`static_equation`) and it is the limit, as `s → 0`
from below, of the fields at `s < 0` (`tendsto_neumann`). `static_field` states the three together.

Thing: the transverse graph of two sources at relative rest, with a unit source at one vertex.
Unknown: the static field: the sum over the paths, as an integral over the angles.
Uses: `Propagation` (`TVtx`, `tWz`, `tStep`, `tStep_two`, `nbrSum`, `neumann`); `TransverseSymbol` (`sqNorm`,
`pair`, `box`, `symbolD`); Mathlib.
Gives: `symbol_steps`, `paths_succ`, `paths_two`, `paths_nonneg`, `paths_le`, `paths_eq_zero`,
`integral_cos_box`, `paths_eq_integral`, `integrableOn_inv_symbolD`, `hasSum_paths`, `summable_paths`,
`staticField_sheet_zero`, `staticField_sheet_one`, `staticField_eq_zero`, `staticField_nonneg`,
`static_equation`, `tendsto_neumann`, `static_field`.
-/

namespace ClosedDescription.StaticField

open ClosedDescription.TransverseSymbol
open MeasureTheory

noncomputable section

/-! ## The objects -/

/-- The origin of the transverse graph: the lattice point `0` on the sheet `0`. -/
def origin : Propagation.TVtx := ((0 : Fin 3 → ℤ), (0 : Fin 2))

/-- The unit source at the origin. -/
def unitSource : Propagation.TVtx → ℝ := fun x => if x = origin then 1 else 0

/-- The number of paths of `m` steps between `x` and the origin. -/
def paths (m : ℕ) (x : Propagation.TVtx) : ℝ :=
  (Propagation.nbrSum Propagation.tStep)^[m] unitSource x

/-- The static field of the unit source: the sum over the paths, each step weighted by `1/5`. -/
def staticField (x : Propagation.TVtx) : ℝ := ∑' m : ℕ, paths m x / 5 ^ (m + 1)

/-- The lattice points of one parity: the three coordinates are all even or all odd. -/
def OneParity (y : Fin 3 → ℤ) : Prop := (y 0 - y 1) % 2 = 0 ∧ (y 1 - y 2) % 2 = 0

theorem unitSource_apply (x : Propagation.TVtx) : unitSource x = if x = origin then 1 else 0 := rfl

theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i; decide

/-! ## 1. The symbol of two steps -/

/-- The pairing of the five steps with the angles. -/
theorem pair_tWz (θ : Fin 3 → ℝ) :
    pair (fun i => (Propagation.tWz 0 i : ℝ)) θ = 0 ∧
      pair (fun i => (Propagation.tWz 1 i : ℝ)) θ = θ 0 + θ 1 + θ 2 ∧
      pair (fun i => (Propagation.tWz 2 i : ℝ)) θ = θ 0 - θ 1 - θ 2 ∧
      pair (fun i => (Propagation.tWz 3 i : ℝ)) θ = -θ 0 + θ 1 - θ 2 ∧
      pair (fun i => (Propagation.tWz 4 i : ℝ)) θ = -θ 0 - θ 1 + θ 2 := by
  simp only [pair, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Propagation.tWz] <;> ring

/-- The sum of the cosines of the five phases: `1 + 4 cos θ₀ cos θ₁ cos θ₂`. -/
theorem sum_cos_steps (θ : Fin 3 → ℝ) :
    ∑ s : Fin 5, Real.cos (pair (fun i => (Propagation.tWz s i : ℝ)) θ) =
      1 + 4 * (Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := pair_tWz θ
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp only [Real.cos_zero, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg,
    Real.sin_neg]
  ring

/-- The sum of the sines of the five phases: `-4 sin θ₀ sin θ₁ sin θ₂`. -/
theorem sum_sin_steps (θ : Fin 3 → ℝ) :
    ∑ s : Fin 5, Real.sin (pair (fun i => (Propagation.tWz s i : ℝ)) θ) =
      -(4 * (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2))) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := pair_tWz θ
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp only [Real.sin_zero, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg,
    Real.sin_neg]
  ring

/-- The double sum of the cosines of the differences is the squared modulus of the sum of the phases. -/
theorem double_sum_cos (x : Fin 5 → ℝ) :
    ∑ s : Fin 5, ∑ s' : Fin 5, Real.cos (x s - x s') =
      (∑ s : Fin 5, Real.cos (x s)) ^ 2 + (∑ s : Fin 5, Real.sin (x s)) ^ 2 := by
  simp only [Real.cos_sub, Finset.sum_add_distrib, sq, Finset.sum_mul_sum]

/-- **The symbol of two steps** is the squared modulus of the sum of the five phases, divided by `25` and
taken from `1`; written as a double sum it is the mean of `cos((t_s - t_{s'}) · θ)`. Hence `D ≤ 1`. -/
theorem symbol_steps (θ : Fin 3 → ℝ) :
    25 * (1 - symbolD θ) =
        (∑ s : Fin 5, Real.cos (pair (fun i => (Propagation.tWz s i : ℝ)) θ)) ^ 2 +
          (∑ s : Fin 5, Real.sin (pair (fun i => (Propagation.tWz s i : ℝ)) θ)) ^ 2 ∧
      25 * (1 - symbolD θ) = ∑ s : Fin 5, ∑ s' : Fin 5,
        Real.cos (pair (fun i => (Propagation.tWz s i : ℝ)) θ -
          pair (fun i => (Propagation.tWz s' i : ℝ)) θ) ∧
      symbolD θ ≤ 1 := by
  have h1 : 25 * (1 - symbolD θ) =
      (∑ s : Fin 5, Real.cos (pair (fun i => (Propagation.tWz s i : ℝ)) θ)) ^ 2 +
        (∑ s : Fin 5, Real.sin (pair (fun i => (Propagation.tWz s i : ℝ)) θ)) ^ 2 := by
    rw [sum_cos_steps, sum_sin_steps]
    unfold symbolD
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [double_sum_cos]
    exact h1
  · have : 0 ≤ 25 * (1 - symbolD θ) := by rw [h1]; positivity
    linarith

theorem symbolD_le_one (θ : Fin 3 → ℝ) : symbolD θ ≤ 1 := (symbol_steps θ).2.2

theorem symbolD_zero : symbolD 0 = 0 := by
  simp [symbolD]

theorem continuous_symbolD : Continuous symbolD := by
  unfold symbolD
  fun_prop

theorem continuous_pair (Y : Fin 3 → ℝ) : Continuous fun θ : Fin 3 → ℝ => pair Y θ := by
  simp only [pair, Fin.sum_univ_three]
  fun_prop

/-- The double sum of `cos(A + (x_s - x_{s'}))` is `cos A` times the double sum of `cos(x_s - x_{s'})`:
the double sum of the sines of the differences vanishes. -/
theorem double_sum_cos_shift (A : ℝ) (x : Fin 5 → ℝ) :
    ∑ s : Fin 5, ∑ s' : Fin 5, Real.cos (A + (x s - x s')) =
      Real.cos A * ∑ s : Fin 5, ∑ s' : Fin 5, Real.cos (x s - x s') := by
  have hsin : ∑ s : Fin 5, ∑ s' : Fin 5, Real.sin (x s - x s') = 0 := by
    simp only [Real.sin_sub, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
    ring
  simp only [Real.cos_add, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsin]
  ring

/-- Two steps multiply a plane wave by the symbol: `25 (1 - D) cos A` is the double sum over the two steps of
`cos(A + (t_s - t_{s'}) · θ)`. -/
theorem two_step_symbol (A : ℝ) (θ : Fin 3 → ℝ) (k : ℕ) :
    (25 * (1 - symbolD θ)) ^ (k + 1) * Real.cos A =
      ∑ s : Fin 5, ∑ s' : Fin 5, (25 * (1 - symbolD θ)) ^ k *
        Real.cos (A + (pair (fun i => (Propagation.tWz s i : ℝ)) θ -
          pair (fun i => (Propagation.tWz s' i : ℝ)) θ)) := by
  simp_rw [← Finset.mul_sum]
  rw [double_sum_cos_shift, ← (symbol_steps θ).2.1]
  ring

/-! ## 2. The number of paths -/

theorem paths_zero (x : Propagation.TVtx) : paths 0 x = unitSource x := rfl

/-- **One step**: a path of `m + 1` steps is a step followed by a path of `m` steps. -/
theorem paths_succ (m : ℕ) (x : Propagation.TVtx) :
    paths (m + 1) x = ∑ s : Fin 5, paths m (Propagation.tStep s x) := by
  unfold paths
  rw [Function.iterate_succ_apply']
  rfl

/-- **Two steps** return to the sheet `0`, displaced by the difference of two of the five steps. -/
theorem paths_two (m : ℕ) (y : Fin 3 → ℤ) :
    paths (m + 2) (y, 0) =
      ∑ s : Fin 5, ∑ s' : Fin 5, paths m (y + Propagation.tWz s - Propagation.tWz s', 0) := by
  rw [show m + 2 = m + 1 + 1 from rfl, paths_succ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [paths_succ]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Propagation.tStep_two]

theorem paths_nonneg (m : ℕ) (x : Propagation.TVtx) : 0 ≤ paths m x := by
  induction m generalizing x with
  | zero =>
    rw [paths_zero, unitSource_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [paths_succ]
    exact Finset.sum_nonneg fun s _ => ih _

theorem paths_le (m : ℕ) (x : Propagation.TVtx) : paths m x ≤ 5 ^ m := by
  induction m generalizing x with
  | zero =>
    rw [paths_zero, unitSource_apply, pow_zero]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [paths_succ]
    calc ∑ s : Fin 5, paths m (Propagation.tStep s x) ≤ ∑ _s : Fin 5, (5 : ℝ) ^ m :=
          Finset.sum_le_sum fun s _ => ih _
      _ = 5 ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

theorem tStep_sheet_zero (s : Fin 5) (y : Fin 3 → ℤ) :
    Propagation.tStep s (y, 0) = (y + Propagation.tWz s, 1) := by
  simp [Propagation.tStep]

theorem tStep_sheet_one (s : Fin 5) (y : Fin 3 → ℤ) :
    Propagation.tStep s (y, 1) = (y - Propagation.tWz s, 0) := by
  simp [Propagation.tStep]

theorem tWz_parity (s : Fin 5) :
    (Propagation.tWz s 0 - Propagation.tWz s 1) % 2 = 0 ∧
      (Propagation.tWz s 1 - Propagation.tWz s 2) % 2 = 0 := by
  revert s
  decide +kernel

theorem oneParity_add_tWz (y : Fin 3 → ℤ) (s : Fin 5) :
    OneParity (y + Propagation.tWz s) ↔ OneParity y := by
  obtain ⟨h1, h2⟩ := tWz_parity s
  simp only [OneParity, Pi.add_apply]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, by omega⟩

theorem oneParity_sub_tWz (y : Fin 3 → ℤ) (s : Fin 5) :
    OneParity (y - Propagation.tWz s) ↔ OneParity y := by
  obtain ⟨h1, h2⟩ := tWz_parity s
  simp only [OneParity, Pi.sub_apply]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, by omega⟩

theorem OneParity.sub_emod {y : Fin 3 → ℤ} (hy : OneParity y) (i k : Fin 3) :
    (y i - y k) % 2 = 0 := by
  obtain ⟨h1, h2⟩ := hy
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;> omega

/-- **The paths stay on the lattice of one parity and alternate the sheets**. -/
theorem paths_eq_zero (m : ℕ) (y : Fin 3 → ℤ) (a : Fin 2) :
    ¬ OneParity y ∨ (a : ℕ) ≠ m % 2 → paths m (y, a) = 0 := by
  induction m generalizing y a with
  | zero =>
    intro h
    simp only [paths_zero, unitSource]
    rw [ite_eq_right]
    intro hya
    simp only [origin, Prod.mk.injEq] at hya
    obtain ⟨rfl, rfl⟩ := hya
    rcases h with h | h
    · exact h ⟨by simp, by simp⟩
    · exact h (by simp)
  | succ m ih =>
    intro h
    rw [paths_succ]
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases fin2_cases a with rfl | rfl
    · rw [tStep_sheet_zero]
      apply ih
      rcases h with h | h
      · exact Or.inl (by rwa [oneParity_add_tWz])
      · right
        have h' : (0 : ℕ) ≠ (m + 1) % 2 := h
        show (1 : ℕ) ≠ m % 2
        omega
    · rw [tStep_sheet_one]
      apply ih
      rcases h with h | h
      · exact Or.inl (by rwa [oneParity_sub_tWz])
      · right
        have h' : (1 : ℕ) ≠ (m + 1) % 2 := h
        show (0 : ℕ) ≠ m % 2
        omega

theorem paths_zero_sheet (y : Fin 3 → ℤ) : paths 0 (y, 0) = if y = 0 then 1 else 0 := by
  by_cases h : y = 0
  · subst h
    simp [paths_zero, unitSource, origin]
  · simp [paths_zero, unitSource, origin, h]

theorem paths_succ_sheet_one (m : ℕ) (y : Fin 3 → ℤ) :
    paths (m + 1) (y, 1) = ∑ s : Fin 5, paths m (y - Propagation.tWz s, 0) := by
  rw [paths_succ]
  simp only [tStep_sheet_one]

/-! ## 3. The plane waves on the domain of the angles -/

/-- The half-length of the domain `box j` in the direction `i`: `π` for `i = j`, `π/2` otherwise. -/
def side (j i : Fin 3) : ℝ := if i = j then Real.pi else Real.pi / 2

theorem side_nonneg (j i : Fin 3) : 0 ≤ side j i := by
  unfold side
  split_ifs <;> positivity

theorem side_le_pi (j i : Fin 3) : side j i ≤ Real.pi := by
  unfold side
  split_ifs <;> linarith [Real.pi_pos]

theorem box_eq_pi (j : Fin 3) :
    box j = Set.univ.pi (fun i => Set.Icc (-side j i) (side j i)) := by
  ext θ
  simp only [box, side, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = j
    · rw [ite_eq_left hi, hi]
      exact abs_le.1 h1
    · rw [ite_eq_right hi]
      exact abs_le.1 (h2 i hi)
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have := h j
      rw [ite_eq_left rfl] at this
      exact abs_le.2 this
    · have := h i
      rw [ite_eq_right hi] at this
      exact abs_le.2 this

theorem measurableSet_box (j : Fin 3) : MeasurableSet (box j) := by
  rw [box_eq_pi]
  exact MeasurableSet.univ_pi fun i => measurableSet_Icc

theorem isCompact_box (j : Fin 3) : IsCompact (box j) := by
  rw [box_eq_pi]
  exact isCompact_univ_pi fun i => isCompact_Icc

theorem integrableOn_box_of_continuous {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (j : Fin 3) :
    IntegrableOn f (box j) :=
  hf.continuousOn.integrableOn_compact (isCompact_box j)

/-- On `box j` the integral of a product of functions of the three angles is the product of the integrals. -/
theorem integral_box_prod (j : Fin 3) (f : Fin 3 → ℝ → ℝ) :
    ∫ θ in box j, ∏ i, f i (θ i) = ∏ i, ∫ x in Set.Icc (-side j i) (side j i), f i x := by
  rw [box_eq_pi, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

theorem integral_sin_symm (a b : ℝ) : ∫ x in Set.Icc (-a) a, Real.sin (b * x) = 0 := by
  rcases le_or_gt 0 a with ha | ha
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show -a ≤ a by linarith)]
    rcases eq_or_ne b 0 with hb | hb
    · subst hb
      simp
    · rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) hb, integral_sin]
      simp [Real.cos_neg]
  · rw [Set.Icc_eq_empty_of_lt (show a < -a by linarith)]
    simp

theorem integral_cos_symm (a b : ℝ) (ha : 0 ≤ a) :
    ∫ x in Set.Icc (-a) a, Real.cos (b * x) =
      if b = 0 then 2 * a else 2 * Real.sin (b * a) / b := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show -a ≤ a by linarith)]
  split_ifs with hb
  · subst hb
    simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hb, integral_cos]
    rw [smul_eq_mul, mul_neg, Real.sin_neg, div_eq_inv_mul]
    ring

/-- The factor of `cos(Y · θ)` in the direction `i` of the term with the cosine in the direction `k` and
the sines in the two others. -/
def cosSin (Y : Fin 3 → ℝ) (k i : Fin 3) (x : ℝ) : ℝ :=
  if i = k then Real.cos (Y i * x) else Real.sin (Y i * x)

theorem continuous_cosSin (Y : Fin 3 → ℝ) (k i : Fin 3) : Continuous (cosSin Y k i) := by
  unfold cosSin
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

theorem cos_pair_expand (Y θ : Fin 3 → ℝ) :
    Real.cos (pair Y θ) = ∏ i, Real.cos (Y i * θ i) - ∏ i, cosSin Y 0 i (θ i) -
      ∏ i, cosSin Y 1 i (θ i) - ∏ i, cosSin Y 2 i (θ i) := by
  simp [cosSin, pair, Fin.prod_univ_three, Fin.sum_univ_three]
  simp only [Real.cos_add, Real.sin_add]
  ring

theorem integrableOn_prod (j : Fin 3) (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    IntegrableOn (fun θ : Fin 3 → ℝ => ∏ i, f i (θ i)) (box j) :=
  integrableOn_box_of_continuous
    (continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)) j

theorem integral_cosSin (j : Fin 3) (Y : Fin 3 → ℝ) (k : Fin 3) :
    ∫ θ in box j, ∏ i, cosSin Y k i (θ i) = 0 := by
  rw [integral_box_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (k + 1))
  have hk : k + 1 ≠ k := by revert k; decide
  simp only [cosSin, ite_eq_right hk]
  exact integral_sin_symm _ _

/-- On `box j` the integral of `cos(Y · θ)` is the product of the three integrals of `cos(Y i x)`. -/
theorem integral_cos_pair_box (j : Fin 3) (Y : Fin 3 → ℝ) :
    ∫ θ in box j, Real.cos (pair Y θ) =
      ∏ i, ∫ x in Set.Icc (-side j i) (side j i), Real.cos (Y i * x) := by
  have h0 : IntegrableOn (fun θ : Fin 3 → ℝ => ∏ i, Real.cos (Y i * θ i)) (box j) :=
    integrableOn_prod j (fun i x => Real.cos (Y i * x)) (fun i => by fun_prop)
  have h1 : IntegrableOn (fun θ : Fin 3 → ℝ => ∏ i, cosSin Y 0 i (θ i)) (box j) :=
    integrableOn_prod j (cosSin Y 0) (continuous_cosSin Y 0)
  have h2 : IntegrableOn (fun θ : Fin 3 → ℝ => ∏ i, cosSin Y 1 i (θ i)) (box j) :=
    integrableOn_prod j (cosSin Y 1) (continuous_cosSin Y 1)
  have h3 : IntegrableOn (fun θ : Fin 3 → ℝ => ∏ i, cosSin Y 2 i (θ i)) (box j) :=
    integrableOn_prod j (cosSin Y 2) (continuous_cosSin Y 2)
  have h01 : IntegrableOn (fun θ : Fin 3 → ℝ =>
      ∏ i, Real.cos (Y i * θ i) - ∏ i, cosSin Y 0 i (θ i)) (box j) :=
    Integrable.sub h0 h1
  have h012 : IntegrableOn (fun θ : Fin 3 → ℝ =>
      ∏ i, Real.cos (Y i * θ i) - ∏ i, cosSin Y 0 i (θ i) - ∏ i, cosSin Y 1 i (θ i)) (box j) :=
    Integrable.sub h01 h2
  have e : ∫ θ in box j, Real.cos (pair Y θ) =
      ∫ θ in box j, (∏ i, Real.cos (Y i * θ i) - ∏ i, cosSin Y 0 i (θ i) -
        ∏ i, cosSin Y 1 i (θ i) - ∏ i, cosSin Y 2 i (θ i)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun θ => cos_pair_expand Y θ)
  rw [e, integral_sub h012 h3, integral_sub h01 h2, integral_sub h0 h1, integral_cosSin,
    integral_cosSin, integral_cosSin, sub_zero, sub_zero, sub_zero]
  exact integral_box_prod j (fun i x => Real.cos (Y i * x))

/-- **The plane waves of the lattice points of one parity are orthogonal on `box j`**. -/
theorem integral_cos_box (j : Fin 3) (y : Fin 3 → ℤ) (hy : OneParity y) :
    ∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) =
      if y = 0 then 2 * Real.pi ^ 3 else 0 := by
  rw [integral_cos_pair_box,
    Finset.prod_congr rfl (fun i _ => integral_cos_symm (side j i) (y i : ℝ) (side_nonneg j i))]
  split_ifs with h0
  · subst h0
    simp only [Pi.zero_apply, Int.cast_zero, ite_true]
    rw [Fin.prod_univ_three]
    rcases fin3_cases j with rfl | rfl | rfl <;> simp [side] <;> ring
  · apply Finset.prod_eq_zero_iff.2
    by_cases hj : y j = 0
    · obtain ⟨i, hi0⟩ := Function.ne_iff.1 h0
      have hi : y i ≠ 0 := hi0
      have hij : i ≠ j := fun e => hi (by rw [e]; exact hj)
      have hev : (y i - y j) % 2 = 0 := hy.sub_emod i j
      rw [hj, sub_zero] at hev
      obtain ⟨m, hm⟩ : ∃ m : ℤ, y i = 2 * m := ⟨y i / 2, by omega⟩
      refine ⟨i, Finset.mem_univ _, ?_⟩
      have hyi : ((y i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hi
      rw [ite_eq_right hyi]
      have hs : ((y i : ℤ) : ℝ) * side j i = (m : ℝ) * Real.pi := by
        rw [side, ite_eq_right hij, hm]
        push_cast
        ring
      rw [hs, Real.sin_int_mul_pi]
      simp
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      have hyj : ((y j : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hj
      rw [ite_eq_right hyj, side, ite_eq_left rfl, Real.sin_int_mul_pi]
      simp

/-! ## 4. The number of paths as an integral over the angles -/

theorem pair_cast_add_sub (y : Fin 3 → ℤ) (s s' : Fin 5) (θ : Fin 3 → ℝ) :
    pair (fun i => ((y + Propagation.tWz s - Propagation.tWz s') i : ℝ)) θ =
      pair (fun i => (y i : ℝ)) θ + (pair (fun i => (Propagation.tWz s i : ℝ)) θ -
        pair (fun i => (Propagation.tWz s' i : ℝ)) θ) := by
  simp only [pair, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, Fin.sum_univ_three]
  ring

theorem continuous_term (a : ℝ) (k : ℕ) (Y : Fin 3 → ℝ) :
    Continuous fun θ : Fin 3 → ℝ => (a * (1 - symbolD θ)) ^ k * Real.cos (pair Y θ) :=
  ((continuous_const.mul (continuous_const.sub continuous_symbolD)).pow k).mul
    (Real.continuous_cos.comp (continuous_pair Y))

/-- **The number of paths of `2k` steps from the origin to `(y, 0)`** is
`(2π³)⁻¹ ∫_{box j} (25 (1 - D))^k cos(y · θ) dθ`, for each of the three domains. -/
theorem paths_eq_integral (j : Fin 3) (k : ℕ) (y : Fin 3 → ℤ) (hy : OneParity y) :
    paths (2 * k) (y, 0) = (2 * Real.pi ^ 3)⁻¹ *
      ∫ θ in box j, (25 * (1 - symbolD θ)) ^ k * Real.cos (pair (fun i => (y i : ℝ)) θ) := by
  induction k generalizing y with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_mul]
    rw [integral_cos_box j y hy, paths_zero_sheet]
    split_ifs
    · rw [inv_mul_cancel₀ (by positivity)]
    · simp
  | succ k ih =>
    have hpar : ∀ s s' : Fin 5, OneParity (y + Propagation.tWz s - Propagation.tWz s') :=
      fun s s' => (oneParity_sub_tWz _ _).2 ((oneParity_add_tWz _ _).2 hy)
    have hint : ∀ y' : Fin 3 → ℤ, Integrable (fun θ : Fin 3 → ℝ =>
        (25 * (1 - symbolD θ)) ^ k * Real.cos (pair (fun i => (y' i : ℝ)) θ))
          (volume.restrict (box j)) :=
      fun y' => integrableOn_box_of_continuous (continuous_term 25 k _) j
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, paths_two,
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ih _ (hpar s s')]
    simp_rw [← Finset.mul_sum]
    congr 1
    symm
    calc ∫ θ in box j, (25 * (1 - symbolD θ)) ^ (k + 1) * Real.cos (pair (fun i => (y i : ℝ)) θ)
        = ∫ θ in box j, ∑ s : Fin 5, ∑ s' : Fin 5, (25 * (1 - symbolD θ)) ^ k *
            Real.cos (pair (fun i => ((y + Propagation.tWz s - Propagation.tWz s') i : ℝ)) θ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
          simp only [two_step_symbol, pair_cast_add_sub]
      _ = ∑ s : Fin 5, ∫ θ in box j, ∑ s' : Fin 5, (25 * (1 - symbolD θ)) ^ k *
            Real.cos (pair (fun i => ((y + Propagation.tWz s - Propagation.tWz s') i : ℝ)) θ) :=
          integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ => hint _
      _ = ∑ s : Fin 5, ∑ s' : Fin 5, ∫ θ in box j, (25 * (1 - symbolD θ)) ^ k *
            Real.cos (pair (fun i => ((y + Propagation.tWz s - Propagation.tWz s') i : ℝ)) θ) :=
          Finset.sum_congr rfl fun s _ => integral_finsetSum _ fun s' _ => hint _

/-! ## 5. The inverse of the symbol is integrable -/

theorem sqNorm_nonneg (θ : Fin 3 → ℝ) : 0 ≤ sqNorm θ :=
  Finset.sum_nonneg fun i _ => sq_nonneg (θ i)

/-- The square of the largest coordinate is at most the square of the length. -/
theorem sq_norm_le_sqNorm (θ : Fin 3 → ℝ) : ‖θ‖ ^ 2 ≤ sqNorm θ := by
  have hn : ‖θ‖ ≤ Real.sqrt (sqNorm θ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun k => θ k ^ 2) (fun k _ => sq_nonneg (θ k)) (Finset.mem_univ i))
  calc ‖θ‖ ^ 2 ≤ Real.sqrt (sqNorm θ) ^ 2 := by gcongr
    _ = sqNorm θ := Real.sq_sqrt (sqNorm_nonneg θ)

theorem sqNorm_pos {θ : Fin 3 → ℝ} (h : θ ≠ 0) : 0 < sqNorm θ :=
  lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h) 2) (sq_norm_le_sqNorm θ)

theorem box_subset_ball (j : Fin 3) : box j ⊆ Metric.ball (0 : Fin 3 → ℝ) 5 := by
  intro θ hθ
  rw [box_eq_pi] at hθ
  rw [mem_ball_zero_iff]
  have hle : ‖θ‖ ≤ Real.pi := by
    refine (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun i => ?_
    have h := hθ i (Set.mem_univ i)
    have hs := side_le_pi j i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  linarith [Real.pi_le_four]

/-- **The inverse of the symbol is integrable on each domain**, given the lower bound of the symbol. -/
theorem integrableOn_inv_symbolD (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) (j : Fin 3) :
    IntegrableOn (fun θ => 1 / symbolD θ) (box j) := by
  have hmeasD : Measurable (fun θ : Fin 3 → ℝ => 1 / symbolD θ) :=
    measurable_const.div continuous_symbolD.measurable
  have hmeas : AEStronglyMeasurable ((box j).indicator (fun θ : Fin 3 → ℝ => 1 / symbolD θ)) volume :=
    (hmeasD.indicator (measurableSet_box j)).aestronglyMeasurable
  have hbound : ∀ θ : Fin 3 → ℝ,
      ‖(box j).indicator (fun θ : Fin 3 → ℝ => 1 / symbolD θ) θ‖ ≤ c⁻¹ * ‖θ‖ ^ (-(2 : ℝ)) := by
    classical
    intro θ
    have hR : 0 ≤ c⁻¹ * ‖θ‖ ^ (-(2 : ℝ)) :=
      mul_nonneg (inv_nonneg.2 hc.le) (Real.rpow_nonneg (norm_nonneg θ) _)
    rw [Set.indicator_apply]
    split_ifs with hθ
    · by_cases h0 : θ = 0
      · calc ‖1 / symbolD θ‖ = 0 := by rw [h0, symbolD_zero, div_zero, norm_zero]
          _ ≤ c⁻¹ * ‖θ‖ ^ (-(2 : ℝ)) := hR
      · have hn : 0 < ‖θ‖ := norm_pos_iff.2 h0
        have hD : c * ‖θ‖ ^ 2 ≤ symbolD θ :=
          le_trans (mul_le_mul_of_nonneg_left (sq_norm_le_sqNorm θ) hc.le) (hlow j θ hθ)
        have hpos : 0 < c * ‖θ‖ ^ 2 := by positivity
        rw [Real.rpow_neg (norm_nonneg θ), Real.rpow_two, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.2 (lt_of_lt_of_le hpos hD))]
        calc 1 / symbolD θ ≤ 1 / (c * ‖θ‖ ^ 2) := one_div_le_one_div_of_le hpos hD
          _ = c⁻¹ * (‖θ‖ ^ 2)⁻¹ := by rw [one_div, mul_inv]
    · rw [norm_zero]
      exact hR
  have hball : IntegrableOn ((box j).indicator (fun θ : Fin 3 → ℝ => 1 / symbolD θ))
      (Metric.ball (0 : Fin 3 → ℝ) 5) :=
    integrableOn_ball_of_norm_le_rpow (C := c⁻¹) (α := 2)
      (by rw [Module.finrank_fin_fun]; norm_num) (by rw [Module.finrank_fin_fun]; norm_num)
      (Filter.Eventually.of_forall hbound) hmeas
  exact (hball.mono_set (box_subset_ball j)).congr_fun
    (fun θ hθ => Set.indicator_of_mem hθ _) (measurableSet_box j)

/-! ## 6. The sum over the paths of the sheet `0` -/

theorem ae_ne_zero : ∀ᵐ θ ∂(volume : Measure (Fin 3 → ℝ)), θ ≠ 0 := by
  have h : (volume : Measure (Fin 3 → ℝ)) {θ | θ 0 = 0} = 0 :=
    Measure.pi_hyperplane (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (0 : Fin 3) (0 : ℝ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with θ hθ h0
  exact hθ (by simp [h0])

theorem ae_box (j : Fin 3) : ∀ᵐ θ ∂(volume.restrict (box j)), θ ∈ box j ∧ θ ≠ 0 :=
  (ae_restrict_mem (measurableSet_box j)).and (ae_restrict_of_ae ae_ne_zero)

/-- **The sum over the paths of the sheet `0`**: the number of paths of `2k` steps to `(y, 0)` divided by
`25^k` sums to `(2π³)⁻¹ ∫_{box j} cos(y · θ)/D(θ) dθ`. -/
theorem hasSum_paths (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ)
    (j : Fin 3) (y : Fin 3 → ℤ) (hy : OneParity y) :
    HasSum (fun k : ℕ => paths (2 * k) (y, 0) / 25 ^ k)
      ((2 * Real.pi ^ 3)⁻¹ * ∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) / symbolD θ) := by
  have hpos : ∀ θ ∈ box j, θ ≠ 0 → 0 < symbolD θ := fun θ hθ h0 =>
    lt_of_lt_of_le (mul_pos hc (sqNorm_pos h0)) (hlow j θ hθ)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun θ : Fin 3 → ℝ =>
      (1 - symbolD θ) ^ n * Real.cos (pair (fun i => (y i : ℝ)) θ)) (volume.restrict (box j)) :=
    fun n => (((continuous_const.sub continuous_symbolD).pow n).mul
      (Real.continuous_cos.comp (continuous_pair _))).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ θ ∂(volume.restrict (box j)),
      ‖(1 - symbolD θ) ^ n * Real.cos (pair (fun i => (y i : ℝ)) θ)‖ ≤ (1 - symbolD θ) ^ n := by
    intro n
    refine Filter.Eventually.of_forall fun θ => ?_
    have h1 : 0 ≤ 1 - symbolD θ := by linarith [symbolD_le_one θ]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h1 n)]
    exact mul_le_of_le_one_right (pow_nonneg h1 n) (Real.abs_cos_le_one _)
  have hsumm : ∀ᵐ θ ∂(volume.restrict (box j)), Summable fun n : ℕ => (1 - symbolD θ) ^ n := by
    filter_upwards [ae_box j] with θ hθ
    exact summable_geometric_of_lt_one (by linarith [symbolD_le_one θ])
      (by linarith [hpos θ hθ.1 hθ.2])
  have hinteg : Integrable (fun θ : Fin 3 → ℝ => ∑' n : ℕ, (1 - symbolD θ) ^ n)
      (volume.restrict (box j)) := by
    refine Integrable.congr (integrableOn_inv_symbolD c hc hlow j) ?_
    filter_upwards [ae_box j] with θ hθ
    rw [tsum_geometric_of_lt_one (by linarith [symbolD_le_one θ]) (by linarith [hpos θ hθ.1 hθ.2]),
      sub_sub_cancel, one_div]
  have hlim : ∀ᵐ θ ∂(volume.restrict (box j)),
      HasSum (fun n : ℕ => (1 - symbolD θ) ^ n * Real.cos (pair (fun i => (y i : ℝ)) θ))
        (Real.cos (pair (fun i => (y i : ℝ)) θ) / symbolD θ) := by
    filter_upwards [ae_box j] with θ hθ
    have h1 : 0 ≤ 1 - symbolD θ := by linarith [symbolD_le_one θ]
    have h2 : 1 - symbolD θ < 1 := by linarith [hpos θ hθ.1 hθ.2]
    have h := (hasSum_geometric_of_lt_one h1 h2).mul_right (Real.cos (pair (fun i => (y i : ℝ)) θ))
    rw [sub_sub_cancel] at h
    rw [div_eq_inv_mul]
    exact h
  have hint := hasSum_integral_of_dominated_convergence (fun (n : ℕ) (θ : Fin 3 → ℝ) =>
    (1 - symbolD θ) ^ n) hmeas hbound hsumm hinteg hlim
  have e : (fun k : ℕ => paths (2 * k) (y, 0) / 25 ^ k) = fun k : ℕ => (2 * Real.pi ^ 3)⁻¹ *
      ∫ θ in box j, (1 - symbolD θ) ^ k * Real.cos (pair (fun i => (y i : ℝ)) θ) := by
    funext k
    rw [paths_eq_integral j k y hy]
    have h25 : ∫ θ in box j, (25 * (1 - symbolD θ)) ^ k * Real.cos (pair (fun i => (y i : ℝ)) θ) =
        25 ^ k * ∫ θ in box j, (1 - symbolD θ) ^ k * Real.cos (pair (fun i => (y i : ℝ)) θ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      simp only [mul_pow]
      ring
    rw [h25]
    field_simp
  rw [e]
  exact hint.mul_left _

/-! ## 7. The static field -/

theorem hasSum_sheet_zero (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ)
    (j : Fin 3) (y : Fin 3 → ℤ) (hy : OneParity y) :
    HasSum (fun m : ℕ => paths m (y, 0) / 5 ^ (m + 1))
      (1 / 5 * ((2 * Real.pi ^ 3)⁻¹ *
        ∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) / symbolD θ)) := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by
    have h' : 2 * a = 2 * b := h
    omega
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro m hm
    have hodd : m % 2 = 1 := by
      by_contra h
      exact hm ⟨m / 2, by show 2 * (m / 2) = m; omega⟩
    rw [paths_eq_zero m y 0 (Or.inr (by show (0 : ℕ) ≠ m % 2; omega)), zero_div]
  · have h6 := (hasSum_paths c hc hlow j y hy).mul_left (1 / 5)
    convert h6 using 1
    funext k
    simp only [Function.comp_apply]
    have h25 : (5 : ℝ) ^ (2 * k + 1) = 5 * 25 ^ k := by
      rw [pow_succ, pow_mul]
      norm_num [mul_comm]
    rw [h25]
    ring

theorem summable_sheet_zero (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) (y : Fin 3 → ℤ) :
    Summable (fun m : ℕ => paths m (y, 0) / 5 ^ (m + 1)) := by
  by_cases hy : OneParity y
  · exact (hasSum_sheet_zero c hc hlow 0 y hy).summable
  · have h : (fun m : ℕ => paths m (y, 0) / 5 ^ (m + 1)) = fun _ => 0 := by
      funext m
      rw [paths_eq_zero m y 0 (Or.inl hy), zero_div]
    rw [h]
    exact summable_zero

theorem hasSum_sheet_one (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) (y : Fin 3 → ℤ) :
    HasSum (fun m : ℕ => paths m (y, 1) / 5 ^ (m + 1))
      (1 / 5 * ∑ s : Fin 5, staticField (y - Propagation.tWz s, 0)) := by
  have hinj : Function.Injective (fun k : ℕ => k + 1) := fun a b h => by
    have h' : a + 1 = b + 1 := h
    omega
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro m hm
    have hm0 : m = 0 := by
      by_contra h
      exact hm ⟨m - 1, by show m - 1 + 1 = m; omega⟩
    subst hm0
    simp [paths_zero, unitSource, origin]
  · have hs : ∀ s ∈ (Finset.univ : Finset (Fin 5)),
        HasSum (fun k : ℕ => paths k (y - Propagation.tWz s, 0) / 5 ^ (k + 1))
          (staticField (y - Propagation.tWz s, 0)) :=
      fun s _ => (summable_sheet_zero c hc hlow _).hasSum
    have h := (hasSum_sum hs).mul_left (1 / 5)
    convert h using 1
    funext k
    simp only [Function.comp_apply]
    rw [paths_succ_sheet_one, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring

/-- **The sum over the paths converges at every vertex**, and the static field is well defined. -/
theorem summable_paths (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) (x : Propagation.TVtx) :
    Summable (fun m : ℕ => paths m x / 5 ^ (m + 1)) := by
  obtain ⟨y, a⟩ := x
  rcases fin2_cases a with rfl | rfl
  · exact summable_sheet_zero c hc hlow y
  · exact (hasSum_sheet_one c hc hlow y).summable

/-- **The static field on the sheet `0`** is `(1/5) (2π³)⁻¹ ∫_{box j} cos(y · θ)/D(θ) dθ`. -/
theorem staticField_sheet_zero (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ)
    (j : Fin 3) (y : Fin 3 → ℤ) (hy : OneParity y) :
    staticField (y, 0) = 1 / 5 * ((2 * Real.pi ^ 3)⁻¹ *
      ∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) / symbolD θ) :=
  (hasSum_sheet_zero c hc hlow j y hy).tsum_eq

/-- **The static field on the sheet `1`** is one fifth of the sum over the five neighbours on the sheet `0`. -/
theorem staticField_sheet_one (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) (y : Fin 3 → ℤ) :
    staticField (y, 1) = 1 / 5 * ∑ s : Fin 5, staticField (y - Propagation.tWz s, 0) :=
  (hasSum_sheet_one c hc hlow y).tsum_eq

theorem staticField_eq_zero' (y : Fin 3 → ℤ) (a : Fin 2) (hy : ¬ OneParity y) :
    staticField (y, a) = 0 := by
  have h : ∀ m : ℕ, paths m (y, a) / 5 ^ (m + 1) = 0 := fun m => by
    rw [paths_eq_zero m y a (Or.inl hy), zero_div]
  simp only [staticField, h, tsum_zero]

/-- **The static field vanishes off the lattice of one parity**. -/
theorem staticField_eq_zero (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) (y : Fin 3 → ℤ) (a : Fin 2) :
    ¬ OneParity y → staticField (y, a) = 0 :=
  staticField_eq_zero' y a

theorem staticField_nonneg' (x : Propagation.TVtx) : 0 ≤ staticField x :=
  tsum_nonneg fun m => div_nonneg (paths_nonneg m x) (by positivity)

/-- **The static field is not negative**. -/
theorem staticField_nonneg (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) (x : Propagation.TVtx) :
    0 ≤ staticField x :=
  staticField_nonneg' x

/-! ## 8. The static equation -/

/-- **The static field solves the static equation** `5 φ - Σ_s φ(step s) = unit source`. -/
theorem static_equation (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) (x : Propagation.TVtx) :
    5 * staticField x - Propagation.nbrSum Propagation.tStep staticField x = unitSource x := by
  have hsum := fun z => summable_paths c hc hlow z
  have hs' : Summable fun m : ℕ => paths m x / 5 ^ m := by
    have := (hsum x).mul_left 5
    convert this using 1
    funext m
    rw [pow_succ]
    field_simp
  have e1 : 5 * staticField x = unitSource x + ∑' m : ℕ, paths (m + 1) x / 5 ^ (m + 1) := by
    calc 5 * staticField x = ∑' m : ℕ, paths m x / 5 ^ m := by
          rw [staticField, ← tsum_mul_left]
          refine tsum_congr fun m => ?_
          rw [pow_succ]
          field_simp
      _ = unitSource x + ∑' m : ℕ, paths (m + 1) x / 5 ^ (m + 1) := by
          rw [hs'.tsum_eq_zero_add]
          simp [paths_zero]
  have e2 : Propagation.nbrSum Propagation.tStep staticField x =
      ∑' m : ℕ, paths (m + 1) x / 5 ^ (m + 1) := by
    simp only [Propagation.nbrSum, staticField]
    rw [← Summable.tsum_finsetSum (fun t _ => hsum (Propagation.tStep t x))]
    refine tsum_congr fun m => ?_
    rw [paths_succ, Finset.sum_div]
  rw [e1, e2]
  ring

/-! ## 9. The limit of the fields at `s < 0` -/

/-- **The static field is the limit of the fields at `s < 0`** as `s → 0` from below. -/
theorem tendsto_neumann (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) (x : Propagation.TVtx) :
    Filter.Tendsto (fun s : ℝ => Propagation.neumann Propagation.tStep s unitSource x)
      (nhdsWithin 0 (Set.Iio 0)) (nhds (staticField x)) := by
  have hsum := summable_paths c hc hlow x
  have hab : ∀ m : ℕ, Filter.Tendsto (fun s : ℝ => paths m x / (5 - s) ^ (m + 1))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (paths m x / 5 ^ (m + 1))) := by
    intro m
    have hcont : ContinuousAt (fun s : ℝ => paths m x / (5 - s) ^ (m + 1)) 0 :=
      continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow _) (by norm_num)
    have h : Filter.Tendsto (fun s : ℝ => paths m x / (5 - s) ^ (m + 1)) (nhds 0)
        (nhds (paths m x / 5 ^ (m + 1))) := by
      simpa using hcont.tendsto
    exact h.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0),
      ∀ m : ℕ, ‖paths m x / (5 - s) ^ (m + 1)‖ ≤ paths m x / 5 ^ (m + 1) := by
    filter_upwards [self_mem_nhdsWithin] with s hs m
    have hs' : s < 0 := hs
    have hp := paths_nonneg m x
    have h5 : (5 : ℝ) ^ (m + 1) ≤ (5 - s) ^ (m + 1) := by
      gcongr
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (pow_pos (by linarith) _).le)]
    exact div_le_div_of_nonneg_left hp (by positivity) h5
  exact tendsto_tsum_of_dominated_convergence hsum hab hbound

/-! ## 10. The static field -/

/-- **The static field of a unit source on the transverse graph**: under the lower bound of the symbol, the
sum over the paths converges, it is the integral over the angles on the sheet `0` and the mean of the
neighbours on the sheet `1`, it vanishes off the lattice of one parity and is not negative; it solves the
static equation, and it is the limit of the fields at `s < 0`. -/
theorem static_field (c : ℝ) (hc : 0 < c)
    (hlow : ∀ j : Fin 3, ∀ θ ∈ box j, c * sqNorm θ ≤ symbolD θ) :
    (∀ x : Propagation.TVtx, Summable (fun m : ℕ => paths m x / 5 ^ (m + 1))) ∧
    (∀ (j : Fin 3) (y : Fin 3 → ℤ), OneParity y →
      staticField (y, 0) = 1 / 5 * ((2 * Real.pi ^ 3)⁻¹ *
        ∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) / symbolD θ)) ∧
    (∀ y : Fin 3 → ℤ,
      staticField (y, 1) = 1 / 5 * ∑ s : Fin 5, staticField (y - Propagation.tWz s, 0)) ∧
    (∀ (y : Fin 3 → ℤ) (a : Fin 2), ¬ OneParity y → staticField (y, a) = 0) ∧
    (∀ x : Propagation.TVtx, 0 ≤ staticField x) ∧
    (∀ x : Propagation.TVtx,
      5 * staticField x - Propagation.nbrSum Propagation.tStep staticField x = unitSource x) ∧
    (∀ x : Propagation.TVtx,
      Filter.Tendsto (fun s : ℝ => Propagation.neumann Propagation.tStep s unitSource x)
        (nhdsWithin 0 (Set.Iio 0)) (nhds (staticField x))) :=
  ⟨summable_paths c hc hlow, staticField_sheet_zero c hc hlow, staticField_sheet_one c hc hlow,
    staticField_eq_zero c hc hlow, staticField_nonneg c hc hlow, static_equation c hc hlow,
    tendsto_neumann c hc hlow⟩

end

end ClosedDescription.StaticField
