import Mathlib
import ClosedDescription.Field.Propagation
import ClosedDescription.Field.TransverseSymbol
import ClosedDescription.Field.GaussianKernel
import ClosedDescription.Field.FarFieldIntegral
import ClosedDescription.Field.StaticField

/-!
# The far field of the static field on the transverse graph

Two sources at relative rest are joined by the walk on the transverse graph; the static field `K` of a unit
source at the origin is the sum over the paths, each step weighted by `1/5`. This file joins the bounds of the
symbol of two steps, the integral of `cos(y · θ)/D(θ)` far away against the comparison kernel, the transform of
that kernel, and the static field as an integral over the angles, and states the far field of the static law
with no hypothesis left. `|y|` is the length of the lattice vector `y` in units of half the step.

* The symbol satisfies `D ≥ (16/(75π²))|θ|²` on the domains of the angles; so the static field exists, solves
  the static equation and is the limit of the fields at `s < 0`, with no hypothesis
  (`static_field_unconditional`).
* On the lattice of one parity, `|y| K(y, a) → 1/(4π)` on both sheets. On the sheet `0` the field is
  `(10π³)⁻¹` times the integral of `cos(y · θ)/D` over each of the three domains; for each direction `j`,
  `y_j` times the difference of that integral to the transform of the comparison kernel tends to zero;
  `|y| ≤ Σ_j |y_j|`; and `|y|` times the transform tends to `2π²/κ = 5π²/2` (`κ = 4/5`). On the sheet `1` the
  field is the mean over five neighbours on the sheet `0`, each at most `√3` away (`staticField_far`). Off the
  lattice of one parity the field vanishes, so it tends to zero everywhere (`staticField_tendsto_zero`).
* In the units of the step `e`, the distance is `r = (e/2)|y|` and `r K → e/(8π)`, the constant
  `V_⊥/(2πσ²)/5` of the continuum with `σ² = 2e²/5`, `V_⊥ = e³/2`; the source `2/e` of unit flux has
  `r (2/e) K → 1/(4π)` (`staticField_far_step`, `staticField_far_lattice`).
* A source at any vertex: a translation, and the inversion `(y, a) ↦ (-y, 1 - a)`, carry every step to the same
  step, so the field of a unit source at `x₀` is the static field at the carried vertex (`fieldFrom_carry`); it
  is symmetric in the source and the point, solves the static equation with its source at `x₀`, and has the
  same far field (`fieldFrom_far`).
* The energy of two opposite unit fluxes is `-(2/e)` times the field of the one at the other; at the distance
  `r` it is `-1/(4πr)` in the limit (`work_opposite_fluxes`, `work_far`).
* A function with `5ψ = Σ_s ψ(step s)` at every vertex that tends to zero far away vanishes: at a vertex where it
  is greatest the five neighbours take the same value, and two steps move by `(1, 1, 1)` without bound
  (`harmonic_decay_eq_zero`). Hence the static field is the only solution of the static equation with the unit
  source that tends to zero (`staticField_unique`). `far_field` states the limit, the constants in the units of
  the step and the uniqueness together.

Thing: two sources at relative rest, far apart.
Unknown: the far field of the static law; the energy of two opposite unit fluxes.
Uses: `Propagation` (`TVtx`, `tWz`, `tStep`, `tStep_tStep`, `tStep_translate`, `tStep_invert`, `tStep_two`, `nbrSum`, `neumann`, `iterate_comp`, `iterate_indicator_symm`, `energy`, `work_opposite`, `far_constant`, `unit_flux`, `green_constant`); `TransverseSymbol` (`sqNorm`, `pair`, `box`, `gaussKernel`, `symbolD`, `symbolD'`, `symbolD_lower`, `symbol_hypotheses`); `GaussianKernel` (`gaussKernel_far`); `FarFieldIntegral` (`far_field_integral`); `StaticField` (`origin`, `unitSource`, `paths`, `staticField`, `OneParity`, `static_field`, `staticField_eq_zero'`, `staticField_nonneg'`, `oneParity_sub_tWz`, `tStep_sheet_one`, `fin2_cases`); Mathlib.
Gives: `symbol_lower`, `static_field_unconditional` (1); `difference_to_kernel` (2); `sqrt_le_sum_abs` (3); `staticField_far_sheet_zero` (4); `staticField_far`, `staticField_far_uniform` (5); `staticField_tendsto_zero` (6); `staticField_far_step`, `staticField_far_lattice` (7); `fieldFrom`, `fieldFrom_origin`, `fieldFrom_sheet_zero`, `fieldFrom_sheet_one`, `fieldFrom_symm`, `fieldFrom_equation`, `fieldFrom_far` (8); `work_opposite_fluxes`, `work_far` (9); `harmonic_decay_eq_zero`, `staticField_unique` (10); `far_field` (11).
-/

namespace ClosedDescription.FarField

open ClosedDescription.TransverseSymbol ClosedDescription.StaticField
open MeasureTheory

noncomputable section

/-! ## 1. The lower bound of the symbol, and the static field with no hypothesis -/

/-- The constant of the lower bound of the symbol is positive. -/
theorem symbol_lower_pos : (0 : ℝ) < 16 / (75 * Real.pi ^ 2) := by positivity

/-- **The lower bound of the symbol on the domains of the angles**: `D ≥ (16/(75π²))|θ|²` on `box j`. -/
theorem symbol_lower : ∀ j : Fin 3, ∀ θ ∈ box j, 16 / (75 * Real.pi ^ 2) * sqNorm θ ≤ symbolD θ :=
  fun j θ hθ => symbolD_lower j θ hθ

/-- **The static field of a unit source, with no hypothesis**: the sum over the paths converges, it is the
integral over the angles on the sheet `0` and the mean of the neighbours on the sheet `1`, it vanishes off the
lattice of one parity and is not negative; it solves the static equation, and it is the limit of the fields at
`s < 0`. -/
theorem static_field_unconditional :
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
  static_field _ symbol_lower_pos symbol_lower

/-! ## 2. The integral over a domain against the transform of the comparison kernel -/

/-- **`y_j` times the difference of the integral over `box j` to the transform of the comparison kernel tends
to zero**, with `κ = 4/5`. -/
theorem difference_to_kernel (j : Fin 3) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |(y j : ℝ) * ((∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) / symbolD θ) -
        ∫ θ : Fin 3 → ℝ, Real.cos (pair (fun i => (y i : ℝ)) θ) * gaussKernel (4 / 5) θ)| < ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := symbol_hypotheses j
  exact FarFieldIntegral.far_field_integral j (4 / 5) (16 / (75 * Real.pi ^ 2)) (13 / 25) (68 / 25)
    (by norm_num) symbol_lower_pos symbolD (symbolD' j) h1 h2 h3 h4 h5 h6 h7

/-! ## 3. The length and the components -/

/-- **The length of an integer vector is at most the sum of the moduli of its components.** -/
theorem sqrt_le_sum_abs (y : Fin 3 → ℤ) :
    Real.sqrt (∑ i, (y i : ℝ) ^ 2) ≤ ∑ i, |(y i : ℝ)| := by
  have h0 : 0 ≤ ∑ i, |(y i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : ∑ i, (y i : ℝ) ^ 2 ≤ (∑ i, |(y i : ℝ)|) ^ 2 := by
    simp only [Fin.sum_univ_three]
    have a0 := abs_nonneg (y 0 : ℝ)
    have a1 := abs_nonneg (y 1 : ℝ)
    have a2 := abs_nonneg (y 2 : ℝ)
    have s0 := sq_abs (y 0 : ℝ)
    have s1 := sq_abs (y 1 : ℝ)
    have s2 := sq_abs (y 2 : ℝ)
    nlinarith [mul_nonneg a0 a1, mul_nonneg a1 a2, mul_nonneg a0 a2]
  calc Real.sqrt (∑ i, (y i : ℝ) ^ 2) ≤ Real.sqrt ((∑ i, |(y i : ℝ)|) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ∑ i, |(y i : ℝ)| := Real.sqrt_sq h0

/-! ## 4. The far field on the sheet `0` -/

/-- On the lattice of one parity the integral over each domain is `10π³` times the static field. -/
theorem sheet_zero_integral (j : Fin 3) (y : Fin 3 → ℤ) (hy : OneParity y) :
    (∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) / symbolD θ) =
      10 * Real.pi ^ 3 * staticField (y, 0) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [static_field_unconditional.2.1 j y hy]
  field_simp
  try ring

/-- The algebra of the limit on the sheet `0`: from the three components and the transform of the kernel. -/
theorem far_algebra {s k J y0 y1 y2 ε : ℝ} (hs : 0 ≤ s) (hsum : s ≤ |y0| + |y1| + |y2|)
    (h0 : |y0 * (10 * Real.pi ^ 3 * k - J)| < ε) (h1 : |y1 * (10 * Real.pi ^ 3 * k - J)| < ε)
    (h2 : |y2 * (10 * Real.pi ^ 3 * k - J)| < ε) (h3 : |s * J - 2 * Real.pi ^ 2 / (4 / 5)| < ε) :
    |s * k - 1 / (4 * Real.pi)| < ε := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) h0
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hP : 0 < 10 * Real.pi ^ 3 := by positivity
  have hP4 : 4 ≤ 10 * Real.pi ^ 3 := by
    have h27 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 3
    norm_num at h27
    linarith
  have hA0 : 0 ≤ |10 * Real.pi ^ 3 * k - J| := abs_nonneg _
  rw [abs_mul] at h0 h1 h2
  have hsA : s * |10 * Real.pi ^ 3 * k - J| < 3 * ε := by
    calc s * |10 * Real.pi ^ 3 * k - J| ≤ (|y0| + |y1| + |y2|) * |10 * Real.pi ^ 3 * k - J| :=
          mul_le_mul_of_nonneg_right hsum hA0
      _ < 3 * ε := by linarith
  have hsA' : |s * (10 * Real.pi ^ 3 * k - J)| < 3 * ε := by
    rw [abs_mul, abs_of_nonneg hs]
    exact hsA
  have key : s * k - 1 / (4 * Real.pi) =
      (s * (10 * Real.pi ^ 3 * k - J) + (s * J - 2 * Real.pi ^ 2 / (4 / 5))) / (10 * Real.pi ^ 3) := by
    field_simp
    try ring
  rw [key, abs_div, abs_of_pos hP, div_lt_iff₀ hP]
  have hεP : ε * 4 ≤ ε * (10 * Real.pi ^ 3) := mul_le_mul_of_nonneg_left hP4 hε.le
  obtain ⟨a1, a2⟩ := abs_lt.1 hsA'
  obtain ⟨b1, b2⟩ := abs_lt.1 h3
  rw [abs_lt]
  constructor <;> linarith

/-- **The far field on the sheet `0`**: `|y| K(y, 0) → 1/(4π)` on the lattice of one parity. -/
theorem staticField_far_sheet_zero :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, 0) - 1 / (4 * Real.pi)| < ε := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := difference_to_kernel 0 ε hε
  obtain ⟨R1, hR1⟩ := difference_to_kernel 1 ε hε
  obtain ⟨R2, hR2⟩ := difference_to_kernel 2 ε hε
  obtain ⟨R3, hR3⟩ := GaussianKernel.gaussKernel_far (κ := 4 / 5) (by norm_num) ε hε
  refine ⟨max (max R0 R1) (max R2 R3), fun y hy hR => ?_⟩
  have hR0' : R0 ≤ ∑ i, (y i : ℝ) ^ 2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR1' : R1 ≤ ∑ i, (y i : ℝ) ^ 2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR2' : R2 ≤ ∑ i, (y i : ℝ) ^ 2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR3' : R3 ≤ ∑ i, (y i : ℝ) ^ 2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have h0 : |(y 0 : ℝ) * (10 * Real.pi ^ 3 * staticField (y, 0) -
      ∫ θ : Fin 3 → ℝ, Real.cos (pair (fun i => (y i : ℝ)) θ) * gaussKernel (4 / 5) θ)| < ε := by
    have h := hR0 y hR0'
    rwa [sheet_zero_integral 0 y hy] at h
  have h1 : |(y 1 : ℝ) * (10 * Real.pi ^ 3 * staticField (y, 0) -
      ∫ θ : Fin 3 → ℝ, Real.cos (pair (fun i => (y i : ℝ)) θ) * gaussKernel (4 / 5) θ)| < ε := by
    have h := hR1 y hR1'
    rwa [sheet_zero_integral 1 y hy] at h
  have h2 : |(y 2 : ℝ) * (10 * Real.pi ^ 3 * staticField (y, 0) -
      ∫ θ : Fin 3 → ℝ, Real.cos (pair (fun i => (y i : ℝ)) θ) * gaussKernel (4 / 5) θ)| < ε := by
    have h := hR2 y hR2'
    rwa [sheet_zero_integral 2 y hy] at h
  have h3 : |Real.sqrt (∑ i, (y i : ℝ) ^ 2) *
      (∫ θ : Fin 3 → ℝ, Real.cos (pair (fun i => (y i : ℝ)) θ) * gaussKernel (4 / 5) θ) -
      2 * Real.pi ^ 2 / (4 / 5)| < ε := hR3 (fun i => (y i : ℝ)) hR3'
  have hsum : Real.sqrt (∑ i, (y i : ℝ) ^ 2) ≤ |(y 0 : ℝ)| + |(y 1 : ℝ)| + |(y 2 : ℝ)| :=
    le_of_le_of_eq (sqrt_le_sum_abs y) (Fin.sum_univ_three _)
  exact far_algebra (Real.sqrt_nonneg _) hsum h0 h1 h2 h3

/-! ## 5. The far field on both sheets -/

/-- `(t_s)_i² ≤ 1` for the five steps. -/
theorem tWz_sq_le (s : Fin 5) (i : Fin 3) : ((Propagation.tWz s i : ℤ) : ℝ) ^ 2 ≤ 1 := by
  have h : ∀ s : Fin 5, ∀ i : Fin 3, Propagation.tWz s i ^ 2 ≤ 1 := by decide +kernel
  exact_mod_cast h s i

/-- The length of a step is at most `2` (it is `0` or `√3`). -/
theorem sqrt_tWz_le (s : Fin 5) : Real.sqrt (∑ i, ((Propagation.tWz s i : ℤ) : ℝ) ^ 2) ≤ 2 := by
  have h : ∑ i, ((Propagation.tWz s i : ℤ) : ℝ) ^ 2 ≤ 2 ^ 2 := by
    rw [Fin.sum_univ_three]
    linarith [tWz_sq_le s 0, tWz_sq_le s 1, tWz_sq_le s 2]
  calc Real.sqrt (∑ i, ((Propagation.tWz s i : ℤ) : ℝ) ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt h
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- **The triangle inequality for the length of vectors of three reals.** -/
theorem sqrt_sum_sq_le {u v w : Fin 3 → ℝ} (h : ∀ i, w i = u i + v i) :
    Real.sqrt (∑ i, w i ^ 2) ≤ Real.sqrt (∑ i, u i ^ 2) + Real.sqrt (∑ i, v i ^ 2) := by
  have hU := Real.sqrt_nonneg (∑ i, u i ^ 2)
  have hV := Real.sqrt_nonneg (∑ i, v i ^ 2)
  have hU2 : Real.sqrt (∑ i, u i ^ 2) ^ 2 = ∑ i, u i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
  have hV2 : Real.sqrt (∑ i, v i ^ 2) ^ 2 = ∑ i, v i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))
  have hW : ∑ i, w i ^ 2 = (∑ i, u i ^ 2) + 2 * (∑ i, u i * v i) + ∑ i, v i ^ 2 := by
    simp only [h, Fin.sum_univ_three]
    ring
  have hcs : (∑ i, u i * v i) ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (u 1 * v 2 - u 2 * v 1)]
  have hPQ : 0 ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := mul_nonneg hU hV
  have hle : ∑ i, u i * v i ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
    have h2 : (∑ i, u i * v i) ^ 2 ≤ (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2)) ^ 2 := by
      rw [mul_pow, hU2, hV2]
      exact hcs
    nlinarith
  have hsq : ∑ i, w i ^ 2 ≤ (Real.sqrt (∑ i, u i ^ 2) + Real.sqrt (∑ i, v i ^ 2)) ^ 2 := by
    rw [hW]
    nlinarith
  calc Real.sqrt (∑ i, w i ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i, u i ^ 2) + Real.sqrt (∑ i, v i ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i, u i ^ 2) + Real.sqrt (∑ i, v i ^ 2) := Real.sqrt_sq (add_nonneg hU hV)

/-- **A neighbour on the sheet `0` is at most `2` farther or nearer**: `| |y| - |y - t_s| | ≤ 2`. -/
theorem sqrt_sub_tWz_le (y : Fin 3 → ℤ) (s : Fin 5) :
    |Real.sqrt (∑ i, (y i : ℝ) ^ 2) - Real.sqrt (∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2)| ≤ 2 := by
  have ht : Real.sqrt (∑ i, ((Propagation.tWz s i : ℤ) : ℝ) ^ 2) ≤ 2 := sqrt_tWz_le s
  have ht' : Real.sqrt (∑ i, (-((Propagation.tWz s i : ℤ) : ℝ)) ^ 2) ≤ 2 := by
    simpa only [neg_sq] using ht
  have m1 : Real.sqrt (∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2) ≤
      Real.sqrt (∑ i, (y i : ℝ) ^ 2) + Real.sqrt (∑ i, (-((Propagation.tWz s i : ℤ) : ℝ)) ^ 2) :=
    sqrt_sum_sq_le fun i => by rw [Pi.sub_apply, Int.cast_sub, sub_eq_add_neg]
  have m2 : Real.sqrt (∑ i, (y i : ℝ) ^ 2) ≤
      Real.sqrt (∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2) +
        Real.sqrt (∑ i, ((Propagation.tWz s i : ℤ) : ℝ) ^ 2) :=
    sqrt_sum_sq_le fun i => by rw [Pi.sub_apply, Int.cast_sub, sub_add_cancel]
  rw [abs_le]
  constructor <;> linarith

/-- The algebra of the limit on the sheet `1`, for one neighbour. -/
theorem sheet_one_algebra {a b k L ε : ℝ} (hk : 0 ≤ k) (hb0 : 0 ≤ b) (hab : |a - b| ≤ 2)
    (hb : 4 * (L + ε / 2) ≤ b * ε) (hF : |b * k - L| < ε / 2) : |a * k - L| < ε := by
  obtain ⟨f1, f2⟩ := abs_lt.1 hF
  have hk4 : k < ε / 4 := by
    by_contra hcon
    have hk' : ε / 4 ≤ k := not_lt.1 hcon
    have h1 : b * (ε / 4) ≤ b * k := mul_le_mul_of_nonneg_left hk' hb0
    linarith
  have h1 : |(a - b) * k| ≤ 2 * k := by
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_right hab hk
  obtain ⟨g1, g2⟩ := abs_le.1 h1
  have e2 : a * k - L = (a - b) * k + (b * k - L) := by ring
  rw [e2, abs_lt]
  constructor <;> linarith

/-- **The far field on the sheet `1`**: `|y| K(y, 1) → 1/(4π)` on the lattice of one parity. -/
theorem staticField_far_sheet_one :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, 1) - 1 / (4 * Real.pi)| < ε := by
  intro ε hε
  obtain ⟨R4, hR4⟩ := staticField_far_sheet_zero (ε / 2) (by positivity)
  obtain ⟨B, hB1, hBR, hBc⟩ : ∃ B : ℝ, 1 ≤ B ∧ R4 ≤ B ∧ 4 * (1 / (4 * Real.pi) + ε / 2) ≤ B * ε := by
    refine ⟨max (max R4 1) (4 * (1 / (4 * Real.pi) + ε / 2) / ε),
      le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
    have h := mul_le_mul_of_nonneg_right
      (le_max_right (max R4 1) (4 * (1 / (4 * Real.pi) + ε / 2) / ε)) hε.le
    have e : 4 * (1 / (4 * Real.pi) + ε / 2) / ε * ε = 4 * (1 / (4 * Real.pi) + ε / 2) :=
      div_mul_cancel₀ _ hε.ne'
    rw [e] at h
    exact h
  refine ⟨(B + 2) ^ 2, fun y hy hR => ?_⟩
  have ha : B + 2 ≤ Real.sqrt (∑ i, (y i : ℝ) ^ 2) := by
    calc B + 2 = Real.sqrt ((B + 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (∑ i, (y i : ℝ) ^ 2) := Real.sqrt_le_sqrt hR
  have hs : ∀ s : Fin 5,
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y - Propagation.tWz s, 0) - 1 / (4 * Real.pi)| < ε := by
    intro s
    have hab := sqrt_sub_tWz_le y s
    have hb : B ≤ Real.sqrt (∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2) := by
      have := (abs_le.1 hab).2
      linarith
    have hsq : Real.sqrt (∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2) ^ 2 =
        ∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hb1 : 1 ≤ Real.sqrt (∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2) := le_trans hB1 hb
    have hbb : Real.sqrt (∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2) ≤
        Real.sqrt (∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2) ^ 2 := by nlinarith
    have hz2 : R4 ≤ ∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2 := by linarith
    have hF := hR4 (y - Propagation.tWz s) ((oneParity_sub_tWz y s).2 hy) hz2
    have hbε : 4 * (1 / (4 * Real.pi) + ε / 2) ≤
        Real.sqrt (∑ i, ((y - Propagation.tWz s) i : ℝ) ^ 2) * ε :=
      le_trans hBc (mul_le_mul_of_nonneg_right hb hε.le)
    exact sheet_one_algebra (staticField_nonneg' _) (Real.sqrt_nonneg _) hab hbε hF
  rw [static_field_unconditional.2.2.1 y, Fin.sum_univ_five]
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  rw [abs_lt] at h0 h1 h2 h3 h4 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **The far field on both sheets, with one radius for both.** -/
theorem staticField_far_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - 1 / (4 * Real.pi)| < ε := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := staticField_far_sheet_zero ε hε
  obtain ⟨R1, hR1⟩ := staticField_far_sheet_one ε hε
  refine ⟨max R0 R1, fun y a hy hR => ?_⟩
  rcases fin2_cases a with rfl | rfl
  · exact hR0 y hy (le_trans (le_max_left _ _) hR)
  · exact hR1 y hy (le_trans (le_max_right _ _) hR)

/-- **The far field of the static law**: `|y| K(y, a) → 1/(4π)` on both sheets of the lattice of one parity. -/
theorem staticField_far :
    ∀ a : Fin 2, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - 1 / (4 * Real.pi)| < ε := by
  intro a ε hε
  obtain ⟨R, hR⟩ := staticField_far_uniform ε hε
  exact ⟨R, fun y hy h => hR y a hy h⟩

/-! ## 6. The field tends to zero -/

/-- **The static field tends to zero far away**, on both sheets (off the lattice of one parity it vanishes). -/
theorem staticField_tendsto_zero :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |staticField (y, a)| < ε := by
  intro ε hε
  obtain ⟨R1, hR1⟩ := staticField_far_uniform 1 one_pos
  obtain ⟨c, hc0, hce⟩ : ∃ c : ℝ, 0 < c ∧ c * ε = 1 / (4 * Real.pi) + 1 := by
    refine ⟨(1 / (4 * Real.pi) + 1) / ε, by positivity, div_mul_cancel₀ _ hε.ne'⟩
  refine ⟨max R1 ((c + 1) ^ 2), fun y a hR => ?_⟩
  have hk0 : 0 ≤ staticField (y, a) := staticField_nonneg' _
  rw [abs_of_nonneg hk0]
  by_cases hy : OneParity y
  · have h1 := hR1 y a hy (le_trans (le_max_left _ _) hR)
    have hs : c + 1 ≤ Real.sqrt (∑ i, (y i : ℝ) ^ 2) := by
      calc c + 1 = Real.sqrt ((c + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (∑ i, (y i : ℝ) ^ 2) := Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hR)
    have h2 : Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) < 1 / (4 * Real.pi) + 1 := by
      linarith [(abs_lt.1 h1).2]
    by_contra hcon
    have hk : ε ≤ staticField (y, a) := not_lt.1 hcon
    have h3 : (c + 1) * ε ≤ Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) :=
      mul_le_mul hs hk hε.le (Real.sqrt_nonneg _)
    nlinarith
  · rw [staticField_eq_zero' y a hy]
    exact hε

/-! ## 7. In the units of the step -/

/-- **The far field in the units of the step `e`**: with the distance `r = (e/2)|y|`, `r K(y, a) → e/(8π)`;
for the source `2/e` of unit flux, `r (2/e) K(y, a) → 1/(4π)`. -/
theorem staticField_far_step (e : ℝ) (he : 0 < e) (a : Fin 2) :
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - e / (8 * Real.pi)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (2 / e * staticField (y, a)) - 1 / (4 * Real.pi)| < ε) := by
  have he' : e ≠ 0 := he.ne'
  constructor
  · intro ε hε
    obtain ⟨R, hR⟩ := staticField_far a (2 * ε / e) (by positivity)
    refine ⟨R, fun y hy h => ?_⟩
    have h1 := hR y hy h
    have key : e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - e / (8 * Real.pi) =
        e / 2 * (Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - 1 / (4 * Real.pi)) := by
      ring
    rw [key, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < e / 2)]
    calc e / 2 * |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - 1 / (4 * Real.pi)|
        < e / 2 * (2 * ε / e) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := by field_simp
  · intro ε hε
    obtain ⟨R, hR⟩ := staticField_far a ε hε
    refine ⟨R, fun y hy h => ?_⟩
    have hu : e * (2 / e) / 2 = 1 := (Propagation.unit_flux he' 0).2
    have key : e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (2 / e * staticField (y, a)) =
        e * (2 / e) / 2 * (Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a)) := by
      ring
    rw [key, hu, one_mul]
    exact hR y hy h

/-- **The constant of the far field is the one of the continuum**: `r K(y, a) → V_⊥/(2πσ²)/5` with
`σ² = 2e²/5` and `V_⊥ = e³/2`. -/
theorem staticField_far_lattice (e : ℝ) (he : 0 < e) (a : Fin 2) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) -
        (e ^ 3 / 2) / (2 * Real.pi * (2 / 5 * e ^ 2)) / 5| < ε := by
  have hc := Propagation.far_constant he.ne'
  rw [hc.1, hc.2]
  exact (staticField_far_step e he a).1

/-! ## 8. A source at any vertex -/

/-- **The field of a unit source at the vertex `x₀`**: the sum over the paths from `x₀`, each step weighted by
`1/5`. -/
def fieldFrom (x₀ x : Propagation.TVtx) : ℝ :=
  ∑' m : ℕ, (Propagation.nbrSum Propagation.tStep)^[m] (fun z => if z = x₀ then 1 else 0) x / 5 ^ (m + 1)

/-- **The field of the unit source at the origin is the static field.** -/
theorem fieldFrom_origin (x : Propagation.TVtx) : fieldFrom origin x = staticField x := rfl

/-- A map of the vertices that carries every step to the same step carries the paths from a source to the
paths from its image. -/
theorem iterate_indicator_map (g : Propagation.TVtx → Propagation.TVtx) (hg : Function.Injective g)
    (hcomm : ∀ s x, g (Propagation.tStep s x) = Propagation.tStep s (g x)) (m : ℕ)
    (x₀ x : Propagation.TVtx) :
    (Propagation.nbrSum Propagation.tStep)^[m] (fun z => if z = g x₀ then (1 : ℝ) else 0) (g x) =
      (Propagation.nbrSum Propagation.tStep)^[m] (fun z => if z = x₀ then (1 : ℝ) else 0) x := by
  have e : (fun z => if z = g x₀ then (1 : ℝ) else 0) ∘ g = fun z => if z = x₀ then (1 : ℝ) else 0 := by
    funext z
    simp only [Function.comp_apply]
    by_cases hz : z = x₀
    · simp [hz]
    · have hgz : g z ≠ g x₀ := fun h => hz (hg h)
      simp [hz, hgz]
  have h := congrFun (Propagation.iterate_comp Propagation.tStep Propagation.tStep g hcomm
    (fun z => if z = g x₀ then (1 : ℝ) else 0) m) x
  rw [e] at h
  exact h.symm

/-- **A map of the vertices that carries every step to the same step carries the field of a source to the
field of its image.** -/
theorem fieldFrom_map (g : Propagation.TVtx → Propagation.TVtx) (hg : Function.Injective g)
    (hcomm : ∀ s x, g (Propagation.tStep s x) = Propagation.tStep s (g x)) (x₀ x : Propagation.TVtx) :
    fieldFrom (g x₀) (g x) = fieldFrom x₀ x := by
  unfold fieldFrom
  exact tsum_congr fun m => by rw [iterate_indicator_map g hg hcomm m x₀ x]

/-- The map that carries the origin to `x₀` and every step to the same step: the translation by `x₀.1` if `x₀`
is on the sheet `0`; the inversion `(y, a) ↦ (-y, 1 - a)` followed by the translation if it is on the
sheet `1`. -/
def carry (x₀ x : Propagation.TVtx) : Propagation.TVtx :=
  if x₀.2 = 0 then (x.1 + x₀.1, x.2) else (x₀.1 - x.1, 1 - x.2)

theorem carry_origin (x₀ : Propagation.TVtx) : carry x₀ origin = x₀ := by
  obtain ⟨y₀, b₀⟩ := x₀
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases fin2_cases b₀ with rfl | rfl
  · simp [carry, origin]
  · simp [carry, origin, h10]

theorem carry_injective (x₀ : Propagation.TVtx) : Function.Injective (carry x₀) := by
  intro x x' h
  unfold carry at h
  by_cases h0 : x₀.2 = 0
  · rw [ite_eq_left h0, ite_eq_left h0] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_cancel h1) h2
  · rw [ite_eq_right h0, ite_eq_right h0] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (sub_right_injective h1) (sub_right_injective h2)

theorem carry_surjective (x₀ : Propagation.TVtx) : Function.Surjective (carry x₀) := by
  intro x
  by_cases h0 : x₀.2 = 0
  · refine ⟨(x.1 - x₀.1, x.2), ?_⟩
    rw [carry, ite_eq_left h0]
    simp
  · refine ⟨(x₀.1 - x.1, 1 - x.2), ?_⟩
    rw [carry, ite_eq_right h0]
    simp

/-- **The carrying map commutes with every step** (`tStep_translate`, `tStep_invert`). -/
theorem carry_tStep (x₀ : Propagation.TVtx) (s : Fin 5) (x : Propagation.TVtx) :
    carry x₀ (Propagation.tStep s x) = Propagation.tStep s (carry x₀ x) := by
  obtain ⟨y, a⟩ := x
  unfold carry
  by_cases h0 : x₀.2 = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact (Propagation.tStep_translate s y x₀.1 a).symm
  · rw [ite_eq_right h0, ite_eq_right h0]
    have h1 := Propagation.tStep_translate s (-y) x₀.1 (1 - a)
    rw [Propagation.tStep_invert] at h1
    have e : -y + x₀.1 = x₀.1 - y := by abel
    rw [e] at h1
    rw [h1]
    refine Prod.ext ?_ rfl
    show x₀.1 - (Propagation.tStep s (y, a)).1 = -(Propagation.tStep s (y, a)).1 + x₀.1
    abel

/-- **The field of a unit source at `x₀` is the static field at the carried vertex.** -/
theorem fieldFrom_carry (x₀ w : Propagation.TVtx) : fieldFrom x₀ (carry x₀ w) = staticField w := by
  have h := fieldFrom_map (carry x₀) (carry_injective x₀) (fun s x => carry_tStep x₀ s x) origin w
  rw [carry_origin] at h
  rw [h, fieldFrom_origin]

/-- **A source on the sheet `0`**: the field is the static field translated. -/
theorem fieldFrom_sheet_zero (y₀ y : Fin 3 → ℤ) (a : Fin 2) :
    fieldFrom (y₀, 0) (y, a) = staticField (y - y₀, a) := by
  have h : carry (y₀, 0) (y - y₀, a) = (y, a) := by
    simp [carry]
  rw [← h, fieldFrom_carry]

/-- **A source on the sheet `1`**: the field is the static field at the inverted vertex,
`K(y₀ - y, 1 - a)`. -/
theorem fieldFrom_sheet_one (y₀ y : Fin 3 → ℤ) (a : Fin 2) :
    fieldFrom (y₀, 1) (y, a) = staticField (y₀ - y, 1 - a) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h : carry (y₀, 1) (y₀ - y, 1 - a) = (y, a) := by
    simp [carry, h10]
  rw [← h, fieldFrom_carry]

/-- **The field is symmetric in the source and the point** (`iterate_indicator_symm`). -/
theorem fieldFrom_symm (x₀ x : Propagation.TVtx) : fieldFrom x₀ x = fieldFrom x x₀ := by
  unfold fieldFrom
  exact tsum_congr fun m => by
    rw [Propagation.iterate_indicator_symm Propagation.tStep Propagation.tStep_tStep m x x₀]

/-- **The field of a unit source at `x₀` solves the static equation with its source at `x₀`.** -/
theorem fieldFrom_equation (x₀ x : Propagation.TVtx) :
    5 * fieldFrom x₀ x - Propagation.nbrSum Propagation.tStep (fieldFrom x₀) x =
      if x = x₀ then 1 else 0 := by
  obtain ⟨w, rfl⟩ := carry_surjective x₀ x
  have h2 : Propagation.nbrSum Propagation.tStep (fieldFrom x₀) (carry x₀ w) =
      Propagation.nbrSum Propagation.tStep staticField w := by
    unfold Propagation.nbrSum
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← carry_tStep, fieldFrom_carry]
  rw [fieldFrom_carry, h2, static_field_unconditional.2.2.2.2.2.1 w, unitSource_apply]
  have e : carry x₀ w = x₀ ↔ w = origin := by
    constructor
    · intro h
      apply carry_injective x₀
      rw [h, carry_origin]
    · rintro rfl
      exact carry_origin x₀
  by_cases hw : w = origin
  · subst hw
    simp [carry_origin]
  · have hc : carry x₀ w ≠ x₀ := fun h => hw (e.1 h)
    simp [hw, hc]

/-- The lattice of one parity is kept by `y ↦ -y`. -/
theorem oneParity_neg_sub (y y₀ : Fin 3 → ℤ) : OneParity (y₀ - y) ↔ OneParity (y - y₀) := by
  simp only [OneParity, Pi.sub_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

theorem fieldFrom_far_aux (y₀ : Fin 3 → ℤ) (b₀ : Fin 2) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity (y - y₀) →
      R ≤ ∑ i, ((y i : ℝ) - (y₀ i : ℝ)) ^ 2 →
      |Real.sqrt (∑ i, ((y i : ℝ) - (y₀ i : ℝ)) ^ 2) * fieldFrom (y₀, b₀) (y, a) - 1 / (4 * Real.pi)| < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := staticField_far_uniform ε hε
  refine ⟨R, fun y a hy hRy => ?_⟩
  rcases fin2_cases b₀ with rfl | rfl
  · have e : ∑ i, ((y i : ℝ) - (y₀ i : ℝ)) ^ 2 = ∑ i, (((y - y₀) i : ℤ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, Int.cast_sub]
    rw [fieldFrom_sheet_zero, e]
    rw [e] at hRy
    exact hR (y - y₀) a hy hRy
  · have e : ∑ i, ((y i : ℝ) - (y₀ i : ℝ)) ^ 2 = ∑ i, (((y₀ - y) i : ℤ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        rw [Pi.sub_apply, Int.cast_sub]
        ring
    rw [fieldFrom_sheet_one, e]
    rw [e] at hRy
    exact hR (y₀ - y) (1 - a) ((oneParity_neg_sub y y₀).2 hy) hRy

/-- **The far field of a unit source at any vertex `x₀`**: `|y - y₀| φ_{x₀}(y, a) → 1/(4π)` on the lattice of
one parity around `y₀`, on both sheets. -/
theorem fieldFrom_far (x₀ : Propagation.TVtx) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), OneParity (y - x₀.1) →
      R ≤ ∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2 →
      |Real.sqrt (∑ i, ((y i : ℝ) - (x₀.1 i : ℝ)) ^ 2) * fieldFrom x₀ (y, a) - 1 / (4 * Real.pi)| < ε :=
  fieldFrom_far_aux x₀.1 x₀.2

/-! ## 9. The energy of two opposite unit fluxes -/

/-- **The work of two opposite unit fluxes**: with the charges `±1` at `v x₁`, `v x₂` (the sources `±(2/e) δ`),
the energy beyond what each has alone is `-(2/e)` times the field of the one at the other. -/
theorem work_opposite_fluxes {X : Type*} [Fintype X] [DecidableEq X] (v : X → Propagation.TVtx) (e : ℝ)
    (x₁ x₂ : X) :
    Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e (Pi.single x₁ 1 + -Pi.single x₂ 1) -
        Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e (Pi.single x₁ 1) -
        Propagation.energy (Matrix.of fun x x' => fieldFrom (v x) (v x')) e (-Pi.single x₂ 1) =
      -(2 / e) * fieldFrom (v x₁) (v x₂) := by
  have hK : Matrix.transpose (Matrix.of fun x x' => fieldFrom (v x) (v x')) =
      Matrix.of fun x x' => fieldFrom (v x) (v x') := by
    ext i k
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact fieldFrom_symm (v k) (v i)
  rw [Propagation.work_opposite _ hK e x₁ x₂, Matrix.of_apply]

/-- **The work of two opposite unit fluxes far apart**: at the distance `r = (e/2)|y|` it is `-1/(4πr)` in the
limit. -/
theorem work_far (e : ℝ) (he : 0 < e) (a : Fin 2) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (-(2 / e) * fieldFrom origin (y, a)) -
        -(1 / (4 * Real.pi))| < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := (staticField_far_step e he a).1 (e / 2 * ε) (by positivity)
  refine ⟨R, fun y hy h => ?_⟩
  have h1 := hR y hy h
  have hg := (Propagation.green_constant he.ne').2
  rw [fieldFrom_origin, ← hg]
  have key : e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (-(2 / e) * staticField (y, a)) -
      -(2 / e) * (e / (8 * Real.pi)) =
      -(2 / e) * (e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - e / (8 * Real.pi)) := by
    ring
  rw [key, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / e)]
  calc 2 / e * |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - e / (8 * Real.pi)|
      < 2 / e * (e / 2 * ε) := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = ε := by field_simp

/-! ## 10. The decaying solution is the only one -/

/-- `|n| ≤ n²` for an integer `n`. -/
theorem abs_le_sq_int (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases lt_trichotomy n 0 with h | h | h
  · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]
    nlinarith
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    rw [abs_of_pos (by linarith)]
    nlinarith

theorem tWz_zero : Propagation.tWz 0 = 0 := by
  ext i
  simp [Propagation.tWz]

theorem tWz_one_zero : Propagation.tWz 1 0 = 1 := by
  simp [Propagation.tWz]

/-- **The maximum principle**: a function with `5ψ = Σ_s ψ(step s)` at every vertex that tends to zero far away
is nowhere positive. At a vertex where it is greatest the five neighbours take the same value; two steps move
`(z, 0)` to `(z + (1, 1, 1), 0)`, so that value is taken arbitrarily far away. -/
theorem nonpos_of_harmonic (ψ : Propagation.TVtx → ℝ)
    (hψ : ∀ x, 5 * ψ x = Propagation.nbrSum Propagation.tStep ψ x)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2),
      R ≤ ∑ i, (y i : ℝ) ^ 2 → |ψ (y, a)| < ε)
    (x₀ : Propagation.TVtx) : ψ x₀ ≤ 0 := by
  by_contra hcon
  have hpos : 0 < ψ x₀ := not_le.1 hcon
  obtain ⟨R, hR⟩ := hdec (ψ x₀) hpos
  obtain ⟨N, hN⟩ := exists_nat_ge R
  -- the vertices where `ψ ≥ ψ x₀` lie in a finite box
  have hB : ∀ x : Propagation.TVtx, ψ x₀ ≤ ψ x →
      x ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.univ : Finset (Fin 2)) := by
    rintro ⟨y, a⟩ hx
    have hlt : ∑ i, (y i : ℝ) ^ 2 < R := by
      by_contra h
      have h1 := hR y a (not_lt.1 h)
      have h2 := le_abs_self (ψ (y, a))
      linarith
    have hc : ∀ i, -(N : ℤ) ≤ y i ∧ y i ≤ N := by
      intro i
      have h1 : |(y i : ℝ)| ≤ (y i : ℝ) ^ 2 := abs_le_sq_int (y i)
      have h2 : (y i : ℝ) ^ 2 ≤ ∑ j, (y j : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j => (y j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h3 : |(y i : ℝ)| ≤ (N : ℝ) := by linarith
      obtain ⟨h5, h6⟩ := abs_le.1 h3
      have h7 : -(N : ℤ) ≤ y i := by exact_mod_cast h5
      have h8 : y i ≤ (N : ℤ) := by exact_mod_cast h6
      exact ⟨h7, h8⟩
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (hc i),
      Finset.mem_univ _⟩
  -- a vertex where `ψ` is greatest
  have hx₀S : x₀ ∈ ((Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N) ×ˢ
      (Finset.univ : Finset (Fin 2))).filter (fun x => ψ x₀ ≤ ψ x) :=
    Finset.mem_filter.2 ⟨hB x₀ le_rfl, le_rfl⟩
  obtain ⟨xm, hxmS, hmax⟩ := Finset.exists_max_image
    (((Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N) ×ˢ
      (Finset.univ : Finset (Fin 2))).filter (fun x => ψ x₀ ≤ ψ x)) ψ ⟨x₀, hx₀S⟩
  have hM0 : ψ x₀ ≤ ψ xm := (Finset.mem_filter.1 hxmS).2
  have hglob : ∀ x, ψ x ≤ ψ xm := by
    intro x
    by_cases hx : ψ x₀ ≤ ψ x
    · exact hmax x (Finset.mem_filter.2 ⟨hB x hx, hx⟩)
    · linarith [not_le.1 hx]
  -- at a greatest vertex the five neighbours take the same value
  have hstep : ∀ x, ψ x = ψ xm → ∀ s, ψ (Propagation.tStep s x) = ψ xm := by
    intro x hx s
    have hsum : ∑ t : Fin 5, (ψ xm - ψ (Propagation.tStep t x)) = 0 := by
      have h5 := hψ x
      rw [hx] at h5
      simp only [Propagation.nbrSum] at h5
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sub_nonneg.2 (hglob _)).1 hsum s
      (Finset.mem_univ s)
    linarith
  -- a greatest vertex on the sheet `0`
  have hw : ∃ w : Fin 3 → ℤ, ψ (w, 0) = ψ xm := by
    obtain ⟨z, b⟩ := xm
    rcases fin2_cases b with rfl | rfl
    · exact ⟨z, rfl⟩
    · refine ⟨z, ?_⟩
      have h1 := hstep (z, 1) rfl 0
      rwa [tStep_sheet_one, tWz_zero, sub_zero] at h1
  obtain ⟨w, hw⟩ := hw
  -- two steps move by `(1, 1, 1)`
  have hfar : ∀ k : ℕ, ψ (w + k • Propagation.tWz 1, 0) = ψ xm := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      have h1 := hstep _ ih 1
      have h2 := hstep _ h1 0
      rw [Propagation.tStep_two, tWz_zero, sub_zero] at h2
      rw [succ_nsmul, ← add_assoc]
      exact h2
  -- far away the value is below `ψ x₀`
  obtain ⟨k, hk⟩ := exists_nat_ge (max R 1 + |(w 0 : ℝ)|)
  have hcoord : (((w + k • Propagation.tWz 1) 0 : ℤ) : ℝ) = (w 0 : ℝ) + (k : ℝ) := by
    rw [Pi.add_apply, Pi.smul_apply, tWz_one_zero, nsmul_eq_mul, mul_one, Int.cast_add, Int.cast_natCast]
  have hbig : R ≤ ∑ i, (((w + k • Propagation.tWz 1) i : ℤ) : ℝ) ^ 2 := by
    have h0 : max R 1 ≤ (((w + k • Propagation.tWz 1) 0 : ℤ) : ℝ) := by
      rw [hcoord]
      have := neg_abs_le (w 0 : ℝ)
      linarith
    have h1 : (((w + k • Propagation.tWz 1) 0 : ℤ) : ℝ) ≤ (((w + k • Propagation.tWz 1) 0 : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (((w + k • Propagation.tWz 1) 0 : ℤ) : ℝ) := le_trans (le_max_right _ _) h0
      nlinarith
    have h2 : (((w + k • Propagation.tWz 1) 0 : ℤ) : ℝ) ^ 2 ≤ ∑ i, (((w + k • Propagation.tWz 1) i : ℤ) : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun i => (((w + k • Propagation.tWz 1) i : ℤ) : ℝ) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
    have h3 := le_max_left R 1
    linarith
  have hlast := hR _ 0 hbig
  rw [hfar k] at hlast
  have habs := le_abs_self (ψ xm)
  linarith

/-- **A function with `5ψ = Σ_s ψ(step s)` at every vertex that tends to zero far away vanishes.** -/
theorem harmonic_decay_eq_zero (ψ : Propagation.TVtx → ℝ)
    (hψ : ∀ x, 5 * ψ x = Propagation.nbrSum Propagation.tStep ψ x)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2),
      R ≤ ∑ i, (y i : ℝ) ^ 2 → |ψ (y, a)| < ε) :
    ψ = 0 := by
  funext x
  have h1 := nonpos_of_harmonic ψ hψ hdec x
  have h2 : -ψ x ≤ 0 := nonpos_of_harmonic (fun z => -ψ z)
    (fun z => by
      have h := hψ z
      simp only [Propagation.nbrSum] at h ⊢
      rw [Finset.sum_neg_distrib]
      linarith)
    (fun ε hε => by
      obtain ⟨R, hR⟩ := hdec ε hε
      exact ⟨R, fun y a h => by simpa only [abs_neg] using hR y a h⟩) x
  simp only [Pi.zero_apply]
  linarith

/-- **The static field is the only solution of the static equation with the unit source that tends to zero.** -/
theorem staticField_unique (φ : Propagation.TVtx → ℝ)
    (hφ : ∀ x, 5 * φ x - Propagation.nbrSum Propagation.tStep φ x = unitSource x)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2),
      R ≤ ∑ i, (y i : ℝ) ^ 2 → |φ (y, a)| < ε) :
    φ = staticField := by
  have h := harmonic_decay_eq_zero (fun x => φ x - staticField x)
    (fun x => by
      have e1 := hφ x
      have e2 := static_field_unconditional.2.2.2.2.2.1 x
      simp only [Propagation.nbrSum] at e1 e2 ⊢
      rw [Finset.sum_sub_distrib]
      linarith)
    (fun ε hε => by
      obtain ⟨R1, hR1⟩ := hdec (ε / 2) (by positivity)
      obtain ⟨R2, hR2⟩ := staticField_tendsto_zero (ε / 2) (by positivity)
      refine ⟨max R1 R2, fun y a hR => ?_⟩
      obtain ⟨p1, p2⟩ := abs_lt.1 (hR1 y a (le_trans (le_max_left _ _) hR))
      obtain ⟨q1, q2⟩ := abs_lt.1 (hR2 y a (le_trans (le_max_right _ _) hR))
      rw [abs_lt]
      constructor <;> linarith)
  funext x
  have h' := congrFun h x
  simp only [Pi.zero_apply] at h'
  linarith

/-! ## 11. The far field -/

/-- **The far field of the static law on the transverse graph**: `|y| K(y, a) → 1/(4π)` on both sheets; in the
units of the step `r K → e/(8π)` and, for the unit flux, `r (2/e) K → 1/(4π)`; a solution of `5ψ = Σ_s ψ(step s)`
that tends to zero vanishes, and the static field is the only solution of the static equation with the unit
source that tends to zero. -/
theorem far_field :
    (∀ a : Fin 2, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - 1 / (4 * Real.pi)| < ε) ∧
    (∀ e : ℝ, 0 < e → ∀ a : Fin 2,
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
        |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * staticField (y, a) - e / (8 * Real.pi)| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, OneParity y → R ≤ ∑ i, (y i : ℝ) ^ 2 →
        |e / 2 * Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (2 / e * staticField (y, a)) - 1 / (4 * Real.pi)| < ε)) ∧
    (∀ ψ : Propagation.TVtx → ℝ, (∀ x, 5 * ψ x = Propagation.nbrSum Propagation.tStep ψ x) →
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), R ≤ ∑ i, (y i : ℝ) ^ 2 → |ψ (y, a)| < ε) →
      ψ = 0) ∧
    (∀ φ : Propagation.TVtx → ℝ,
      (∀ x, 5 * φ x - Propagation.nbrSum Propagation.tStep φ x = unitSource x) →
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), R ≤ ∑ i, (y i : ℝ) ^ 2 → |φ (y, a)| < ε) →
      φ = staticField) :=
  ⟨staticField_far, fun e he a => staticField_far_step e he a,
    fun ψ h1 h2 => harmonic_decay_eq_zero ψ h1 h2, fun φ h1 h2 => staticField_unique φ h1 h2⟩

end

end ClosedDescription.FarField
