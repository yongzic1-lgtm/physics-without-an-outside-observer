import Mathlib
import ClosedDescription.Field.TransverseSymbol

/-!
# The comparison kernel `e^{-κ|θ|²}/(κ|θ|²)` on three angles

The static field of a source on the transverse lattice is an integral over a domain of the angles of
`cos(y · θ)/D(θ)`, and near `θ = 0` the symbol is `D = κ|θ|² + O(|θ|⁴)` with `κ = 4/5`. This file computes
the transform of the comparison kernel `E_κ(θ) = e^{-κ|θ|²}/(κ|θ|²)`, which has the same behaviour at
`θ = 0` and decays fast at large `θ`:

* `1/|θ|²` is integrable on every cube: by the inequality of the three means,
  `1/|θ|² ≤ (1/3) ∏ᵢ |θᵢ|^{-2/3}`, a product of integrable functions of the separate angles; hence `E_κ`
  is integrable on the angles;
* `E_κ(θ) = ∫_1^∞ e^{-tκ|θ|²} dt`, and the transform of a Gaussian is a Gaussian, so the transform of
  `E_κ` at `y` is `∫_1^∞ (π/(κt))^{3/2} e^{-|y|²/(4κt)} dt`;
* with `u = |y|²/(4κt)` this is `(2π^{3/2}/κ) |y|⁻¹ ∫_0^{|y|²/(4κ)} u^{-1/2} e^{-u} du`, and since
  `∫_0^∞ u^{-1/2} e^{-u} du = Γ(1/2) = √π`, `|y|` times the transform tends to `2π²/κ` as `|y|` grows.

The integrals over the angles are with the product of three Lebesgue measures. The quotient by zero is
zero, so `E_κ(0) = 0`; the point `θ = 0` is a null set. The limit is stated with an explicit `ε` and a
radius on `|y|²`.

Thing: the kernel `e^{-κ|θ|²}/(κ|θ|²)` on the angles.
Unknown: its transform at a vector `y`, far away.
Uses: `TransverseSymbol` (`sqNorm`, `pair`, `gaussKernel`); Mathlib.
Gives: `gaussKernel_nonneg`, `gaussKernel_le` (1), `integrableOn_inv_sqNorm` (2),
`integrable_gaussKernel` (3), `gaussKernel_eq_integral` (4), `gauss_transform` (5),
`gaussKernel_transform` (6), `integral_rpow_exp_inv` (7), `sqrt_mul_transform` (8),
`gaussKernel_far` (9), `gaussian_kernel` (10).
-/

namespace ClosedDescription.GaussianKernel

open ClosedDescription.TransverseSymbol
open MeasureTheory Set Filter Topology

noncomputable section

/-! ## The square of the length and the pairing -/

theorem sqNorm_eq (θ : Fin 3 → ℝ) : sqNorm θ = θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 := by
  simp only [sqNorm, Fin.sum_univ_three]

theorem pair_eq (y θ : Fin 3 → ℝ) : pair y θ = y 0 * θ 0 + y 1 * θ 1 + y 2 * θ 2 := by
  simp only [pair, Fin.sum_univ_three]

theorem sqNorm_nonneg (θ : Fin 3 → ℝ) : 0 ≤ sqNorm θ := by
  rw [sqNorm_eq]; positivity

theorem sq_le_sqNorm (θ : Fin 3 → ℝ) (i : Fin 3) : θ i ^ 2 ≤ sqNorm θ :=
  Finset.single_le_sum (f := fun j => θ j ^ 2) (fun j _ => sq_nonneg (θ j)) (Finset.mem_univ i)

theorem sqNorm_pos {θ : Fin 3 → ℝ} (h : sqNorm θ ≠ 0) : 0 < sqNorm θ :=
  lt_of_le_of_ne (sqNorm_nonneg θ) (Ne.symm h)

theorem sqNorm_zero : sqNorm (0 : Fin 3 → ℝ) = 0 := by
  simp [sqNorm]

theorem pair_zero_left (θ : Fin 3 → ℝ) : pair 0 θ = 0 := by
  simp [pair]

theorem continuous_sqNorm : Continuous sqNorm := by
  unfold sqNorm
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)

theorem continuous_pair_left (y : Fin 3 → ℝ) : Continuous (pair y) := by
  unfold pair
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

/-- Almost every vector of three angles has a nonzero angle `i`. -/
theorem ae_ne_zero (i : Fin 3) : ∀ᵐ θ ∂(volume : Measure (Fin 3 → ℝ)), θ i ≠ 0 :=
  Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) i 0

theorem ae_sqNorm_ne_zero : ∀ᵐ θ ∂(volume : Measure (Fin 3 → ℝ)), sqNorm θ ≠ 0 := by
  filter_upwards [ae_ne_zero 0] with θ hθ
  have h1 : 0 < θ 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hθ))
  exact (lt_of_lt_of_le h1 (sq_le_sqNorm θ 0)).ne'

/-! ## 1. The kernel is nonnegative and at most `1/(κ|θ|²)` -/

/-- **1.** The kernel is nonnegative. -/
theorem gaussKernel_nonneg {κ : ℝ} (hκ : 0 < κ) (θ : Fin 3 → ℝ) : 0 ≤ gaussKernel κ θ :=
  div_nonneg (Real.exp_pos _).le (mul_nonneg hκ.le (sqNorm_nonneg θ))

/-- **1.** Away from `θ = 0` the kernel is at most `1/(κ|θ|²)`. -/
theorem gaussKernel_le {κ : ℝ} (hκ : 0 < κ) {θ : Fin 3 → ℝ} (hθ : sqNorm θ ≠ 0) :
    gaussKernel κ θ ≤ 1 / (κ * sqNorm θ) := by
  have hq : 0 < κ * sqNorm θ := mul_pos hκ (sqNorm_pos hθ)
  have h1 : Real.exp (-(κ * sqNorm θ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold gaussKernel
  rw [div_eq_mul_inv, one_div]
  calc Real.exp (-(κ * sqNorm θ)) * (κ * sqNorm θ)⁻¹ ≤ 1 * (κ * sqNorm θ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hq.le)
    _ = (κ * sqNorm θ)⁻¹ := one_mul _

theorem measurable_gaussKernel (κ : ℝ) : Measurable (gaussKernel κ) := by
  have hS : Measurable sqNorm := continuous_sqNorm.measurable
  unfold gaussKernel
  exact ((measurable_const.mul hS).neg.exp).div (measurable_const.mul hS)

/-! ## 2. `1/|θ|²` on a cube, by the three means -/

theorem rpow_abs_eq (x r : ℝ) : (x ^ 2) ^ r = |x| ^ (2 * r) := by
  rw [Real.rpow_mul (abs_nonneg x), Real.rpow_two, sq_abs]

theorem intervalIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x| ^ r) volume a b := by
  have hpos : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 c := by
    intro c hc
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hr
    rw [intervalIntegrable_iff, uIoc_of_le hc] at h ⊢
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioc
    show x ^ r = |x| ^ r
    rw [abs_of_pos hx.1]
  have hall : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact hpos c hc
    · rw [IntervalIntegrable.iff_comp_neg]
      simp only [neg_zero, abs_neg]
      exact hpos (-c) (by linarith)
  exact (hall a).symm.trans (hall b)

theorem integrableOn_abs_rpow_Icc {r : ℝ} (hr : -1 < r) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x : ℝ => |x| ^ r) (Icc (-R) R) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
    (intervalIntegrable_abs_rpow hr (-R) R)

theorem measurableSet_cube (R : ℝ) : MeasurableSet {θ : Fin 3 → ℝ | ∀ i, |θ i| ≤ R} := by
  have : {θ : Fin 3 → ℝ | ∀ i, |θ i| ≤ R} = ⋂ i, {θ | |θ i| ≤ R} := by
    ext θ; simp only [mem_ofPred_eq, mem_iInter]
  rw [this]
  exact MeasurableSet.iInter
    (fun i => (isClosed_le (continuous_apply i).abs continuous_const).measurableSet)

/-- The inequality of the three means: `1/|θ|² ≤ (1/3) ∏ᵢ |θᵢ|^{-2/3}` where no angle vanishes. -/
theorem inv_sqNorm_le_prod {θ : Fin 3 → ℝ} (hθ : ∀ i, θ i ≠ 0) :
    1 / sqNorm θ ≤ 1 / 3 * ∏ i, |θ i| ^ (-(2 / 3) : ℝ) := by
  have hp : ∀ i, 0 < θ i ^ 2 := fun i =>
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hθ i)))
  have hG : ∀ i, 0 < (θ i ^ 2) ^ (1 / 3 : ℝ) := fun i => Real.rpow_pos_of_pos (hp i) _
  have hfac : ∀ i, |θ i| ^ (-(2 / 3) : ℝ) = ((θ i ^ 2) ^ (1 / 3 : ℝ))⁻¹ := by
    intro i
    rw [rpow_abs_eq, Real.rpow_neg (abs_nonneg _)]
    norm_num
  have hamgm := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (p₁ := θ 0 ^ 2) (p₂ := θ 1 ^ 2) (p₃ := θ 2 ^ 2) (by norm_num) (by norm_num) (by norm_num)
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by norm_num)
  have hS : sqNorm θ = θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 := sqNorm_eq θ
  rw [Fin.prod_univ_three, hfac 0, hfac 1, hfac 2]
  have hG0 := hG 0
  have hG1 := hG 1
  have hG2 := hG 2
  set G0 := (θ 0 ^ 2) ^ (1 / 3 : ℝ)
  set G1 := (θ 1 ^ 2) ^ (1 / 3 : ℝ)
  set G2 := (θ 2 ^ 2) ^ (1 / 3 : ℝ)
  have h3 : 3 * (G0 * G1 * G2) ≤ sqNorm θ := by rw [hS]; linarith
  have hpos : 0 < 3 * (G0 * G1 * G2) := by
    have := mul_pos (mul_pos hG0 hG1) hG2
    linarith
  calc 1 / sqNorm θ ≤ 1 / (3 * (G0 * G1 * G2)) := one_div_le_one_div_of_le hpos h3
    _ = 1 / 3 * (G0⁻¹ * G1⁻¹ * G2⁻¹) := by ring

/-- **2.** `1/|θ|²` is integrable on every cube `{θ | ∀ i, |θ i| ≤ R}`. -/
theorem integrableOn_inv_sqNorm (R : ℝ) :
    MeasureTheory.IntegrableOn (fun θ : Fin 3 → ℝ => 1 / sqNorm θ) {θ | ∀ i, |θ i| ≤ R} := by
  rcases lt_or_ge R 0 with hR | hR
  · have hempty : {θ : Fin 3 → ℝ | ∀ i, |θ i| ≤ R} = ∅ := by
      ext θ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact ⟨0, lt_of_lt_of_le hR (abs_nonneg _)⟩
    rw [hempty]
    exact integrableOn_empty
  · set h : ℝ → ℝ := (Icc (-R) R).indicator (fun x => |x| ^ (-(2 / 3) : ℝ)) with hh
    have h_int : Integrable h :=
      (integrableOn_abs_rpow_Icc (by norm_num) hR).integrable_indicator measurableSet_Icc
    have g_int : Integrable (fun θ : Fin 3 → ℝ => ∏ i, h (θ i)) :=
      Integrable.fintype_prod (f := fun _ => h) (μ := fun _ => volume) (fun _ => h_int)
    have hmeas : AEStronglyMeasurable (fun θ : Fin 3 → ℝ => 1 / sqNorm θ)
        (volume.restrict {θ : Fin 3 → ℝ | ∀ i, |θ i| ≤ R}) :=
      (measurable_const.div continuous_sqNorm.measurable).aestronglyMeasurable
    refine Integrable.mono' (g_int.const_mul (1 / 3)).integrableOn hmeas ?_
    have hae : ∀ᵐ θ ∂(volume : Measure (Fin 3 → ℝ)), ∀ i, θ i ≠ 0 :=
      ae_all_iff.mpr (fun i => ae_ne_zero i)
    rw [ae_restrict_iff' (measurableSet_cube R)]
    filter_upwards [hae] with θ hθ hθB
    have hSpos : 0 < sqNorm θ :=
      lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hθ 0))))
        (sq_le_sqNorm θ 0)
    have hfac : ∀ i, h (θ i) = |θ i| ^ (-(2 / 3) : ℝ) := fun i =>
      indicator_of_mem (mem_Icc.mpr (abs_le.mp (hθB i))) _
    show ‖1 / sqNorm θ‖ ≤ 1 / 3 * ∏ i, h (θ i)
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hSpos)]
    simp only [hfac]
    exact inv_sqNorm_le_prod hθ

/-! ## 3. The kernel is integrable -/

theorem exp_neg_mul_sqNorm (b : ℝ) (θ : Fin 3 → ℝ) :
    Real.exp (-(b * sqNorm θ)) = ∏ i, Real.exp (-b * θ i ^ 2) := by
  rw [Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add, sqNorm_eq]
  congr 1
  ring

theorem integrable_exp_neg_sqNorm {b : ℝ} (hb : 0 < b) :
    Integrable (fun θ : Fin 3 → ℝ => Real.exp (-(b * sqNorm θ))) := by
  have h := Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) => Real.exp (-b * x ^ 2))
    (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq hb)
  refine h.congr (ae_of_all _ (fun θ => ?_))
  exact (exp_neg_mul_sqNorm b θ).symm

/-- **3.** The kernel is integrable on the angles. -/
theorem integrable_gaussKernel {κ : ℝ} (hκ : 0 < κ) : MeasureTheory.Integrable (gaussKernel κ) := by
  set B : Set (Fin 3 → ℝ) := {θ | ∀ i, |θ i| ≤ 1} with hB
  have h1 : Integrable (B.indicator (fun θ => κ⁻¹ * (1 / sqNorm θ))) := by
    have : IntegrableOn (fun θ : Fin 3 → ℝ => κ⁻¹ * (1 / sqNorm θ)) B :=
      Integrable.const_mul (integrableOn_inv_sqNorm 1) κ⁻¹
    exact this.integrable_indicator (measurableSet_cube 1)
  have h2 : Integrable (fun θ : Fin 3 → ℝ => κ⁻¹ * Real.exp (-(κ * sqNorm θ))) :=
    (integrable_exp_neg_sqNorm hκ).const_mul κ⁻¹
  refine Integrable.mono' (h1.add h2) (measurable_gaussKernel κ).aestronglyMeasurable
    (ae_of_all _ (fun θ => ?_))
  have hnn := gaussKernel_nonneg hκ θ
  have hind : 0 ≤ B.indicator (fun θ => κ⁻¹ * (1 / sqNorm θ)) θ :=
    indicator_nonneg (fun θ _ => mul_nonneg (inv_nonneg.mpr hκ.le)
      (one_div_nonneg.mpr (sqNorm_nonneg θ))) θ
  have hexp : 0 ≤ κ⁻¹ * Real.exp (-(κ * sqNorm θ)) :=
    mul_nonneg (inv_nonneg.mpr hκ.le) (Real.exp_pos _).le
  show ‖gaussKernel κ θ‖ ≤
    B.indicator (fun θ => κ⁻¹ * (1 / sqNorm θ)) θ + κ⁻¹ * Real.exp (-(κ * sqNorm θ))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  by_cases hS : sqNorm θ = 0
  · have h0 : gaussKernel κ θ = 0 := by simp [gaussKernel, hS]
    rw [h0]
    exact add_nonneg hind hexp
  · by_cases hθB : θ ∈ B
    · rw [indicator_of_mem hθB]
      show gaussKernel κ θ ≤ κ⁻¹ * (1 / sqNorm θ) + κ⁻¹ * Real.exp (-(κ * sqNorm θ))
      have hle := gaussKernel_le hκ hS
      have heq : 1 / (κ * sqNorm θ) = κ⁻¹ * (1 / sqNorm θ) := by ring
      linarith
    · rw [indicator_of_notMem hθB, zero_add]
      have hex : ∃ i, 1 < |θ i| := by
        by_contra hcon
        exact hθB (fun i => not_lt.mp (fun h => hcon ⟨i, h⟩))
      obtain ⟨i, hi⟩ := hex
      have hSpos : 0 < sqNorm θ := sqNorm_pos hS
      have hS1 : 1 ≤ sqNorm θ := by
        have h2 : 1 < θ i ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (θ i)]
        linarith [sq_le_sqNorm θ i]
      have hle1 : 1 / sqNorm θ ≤ 1 := by
        calc 1 / sqNorm θ ≤ 1 / 1 := one_div_le_one_div_of_le one_pos hS1
          _ = 1 := div_one 1
      calc gaussKernel κ θ = κ⁻¹ * Real.exp (-(κ * sqNorm θ)) * (1 / sqNorm θ) := by
            unfold gaussKernel; ring
        _ ≤ κ⁻¹ * Real.exp (-(κ * sqNorm θ)) * 1 := mul_le_mul_of_nonneg_left hle1 hexp
        _ = κ⁻¹ * Real.exp (-(κ * sqNorm θ)) := mul_one _

/-! ## 4. The kernel as an integral over `t > 1` -/

/-- **4.** `E_κ(θ) = ∫_1^∞ e^{-tκ|θ|²} dt` away from `θ = 0`. -/
theorem gaussKernel_eq_integral {κ : ℝ} (hκ : 0 < κ) {θ : Fin 3 → ℝ} (hθ : sqNorm θ ≠ 0) :
    gaussKernel κ θ = ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(t * (κ * sqNorm θ))) := by
  have hq : 0 < κ * sqNorm θ := mul_pos hκ (sqNorm_pos hθ)
  have h : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(t * (κ * sqNorm θ))) =
      (κ * sqNorm θ)⁻¹ • ∫ u in Set.Ioi (1 * (κ * sqNorm θ)), Real.exp (-u) :=
    integral_comp_mul_right_Ioi (fun u => Real.exp (-u)) 1 hq
  rw [h, one_mul, integral_exp_neg_Ioi, smul_eq_mul, gaussKernel, div_eq_inv_mul]

/-- At `θ = 0` both sides of 4 are `0`, by the conventions of the formal text alone: the quotient by zero
is zero, and the integral of a function that is not integrable (here the constant `1` on `t > 1`) is
zero. On paper the right side is infinite there; 4 excludes this point. -/
theorem gaussKernel_eq_integral_at_zero (κ : ℝ) :
    gaussKernel κ 0 = 0 ∧ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(t * (κ * sqNorm 0))) = 0 := by
  refine ⟨by simp [gaussKernel, sqNorm_zero], ?_⟩
  simp only [sqNorm_zero, mul_zero, neg_zero, Real.exp_zero]
  apply integral_undef
  rw [integrable_const_iff, isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioi]
  simp

/-! ## 5. The transform of a Gaussian -/

/-- The factor of one angle in the transform of a Gaussian: `e^{i c x} e^{-b x²}`. -/
def gaussFactor (b c x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)

theorem norm_gaussFactor (b c x : ℝ) : ‖gaussFactor b c x‖ = Real.exp (-b * x ^ 2) := by
  unfold gaussFactor
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (Complex.I * (c : ℂ) * (x : ℂ)).re = 0 := by simp
  have h2 : (-(b : ℂ) * (x : ℂ) ^ 2).re = -b * x ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h1, h2, Real.exp_zero, one_mul]

theorem continuous_gaussFactor (b c : ℝ) : Continuous (gaussFactor b c) := by
  unfold gaussFactor
  exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))

theorem integrable_gaussFactor {b : ℝ} (hb : 0 < b) (c : ℝ) : Integrable (gaussFactor b c) := by
  refine (integrable_exp_neg_mul_sq hb).mono' (continuous_gaussFactor b c).aestronglyMeasurable
    (ae_of_all _ (fun x => (norm_gaussFactor b c x).le))

theorem integral_gaussFactor {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ x : ℝ, gaussFactor b c x =
      (((Real.pi / b) ^ (1 / 2 : ℝ) * Real.exp (-(c ^ 2 / (4 * b))) : ℝ) : ℂ) := by
  have hre : 0 < (b : ℂ).re := by simpa using hb
  have h := fourierIntegral_gaussian hre (c : ℂ)
  have hpb : 0 ≤ Real.pi / b := (div_pos Real.pi_pos hb).le
  have e1 : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
      (((Real.pi / b) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hpb, Complex.ofReal_div]
    norm_num
  have e2 : Complex.exp (-(c : ℂ) ^ 2 / (4 * (b : ℂ))) =
      ((Real.exp (-(c ^ 2 / (4 * b))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  unfold gaussFactor
  rw [h, e1, e2, Complex.ofReal_mul]

theorem integral_prod_gaussFactor {b : ℝ} (hb : 0 < b) (y : Fin 3 → ℝ) :
    ∫ θ : Fin 3 → ℝ, ∏ i, gaussFactor b (y i) (θ i) =
      (((Real.pi / b) ^ (3 / 2 : ℝ) * Real.exp (-(sqNorm y / (4 * b))) : ℝ) : ℂ) := by
  have hprod : ∫ θ : Fin 3 → ℝ, ∏ i, gaussFactor b (y i) (θ i) =
      ∏ i, ∫ x : ℝ, gaussFactor b (y i) x :=
    integral_fintype_prod_eq_prod (fun i x => gaussFactor b (y i) x) (μ := fun _ => volume)
  rw [hprod]
  simp only [integral_gaussFactor hb]
  rw [← Complex.ofReal_prod]
  congr 1
  rw [Fin.prod_univ_three]
  have hx : 0 < Real.pi / b := div_pos Real.pi_pos hb
  have h32 : (Real.pi / b) ^ (3 / 2 : ℝ) = (Real.pi / b) ^ (1 / 2 : ℝ) *
      (Real.pi / b) ^ (1 / 2 : ℝ) * (Real.pi / b) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  have hexp : Real.exp (-(sqNorm y / (4 * b))) = Real.exp (-(y 0 ^ 2 / (4 * b))) *
      Real.exp (-(y 1 ^ 2 / (4 * b))) * Real.exp (-(y 2 ^ 2 / (4 * b))) := by
    rw [← Real.exp_add, ← Real.exp_add, sqNorm_eq]
    congr 1
    ring
  rw [h32, hexp]
  ring

/-- **5.** The transform of the Gaussian `e^{-tκ|θ|²}`, for `t > 0`. -/
theorem gauss_transform {κ : ℝ} (hκ : 0 < κ) (y : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ θ : Fin 3 → ℝ, Real.cos (pair y θ) * Real.exp (-(t * (κ * sqNorm θ))) =
      (Real.pi / (κ * t)) ^ (3 / 2 : ℝ) * Real.exp (-(sqNorm y / (4 * κ * t))) := by
  have hb : 0 < κ * t := mul_pos hκ ht
  have hint : Integrable (fun θ : Fin 3 → ℝ => ∏ i, gaussFactor (κ * t) (y i) (θ i)) :=
    Integrable.fintype_prod (f := fun i x => gaussFactor (κ * t) (y i) x)
      (μ := fun _ => volume) (fun i => integrable_gaussFactor hb (y i))
  have hre : ∀ θ : Fin 3 → ℝ, (∏ i, gaussFactor (κ * t) (y i) (θ i)).re =
      Real.cos (pair y θ) * Real.exp (-(t * (κ * sqNorm θ))) := by
    intro θ
    have hF : ∏ i, gaussFactor (κ * t) (y i) (θ i) =
        Complex.exp (((pair y θ : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(t * (κ * sqNorm θ))) : ℝ) : ℂ) := by
      simp only [gaussFactor, Fin.prod_univ_three, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [pair_eq, sqNorm_eq]
      push_cast
      ring
    rw [hF, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  calc ∫ θ : Fin 3 → ℝ, Real.cos (pair y θ) * Real.exp (-(t * (κ * sqNorm θ)))
      = ∫ θ : Fin 3 → ℝ, (∏ i, gaussFactor (κ * t) (y i) (θ i)).re := by
        congr 1
        ext θ
        exact (hre θ).symm
    _ = (∫ θ : Fin 3 → ℝ, ∏ i, gaussFactor (κ * t) (y i) (θ i)).re := hcomm
    _ = (Real.pi / (κ * t)) ^ (3 / 2 : ℝ) * Real.exp (-(sqNorm y / (4 * κ * t))) := by
        rw [integral_prod_gaussFactor hb y, Complex.ofReal_re, mul_assoc 4 κ t]

/-! ## 6. The transform of the kernel -/

theorem rpow_div_mul {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    (Real.pi / (κ * t)) ^ (3 / 2 : ℝ) = (Real.pi / κ) ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ) := by
  rw [← div_div, div_eq_mul_inv (Real.pi / κ) t,
    Real.mul_rpow (div_pos Real.pi_pos hκ).le (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le,
    Real.rpow_neg ht.le]

/-- The Gaussian integral over the angles. -/
theorem integral_exp_neg_sqNorm {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) :
    ∫ θ : Fin 3 → ℝ, Real.exp (-(t * (κ * sqNorm θ))) = (Real.pi / (κ * t)) ^ (3 / 2 : ℝ) := by
  have h := gauss_transform hκ 0 ht
  simp only [pair_zero_left, Real.cos_zero, one_mul, sqNorm_zero, zero_div, neg_zero,
    Real.exp_zero, mul_one] at h
  exact h

/-- **6.** The transform of the kernel is an integral over `t > 1` of Gaussian transforms. -/
theorem gaussKernel_transform {κ : ℝ} (hκ : 0 < κ) (y : Fin 3 → ℝ) :
    ∫ θ : Fin 3 → ℝ, Real.cos (pair y θ) * gaussKernel κ θ =
      ∫ t in Set.Ioi (1 : ℝ),
        (Real.pi / (κ * t)) ^ (3 / 2 : ℝ) * Real.exp (-(sqNorm y / (4 * κ * t))) := by
  have hG : Continuous (fun p : (Fin 3 → ℝ) × ℝ => Real.exp (-(p.2 * (κ * sqNorm p.1)))) :=
    Real.continuous_exp.comp
      ((continuous_snd.mul (continuous_const.mul (continuous_sqNorm.comp continuous_fst))).neg)
  have hF : Continuous (fun p : (Fin 3 → ℝ) × ℝ =>
      Real.cos (pair y p.1) * Real.exp (-(p.2 * (κ * sqNorm p.1)))) :=
    (Real.continuous_cos.comp ((continuous_pair_left y).comp continuous_fst)).mul hG
  have hGint : Integrable (fun p : (Fin 3 → ℝ) × ℝ => Real.exp (-(p.2 * (κ * sqNorm p.1))))
      ((volume : Measure (Fin 3 → ℝ)).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rw [integrable_prod_iff' hG.aestronglyMeasurable]
    constructor
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ (fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      refine (integrable_exp_neg_sqNorm (mul_pos ht0 hκ)).congr (ae_of_all _ (fun θ => ?_))
      simp only [mul_assoc]
    · have h1 : IntegrableOn (fun t : ℝ => (Real.pi / κ) ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ))
          (Ioi 1) :=
        Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) _
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      simp only [Real.norm_eq_abs, Real.abs_exp]
      rw [integral_exp_neg_sqNorm hκ ht0, rpow_div_mul hκ ht0]
  have hFint : Integrable (Function.uncurry fun (θ : Fin 3 → ℝ) (t : ℝ) =>
      Real.cos (pair y θ) * Real.exp (-(t * (κ * sqNorm θ))))
      ((volume : Measure (Fin 3 → ℝ)).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    refine hGint.mono' hF.aestronglyMeasurable (ae_of_all _ (fun p => ?_))
    show ‖Real.cos (pair y p.1) * Real.exp (-(p.2 * (κ * sqNorm p.1)))‖ ≤
      Real.exp (-(p.2 * (κ * sqNorm p.1)))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  calc ∫ θ : Fin 3 → ℝ, Real.cos (pair y θ) * gaussKernel κ θ
      = ∫ θ : Fin 3 → ℝ, ∫ t in Ioi (1 : ℝ),
          Real.cos (pair y θ) * Real.exp (-(t * (κ * sqNorm θ))) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_sqNorm_ne_zero] with θ hθ
        rw [gaussKernel_eq_integral hκ hθ, integral_const_mul]
    _ = ∫ t in Ioi (1 : ℝ), ∫ θ : Fin 3 → ℝ,
          Real.cos (pair y θ) * Real.exp (-(t * (κ * sqNorm θ))) :=
        integral_integral_swap hFint
    _ = ∫ t in Ioi (1 : ℝ),
          (Real.pi / (κ * t)) ^ (3 / 2 : ℝ) * Real.exp (-(sqNorm y / (4 * κ * t))) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        exact gauss_transform hκ y (lt_trans zero_lt_one ht)

/-! ## 7. The change of variable `u = a/t` -/

theorem rpow_neg_half {x : ℝ} (hx : 0 < x) : x ^ (-(1 / 2) : ℝ) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]

theorem rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

theorem change_of_variable_factor {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t ^ (-(3 / 2) : ℝ) * Real.exp (-(a / t)) =
      |-(a / t ^ 2)| * (a ^ (-(1 / 2) : ℝ) * ((a / t) ^ (-(1 / 2) : ℝ) * Real.exp (-(a / t)))) := by
  rw [Real.rpow_neg ht.le, rpow_three_halves ht, rpow_neg_half ha, rpow_neg_half (div_pos ha ht),
    Real.sqrt_div' a ht.le, abs_neg, abs_of_pos (div_pos ha (pow_pos ht 2))]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hp2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  generalize Real.exp (-(a / t)) = E
  generalize Real.sqrt t = s at hs hs2 ⊢
  generalize Real.sqrt a = p at hp hp2 ⊢
  subst hs2 hp2
  field_simp

/-- **7.** The change of variable `u = a/t` in `∫_1^∞ t^{-3/2} e^{-a/t} dt`. -/
theorem integral_rpow_exp_inv {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2) : ℝ) * Real.exp (-(a / t)) =
      a ^ (-(1 / 2) : ℝ) * ∫ u in (0 : ℝ)..a, u ^ (-(1 / 2) : ℝ) * Real.exp (-u) := by
  have himage : (fun t : ℝ => a / t) '' Ioi 1 = Ioo 0 a := by
    ext u
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      refine ⟨div_pos ha ht0, ?_⟩
      rw [div_lt_iff₀ ht0]
      nlinarith [mul_pos ha (sub_pos.mpr ht)]
    · rintro ⟨hu0, hua⟩
      refine ⟨a / u, ?_, ?_⟩
      · rw [lt_div_iff₀ hu0]
        linarith
      · show a / (a / u) = u
        field_simp [ha.ne', hu0.ne']
  have hderiv : ∀ t ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun t : ℝ => a / t) (-(a / t ^ 2)) (Ioi 1) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_trans zero_lt_one (mem_Ioi.mp ht)).ne'
    have h := (hasDerivAt_inv ht0).const_mul a
    have e : (fun t : ℝ => a / t) = fun s => a * s⁻¹ := by
      funext s
      rw [div_eq_mul_inv]
    have h' : HasDerivAt (fun t : ℝ => a / t) (-(a / t ^ 2)) t := by
      rw [e, show -(a / t ^ 2) = a * -(t ^ 2)⁻¹ by ring]
      exact h
    exact h'.hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => a / t) (Ioi 1) := by
    intro t₁ h₁ t₂ h₂ heq
    have h₁0 : t₁ ≠ 0 := (lt_trans zero_lt_one (mem_Ioi.mp h₁)).ne'
    have h₂0 : t₂ ≠ 0 := (lt_trans zero_lt_one (mem_Ioi.mp h₂)).ne'
    simp only at heq
    rw [div_eq_div_iff h₁0 h₂0] at heq
    exact mul_left_cancel₀ ha.ne' heq.symm
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => a ^ (-(1 / 2) : ℝ) * (u ^ (-(1 / 2) : ℝ) * Real.exp (-u)))
  rw [himage] at hcv
  rw [intervalIntegral.integral_of_le ha.le, ← integral_const_mul, integral_Ioc_eq_integral_Ioo,
    hcv]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [smul_eq_mul]
  exact change_of_variable_factor ha (lt_trans zero_lt_one (mem_Ioi.mp ht))

/-! ## 8. `|y|` times the transform -/

theorem sqrt_factor {κ S : ℝ} (hκ : 0 < κ) (hS : 0 < S) :
    Real.sqrt S * ((Real.pi / κ) ^ (3 / 2 : ℝ) * (S / (4 * κ)) ^ (-(1 / 2) : ℝ)) =
      2 * Real.pi ^ (3 / 2 : ℝ) / κ := by
  have h4κ : 0 < 4 * κ := by linarith
  rw [Real.div_rpow Real.pi_pos.le hκ.le, rpow_three_halves hκ, rpow_neg_half (div_pos hS h4κ),
    Real.sqrt_div' S h4κ.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) κ]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4]
  have hk : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hr : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hk2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  generalize Real.pi ^ (3 / 2 : ℝ) = P
  generalize Real.sqrt S = r at hr ⊢
  generalize Real.sqrt κ = k at hk hk2 ⊢
  subst hk2
  field_simp

/-- **8.** `|y|` times the transform is `(2π^{3/2}/κ) ∫_0^{|y|²/(4κ)} u^{-1/2} e^{-u} du`. -/
theorem sqrt_mul_transform {κ : ℝ} (hκ : 0 < κ) {y : Fin 3 → ℝ} (hy : sqNorm y ≠ 0) :
    Real.sqrt (sqNorm y) * ∫ θ : Fin 3 → ℝ, Real.cos (pair y θ) * gaussKernel κ θ =
      2 * Real.pi ^ (3 / 2 : ℝ) / κ *
        ∫ u in (0 : ℝ)..(sqNorm y / (4 * κ)), u ^ (-(1 / 2) : ℝ) * Real.exp (-u) := by
  have hS : 0 < sqNorm y := sqNorm_pos hy
  have ha : 0 < sqNorm y / (4 * κ) := div_pos hS (by linarith)
  have h1 : ∫ t in Ioi (1 : ℝ),
        (Real.pi / (κ * t)) ^ (3 / 2 : ℝ) * Real.exp (-(sqNorm y / (4 * κ * t))) =
      (Real.pi / κ) ^ (3 / 2 : ℝ) *
        ∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2) : ℝ) * Real.exp (-(sqNorm y / (4 * κ) / t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [rpow_div_mul hκ ht0, div_div]
    ring
  rw [gaussKernel_transform hκ y, h1, integral_rpow_exp_inv ha]
  calc Real.sqrt (sqNorm y) * ((Real.pi / κ) ^ (3 / 2 : ℝ) * ((sqNorm y / (4 * κ)) ^ (-(1 / 2) : ℝ) *
        ∫ u in (0 : ℝ)..(sqNorm y / (4 * κ)), u ^ (-(1 / 2) : ℝ) * Real.exp (-u)))
      = (Real.sqrt (sqNorm y) *
          ((Real.pi / κ) ^ (3 / 2 : ℝ) * (sqNorm y / (4 * κ)) ^ (-(1 / 2) : ℝ))) *
        ∫ u in (0 : ℝ)..(sqNorm y / (4 * κ)), u ^ (-(1 / 2) : ℝ) * Real.exp (-u) := by ring
    _ = 2 * Real.pi ^ (3 / 2 : ℝ) / κ *
        ∫ u in (0 : ℝ)..(sqNorm y / (4 * κ)), u ^ (-(1 / 2) : ℝ) * Real.exp (-u) := by
      rw [sqrt_factor hκ hS]

/-- At `y = 0`, which 8 excludes, both sides of 8 are `0`: a factor `√0` and an integral over `[0, 0]`. -/
theorem sqrt_mul_transform_at_zero (κ : ℝ) :
    Real.sqrt (sqNorm (0 : Fin 3 → ℝ)) *
        ∫ θ : Fin 3 → ℝ, Real.cos (pair 0 θ) * gaussKernel κ θ =
      2 * Real.pi ^ (3 / 2 : ℝ) / κ *
        ∫ u in (0 : ℝ)..(sqNorm (0 : Fin 3 → ℝ) / (4 * κ)), u ^ (-(1 / 2) : ℝ) * Real.exp (-u) := by
  simp [sqNorm_zero]

/-! ## 9. The far field -/

/-- `∫_0^A u^{-1/2} e^{-u} du → Γ(1/2) = √π` as `A → ∞`. -/
theorem tendsto_integral_rpow_exp :
    Tendsto (fun A : ℝ => ∫ u in (0 : ℝ)..A, u ^ (-(1 / 2) : ℝ) * Real.exp (-u)) atTop
      (𝓝 (Real.sqrt Real.pi)) := by
  have hcongr : EqOn (fun u : ℝ => Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1))
      (fun u : ℝ => u ^ (-(1 / 2) : ℝ) * Real.exp (-u)) (Ioi 0) := by
    intro u _
    beta_reduce
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, mul_comm]
  have hint : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2) : ℝ) * Real.exp (-u)) (Ioi 0) :=
    (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun hcongr
      measurableSet_Ioi
  have hval : ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2) : ℝ) * Real.exp (-u) = Real.sqrt Real.pi := by
    rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (setIntegral_congr_fun measurableSet_Ioi hcongr).symm
  have h := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  rw [hval] at h
  exact h

/-- **9.** `|y|` times the transform tends to `2π²/κ`: for every `ε > 0` there is a radius `R` (on
`|y|²`) beyond which the difference is less than `ε`. -/
theorem gaussKernel_far {κ : ℝ} (hκ : 0 < κ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℝ, R ≤ sqNorm y →
      |Real.sqrt (sqNorm y) * (∫ θ : Fin 3 → ℝ, Real.cos (pair y θ) * gaussKernel κ θ) -
        2 * Real.pi ^ 2 / κ| < ε := by
  have hpi : 2 * Real.pi ^ (3 / 2 : ℝ) / κ * Real.sqrt Real.pi = 2 * Real.pi ^ 2 / κ := by
    rw [Real.sqrt_eq_rpow]
    have h32 : Real.pi ^ (3 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) = Real.pi ^ 2 := by
      rw [← Real.rpow_add Real.pi_pos]
      norm_num
    calc 2 * Real.pi ^ (3 / 2 : ℝ) / κ * Real.pi ^ (1 / 2 : ℝ)
        = 2 * (Real.pi ^ (3 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ)) / κ := by ring
      _ = 2 * Real.pi ^ 2 / κ := by rw [h32]
  have hlim : Tendsto (fun A : ℝ => 2 * Real.pi ^ (3 / 2 : ℝ) / κ *
      ∫ u in (0 : ℝ)..A, u ^ (-(1 / 2) : ℝ) * Real.exp (-u)) atTop
      (𝓝 (2 * Real.pi ^ 2 / κ)) := by
    rw [← hpi]
    exact tendsto_integral_rpow_exp.const_mul _
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max (N * (4 * κ)) 1, fun y hy => ?_⟩
  have hS1 : 1 ≤ sqNorm y := le_trans (le_max_right _ _) hy
  have hSne : sqNorm y ≠ 0 := (lt_of_lt_of_le one_pos hS1).ne'
  have hA : N ≤ sqNorm y / (4 * κ) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * κ)]
    exact le_trans (le_max_left _ _) hy
  have h := hN (sqNorm y / (4 * κ)) hA
  rw [Real.dist_eq] at h
  rw [sqrt_mul_transform hκ hSne]
  exact h

/-! ## 10. The chapter in one theorem -/

/-- **10.** The kernel is integrable, its transform is an integral over `t > 1` of Gaussian
transforms, and `|y|` times the transform tends to `2π²/κ`. -/
theorem gaussian_kernel {κ : ℝ} (hκ : 0 < κ) :
    MeasureTheory.Integrable (gaussKernel κ) ∧
      (∀ y : Fin 3 → ℝ, ∫ θ : Fin 3 → ℝ, Real.cos (pair y θ) * gaussKernel κ θ =
        ∫ t in Set.Ioi (1 : ℝ),
          (Real.pi / (κ * t)) ^ (3 / 2 : ℝ) * Real.exp (-(sqNorm y / (4 * κ * t)))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℝ, R ≤ sqNorm y →
        |Real.sqrt (sqNorm y) * (∫ θ : Fin 3 → ℝ, Real.cos (pair y θ) * gaussKernel κ θ) -
          2 * Real.pi ^ 2 / κ| < ε) :=
  ⟨integrable_gaussKernel hκ, fun y => gaussKernel_transform hκ y, gaussKernel_far hκ⟩

end

end ClosedDescription.GaussianKernel
