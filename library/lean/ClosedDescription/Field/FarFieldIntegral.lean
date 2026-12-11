import Mathlib
import ClosedDescription.Field.TransverseSymbol

/-!
# The integral of `cos(y · θ)/D(θ)` over the domain of the angles, far away

The static field of a unit source on the transverse graph is an integral of `cos(y · θ)/D(θ)` over a
domain `box j` of the angles (the angle `j` in `[-π, π]`, the two others in `[-π/2, π/2]`), `D` the symbol
of two steps. This file treats that integral for any function `D` with the properties of the symbol: `D`
and its derivative `D'` in the angle `j` are continuous, `D` has the period `2π` in the angle `j`,
`D ≥ c |θ|²` on the domain, and `|D - κ|θ|²| ≤ A |θ|⁴`, `|D' - 2κθ_j| ≤ B |θ|³` everywhere.

Against the comparison kernel `e^{-κ|θ|²}/(κ|θ|²)` integrated over the whole space, the integral over
the domain differs by a quantity that, multiplied by `y_j`, tends to zero as `|y|` grows:

* `1/|θ|²` and `1/|θ|` are integrable on the domain (the sup norm is at most the length; the radial
  integral of `r² · r⁻²` is finite);
* on the domain the derivative of `1/D - 1/(κ|θ|²)` in the angle `j` is at most a constant times `1/|θ|`;
* the derivative of the comparison kernel in the angle `j`, and its distance to that of `1/(κ|θ|²)`,
  at most `κ|θ_j|`;
* the derivative `dF` of `1_{box j}/D - e^{-κ|θ|²}/(κ|θ|²)` in the angle `j` is integrable;
* one integration by parts in the angle `j`: on the domain the boundary terms cancel, because `D` is
  periodic in the angle `j` and `y_j` is an integer; on the whole line the kernel vanishes far away:
  `y_j (∫_{box j} cos(y·θ)/D - ∫ cos(y·θ) e^{-κ|θ|²}/(κ|θ|²)) = -∫ sin(y·θ) dF`;
* the Riemann-Lebesgue lemma: `∫ sin(y·θ) g(θ) dθ → 0` for every integrable `g`.

Thing: the integral of `cos(y·θ)/D(θ)` over the domain of the angles, for a function `D` that vanishes there only at zero, to the second order.
Unknown: its value far away, against the comparison kernel.
Uses: `TransverseSymbol` (`sqNorm`, `pair`, `box`, `gaussKernel`); Mathlib.
Gives: `integrableOn_inv_sqNorm`, `integrableOn_inv_sqrt_sqNorm`, `derivDifference_bound`, `gaussKernel'`, `hasDerivAt_gaussKernel`, `gaussKernel'_sub_le`, `integrable_derivDifference`, `integrableOn_inv_D`, `integral_by_parts`, `riemann_lebesgue_sin`, `far_field_integral`.
-/

namespace ClosedDescription.FarFieldIntegral

open ClosedDescription.TransverseSymbol MeasureTheory Filter Topology

noncomputable section

/-! ## The square of the length, the pairing, the domain -/

lemma sqNorm_nonneg (θ : Fin 3 → ℝ) : 0 ≤ sqNorm θ :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (θ i))

lemma sq_le_sqNorm (θ : Fin 3 → ℝ) (i : Fin 3) : θ i ^ 2 ≤ sqNorm θ :=
  Finset.single_le_sum (f := fun k => θ k ^ 2) (fun k _ => sq_nonneg (θ k)) (Finset.mem_univ i)

lemma abs_le_sqrt_sqNorm (θ : Fin 3 → ℝ) (i : Fin 3) : |θ i| ≤ Real.sqrt (sqNorm θ) :=
  Real.abs_le_sqrt (sq_le_sqNorm θ i)

lemma sqNorm_eq_zero_iff (θ : Fin 3 → ℝ) : sqNorm θ = 0 ↔ θ = 0 := by
  constructor
  · intro h
    funext i
    have h1 := sq_le_sqNorm θ i
    rw [h] at h1
    have h2 : θ i ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
    simpa using h2
  · rintro rfl
    simp [sqNorm]

lemma sqNorm_eq_three (θ : Fin 3 → ℝ) : sqNorm θ = θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 := by
  simp [sqNorm, Fin.sum_univ_three]

lemma pair_eq_three (y θ : Fin 3 → ℝ) : pair y θ = y 0 * θ 0 + y 1 * θ 1 + y 2 * θ 2 := by
  simp [pair, Fin.sum_univ_three]

lemma continuous_sqNorm : Continuous sqNorm := by
  have h : sqNorm = fun θ : Fin 3 → ℝ => θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 := funext sqNorm_eq_three
  rw [h]
  fun_prop

@[fun_prop] lemma measurable_sqNorm : Measurable sqNorm := continuous_sqNorm.measurable

@[fun_prop] lemma continuous_pair (y : Fin 3 → ℝ) : Continuous (pair y) := by
  have h : pair y = fun θ : Fin 3 → ℝ => y 0 * θ 0 + y 1 * θ 1 + y 2 * θ 2 := funext (pair_eq_three y)
  rw [h]
  fun_prop

lemma sqNorm_update (θ : Fin 3 → ℝ) (j : Fin 3) (s : ℝ) :
    sqNorm (Function.update θ j s) = s ^ 2 + sqNorm (Function.update θ j 0) := by
  unfold sqNorm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h : ∀ i ∈ Finset.univ.erase j,
      Function.update θ j s i ^ 2 = Function.update θ j 0 i ^ 2 := by
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Finset.sum_congr rfl h]
  simp

lemma pair_update (Y θ : Fin 3 → ℝ) (j : Fin 3) (s : ℝ) :
    pair Y (Function.update θ j s) = Y j * s + pair Y (Function.update θ j 0) := by
  unfold pair
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h : ∀ i ∈ Finset.univ.erase j,
      Y i * Function.update θ j s i = Y i * Function.update θ j 0 i := by
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Finset.sum_congr rfl h]
  simp

lemma mem_box_iff (j : Fin 3) (θ : Fin 3 → ℝ) :
    θ ∈ box j ↔ |θ j| ≤ Real.pi ∧ ∀ i, i ≠ j → |θ i| ≤ Real.pi / 2 := Iff.rfl

lemma box_eq_pi (j : Fin 3) :
    box j = Set.univ.pi (fun i => Set.Icc (-(if i = j then Real.pi else Real.pi / 2))
      (if i = j then Real.pi else Real.pi / 2)) := by
  ext θ
  rw [mem_box_iff, Set.mem_univ_pi]
  constructor
  · rintro ⟨hj, ho⟩ i
    rw [Set.mem_Icc, ← abs_le]
    by_cases hi : i = j
    · rw [ite_eq_left hi, hi]
      exact hj
    · rw [ite_eq_right hi]
      exact ho i hi
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have h1 := h j
      rw [Set.mem_Icc, ← abs_le, ite_eq_left rfl] at h1
      exact h1
    · have h1 := h i
      rw [Set.mem_Icc, ← abs_le, ite_eq_right hi] at h1
      exact h1

lemma measurableSet_box (j : Fin 3) : MeasurableSet (box j) := by
  rw [box_eq_pi]
  exact MeasurableSet.univ_pi (fun i => measurableSet_Icc)

lemma isCompact_box (j : Fin 3) : IsCompact (box j) := by
  rw [box_eq_pi]
  exact isCompact_univ_pi (fun i => isCompact_Icc)

lemma abs_le_pi_of_mem_box {j : Fin 3} {θ : Fin 3 → ℝ} (h : θ ∈ box j) (i : Fin 3) :
    |θ i| ≤ Real.pi := by
  rw [mem_box_iff] at h
  by_cases hi : i = j
  · rw [hi]
    exact h.1
  · exact (h.2 i hi).trans (by linarith [Real.pi_pos])

lemma sqNorm_le_of_mem_box {j : Fin 3} {θ : Fin 3 → ℝ} (h : θ ∈ box j) :
    sqNorm θ ≤ 3 * Real.pi ^ 2 / 2 := by
  rw [mem_box_iff] at h
  obtain ⟨hj, ho⟩ := h
  have key : ∀ i : Fin 3, ∀ a : ℝ, |θ i| ≤ a → θ i ^ 2 ≤ a ^ 2 := by
    intro i a ha
    have h2 := pow_le_pow_left₀ (abs_nonneg (θ i)) ha 2
    rwa [sq_abs] at h2
  have h1 := key j _ hj
  unfold sqNorm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h2 : ∑ i ∈ Finset.univ.erase j, θ i ^ 2 ≤ ∑ i ∈ Finset.univ.erase j, (Real.pi / 2) ^ 2 :=
    Finset.sum_le_sum (fun i hi => key i _ (ho i (Finset.ne_of_mem_erase hi)))
  have h3 : ∑ i ∈ Finset.univ.erase j, (Real.pi / 2) ^ 2 = 2 * (Real.pi / 2) ^ 2 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  linarith

lemma sqNorm_ge_of_not_mem_box {j : Fin 3} {θ : Fin 3 → ℝ} (h : θ ∉ box j) :
    (Real.pi / 2) ^ 2 ≤ sqNorm θ := by
  have hex : ∃ i, Real.pi / 2 < |θ i| := by
    by_contra hc
    push Not at hc
    exact h ((mem_box_iff j θ).2 ⟨(hc j).trans (by linarith [Real.pi_pos]), fun i _ => hc i⟩)
  obtain ⟨i, hi⟩ := hex
  have h2 : (Real.pi / 2) ^ 2 ≤ θ i ^ 2 := by
    have h3 := pow_le_pow_left₀ (by positivity) hi.le 2
    rwa [sq_abs] at h3
  exact h2.trans (sq_le_sqNorm θ i)

/-! ## 1. `1/|θ|²` and `1/|θ|` are integrable on the domain -/

lemma sq_norm_le_sqNorm (θ : Fin 3 → ℝ) : ‖θ‖ ^ 2 ≤ sqNorm θ := by
  have h : ‖θ‖ ≤ Real.sqrt (sqNorm θ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_sqrt_sqNorm θ i
  calc ‖θ‖ ^ 2 ≤ Real.sqrt (sqNorm θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = sqNorm θ := Real.sq_sqrt (sqNorm_nonneg θ)

lemma box_subset_ball (j : Fin 3) : box j ⊆ Metric.ball (0 : Fin 3 → ℝ) 5 := by
  intro θ hθ
  rw [mem_ball_zero_iff]
  have h : ‖θ‖ ≤ Real.pi :=
    (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 (fun i => by
      rw [Real.norm_eq_abs]
      exact abs_le_pi_of_mem_box hθ i)
  linarith [Real.pi_le_four]

lemma integrableOn_ball_inv_norm_sq :
    IntegrableOn (fun θ : Fin 3 → ℝ => 1 / ‖θ‖ ^ 2) (Metric.ball (0 : Fin 3 → ℝ) 5) := by
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) - 1 = 2 := by simp
  have h : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ (Fin 3 → ℝ) - 1) • (1 / y ^ 2))
      (Set.Ioo 0 5) := by
    rw [hdim]
    have hEq : Set.EqOn (fun y : ℝ => y ^ 2 • (1 / y ^ 2)) (fun _ => (1 : ℝ)) (Set.Ioo 0 5) := by
      intro y hy
      have hy0 : y ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hy.1)
      simp only [smul_eq_mul]
      rw [mul_one_div, div_self hy0]
    rw [integrableOn_congr_fun hEq measurableSet_Ioo]
    exact (continuousOn_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  exact (integrableOn_fun_norm_addHaar (volume : Measure (Fin 3 → ℝ))
    (f := fun r : ℝ => 1 / r ^ 2) (r := 5)).2 h

theorem integrableOn_inv_sqNorm (j : Fin 3) :
    MeasureTheory.IntegrableOn (fun θ : Fin 3 → ℝ => 1 / sqNorm θ) (box j) := by
  refine Integrable.mono' (integrableOn_ball_inv_norm_sq.mono_set (box_subset_ball j))
    (by fun_prop : Measurable fun θ : Fin 3 → ℝ => 1 / sqNorm θ).aestronglyMeasurable
    (ae_of_all _ (fun θ => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (sqNorm_nonneg θ))]
  by_cases h : θ = 0
  · subst h
    simp [sqNorm]
  · have hn : 0 < ‖θ‖ := norm_pos_iff.mpr h
    exact one_div_le_one_div_of_le (by positivity) (sq_norm_le_sqNorm θ)

theorem integrableOn_inv_sqrt_sqNorm (j : Fin 3) :
    MeasureTheory.IntegrableOn (fun θ : Fin 3 → ℝ => 1 / Real.sqrt (sqNorm θ)) (box j) := by
  have hc : IntegrableOn (fun _ : Fin 3 → ℝ => (1 : ℝ)) (box j) :=
    continuousOn_const.integrableOn_compact (isCompact_box j)
  refine Integrable.mono' (Integrable.add (integrableOn_inv_sqNorm j) hc)
    (by fun_prop : Measurable fun θ : Fin 3 → ℝ => 1 / Real.sqrt (sqNorm θ)).aestronglyMeasurable
    (ae_of_all _ (fun θ => ?_))
  have hs := sqNorm_nonneg θ
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
  show 1 / Real.sqrt (sqNorm θ) ≤ 1 / sqNorm θ + 1
  rcases eq_or_lt_of_le hs with h0 | hpos
  · rw [← h0]
    simp
  · rcases le_total (sqNorm θ) 1 with h1 | h1
    · have hr := Real.sqrt_nonneg (sqNorm θ)
      have hr1 : Real.sqrt (sqNorm θ) ≤ 1 := by
        have := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_one] at this
      have hsq := Real.sq_sqrt hs
      have hle : sqNorm θ ≤ Real.sqrt (sqNorm θ) := by nlinarith
      have h2 := one_div_le_one_div_of_le hpos hle
      linarith
    · have hr1 : 1 ≤ Real.sqrt (sqNorm θ) := by
        have := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_one] at this
      have h2 : 1 / Real.sqrt (sqNorm θ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hr1
      have h3 : 0 ≤ 1 / sqNorm θ := by positivity
      linarith

/-! ## 2. The derivative of `1/D - 1/(κ|θ|²)` in the angle `j` on the domain -/

lemma A_nonneg {κ A : ℝ} {D : (Fin 3 → ℝ) → ℝ}
    (hA : ∀ θ : Fin 3 → ℝ, |D θ - κ * sqNorm θ| ≤ A * sqNorm θ ^ 2) : 0 ≤ A := by
  have h := hA (Pi.single 0 1)
  have hs : sqNorm (Pi.single 0 1 : Fin 3 → ℝ) = 1 := by
    rw [sqNorm_eq_three]
    simp
  simp only [hs, one_pow, mul_one] at h
  exact (abs_nonneg _).trans h

lemma B_nonneg {κ B : ℝ} {j : Fin 3} {D' : (Fin 3 → ℝ) → ℝ}
    (hB : ∀ θ : Fin 3 → ℝ, |D' θ - 2 * κ * θ j| ≤ B * (sqNorm θ * Real.sqrt (sqNorm θ))) :
    0 ≤ B := by
  have h := hB (Pi.single 0 1)
  have hs : sqNorm (Pi.single 0 1 : Fin 3 → ℝ) = 1 := by
    rw [sqNorm_eq_three]
    simp
  simp only [hs, Real.sqrt_one, mul_one] at h
  exact (abs_nonneg _).trans h

/-- The algebra behind statement 2: with `q = κ s`, `r² = s`, `d ≥ c s`, `|d - q| ≤ A s²`,
`|d' - 2κt| ≤ B s r`, `|t| ≤ r` and `s ≤ M`, the derivative of `1/d - 1/q` is at most a constant over `r`. -/
lemma derivDifference_algebra {κ c A B s r d d' t M : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hspos : 0 < s) (hrpos : 0 < r) (hr2 : r ^ 2 = s) (hM : s ≤ M) (ht : |t| ≤ r)
    (hcd : c * s ≤ d) (hdA : |d - κ * s| ≤ A * s ^ 2) (hdB : |d' - 2 * κ * t| ≤ B * (s * r)) :
    |-d' / d ^ 2 - -(2 * κ * t) / (κ * s) ^ 2| ≤
      (2 * κ * A * (2 * κ + A * M) + κ ^ 2 * B) / (κ ^ 2 * c ^ 2) / r := by
  have hdpos : 0 < d := lt_of_lt_of_le (mul_pos hc hspos) hcd
  have hq : 0 < κ * s := mul_pos hκ hspos
  have hd0 : d ≠ 0 := hdpos.ne'
  have hq0 : κ * s ≠ 0 := hq.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hs0 : s ≠ 0 := hspos.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hr0 : r ≠ 0 := hrpos.ne'
  have hM0 : 0 ≤ M := hspos.le.trans hM
  have hK0 : 0 ≤ 2 * κ * A * (2 * κ + A * M) + κ ^ 2 * B := by positivity
  have key : -d' / d ^ 2 - -(2 * κ * t) / (κ * s) ^ 2 =
      (2 * κ * t * ((d - κ * s) * (d + κ * s)) + (κ * s) ^ 2 * (2 * κ * t - d')) /
        (d ^ 2 * (κ * s) ^ 2) := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < d ^ 2 * (κ * s) ^ 2)]
  have hplus : |d + κ * s| ≤ A * s ^ 2 + 2 * κ * s := by
    have e : d + κ * s = (d - κ * s) + 2 * (κ * s) := by ring
    rw [e]
    calc |(d - κ * s) + 2 * (κ * s)| ≤ |d - κ * s| + |2 * (κ * s)| := abs_add_le _ _
      _ ≤ A * s ^ 2 + 2 * κ * s := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * (κ * s))]
        linarith
  have e1 : |2 * κ * t * ((d - κ * s) * (d + κ * s))| ≤
      2 * κ * r * (A * s ^ 2 * (A * s ^ 2 + 2 * κ * s)) := by
    rw [abs_mul (2 * κ * t) ((d - κ * s) * (d + κ * s)), abs_mul (2 * κ) t,
      abs_mul (d - κ * s) (d + κ * s), abs_of_pos (by positivity : (0 : ℝ) < 2 * κ)]
    have h1 : |d - κ * s| * |d + κ * s| ≤ A * s ^ 2 * (A * s ^ 2 + 2 * κ * s) :=
      mul_le_mul hdA hplus (abs_nonneg _) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) h1 (by positivity)
      (by positivity)
  have e2 : |(κ * s) ^ 2 * (2 * κ * t - d')| ≤ (κ * s) ^ 2 * (B * (s * r)) := by
    rw [abs_mul ((κ * s) ^ 2) (2 * κ * t - d'),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (κ * s) ^ 2), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hdB (by positivity)
  have e3 : 2 * κ * r * (A * s ^ 2 * (A * s ^ 2 + 2 * κ * s)) + (κ * s) ^ 2 * (B * (s * r)) ≤
      (2 * κ * A * (2 * κ + A * M) + κ ^ 2 * B) * (r * s ^ 3) := by
    have e4 : 2 * κ * r * (A * s ^ 2 * (A * s ^ 2 + 2 * κ * s)) + (κ * s) ^ 2 * (B * (s * r)) =
        (2 * κ * A * (2 * κ + A * s) + κ ^ 2 * B) * (r * s ^ 3) := by ring
    rw [e4]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hAs : A * s ≤ A * M := mul_le_mul_of_nonneg_left hM hA0
    have e5 : 2 * κ * A * (2 * κ + A * s) ≤ 2 * κ * A * (2 * κ + A * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hnum : |2 * κ * t * ((d - κ * s) * (d + κ * s)) + (κ * s) ^ 2 * (2 * κ * t - d')| ≤
      (2 * κ * A * (2 * κ + A * M) + κ ^ 2 * B) * (r * s ^ 3) :=
    calc |2 * κ * t * ((d - κ * s) * (d + κ * s)) + (κ * s) ^ 2 * (2 * κ * t - d')|
        ≤ |2 * κ * t * ((d - κ * s) * (d + κ * s))| + |(κ * s) ^ 2 * (2 * κ * t - d')| :=
          abs_add_le _ _
      _ ≤ 2 * κ * r * (A * s ^ 2 * (A * s ^ 2 + 2 * κ * s)) + (κ * s) ^ 2 * (B * (s * r)) :=
          add_le_add e1 e2
      _ ≤ _ := e3
  have hden : κ ^ 2 * c ^ 2 * s ^ 4 ≤ d ^ 2 * (κ * s) ^ 2 := by
    have h1 : (c * s) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hcd 2
    have h2 : κ ^ 2 * c ^ 2 * s ^ 4 = (c * s) ^ 2 * (κ * s) ^ 2 := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc |2 * κ * t * ((d - κ * s) * (d + κ * s)) + (κ * s) ^ 2 * (2 * κ * t - d')| /
        (d ^ 2 * (κ * s) ^ 2)
      ≤ (2 * κ * A * (2 * κ + A * M) + κ ^ 2 * B) * (r * s ^ 3) / (κ ^ 2 * c ^ 2 * s ^ 4) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (2 * κ * A * (2 * κ + A * M) + κ ^ 2 * B) / (κ ^ 2 * c ^ 2) / r := by
        rw [← hr2]
        field_simp

/-- The bound of statement 2 with the explicit constant. -/
theorem derivDifference_le (j : Fin 3) {κ c A B : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    {D D' : (Fin 3 → ℝ) → ℝ}
    (hlow : ∀ θ ∈ box j, c * sqNorm θ ≤ D θ)
    (hA : ∀ θ : Fin 3 → ℝ, |D θ - κ * sqNorm θ| ≤ A * sqNorm θ ^ 2)
    (hB : ∀ θ : Fin 3 → ℝ, |D' θ - 2 * κ * θ j| ≤ B * (sqNorm θ * Real.sqrt (sqNorm θ)))
    (θ : Fin 3 → ℝ) (hθ : θ ∈ box j) (hs : sqNorm θ ≠ 0) :
    |-(D' θ) / D θ ^ 2 - -(2 * κ * θ j) / (κ * sqNorm θ) ^ 2| ≤
      (2 * κ * A * (2 * κ + A * (3 * Real.pi ^ 2 / 2)) + κ ^ 2 * B) / (κ ^ 2 * c ^ 2) /
        Real.sqrt (sqNorm θ) := by
  have hspos : 0 < sqNorm θ := lt_of_le_of_ne (sqNorm_nonneg θ) (Ne.symm hs)
  exact derivDifference_algebra hκ hc (A_nonneg hA) (B_nonneg hB) hspos
    (Real.sqrt_pos.mpr hspos) (Real.sq_sqrt (sqNorm_nonneg θ)) (sqNorm_le_of_mem_box hθ)
    (abs_le_sqrt_sqNorm θ j) (hlow θ hθ) (hA θ) (hB θ)

/-- Statement 2: the derivative of `1/D - 1/(κ|θ|²)` in the angle `j` is of the order `1/|θ|`. -/
theorem derivDifference_bound (j : Fin 3) {κ c A B : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    {D D' : (Fin 3 → ℝ) → ℝ}
    (hlow : ∀ θ ∈ box j, c * sqNorm θ ≤ D θ)
    (hA : ∀ θ : Fin 3 → ℝ, |D θ - κ * sqNorm θ| ≤ A * sqNorm θ ^ 2)
    (hB : ∀ θ : Fin 3 → ℝ, |D' θ - 2 * κ * θ j| ≤ B * (sqNorm θ * Real.sqrt (sqNorm θ))) :
    ∃ C : ℝ, ∀ θ ∈ box j, sqNorm θ ≠ 0 →
      |-(D' θ) / D θ ^ 2 - -(2 * κ * θ j) / (κ * sqNorm θ) ^ 2| ≤ C / Real.sqrt (sqNorm θ) :=
  ⟨_, fun θ hθ hs => derivDifference_le j hκ hc hlow hA hB θ hθ hs⟩

/-! ## 3. The comparison kernel in the angle `j` -/

/-- The derivative of the comparison kernel in the angle `j`. -/
def gaussKernel' (κ : ℝ) (j : Fin 3) (θ : Fin 3 → ℝ) : ℝ :=
  -(2 * κ * θ j) * Real.exp (-(κ * sqNorm θ)) * (1 / (κ * sqNorm θ) + 1 / (κ * sqNorm θ) ^ 2)

lemma hasDerivAt_sqNorm_update (θ : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => sqNorm (Function.update θ j s)) (2 * t) t := by
  have h : (fun s : ℝ => sqNorm (Function.update θ j s)) =
      fun s => s ^ 2 + sqNorm (Function.update θ j 0) := funext (fun s => sqNorm_update θ j s)
  rw [h]
  have h2 := (hasDerivAt_pow 2 t).add (hasDerivAt_const t (sqNorm (Function.update θ j 0)))
  convert h2 using 1
  norm_num

theorem hasDerivAt_gaussKernel {κ : ℝ} (hκ : 0 < κ) (j : Fin 3) (θ : Fin 3 → ℝ) (t : ℝ)
    (h : sqNorm (Function.update θ j t) ≠ 0) :
    HasDerivAt (fun s : ℝ => gaussKernel κ (Function.update θ j s))
      (gaussKernel' κ j (Function.update θ j t)) t := by
  have hS := hasDerivAt_sqNorm_update θ j t
  have hq : HasDerivAt (fun s : ℝ => κ * sqNorm (Function.update θ j s)) (κ * (2 * t)) t :=
    hS.const_mul κ
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-(κ * sqNorm (Function.update θ j s))))
      (Real.exp (-(κ * sqNorm (Function.update θ j t))) * -(κ * (2 * t))) t := hq.neg.exp
  have hne : κ * sqNorm (Function.update θ j t) ≠ 0 := mul_ne_zero hκ.ne' h
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hdiv : HasDerivAt (fun s : ℝ => Real.exp (-(κ * sqNorm (Function.update θ j s))) /
      (κ * sqNorm (Function.update θ j s)))
      ((Real.exp (-(κ * sqNorm (Function.update θ j t))) * -(κ * (2 * t)) *
          (κ * sqNorm (Function.update θ j t)) -
        Real.exp (-(κ * sqNorm (Function.update θ j t))) * (κ * (2 * t))) /
        (κ * sqNorm (Function.update θ j t)) ^ 2) t := hE.div hq hne
  unfold gaussKernel gaussKernel'
  refine hdiv.congr_deriv ?_
  rw [Function.update_self]
  field_simp
  ring

lemma exp_neg_mul_bounds {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ 1 - Real.exp (-q) * (1 + q) ∧ 1 - Real.exp (-q) * (1 + q) ≤ q ^ 2 / 2 := by
  constructor
  · have h1 : q + 1 ≤ Real.exp q := Real.add_one_le_exp q
    have h2 : Real.exp (-q) * Real.exp q = 1 := by
      rw [← Real.exp_add]
      simp
    have h3 : 0 < Real.exp (-q) := Real.exp_pos _
    nlinarith
  · have hφd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 1 + Real.exp (-x) * (1 + x))
        (x * (1 - Real.exp (-x))) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        have h0 := (hasDerivAt_pow 2 x).div_const 2
        convert h0 using 1
        norm_num
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_neg' (x := x)).exp
      have h3 : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) x :=
        (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)
      have h4 := (h1.sub (hasDerivAt_const x (1 : ℝ))).add (h2.mul h3)
      convert h4 using 1
      ring
    have hmono : MonotoneOn (fun x : ℝ => x ^ 2 / 2 - 1 + Real.exp (-x) * (1 + x)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hφd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hφd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx' : 0 < x := hx
        rw [(hφd x).deriv]
        have h5 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        exact mul_nonneg hx'.le (by linarith)
    have h6 := hmono (Set.mem_Ici.mpr le_rfl) hq hq
    norm_num at h6
    linarith

/-- Statement 3, second part: the derivative of `1/(κ|θ|²)` against that of the kernel. -/
theorem gaussKernel'_sub_le {κ : ℝ} (hκ : 0 < κ) (j : Fin 3) (θ : Fin 3 → ℝ)
    (hs : sqNorm θ ≠ 0) :
    |-(2 * κ * θ j) / (κ * sqNorm θ) ^ 2 - gaussKernel' κ j θ| ≤ κ * |θ j| := by
  have hspos : 0 < sqNorm θ := lt_of_le_of_ne (sqNorm_nonneg θ) (Ne.symm hs)
  have hq : 0 < κ * sqNorm θ := mul_pos hκ hspos
  obtain ⟨b1, b2⟩ := exp_neg_mul_bounds hq.le
  have hq0 : κ * sqNorm θ ≠ 0 := hq.ne'
  have key : -(2 * κ * θ j) / (κ * sqNorm θ) ^ 2 - gaussKernel' κ j θ =
      -(2 * κ * θ j) * ((1 - Real.exp (-(κ * sqNorm θ)) * (1 + κ * sqNorm θ)) /
        (κ * sqNorm θ) ^ 2) := by
    unfold gaussKernel'
    field_simp
    ring
  rw [key, abs_mul (-(2 * κ * θ j)), abs_neg, abs_mul (2 * κ) (θ j),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * κ), abs_of_nonneg (div_nonneg b1 (by positivity))]
  have h1 : (1 - Real.exp (-(κ * sqNorm θ)) * (1 + κ * sqNorm θ)) / (κ * sqNorm θ) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc 2 * κ * |θ j| * ((1 - Real.exp (-(κ * sqNorm θ)) * (1 + κ * sqNorm θ)) / (κ * sqNorm θ) ^ 2)
      ≤ 2 * κ * |θ j| * (1 / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = κ * |θ j| := by ring

/-! ## 4. The derivative of the difference is integrable -/

@[fun_prop] lemma measurable_gaussKernel (κ : ℝ) : Measurable (gaussKernel κ) := by
  unfold gaussKernel
  fun_prop

@[fun_prop] lemma measurable_gaussKernel' (κ : ℝ) (j : Fin 3) : Measurable (gaussKernel' κ j) := by
  unfold gaussKernel'
  fun_prop

lemma integrable_exp_neg_sqNorm {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun θ : Fin 3 → ℝ => Real.exp (-(κ * sqNorm θ))) := by
  have h : Integrable (fun θ : Fin 3 → ℝ => ∏ i, Real.exp (-κ * θ i ^ 2))
      (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (-κ * x ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hκ)
  refine h.congr (ae_of_all _ (fun θ => ?_))
  show ∏ i, Real.exp (-κ * θ i ^ 2) = Real.exp (-(κ * sqNorm θ))
  rw [← Real.exp_sum]
  congr 1
  simp only [sqNorm, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]

lemma abs_mul_exp_le {κ : ℝ} (hκ : 0 < κ) (θ : Fin 3 → ℝ) (j : Fin 3) :
    |θ j| * Real.exp (-(κ * sqNorm θ)) ≤ (1 + 2 / κ) * Real.exp (-(κ / 2 * sqNorm θ)) := by
  have hs : 0 ≤ sqNorm θ := sqNorm_nonneg θ
  have hκ0 : κ ≠ 0 := hκ.ne'
  have ht : |θ j| ≤ 1 + sqNorm θ := by
    have h1 := sq_le_sqNorm θ j
    have h2 : θ j ^ 2 = |θ j| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (θ j)]
  have hsplit : Real.exp (-(κ * sqNorm θ)) =
      Real.exp (-(κ / 2 * sqNorm θ)) * Real.exp (-(κ / 2 * sqNorm θ)) := by
    rw [← Real.exp_add]
    ring_nf
  have he1 : Real.exp (-(κ / 2 * sqNorm θ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hx : κ / 2 * sqNorm θ ≤ Real.exp (κ / 2 * sqNorm θ) := by
    linarith [Real.add_one_le_exp (κ / 2 * sqNorm θ)]
  have hsb : sqNorm θ * Real.exp (-(κ / 2 * sqNorm θ)) ≤ 2 / κ := by
    have hpos := Real.exp_pos (κ / 2 * sqNorm θ)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have e : sqNorm θ = 2 / κ * (κ / 2 * sqNorm θ) := by
      field_simp
    calc sqNorm θ = 2 / κ * (κ / 2 * sqNorm θ) := e
      _ ≤ 2 / κ * Real.exp (κ / 2 * sqNorm θ) := mul_le_mul_of_nonneg_left hx (by positivity)
  have he := Real.exp_pos (-(κ / 2 * sqNorm θ))
  calc |θ j| * Real.exp (-(κ * sqNorm θ)) ≤ (1 + sqNorm θ) * Real.exp (-(κ * sqNorm θ)) :=
        mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    _ = Real.exp (-(κ / 2 * sqNorm θ)) * Real.exp (-(κ / 2 * sqNorm θ)) +
          (sqNorm θ * Real.exp (-(κ / 2 * sqNorm θ))) * Real.exp (-(κ / 2 * sqNorm θ)) := by
        rw [hsplit]
        ring
    _ ≤ 1 * Real.exp (-(κ / 2 * sqNorm θ)) + 2 / κ * Real.exp (-(κ / 2 * sqNorm θ)) :=
        add_le_add (mul_le_mul_of_nonneg_right he1 he.le) (mul_le_mul_of_nonneg_right hsb he.le)
    _ = (1 + 2 / κ) * Real.exp (-(κ / 2 * sqNorm θ)) := by ring

lemma gaussKernel'_le_of_not_mem_box {κ : ℝ} (hκ : 0 < κ) {j : Fin 3} {θ : Fin 3 → ℝ}
    (h : θ ∉ box j) :
    |gaussKernel' κ j θ| ≤ 2 * κ * (1 / (κ * (Real.pi / 2) ^ 2) + 1 / (κ * (Real.pi / 2) ^ 2) ^ 2) *
      ((1 + 2 / κ) * Real.exp (-(κ / 2 * sqNorm θ))) := by
  have hs := sqNorm_ge_of_not_mem_box h
  have hq₀ : 0 < κ * (Real.pi / 2) ^ 2 := by positivity
  have hq : κ * (Real.pi / 2) ^ 2 ≤ κ * sqNorm θ := mul_le_mul_of_nonneg_left hs hκ.le
  have hqpos : 0 < κ * sqNorm θ := lt_of_lt_of_le hq₀ hq
  have hspos : 0 < sqNorm θ := lt_of_lt_of_le (by positivity) hs
  have h1 : 1 / (κ * sqNorm θ) ≤ 1 / (κ * (Real.pi / 2) ^ 2) := one_div_le_one_div_of_le hq₀ hq
  have h2 : 1 / (κ * sqNorm θ) ^ 2 ≤ 1 / (κ * (Real.pi / 2) ^ 2) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hq₀.le hq 2)
  have hb := abs_mul_exp_le hκ θ j
  have habs : |gaussKernel' κ j θ| = 2 * κ * (|θ j| * Real.exp (-(κ * sqNorm θ))) *
      (1 / (κ * sqNorm θ) + 1 / (κ * sqNorm θ) ^ 2) := by
    unfold gaussKernel'
    rw [abs_mul (-(2 * κ * θ j) * Real.exp (-(κ * sqNorm θ))), abs_mul (-(2 * κ * θ j)), abs_neg,
      abs_mul (2 * κ) (θ j), abs_of_pos (by positivity : (0 : ℝ) < 2 * κ),
      abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (κ * sqNorm θ) + 1 / (κ * sqNorm θ) ^ 2)]
    ring
  rw [habs]
  calc 2 * κ * (|θ j| * Real.exp (-(κ * sqNorm θ))) * (1 / (κ * sqNorm θ) + 1 / (κ * sqNorm θ) ^ 2)
      ≤ 2 * κ * ((1 + 2 / κ) * Real.exp (-(κ / 2 * sqNorm θ))) *
          (1 / (κ * (Real.pi / 2) ^ 2) + 1 / (κ * (Real.pi / 2) ^ 2) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) (add_le_add h1 h2)
          (by positivity) (by positivity)
    _ = _ := by ring

open scoped Classical in
/-- Statement 4: the derivative in the angle `j` of `1_{box j}/D - e^{-κ|θ|²}/(κ|θ|²)` is integrable. -/
theorem integrable_derivDifference (j : Fin 3) {κ c A B : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    {D D' : (Fin 3 → ℝ) → ℝ} (hD : Continuous D) (hD' : Continuous D')
    (hlow : ∀ θ ∈ box j, c * sqNorm θ ≤ D θ)
    (hA : ∀ θ : Fin 3 → ℝ, |D θ - κ * sqNorm θ| ≤ A * sqNorm θ ^ 2)
    (hB : ∀ θ : Fin 3 → ℝ, |D' θ - 2 * κ * θ j| ≤ B * (sqNorm θ * Real.sqrt (sqNorm θ))) :
    MeasureTheory.Integrable (fun θ : Fin 3 → ℝ =>
      (if θ ∈ box j then -(D' θ) / D θ ^ 2 else 0) - gaussKernel' κ j θ) := by
  obtain ⟨C, hC0, hCb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ box j, sqNorm θ ≠ 0 →
      |-(D' θ) / D θ ^ 2 - -(2 * κ * θ j) / (κ * sqNorm θ) ^ 2| ≤ C / Real.sqrt (sqNorm θ) := by
    have hA0 := A_nonneg hA
    have hB0 := B_nonneg hB
    exact ⟨_, by positivity, fun θ hθ hs => derivDifference_le j hκ hc hlow hA hB θ hθ hs⟩
  obtain ⟨K, hK0, hKb⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ θ : Fin 3 → ℝ, θ ∉ box j →
      |gaussKernel' κ j θ| ≤ K * Real.exp (-(κ / 2 * sqNorm θ)) := by
    refine ⟨2 * κ * (1 / (κ * (Real.pi / 2) ^ 2) + 1 / (κ * (Real.pi / 2) ^ 2) ^ 2) * (1 + 2 / κ),
      by positivity, fun θ hθ => ?_⟩
    calc |gaussKernel' κ j θ| ≤ _ := gaussKernel'_le_of_not_mem_box hκ hθ
      _ = _ := by ring
  have hbox : IntegrableOn
      (fun θ : Fin 3 → ℝ => C * (1 / Real.sqrt (sqNorm θ)) + κ * Real.pi) (box j) :=
    Integrable.add (Integrable.const_mul (integrableOn_inv_sqrt_sqNorm j) C)
      (continuousOn_const.integrableOn_compact (isCompact_box j))
  have hG : Integrable (fun θ : Fin 3 → ℝ => K * Real.exp (-(κ / 2 * sqNorm θ))) :=
    (integrable_exp_neg_sqNorm (by positivity)).const_mul K
  have hDm : Measurable D := hD.measurable
  have hD'm : Measurable D' := hD'.measurable
  have hm : Measurable (fun θ : Fin 3 → ℝ =>
      (if θ ∈ box j then -(D' θ) / D θ ^ 2 else 0) - gaussKernel' κ j θ) := by
    refine Measurable.sub ?_ (measurable_gaussKernel' κ j)
    exact Measurable.ite (measurableSet_box j) (by fun_prop) measurable_const
  refine Integrable.mono' ((hbox.integrable_indicator (measurableSet_box j)).add hG)
    hm.aestronglyMeasurable (ae_of_all _ (fun θ => ?_))
  simp only [Pi.add_apply, Set.indicator_apply, Real.norm_eq_abs]
  have hGnn : 0 ≤ K * Real.exp (-(κ / 2 * sqNorm θ)) := by positivity
  by_cases hθ : θ ∈ box j
  · rw [ite_eq_left hθ, ite_eq_left hθ]
    by_cases hs : sqNorm θ = 0
    · have h0 : θ = 0 := (sqNorm_eq_zero_iff θ).mp hs
      have hD0 : D θ = 0 := by
        have h1 := hA θ
        rw [hs] at h1
        simpa using h1
      have hgk : gaussKernel' κ j θ = 0 := by simp [gaussKernel', h0]
      have hz : |-(D' θ) / D θ ^ 2 - gaussKernel' κ j θ| = 0 := by
        rw [hD0, hgk]
        simp
      rw [hz]
      positivity
    · have h2 := hCb θ hθ hs
      have h3 := gaussKernel'_sub_le hκ j θ hs
      have hθj : κ * |θ j| ≤ κ * Real.pi :=
        mul_le_mul_of_nonneg_left (abs_le_pi_of_mem_box hθ j) hκ.le
      have hsplit : -(D' θ) / D θ ^ 2 - gaussKernel' κ j θ =
          (-(D' θ) / D θ ^ 2 - -(2 * κ * θ j) / (κ * sqNorm θ) ^ 2) +
            (-(2 * κ * θ j) / (κ * sqNorm θ) ^ 2 - gaussKernel' κ j θ) := by ring
      rw [hsplit]
      calc |(-(D' θ) / D θ ^ 2 - -(2 * κ * θ j) / (κ * sqNorm θ) ^ 2) +
            (-(2 * κ * θ j) / (κ * sqNorm θ) ^ 2 - gaussKernel' κ j θ)|
          ≤ |-(D' θ) / D θ ^ 2 - -(2 * κ * θ j) / (κ * sqNorm θ) ^ 2| +
              |-(2 * κ * θ j) / (κ * sqNorm θ) ^ 2 - gaussKernel' κ j θ| := abs_add_le _ _
        _ ≤ C / Real.sqrt (sqNorm θ) + κ * |θ j| := add_le_add h2 h3
        _ ≤ C * (1 / Real.sqrt (sqNorm θ)) + κ * Real.pi + K * Real.exp (-(κ / 2 * sqNorm θ)) := by
          rw [mul_one_div]
          linarith
  · rw [ite_eq_right hθ, ite_eq_right hθ, zero_sub, abs_neg, zero_add]
    exact hKb θ hθ

/-- Statement 4, second part: `1/D` is integrable on the domain. -/
theorem integrableOn_inv_D (j : Fin 3) {κ c A : ℝ} (hc : 0 < c) {D : (Fin 3 → ℝ) → ℝ}
    (hD : Continuous D)
    (hlow : ∀ θ ∈ box j, c * sqNorm θ ≤ D θ)
    (hA : ∀ θ : Fin 3 → ℝ, |D θ - κ * sqNorm θ| ≤ A * sqNorm θ ^ 2) :
    MeasureTheory.IntegrableOn (fun θ => 1 / D θ) (box j) := by
  have hDm : Measurable D := hD.measurable
  refine Integrable.mono' (Integrable.const_mul (integrableOn_inv_sqNorm j) c⁻¹)
    (by fun_prop : Measurable fun θ : Fin 3 → ℝ => 1 / D θ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_box j)).2 (ae_of_all _ (fun θ hθ => ?_))
  by_cases hs : sqNorm θ = 0
  · have hD0 : D θ = 0 := by
      have h1 := hA θ
      rw [hs] at h1
      simpa using h1
    rw [hD0, hs]
    simp
  · have hspos : 0 < sqNorm θ := lt_of_le_of_ne (sqNorm_nonneg θ) (Ne.symm hs)
    have hDpos : 0 < D θ := lt_of_lt_of_le (mul_pos hc hspos) (hlow θ hθ)
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hDpos)]
    calc 1 / D θ ≤ 1 / (c * sqNorm θ) := one_div_le_one_div_of_le (mul_pos hc hspos) (hlow θ hθ)
      _ = c⁻¹ * (1 / sqNorm θ) := by rw [one_div, mul_inv, one_div]

lemma integrable_gaussKernel {κ : ℝ} (hκ : 0 < κ) : Integrable (gaussKernel κ) := by
  have h1 : Integrable ((Metric.ball (0 : Fin 3 → ℝ) 5).indicator
      (fun θ : Fin 3 → ℝ => κ⁻¹ * (1 / ‖θ‖ ^ 2))) :=
    IntegrableOn.integrable_indicator (Integrable.const_mul integrableOn_ball_inv_norm_sq κ⁻¹)
      measurableSet_ball
  have h2 : Integrable (fun θ : Fin 3 → ℝ => (25 * κ)⁻¹ * Real.exp (-(κ * sqNorm θ))) :=
    (integrable_exp_neg_sqNorm hκ).const_mul _
  refine (h1.add h2).mono' (measurable_gaussKernel κ).aestronglyMeasurable
    (ae_of_all _ (fun θ => ?_))
  rw [Pi.add_apply, Real.norm_eq_abs]
  unfold gaussKernel
  have hpos2 : 0 ≤ (25 * κ)⁻¹ * Real.exp (-(κ * sqNorm θ)) := by positivity
  have hind0 : 0 ≤ (Metric.ball (0 : Fin 3 → ℝ) 5).indicator
      (fun θ : Fin 3 → ℝ => κ⁻¹ * (1 / ‖θ‖ ^ 2)) θ :=
    Set.indicator_nonneg (fun x _ => mul_nonneg (inv_nonneg.mpr hκ.le)
      (one_div_nonneg.mpr (by positivity))) θ
  by_cases h0 : sqNorm θ = 0
  · have hz : |Real.exp (-(κ * sqNorm θ)) / (κ * sqNorm θ)| = 0 := by
      rw [h0]
      simp
    rw [hz]
    linarith [hind0, hpos2]
  · have hspos : 0 < sqNorm θ := lt_of_le_of_ne (sqNorm_nonneg θ) (Ne.symm h0)
    have hq : 0 < κ * sqNorm θ := mul_pos hκ hspos
    have he : 0 < Real.exp (-(κ * sqNorm θ)) := Real.exp_pos _
    rw [abs_of_pos (div_pos he hq)]
    by_cases hb : θ ∈ Metric.ball (0 : Fin 3 → ℝ) 5
    · rw [Set.indicator_of_mem hb]
      have hθ0 : θ ≠ 0 := fun h => h0 ((sqNorm_eq_zero_iff θ).mpr h)
      have hn : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
      have h3 : Real.exp (-(κ * sqNorm θ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : Real.exp (-(κ * sqNorm θ)) / (κ * sqNorm θ) ≤ 1 / (κ * sqNorm θ) :=
        div_le_div_of_nonneg_right h3 hq.le
      have h5 : 1 / (κ * sqNorm θ) ≤ κ⁻¹ * (1 / ‖θ‖ ^ 2) := by
        calc 1 / (κ * sqNorm θ) = κ⁻¹ * (1 / sqNorm θ) := by rw [one_div, mul_inv, one_div]
          _ ≤ κ⁻¹ * (1 / ‖θ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
              (sq_norm_le_sqNorm θ)) (by positivity)
      linarith
    · rw [Set.indicator_of_notMem hb]
      have hb' : 5 ≤ ‖θ‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hb
        linarith
      have h25 : 25 ≤ sqNorm θ := by
        have h6 := sq_norm_le_sqNorm θ
        nlinarith
      have h7 : Real.exp (-(κ * sqNorm θ)) / (κ * sqNorm θ) ≤
          (25 * κ)⁻¹ * Real.exp (-(κ * sqNorm θ)) := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left he.le (by positivity) (by nlinarith [h25, hκ])
      linarith

/-! ## 5. The integration by parts in the angle `j` -/

lemma continuous_update_line (θ₀ : Fin 3 → ℝ) (j : Fin 3) :
    Continuous fun s : ℝ => Function.update θ₀ j s :=
  continuous_const.update j continuous_id'

lemma sqNorm_update_pos {j : Fin 3} {θ₀ : Fin 3 → ℝ} (hS : 0 < sqNorm (Function.update θ₀ j 0))
    (s : ℝ) : 0 < sqNorm (Function.update θ₀ j s) := by
  rw [sqNorm_update]
  positivity

lemma integrable_kernel_line {κ : ℝ} (hκ : 0 < κ) (j : Fin 3) (θ₀ : Fin 3 → ℝ)
    (hS : 0 < sqNorm (Function.update θ₀ j 0)) :
    Integrable (fun s : ℝ => gaussKernel κ (Function.update θ₀ j s)) := by
  refine ((integrable_exp_neg_mul_sq hκ).const_mul (κ * sqNorm (Function.update θ₀ j 0))⁻¹).mono'
    ((measurable_gaussKernel κ).comp (continuous_update_line θ₀ j).measurable).aestronglyMeasurable
    (ae_of_all _ (fun s => ?_))
  have hq : 0 < κ * sqNorm (Function.update θ₀ j s) := mul_pos hκ (sqNorm_update_pos hS s)
  unfold gaussKernel
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hq), sqNorm_update θ₀ j s]
  have h1 : Real.exp (-(κ * (s ^ 2 + sqNorm (Function.update θ₀ j 0)))) ≤ Real.exp (-κ * s ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_pos hκ hS])
  have h2 : κ * sqNorm (Function.update θ₀ j 0) ≤ κ * (s ^ 2 + sqNorm (Function.update θ₀ j 0)) := by
    nlinarith [mul_nonneg hκ.le (sq_nonneg s)]
  calc Real.exp (-(κ * (s ^ 2 + sqNorm (Function.update θ₀ j 0)))) /
        (κ * (s ^ 2 + sqNorm (Function.update θ₀ j 0)))
      ≤ Real.exp (-κ * s ^ 2) / (κ * sqNorm (Function.update θ₀ j 0)) :=
        div_le_div₀ (Real.exp_pos _).le h1 (by positivity) h2
    _ = (κ * sqNorm (Function.update θ₀ j 0))⁻¹ * Real.exp (-κ * s ^ 2) := by
        rw [div_eq_inv_mul]

lemma integrable_kernel'_line {κ : ℝ} (hκ : 0 < κ) (j : Fin 3) (θ₀ : Fin 3 → ℝ)
    (hS : 0 < sqNorm (Function.update θ₀ j 0)) :
    Integrable (fun s : ℝ => gaussKernel' κ j (Function.update θ₀ j s)) := by
  have hq₀ : 0 < κ * sqNorm (Function.update θ₀ j 0) := mul_pos hκ hS
  refine ((integrable_mul_exp_neg_mul_sq hκ).norm.const_mul
      (2 * κ * (1 / (κ * sqNorm (Function.update θ₀ j 0)) +
        1 / (κ * sqNorm (Function.update θ₀ j 0)) ^ 2))).mono'
    ((measurable_gaussKernel' κ j).comp (continuous_update_line θ₀ j).measurable).aestronglyMeasurable
    (ae_of_all _ (fun s => ?_))
  have hq : κ * sqNorm (Function.update θ₀ j 0) ≤ κ * sqNorm (Function.update θ₀ j s) := by
    rw [sqNorm_update θ₀ j s]
    nlinarith [mul_nonneg hκ.le (sq_nonneg s)]
  have hqpos : 0 < κ * sqNorm (Function.update θ₀ j s) := lt_of_lt_of_le hq₀ hq
  have hSs : 0 < sqNorm (Function.update θ₀ j s) := sqNorm_update_pos hS s
  have h1 := one_div_le_one_div_of_le hq₀ hq
  have h2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hq₀.le hq 2)
  have h3 : Real.exp (-(κ * sqNorm (Function.update θ₀ j s))) ≤ Real.exp (-κ * s ^ 2) := by
    rw [Real.exp_le_exp, sqNorm_update θ₀ j s]
    nlinarith [mul_pos hκ hS]
  have hlhs : ‖gaussKernel' κ j (Function.update θ₀ j s)‖ =
      2 * κ * |s| * Real.exp (-(κ * sqNorm (Function.update θ₀ j s))) *
        (1 / (κ * sqNorm (Function.update θ₀ j s)) + 1 / (κ * sqNorm (Function.update θ₀ j s)) ^ 2) := by
    unfold gaussKernel'
    rw [Function.update_self, Real.norm_eq_abs,
      abs_mul (-(2 * κ * s) * Real.exp (-(κ * sqNorm (Function.update θ₀ j s)))),
      abs_mul (-(2 * κ * s)), abs_neg, abs_mul (2 * κ) s,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * κ), abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (κ * sqNorm (Function.update θ₀ j s)) +
        1 / (κ * sqNorm (Function.update θ₀ j s)) ^ 2)]
  have hrhs : ‖s * Real.exp (-κ * s ^ 2)‖ = |s| * Real.exp (-κ * s ^ 2) := by
    rw [Real.norm_eq_abs, abs_mul s, abs_of_pos (Real.exp_pos _)]
  rw [hlhs, hrhs]
  calc 2 * κ * |s| * Real.exp (-(κ * sqNorm (Function.update θ₀ j s))) *
        (1 / (κ * sqNorm (Function.update θ₀ j s)) + 1 / (κ * sqNorm (Function.update θ₀ j s)) ^ 2)
      ≤ 2 * κ * |s| * Real.exp (-κ * s ^ 2) *
          (1 / (κ * sqNorm (Function.update θ₀ j 0)) + 1 / (κ * sqNorm (Function.update θ₀ j 0)) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (add_le_add h1 h2)
          (by positivity) (by positivity)
    _ = _ := by ring

lemma kernel_parts {κ : ℝ} (hκ : 0 < κ) (j : Fin 3) (θ₀ : Fin 3 → ℝ)
    (hS : 0 < sqNorm (Function.update θ₀ j 0)) (m ρ : ℝ) :
    m * ∫ s, Real.cos (m * s + ρ) * gaussKernel κ (Function.update θ₀ j s) =
      -∫ s, Real.sin (m * s + ρ) * gaussKernel' κ j (Function.update θ₀ j s) := by
  have hE := integrable_kernel_line hκ j θ₀ hS
  have hE' := integrable_kernel'_line hκ j θ₀ hS
  have hu : ∀ x ∈ tsupport (fun s : ℝ => Real.sin (m * s + ρ)),
      HasDerivAt (fun s => gaussKernel κ (Function.update θ₀ j s))
        (gaussKernel' κ j (Function.update θ₀ j x)) x :=
    fun x _ => hasDerivAt_gaussKernel hκ j θ₀ x (sqNorm_update_pos hS x).ne'
  have hv : ∀ x ∈ tsupport (fun s => gaussKernel κ (Function.update θ₀ j s)),
      HasDerivAt (fun s : ℝ => Real.sin (m * s + ρ)) (Real.cos (m * x + ρ) * m) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => m * y + ρ) (m * 1 + 0) x :=
      ((hasDerivAt_id' x).const_mul m).add (hasDerivAt_const x ρ)
    have h := hlin.sin
    convert h using 1
    ring
  have hcm : AEStronglyMeasurable (fun s : ℝ => Real.cos (m * s + ρ) * m) volume :=
    (by fun_prop : Continuous fun s : ℝ => Real.cos (m * s + ρ) * m).aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun s : ℝ => Real.sin (m * s + ρ)) volume :=
    (by fun_prop : Continuous fun s : ℝ => Real.sin (m * s + ρ)).aestronglyMeasurable
  have huv' : Integrable (fun s => gaussKernel κ (Function.update θ₀ j s) * (Real.cos (m * s + ρ) * m)) :=
    (hE.bdd_mul hcm (c := |m|) (ae_of_all _ (fun s => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)))).congr
      (ae_of_all _ (fun s => mul_comm _ _))
  have hu'v : Integrable (fun s => gaussKernel' κ j (Function.update θ₀ j s) * Real.sin (m * s + ρ)) :=
    (hE'.bdd_mul hsm (c := 1) (ae_of_all _ (fun s => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _))).congr (ae_of_all _ (fun s => mul_comm _ _))
  have huv : Integrable (fun s => gaussKernel κ (Function.update θ₀ j s) * Real.sin (m * s + ρ)) :=
    (hE.bdd_mul hsm (c := 1) (ae_of_all _ (fun s => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _))).congr (ae_of_all _ (fun s => mul_comm _ _))
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  calc m * ∫ s, Real.cos (m * s + ρ) * gaussKernel κ (Function.update θ₀ j s)
      = ∫ s, gaussKernel κ (Function.update θ₀ j s) * (Real.cos (m * s + ρ) * m) := by
        rw [← integral_const_mul]
        congr 1
        funext s
        ring
    _ = -∫ s, gaussKernel' κ j (Function.update θ₀ j s) * Real.sin (m * s + ρ) := h
    _ = -∫ s, Real.sin (m * s + ρ) * gaussKernel' κ j (Function.update θ₀ j s) := by
        congr 1
        congr 1
        funext s
        ring

lemma box_parts (j : Fin 3) {D D' : (Fin 3 → ℝ) → ℝ} (hD : Continuous D) (hD' : Continuous D')
    (hderiv : ∀ θ : Fin 3 → ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => D (Function.update θ j s)) (D' (Function.update θ j t)) t)
    (hper : ∀ θ : Fin 3 → ℝ, D (Function.update θ j (θ j + 2 * Real.pi)) = D θ)
    (θ₀ : Fin 3 → ℝ) (hDne : ∀ s ∈ Set.Icc (-Real.pi) Real.pi, D (Function.update θ₀ j s) ≠ 0)
    (m : ℤ) (ρ : ℝ) :
    (m : ℝ) * ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s + ρ) / D (Function.update θ₀ j s) =
      ∫ s in (-Real.pi)..Real.pi,
        Real.sin ((m : ℝ) * s + ρ) * (D' (Function.update θ₀ j s) / D (Function.update θ₀ j s) ^ 2) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hI : Set.uIcc (-Real.pi) Real.pi = Set.Icc (-Real.pi) Real.pi := Set.uIcc_of_le hpi
  have hℓ := continuous_update_line θ₀ j
  have hDl : Continuous fun s : ℝ => D (Function.update θ₀ j s) := hD.comp hℓ
  have hD'l : Continuous fun s : ℝ => D' (Function.update θ₀ j s) := hD'.comp hℓ
  have hu : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s : ℝ => (D (Function.update θ₀ j s))⁻¹)
        (-(D' (Function.update θ₀ j x)) / D (Function.update θ₀ j x) ^ 2) x := by
    intro x hx
    rw [hI] at hx
    exact (hderiv θ₀ x).inv (hDne x hx)
  have hv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s : ℝ => Real.sin ((m : ℝ) * s + ρ)) (Real.cos ((m : ℝ) * x + ρ) * m) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => (m : ℝ) * y + ρ) ((m : ℝ) * 1 + 0) x :=
      ((hasDerivAt_id' x).const_mul (m : ℝ)).add (hasDerivAt_const x ρ)
    have h := hlin.sin
    convert h using 1
    ring
  have hu' : IntervalIntegrable
      (fun x : ℝ => -(D' (Function.update θ₀ j x)) / D (Function.update θ₀ j x) ^ 2)
      volume (-Real.pi) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    exact (hD'l.neg.continuousOn).div ((hDl.pow 2).continuousOn)
      (fun x hx => pow_ne_zero 2 (hDne x hx))
  have hv' : IntervalIntegrable (fun x : ℝ => Real.cos ((m : ℝ) * x + ρ) * m) volume
      (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun x : ℝ => Real.cos ((m : ℝ) * x + ρ) * m).intervalIntegrable _ _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hb1 : D (Function.update θ₀ j Real.pi) = D (Function.update θ₀ j (-Real.pi)) := by
    have h1 := hper (Function.update θ₀ j (-Real.pi))
    rw [Function.update_self, Function.update_idem,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    exact h1
  have hb2 : Real.sin ((m : ℝ) * Real.pi + ρ) = Real.sin ((m : ℝ) * -Real.pi + ρ) := by
    rw [← Real.sin_add_int_mul_two_pi ((m : ℝ) * -Real.pi + ρ) m]
    congr 1
    ring
  rw [hb1, hb2, sub_self, zero_sub] at h
  rw [← intervalIntegral.integral_const_mul]
  calc ∫ s in (-Real.pi)..Real.pi, (m : ℝ) * (Real.cos ((m : ℝ) * s + ρ) / D (Function.update θ₀ j s))
      = ∫ s in (-Real.pi)..Real.pi,
          (D (Function.update θ₀ j s))⁻¹ * (Real.cos ((m : ℝ) * s + ρ) * m) := by
        refine intervalIntegral.integral_congr (fun s _ => ?_)
        ring
    _ = -∫ s in (-Real.pi)..Real.pi,
          -(D' (Function.update θ₀ j s)) / D (Function.update θ₀ j s) ^ 2 *
            Real.sin ((m : ℝ) * s + ρ) := h
    _ = ∫ s in (-Real.pi)..Real.pi,
          Real.sin ((m : ℝ) * s + ρ) *
            (D' (Function.update θ₀ j s) / D (Function.update θ₀ j s) ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr (fun s _ => ?_)
        ring

open scoped Classical in
lemma line_identity {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (j : Fin 3) {D D' : (Fin 3 → ℝ) → ℝ}
    (hD : Continuous D) (hD' : Continuous D')
    (hderiv : ∀ θ : Fin 3 → ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => D (Function.update θ j s)) (D' (Function.update θ j t)) t)
    (hper : ∀ θ : Fin 3 → ℝ, D (Function.update θ j (θ j + 2 * Real.pi)) = D θ)
    (hlow : ∀ θ ∈ box j, c * sqNorm θ ≤ D θ)
    (θ₀ : Fin 3 → ℝ) (k : Fin 3) (hkj : k ≠ j) (hk : θ₀ k ≠ 0) (m : ℤ) (ρ : ℝ) :
    (m : ℝ) * ∫ s, Real.cos ((m : ℝ) * s + ρ) *
        ((if Function.update θ₀ j s ∈ box j then 1 / D (Function.update θ₀ j s) else 0) -
          gaussKernel κ (Function.update θ₀ j s)) =
      -∫ s, Real.sin ((m : ℝ) * s + ρ) *
        ((if Function.update θ₀ j s ∈ box j then
            -(D' (Function.update θ₀ j s)) / D (Function.update θ₀ j s) ^ 2 else 0) -
          gaussKernel' κ j (Function.update θ₀ j s)) := by
  have hS : 0 < sqNorm (Function.update θ₀ j 0) := by
    have h1 := sq_le_sqNorm (Function.update θ₀ j 0) k
    rw [Function.update_of_ne hkj] at h1
    exact lt_of_lt_of_le (by positivity) h1
  have hK := kernel_parts hκ j θ₀ hS (m : ℝ) ρ
  have hE := integrable_kernel_line hκ j θ₀ hS
  have hE' := integrable_kernel'_line hκ j θ₀ hS
  have hcs : AEStronglyMeasurable (fun s : ℝ => Real.cos ((m : ℝ) * s + ρ)) volume :=
    (by fun_prop : Continuous fun s : ℝ => Real.cos ((m : ℝ) * s + ρ)).aestronglyMeasurable
  have hsn : AEStronglyMeasurable (fun s : ℝ => Real.sin ((m : ℝ) * s + ρ)) volume :=
    (by fun_prop : Continuous fun s : ℝ => Real.sin ((m : ℝ) * s + ρ)).aestronglyMeasurable
  have hI2 : Integrable
      (fun s : ℝ => Real.cos ((m : ℝ) * s + ρ) * gaussKernel κ (Function.update θ₀ j s)) :=
    hE.bdd_mul hcs (c := 1) (ae_of_all _ (fun s => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _))
  have hI4 : Integrable
      (fun s : ℝ => Real.sin ((m : ℝ) * s + ρ) * gaussKernel' κ j (Function.update θ₀ j s)) :=
    hE'.bdd_mul hsn (c := 1) (ae_of_all _ (fun s => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _))
  by_cases hin : ∀ i, i ≠ j → |θ₀ i| ≤ Real.pi / 2
  · have hmem : ∀ s, Function.update θ₀ j s ∈ box j ↔ s ∈ Set.Icc (-Real.pi) Real.pi := by
      intro s
      rw [mem_box_iff, Function.update_self, Set.mem_Icc, ← abs_le]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, fun i hi => ?_⟩
        rw [Function.update_of_ne hi]
        exact hin i hi
    have hDpos : ∀ s ∈ Set.Icc (-Real.pi) Real.pi, 0 < D (Function.update θ₀ j s) := fun s hs =>
      lt_of_lt_of_le (mul_pos hc (sqNorm_update_pos hS s)) (hlow _ ((hmem s).2 hs))
    have hℓ := continuous_update_line θ₀ j
    have hDl : Continuous fun s : ℝ => D (Function.update θ₀ j s) := hD.comp hℓ
    have hD'l : Continuous fun s : ℝ => D' (Function.update θ₀ j s) := hD'.comp hℓ
    have e1 : (fun s : ℝ => Real.cos ((m : ℝ) * s + ρ) *
        ((if Function.update θ₀ j s ∈ box j then 1 / D (Function.update θ₀ j s) else 0) -
          gaussKernel κ (Function.update θ₀ j s))) =
        fun s => (Set.Icc (-Real.pi) Real.pi).indicator
          (fun s => Real.cos ((m : ℝ) * s + ρ) / D (Function.update θ₀ j s)) s -
          Real.cos ((m : ℝ) * s + ρ) * gaussKernel κ (Function.update θ₀ j s) := by
      funext s
      by_cases hs : s ∈ Set.Icc (-Real.pi) Real.pi
      · simp only [ite_eq_left ((hmem s).2 hs), Set.indicator_of_mem hs]
        ring
      · simp only [ite_eq_right (fun h => hs ((hmem s).1 h)), Set.indicator_of_notMem hs]
        ring
    have e2 : (fun s : ℝ => Real.sin ((m : ℝ) * s + ρ) *
        ((if Function.update θ₀ j s ∈ box j then
            -(D' (Function.update θ₀ j s)) / D (Function.update θ₀ j s) ^ 2 else 0) -
          gaussKernel' κ j (Function.update θ₀ j s))) =
        fun s => (Set.Icc (-Real.pi) Real.pi).indicator
          (fun s => Real.sin ((m : ℝ) * s + ρ) *
            (-(D' (Function.update θ₀ j s)) / D (Function.update θ₀ j s) ^ 2)) s -
          Real.sin ((m : ℝ) * s + ρ) * gaussKernel' κ j (Function.update θ₀ j s) := by
      funext s
      by_cases hs : s ∈ Set.Icc (-Real.pi) Real.pi
      · simp only [ite_eq_left ((hmem s).2 hs), Set.indicator_of_mem hs]
        ring
      · simp only [ite_eq_right (fun h => hs ((hmem s).1 h)), Set.indicator_of_notMem hs]
        ring
    have hI1 : Integrable ((Set.Icc (-Real.pi) Real.pi).indicator
        (fun s : ℝ => Real.cos ((m : ℝ) * s + ρ) / D (Function.update θ₀ j s))) := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
      refine ContinuousOn.integrableOn_Icc ?_
      exact ((by fun_prop : Continuous fun s : ℝ => Real.cos ((m : ℝ) * s + ρ)).continuousOn).div
        hDl.continuousOn (fun s hs => (hDpos s hs).ne')
    have hI3 : Integrable ((Set.Icc (-Real.pi) Real.pi).indicator
        (fun s : ℝ => Real.sin ((m : ℝ) * s + ρ) *
          (-(D' (Function.update θ₀ j s)) / D (Function.update θ₀ j s) ^ 2))) := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
      refine ContinuousOn.integrableOn_Icc ?_
      exact ((by fun_prop : Continuous fun s : ℝ => Real.sin ((m : ℝ) * s + ρ)).continuousOn).mul
        ((hD'l.neg.continuousOn).div ((hDl.pow 2).continuousOn)
          (fun s hs => pow_ne_zero 2 (hDpos s hs).ne'))
    have hB := box_parts j hD hD' hderiv hper θ₀ (fun s hs => (hDpos s hs).ne') m ρ
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [e1, e2, integral_sub hI1 hI2, integral_sub hI3 hI4,
      integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hpi, ← intervalIntegral.integral_of_le hpi]
    have hneg : ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s + ρ) *
          (-(D' (Function.update θ₀ j s)) / D (Function.update θ₀ j s) ^ 2) =
        -∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s + ρ) *
          (D' (Function.update θ₀ j s) / D (Function.update θ₀ j s) ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      ring
    rw [mul_sub, hB, hK, hneg]
    ring
  · have hnot : ∀ s, Function.update θ₀ j s ∉ box j := by
      intro s hs
      rw [mem_box_iff] at hs
      apply hin
      intro i hi
      have h1 := hs.2 i hi
      rwa [Function.update_of_ne hi] at h1
    have e1 : (fun s : ℝ => Real.cos ((m : ℝ) * s + ρ) *
        ((if Function.update θ₀ j s ∈ box j then 1 / D (Function.update θ₀ j s) else 0) -
          gaussKernel κ (Function.update θ₀ j s))) =
        fun s => -(Real.cos ((m : ℝ) * s + ρ) * gaussKernel κ (Function.update θ₀ j s)) := by
      funext s
      rw [ite_eq_right (hnot s)]
      ring
    have e2 : (fun s : ℝ => Real.sin ((m : ℝ) * s + ρ) *
        ((if Function.update θ₀ j s ∈ box j then
            -(D' (Function.update θ₀ j s)) / D (Function.update θ₀ j s) ^ 2 else 0) -
          gaussKernel' κ j (Function.update θ₀ j s))) =
        fun s => -(Real.sin ((m : ℝ) * s + ρ) * gaussKernel' κ j (Function.update θ₀ j s)) := by
      funext s
      rw [ite_eq_right (hnot s)]
      ring
    rw [e1, e2, integral_neg, integral_neg, mul_neg, hK]

lemma integral_eq_iterated (j : Fin 3) (h : (Fin 3 → ℝ) → ℝ) (hh : Integrable h) :
    ∫ θ, h θ = ∫ θ' : Fin 2 → ℝ, ∫ s : ℝ, h (Fin.insertNth j s θ') := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j).symm
  have hint : Integrable (fun p : ℝ × (Fin 2 → ℝ) => h (Fin.insertNth j p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hh
  calc ∫ θ, h θ = ∫ p : ℝ × (Fin 2 → ℝ), h (Fin.insertNth j p.1 p.2) := (he.integral_comp' h).symm
    _ = ∫ θ' : Fin 2 → ℝ, ∫ s : ℝ, h (Fin.insertNth j s θ') := integral_prod_symm _ hint

open scoped Classical in
/-- Statement 5: one integration by parts in the angle `j`. -/
theorem integral_by_parts (j : Fin 3) (κ c A B : ℝ) (hκ : 0 < κ) (hc : 0 < c)
    (D D' : (Fin 3 → ℝ) → ℝ) (hD : Continuous D) (hD' : Continuous D')
    (hderiv : ∀ θ : Fin 3 → ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => D (Function.update θ j s)) (D' (Function.update θ j t)) t)
    (hper : ∀ θ : Fin 3 → ℝ, D (Function.update θ j (θ j + 2 * Real.pi)) = D θ)
    (hlow : ∀ θ ∈ box j, c * sqNorm θ ≤ D θ)
    (hA : ∀ θ : Fin 3 → ℝ, |D θ - κ * sqNorm θ| ≤ A * sqNorm θ ^ 2)
    (hB : ∀ θ : Fin 3 → ℝ, |D' θ - 2 * κ * θ j| ≤ B * (sqNorm θ * Real.sqrt (sqNorm θ)))
    (y : Fin 3 → ℤ) :
    (y j : ℝ) * ((∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) / D θ) -
        ∫ θ : Fin 3 → ℝ, Real.cos (pair (fun i => (y i : ℝ)) θ) * gaussKernel κ θ) =
      -∫ θ : Fin 3 → ℝ, Real.sin (pair (fun i => (y i : ℝ)) θ) *
        ((if θ ∈ box j then -(D' θ) / D θ ^ 2 else 0) - gaussKernel' κ j θ) := by
  have hDinv := integrableOn_inv_D j hc hD hlow hA
  have hE := integrable_gaussKernel hκ
  have hdF := integrable_derivDifference j hκ hc hD hD' hlow hA hB
  have hcos : AEStronglyMeasurable
      (fun θ : Fin 3 → ℝ => Real.cos (pair (fun i => (y i : ℝ)) θ)) volume :=
    (by fun_prop : Continuous fun θ : Fin 3 → ℝ =>
      Real.cos (pair (fun i => (y i : ℝ)) θ)).aestronglyMeasurable
  have hsin : AEStronglyMeasurable
      (fun θ : Fin 3 → ℝ => Real.sin (pair (fun i => (y i : ℝ)) θ)) volume :=
    (by fun_prop : Continuous fun θ : Fin 3 → ℝ =>
      Real.sin (pair (fun i => (y i : ℝ)) θ)).aestronglyMeasurable
  have hFb : Integrable (fun θ : Fin 3 → ℝ => if θ ∈ box j then 1 / D θ else 0) := by
    refine (hDinv.integrable_indicator (measurableSet_box j)).congr (ae_of_all _ (fun θ => ?_))
    simp only [Set.indicator_apply]
  have h1 : Integrable (fun θ : Fin 3 → ℝ => Real.cos (pair (fun i => (y i : ℝ)) θ) *
      (if θ ∈ box j then 1 / D θ else 0)) :=
    hFb.bdd_mul hcos (c := 1) (ae_of_all _ (fun θ => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _))
  have h2 : Integrable (fun θ : Fin 3 → ℝ =>
      Real.cos (pair (fun i => (y i : ℝ)) θ) * gaussKernel κ θ) :=
    hE.bdd_mul hcos (c := 1) (ae_of_all _ (fun θ => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _))
  have h3 : Integrable (fun θ : Fin 3 → ℝ => Real.cos (pair (fun i => (y i : ℝ)) θ) *
      ((if θ ∈ box j then 1 / D θ else 0) - gaussKernel κ θ)) :=
    (hFb.sub hE).bdd_mul hcos (c := 1) (ae_of_all _ (fun θ => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _))
  have h4 : Integrable (fun θ : Fin 3 → ℝ => Real.sin (pair (fun i => (y i : ℝ)) θ) *
      ((if θ ∈ box j then -(D' θ) / D θ ^ 2 else 0) - gaussKernel' κ j θ)) :=
    hdF.bdd_mul hsin (c := 1) (ae_of_all _ (fun θ => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _))
  have hbox : (∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) / D θ) =
      ∫ θ, Real.cos (pair (fun i => (y i : ℝ)) θ) * (if θ ∈ box j then 1 / D θ else 0) := by
    rw [← integral_indicator (measurableSet_box j)]
    refine integral_congr_ae (ae_of_all _ (fun θ => ?_))
    simp only [Set.indicator_apply]
    split_ifs <;> ring
  have hcomb : (∫ θ, Real.cos (pair (fun i => (y i : ℝ)) θ) * (if θ ∈ box j then 1 / D θ else 0)) -
      ∫ θ : Fin 3 → ℝ, Real.cos (pair (fun i => (y i : ℝ)) θ) * gaussKernel κ θ =
      ∫ θ, Real.cos (pair (fun i => (y i : ℝ)) θ) *
        ((if θ ∈ box j then 1 / D θ else 0) - gaussKernel κ θ) := by
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (ae_of_all _ (fun θ => ?_))
    ring
  rw [hbox, hcomb, integral_eq_iterated j _ h3, integral_eq_iterated j _ h4,
    ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ θ' ∂(volume : Measure (Fin 2 → ℝ)), θ' 0 ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure ℝ)) 0 0
  filter_upwards [hae] with θ' hθ'
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : Fin 3 → ℝ, θ₀ = Fin.insertNth j (0 : ℝ) θ' := ⟨_, rfl⟩
  have hins : ∀ s : ℝ, Fin.insertNth j s θ' = Function.update θ₀ j s := by
    intro s
    rw [hθ₀]
    exact (Fin.update_insertNth (α := fun _ => ℝ) j (0 : ℝ) s θ').symm
  have hk : θ₀ (j.succAbove 0) ≠ 0 := by
    rw [hθ₀, Fin.insertNth_apply_succAbove]
    exact hθ'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = pair (fun i => (y i : ℝ)) (Function.update θ₀ j 0) := ⟨_, rfl⟩
  have hpair : ∀ s : ℝ, pair (fun i => (y i : ℝ)) (Function.update θ₀ j s) = (y j : ℝ) * s + ρ := by
    intro s
    rw [hρ]
    exact pair_update _ _ j s
  simp only [hins, hpair]
  exact line_identity hκ hc j hD hD' hderiv hper hlow θ₀ (j.succAbove 0) (Fin.succAbove_ne j 0) hk
    (y j) ρ

/-! ## 6. The Riemann-Lebesgue lemma -/

/-- The pairing `θ ↦ y · θ` as a continuous linear form. -/
def pairForm (y : Fin 3 → ℝ) : StrongDual ℝ (Fin 3 → ℝ) where
  toFun := pair y
  map_add' a b := by
    simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [pair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  cont := continuous_pair y

lemma pairForm_apply (y θ : Fin 3 → ℝ) : pairForm y θ = pair y θ := rfl

/-- Statement 6: the Riemann-Lebesgue lemma in the form used. -/
theorem riemann_lebesgue_sin (g : (Fin 3 → ℝ) → ℝ) (hg : MeasureTheory.Integrable g) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℝ, R ≤ sqNorm y →
      |∫ θ : Fin 3 → ℝ, Real.sin (pair y θ) * g θ| < ε := by
  intro ε hε
  have hT := tendsto_integral_exp_smul_cocompact (fun θ : Fin 3 → ℝ => ((g θ : ℝ) : ℂ))
    (volume : Measure (Fin 3 → ℝ))
  have hev : ∀ᶠ w in cocompact (StrongDual ℝ (Fin 3 → ℝ)),
      ‖∫ θ, Real.fourierChar (-w θ) • ((g θ : ℝ) : ℂ)‖ < ε := by
    have h1 := (Metric.tendsto_nhds.mp hT) ε hε
    filter_upwards [h1] with w hw
    simpa [dist_zero_right] using hw
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hev
  obtain ⟨ρ, hρ⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ (Fin 3 → ℝ))).mp hK.isBounded
  refine ⟨3 * (2 * Real.pi * (|ρ| + 1)) ^ 2, fun y hy => ?_⟩
  obtain ⟨w, hw_def⟩ : ∃ w : StrongDual ℝ (Fin 3 → ℝ), w = (2 * Real.pi)⁻¹ • pairForm y :=
    ⟨_, rfl⟩
  have hwv : ∀ θ, w θ = (2 * Real.pi)⁻¹ * pair y θ := by
    intro θ
    rw [hw_def]
    rfl
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnotK : w ∉ K := by
    intro hwK
    have h1 : ‖w‖ ≤ ρ := by
      have h2 := hρ hwK
      rwa [Metric.mem_closedBall, dist_zero_right] at h2
    obtain ⟨i, hi⟩ : ∃ i, (2 * Real.pi * (|ρ| + 1)) ^ 2 ≤ y i ^ 2 := by
      by_contra hcon
      push Not at hcon
      have h3 : sqNorm y < 3 * (2 * Real.pi * (|ρ| + 1)) ^ 2 := by
        rw [sqNorm_eq_three]
        linarith [hcon 0, hcon 1, hcon 2]
      linarith
    have h2 : |y i| ≤ 2 * Real.pi * ‖w‖ := by
      have h4 := ContinuousLinearMap.le_opNorm w (Pi.single i 1)
      rw [Pi.norm_single, norm_one, mul_one, hwv, Real.norm_eq_abs] at h4
      have hp : pair y (Pi.single i 1) = y i := by
        simp [pair, Pi.single_apply]
      rw [hp, abs_mul, abs_inv, abs_of_pos hpi] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 hpi.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul] at h5
    have h3 : 2 * Real.pi * (|ρ| + 1) ≤ |y i| := by
      have hnn : 0 ≤ 2 * Real.pi * (|ρ| + 1) := by positivity
      have h6 : (2 * Real.pi * (|ρ| + 1)) ^ 2 ≤ |y i| ^ 2 := by rwa [sq_abs]
      exact (sq_le_sq₀ hnn (abs_nonneg _)).mp h6
    have h4 : 2 * Real.pi * (|ρ| + 1) ≤ 2 * Real.pi * ρ :=
      h3.trans (h2.trans (mul_le_mul_of_nonneg_left h1 hpi.le))
    have h5 : |ρ| + 1 ≤ ρ := le_of_mul_le_mul_left h4 hpi
    linarith [le_abs_self ρ]
  have hlt : ‖∫ θ, Real.fourierChar (-w θ) • ((g θ : ℝ) : ℂ)‖ < ε := hKs hnotK
  have hpt : ∀ θ, Real.fourierChar (-w θ) • ((g θ : ℝ) : ℂ) =
      Complex.exp (((-pair y θ : ℝ) : ℂ) * Complex.I) * ((g θ : ℝ) : ℂ) := by
    intro θ
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, hwv]
    have e : 2 * Real.pi * -((2 * Real.pi)⁻¹ * pair y θ) = -pair y θ := by
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
    rw [e]
  have hint : Integrable (fun θ : Fin 3 → ℝ =>
      Complex.exp (((-pair y θ : ℝ) : ℂ) * Complex.I) * ((g θ : ℝ) : ℂ)) := by
    refine hg.ofReal.bdd_mul (c := 1) ?_ (ae_of_all _ (fun θ => ?_))
    · exact (by fun_prop : Continuous fun θ : Fin 3 → ℝ =>
        Complex.exp (((-pair y θ : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
    · exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  have him : (∫ θ, Real.fourierChar (-w θ) • ((g θ : ℝ) : ℂ)).im =
      -∫ θ, Real.sin (pair y θ) * g θ := by
    have h1 := integral_im hint
    simp only [RCLike.im_to_complex] at h1
    rw [integral_congr_ae (ae_of_all _ hpt), ← h1, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ (fun θ => ?_))
    simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Real.sin_neg, neg_mul]
  calc |∫ θ, Real.sin (pair y θ) * g θ|
      = |(∫ θ, Real.fourierChar (-w θ) • ((g θ : ℝ) : ℂ)).im| := by rw [him, abs_neg]
    _ ≤ ‖∫ θ, Real.fourierChar (-w θ) • ((g θ : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _
    _ < ε := hlt

/-! ## 7. The integral far away -/

/-- Statement 7: `y_j` times the difference between the integral of `cos(y·θ)/D` over the domain and
the integral of `cos(y·θ) e^{-κ|θ|²}/(κ|θ|²)` over the whole space tends to zero as `|y|` grows. -/
theorem far_field_integral (j : Fin 3) (κ c A B : ℝ) (hκ : 0 < κ) (hc : 0 < c)
    (D D' : (Fin 3 → ℝ) → ℝ) (hD : Continuous D) (hD' : Continuous D')
    (hderiv : ∀ θ : Fin 3 → ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => D (Function.update θ j s)) (D' (Function.update θ j t)) t)
    (hper : ∀ θ : Fin 3 → ℝ, D (Function.update θ j (θ j + 2 * Real.pi)) = D θ)
    (hlow : ∀ θ ∈ box j, c * sqNorm θ ≤ D θ)
    (hA : ∀ θ : Fin 3 → ℝ, |D θ - κ * sqNorm θ| ≤ A * sqNorm θ ^ 2)
    (hB : ∀ θ : Fin 3 → ℝ, |D' θ - 2 * κ * θ j| ≤ B * (sqNorm θ * Real.sqrt (sqNorm θ))) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 3 → ℤ, R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |(y j : ℝ) * ((∫ θ in box j, Real.cos (pair (fun i => (y i : ℝ)) θ) / D θ) -
        ∫ θ : Fin 3 → ℝ, Real.cos (pair (fun i => (y i : ℝ)) θ) * gaussKernel κ θ)| < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := riemann_lebesgue_sin _ (integrable_derivDifference j hκ hc hD hD' hlow hA hB) ε hε
  refine ⟨R, fun y hy => ?_⟩
  rw [integral_by_parts j κ c A B hκ hc D D' hD hD' hderiv hper hlow hA hB y, abs_neg]
  exact hR (fun i => (y i : ℝ)) hy

end

end ClosedDescription.FarFieldIntegral
