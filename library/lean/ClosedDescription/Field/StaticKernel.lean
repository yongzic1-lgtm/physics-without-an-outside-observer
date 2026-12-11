import Mathlib
import ClosedDescription.History.Recurrence

/-!
# The static kernel with its point source, radially

The kernel of the static law of two sources on space is `G_μ(r) = e^{-μr}/(4πr)` for `r > 0`
(`Recurrence.kernelG`). For a radial function `f(x) = g(|x|)` in three dimensions the integral over
space is `∫₀^∞ 4πr² (...) dr` and the Laplacian is `g'' + (2/r) g'`. On the half line this file shows
that the kernel is the inverse of `μ² - ∇²` with a point source, computes its radial transform, and
shows that it is the only radial solution outside the source that is bounded times `r` and has unit
flux.

* **The point source.** For every real `μ` and every twice continuously differentiable `g` that
  vanishes beyond some `R`, `∫₀^∞ 4πr² G_μ (μ² g - g'' - (2/r) g') dr = g(0)` (`point_source`). With
  `h = r g` the integrand is `e^{-μr}(μ² h - h'')` (`integrand_eq_radial`), `h(0) = 0` and
  `h'(0) = g(0)` (`radial_boundary`): one integration by parts, with no condition on the slope of `g`
  at the origin. At `μ = 0`, the law without a range, the kernel is `1/(4πr)` (`point_source_zero`);
  so it is in the sectors where the factor of a step has modulus `1/4` (`kernel_of_quarter`).
* **The radial transform.** For `μ > 0`, `∫₀^∞ 4πr² G_μ (sin kr)/(kr) dr = 1/(μ² + k²)` for `k ≠ 0`,
  and `1/μ²` with the factor one (`radial_transform`, `radial_transform_zero`); the factor
  `(sin kr)/(kr)` is the mean of the plane wave `e^{ikrc}` over the directions, the cosine `c` uniform on
  `[-1, 1]` (`direction_mean`, `direction_mean_zero`). With `k = √(p·p)` for a vector `p` the value is
  `1/(μ² + p·p)` (`radial_transform_wave`), the inverse of the leading term `ε²(μ² + p·p)/6` of the pole
  of the walk up to the factor `ε²/6` (`pole_form`): a formula in `p·p`. The mean over the directions
  is that of three dimensions; the wave vectors of the walk fill four.
* **The radial solutions.** Outside the source `y = rφ` solves `y'' = μ² y` (`radial_of_laplacian`);
  every solution is `A e^{-μr} + B e^{μr}`, and a bounded one has `B = 0`; for `μ = 0` it is `A + Br`
  (`radial_solutions`, `radial_solutions_zero`). The flux `-4πr² φ'` of `φ = A e^{-μr}/r` tends to
  `4πA` at the source, so unit flux fixes `A = 1/(4π)` and `φ = G_μ` (`flux_limit`,
  `flux_fixes_constant`). The kernel is such a solution (`kernel_radial_solution`), and for `μ ≥ 0` the
  only one (`kernel_unique`, `kernel_unique_laplacian`).
* **In one theorem.** The point source, the transform and the uniqueness together (`static_kernel`).

Thing: the static law of two sources on space, radially.
Unknown: the kernel with its point source; its transform.
Uses: `Recurrence.kernelG`, `Recurrence.kernel_radial`, `Recurrence.kernel_flux`, `Recurrence.kernel_flux_limit`, `Recurrence.kernelG_zero`, `Recurrence.pole_expansion`, `Recurrence.mass_zero_of_quarter`; Mathlib (the fundamental theorem of calculus on a half line, `integral_exp_mul_complex`, a function with zero derivative on an open interval is constant).
Gives: `StaticKernel.point_source`, `StaticKernel.point_source_zero`, `StaticKernel.radial_transform`, `StaticKernel.radial_transform_zero`, `StaticKernel.direction_mean`, `StaticKernel.radial_transform_wave`, `StaticKernel.radial_solutions`, `StaticKernel.radial_solutions_zero`, `StaticKernel.flux_limit`, `StaticKernel.flux_fixes_constant`, `StaticKernel.kernel_unique`, `StaticKernel.static_kernel`.
-/

namespace ClosedDescription.StaticKernel

open MeasureTheory Filter Set Topology

/-! ## Elementary derivatives, and the vanishing outside a support -/

/-- `d/dr e^{-μr} = -μ e^{-μr}`. -/
theorem hasDerivAt_exp_neg_mul (μ r : ℝ) :
    HasDerivAt (fun s => Real.exp (-(μ * s))) (-μ * Real.exp (-(μ * r))) r := by
  have h : HasDerivAt (fun s => -(μ * s)) (-μ) r := by
    convert ((hasDerivAt_id' r).const_mul μ).neg using 1
    ring
  convert h.exp using 1
  ring

/-- `d/dr e^{μr} = μ e^{μr}`. -/
theorem hasDerivAt_exp_mul (μ r : ℝ) :
    HasDerivAt (fun s => Real.exp (μ * s)) (μ * Real.exp (μ * r)) r := by
  have h : HasDerivAt (fun s => μ * s) μ r := by
    simpa using (hasDerivAt_id r).const_mul μ
  convert h.exp using 1
  ring

theorem tendsto_exp_neg_mul_atTop (μ : ℝ) (hμ : 0 < μ) :
    Tendsto (fun r => Real.exp (-(μ * r))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hμ tendsto_id)

theorem eventuallyEq_zero_of_support {g : ℝ → ℝ} {R x : ℝ} (hR : ∀ r, R ≤ r → g r = 0)
    (hx : R < x) : g =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact hR y (Set.mem_Ioi.mp hy).le

/-- Beyond the support the slope vanishes. -/
theorem deriv_eq_zero_of_support {g : ℝ → ℝ} {R x : ℝ} (hR : ∀ r, R ≤ r → g r = 0)
    (hx : R < x) : deriv g x = 0 := by
  rw [(eventuallyEq_zero_of_support hR hx).deriv_eq]
  simp

/-- Beyond the support the curvature vanishes. -/
theorem deriv_deriv_eq_zero_of_support {g : ℝ → ℝ} {R x : ℝ} (hR : ∀ r, R ≤ r → g r = 0)
    (hx : R < x) : deriv (deriv g) x = 0 := by
  have h : deriv g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_eq_zero_of_support hR (Set.mem_Ioi.mp hy)
  rw [h.deriv_eq]
  simp

theorem contDiff_one_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) := by
  have h := ContDiff.iterate_deriv' 1 1 (f := g) (by simpa using hg)
  simpa using h

/-! ## The point source, against radial test functions -/

/-- For `r > 0`: `4πr² G_μ (μ² g - g'' - (2/r) g') = e^{-μr}(μ² r g - (2g' + r g''))`. -/
theorem source_integrand_eq (μ : ℝ) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
        (μ ^ 2 * g r - (deriv (deriv g) r + 2 / r * deriv g r)) =
      Real.exp (-(μ * r)) * (μ ^ 2 * (r * g r) - (2 * deriv g r + r * deriv (deriv g) r)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold Recurrence.kernelG
  field_simp
  ring

/-- `(r g)' = g + r g'`. -/
theorem deriv_mul_self {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    deriv (fun r => r * g r) = fun r => g r + r * deriv g r := by
  funext r
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have h : HasDerivAt (fun s => s * g s) (1 * g r + r * deriv g r) r :=
    (hasDerivAt_id' r).mul (hd r).hasDerivAt
  rw [h.deriv, one_mul]

/-- `(r g)'' = 2g' + r g''`. -/
theorem deriv_deriv_mul_self {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (r : ℝ) :
    deriv (deriv (fun r => r * g r)) r = 2 * deriv g r + r * deriv (deriv g) r := by
  rw [deriv_mul_self hg]
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have h : HasDerivAt (fun s => g s + s * deriv g s)
      (deriv g r + (1 * deriv g r + r * deriv (deriv g) r)) r :=
    (hd r).hasDerivAt.add ((hasDerivAt_id' r).mul (hdd r).hasDerivAt)
  rw [h.deriv]
  ring

/-- **On the way to the point source.** With `h = r g`, for `r > 0` the integrand is
`e^{-μr}(μ² h - h'')`. -/
theorem integrand_eq_radial (μ : ℝ) {g h : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hh : h = fun r => r * g r) {r : ℝ} (hr : 0 < r) :
    4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
        (μ ^ 2 * g r - (deriv (deriv g) r + 2 / r * deriv g r)) =
      Real.exp (-(μ * r)) * (μ ^ 2 * h r - deriv (deriv h) r) := by
  subst hh
  rw [source_integrand_eq μ g hr, deriv_deriv_mul_self hg]

/-- **On the way to the point source.** With `h = r g`: `h(0) = 0` and `h'(0) = g(0)`, whatever the slope of
`g` at the origin. -/
theorem radial_boundary {g h : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hh : h = fun r => r * g r) :
    h 0 = 0 ∧ deriv h 0 = g 0 := by
  subst hh
  refine ⟨by simp, ?_⟩
  rw [deriv_mul_self hg]
  simp

/-- The primitive `Φ = -e^{-μr}(h' + μh)` of the integrand, at every real `r`. -/
theorem hasDerivAt_source_primitive (μ : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (r : ℝ) :
    HasDerivAt (fun s => -(Real.exp (-(μ * s)) * (g s + s * deriv g s + μ * (s * g s))))
      (Real.exp (-(μ * r)) * (μ ^ 2 * (r * g r) - (2 * deriv g r + r * deriv (deriv g) r))) r := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hG := (hd r).hasDerivAt
  have hG' := (hdd r).hasDerivAt
  have hI := hasDerivAt_id' r
  have hA : HasDerivAt (fun s => g s + s * deriv g s + μ * (s * g s))
      (deriv g r + (1 * deriv g r + r * deriv (deriv g) r) + μ * (1 * g r + r * deriv g r)) r :=
    (hG.add (hI.mul hG')).add ((hI.mul hG).const_mul μ)
  have h : HasDerivAt (fun s => -(Real.exp (-(μ * s)) * (g s + s * deriv g s + μ * (s * g s))))
      (-(-μ * Real.exp (-(μ * r)) * (g r + r * deriv g r + μ * (r * g r)) +
        Real.exp (-(μ * r)) *
          (deriv g r + (1 * deriv g r + r * deriv (deriv g) r) + μ * (1 * g r + r * deriv g r)))) r :=
    ((hasDerivAt_exp_neg_mul μ r).mul hA).neg
  convert h using 1
  ring

theorem tendsto_source_primitive (μ : ℝ) {g : ℝ → ℝ} {R : ℝ} (hR : ∀ r, R ≤ r → g r = 0) :
    Tendsto (fun s => -(Real.exp (-(μ * s)) * (g s + s * deriv g s + μ * (s * g s)))) atTop
      (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop R] with s hs
  rw [hR s hs.le, deriv_eq_zero_of_support hR hs]
  ring

/-- The integrand of the point source is integrable on the half line, for every real `μ`. -/
theorem integrableOn_source (μ : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R : ℝ}
    (hR : ∀ r, R ≤ r → g r = 0) :
    IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
      (μ ^ 2 * g r - (deriv (deriv g) r + 2 / r * deriv g r))) (Set.Ioi 0) := by
  have hc0 : Continuous g := hg.continuous
  have hc1 : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hc2 : Continuous (deriv (deriv g)) := (contDiff_one_deriv hg).continuous_deriv le_rfl
  have hcont : Continuous (fun r => Real.exp (-(μ * r)) *
      (μ ^ 2 * (r * g r) - (2 * deriv g r + r * deriv (deriv g) r))) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_right R 0)]
  refine IntegrableOn.union ?_ ?_
  · refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro x hx
    exact (source_integrand_eq μ g hx.1).symm
  · refine integrableOn_zero.congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hxR : R < x := lt_of_le_of_lt (le_max_left R 0) (Set.mem_Ioi.mp hx)
    simp [hR x hxR.le, deriv_eq_zero_of_support hR hxR, deriv_deriv_eq_zero_of_support hR hxR]

/-- **The point source.** Against every radial test function the kernel gives the value
at the source: `∫₀^∞ 4πr² G_μ(r) (μ² g - g'' - (2/r) g') dr = g(0)`, for every real `μ` (the support is
bounded) and with no condition on the slope of `g` at the origin. -/
theorem point_source (μ : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R : ℝ}
    (hR : ∀ r, R ≤ r → g r = 0) :
    IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
        (μ ^ 2 * g r - (deriv (deriv g) r + 2 / r * deriv g r))) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
        (μ ^ 2 * g r - (deriv (deriv g) r + 2 / r * deriv g r)) = g 0 := by
  have hint := integrableOn_source μ hg hR
  refine ⟨hint, ?_⟩
  have hP := hasDerivAt_source_primitive μ hg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hP 0).continuousAt.continuousWithinAt
    (fun x hx => (hP x).congr_deriv (source_integrand_eq μ g hx).symm) hint
    (tendsto_source_primitive μ hR)
  rw [h]
  simp

/-- **The law without a range.** At `μ = 0` the kernel `1/(4πr)` against `-∇²` gives the value at the
source. -/
theorem point_source_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R : ℝ}
    (hR : ∀ r, R ≤ r → g r = 0) :
    ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * (1 / (4 * Real.pi * r)) *
      (-(deriv (deriv g) r + 2 / r * deriv g r)) = g 0 := by
  have h := (point_source 0 hg hR).2
  have e : (fun r : ℝ => 4 * Real.pi * r ^ 2 * (1 / (4 * Real.pi * r)) *
      (-(deriv (deriv g) r + 2 / r * deriv g r))) = fun r => 4 * Real.pi * r ^ 2 *
      Recurrence.kernelG 0 r * ((0 : ℝ) ^ 2 * g r - (deriv (deriv g) r + 2 / r * deriv g r)) := by
    funext r
    rw [Recurrence.kernelG_zero]
    ring
  rw [e]
  exact h

/-- Where the factor of a step has modulus `1/4` (`Recurrence.mass_zero_of_quarter`), the kernel is
`1/(4πr)`: the law without a range (`point_source_zero`) is the point source there. -/
theorem kernel_of_quarter (ε μ : ℝ) (hε : ε ≠ 0) (h : 4 * (1 / 4 : ℝ) = 1 - ε ^ 2 * μ ^ 2 / 6) :
    ∀ r, Recurrence.kernelG μ r = 1 / (4 * Real.pi * r) := by
  obtain rfl := Recurrence.mass_zero_of_quarter ε μ hε h
  exact Recurrence.kernelG_zero

/-! ## The radial transform -/

/-- For `r > 0`: `4πr² G_μ (sin kr)/(kr) = e^{-μr} (sin kr)/k`. -/
theorem transform_integrand_eq (μ k : ℝ) (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r * (Real.sin (k * r) / (k * r)) =
      Real.exp (-(μ * r)) * Real.sin (k * r) / k := by
  have hr0 : r ≠ 0 := hr.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold Recurrence.kernelG
  field_simp

/-- The primitive `-e^{-μr}(μ sin kr + k cos kr)/(k(μ² + k²))` of `e^{-μr} (sin kr)/k`. -/
theorem hasDerivAt_transform_primitive (μ k : ℝ) (hk : k ≠ 0) (hμk : μ ^ 2 + k ^ 2 ≠ 0) (r : ℝ) :
    HasDerivAt (fun s => -(Real.exp (-(μ * s)) * (μ * Real.sin (k * s) + k * Real.cos (k * s))) /
      (k * (μ ^ 2 + k ^ 2))) (Real.exp (-(μ * r)) * Real.sin (k * r) / k) r := by
  have hkr : HasDerivAt (fun s => k * s) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  have hSC : HasDerivAt (fun s => μ * Real.sin (k * s) + k * Real.cos (k * s))
      (μ * (Real.cos (k * r) * k) + k * (-Real.sin (k * r) * k)) r :=
    (hkr.sin.const_mul μ).add (hkr.cos.const_mul k)
  have h := (((hasDerivAt_exp_neg_mul μ r).mul hSC).neg).div_const (k * (μ ^ 2 + k ^ 2))
  convert h using 1
  field_simp
  ring

theorem tendsto_transform_primitive (μ k : ℝ) (hμ : 0 < μ) :
    Tendsto (fun s => -(Real.exp (-(μ * s)) * (μ * Real.sin (k * s) + k * Real.cos (k * s))) /
      (k * (μ ^ 2 + k ^ 2))) atTop (𝓝 0) := by
  have hE := tendsto_exp_neg_mul_atTop μ hμ
  refine squeeze_zero_norm
    (a := fun s => Real.exp (-(μ * s)) * ((‖μ‖ + ‖k‖) / ‖k * (μ ^ 2 + k ^ 2)‖)) ?_ ?_
  · intro s
    have hsin : ‖Real.sin (k * s)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have hcos : ‖Real.cos (k * s)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have hB : ‖μ * Real.sin (k * s) + k * Real.cos (k * s)‖ ≤ ‖μ‖ + ‖k‖ := by
      calc ‖μ * Real.sin (k * s) + k * Real.cos (k * s)‖
          ≤ ‖μ * Real.sin (k * s)‖ + ‖k * Real.cos (k * s)‖ := norm_add_le _ _
        _ = ‖μ‖ * ‖Real.sin (k * s)‖ + ‖k‖ * ‖Real.cos (k * s)‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖μ‖ * 1 + ‖k‖ * 1 := by gcongr
        _ = ‖μ‖ + ‖k‖ := by ring
    have hE0 : ‖Real.exp (-(μ * s))‖ = Real.exp (-(μ * s)) := by
      rw [Real.norm_eq_abs, Real.abs_exp]
    rw [norm_div, norm_neg, norm_mul, hE0, mul_div_assoc]
    gcongr
  · have h := hE.mul_const ((‖μ‖ + ‖k‖) / ‖k * (μ ^ 2 + k ^ 2)‖)
    rwa [zero_mul] at h

/-- The integrand of the radial transform is integrable on the half line: it is bounded by
`e^{-μr}/|k|`. -/
theorem integrableOn_transform (μ k : ℝ) (hμ : 0 < μ) (hk : k ≠ 0) :
    IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
      (Real.sin (k * r) / (k * r))) (Set.Ioi 0) := by
  have hexp : IntegrableOn (fun r : ℝ => Real.exp (-μ * r) / |k|) (Set.Ioi 0) :=
    Integrable.div_const (exp_neg_integrableOn_Ioi 0 hμ) |k|
  have h0 : IntegrableOn (fun r => Real.exp (-(μ * r)) * Real.sin (k * r) / k) (Set.Ioi 0) := by
    refine Integrable.mono' hexp ?_ ?_
    · exact (by fun_prop : Continuous fun r => Real.exp (-(μ * r)) * Real.sin (k * r) / k
        ).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun r _ => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_mul, Real.abs_exp, neg_mul]
      gcongr
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  exact h0.congr_fun (fun r hr => (transform_integrand_eq μ k hk hr).symm) measurableSet_Ioi

/-- **The radial transform**, `k ≠ 0`:
`∫₀^∞ 4πr² G_μ(r) (sin kr)/(kr) dr = 1/(μ² + k²)` for `μ > 0`. -/
theorem radial_transform (μ k : ℝ) (hμ : 0 < μ) (hk : k ≠ 0) :
    IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
        (Real.sin (k * r) / (k * r))) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
        (Real.sin (k * r) / (k * r)) = 1 / (μ ^ 2 + k ^ 2) := by
  have hμk : μ ^ 2 + k ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < μ ^ 2 + k ^ 2).ne'
  have hint := integrableOn_transform μ k hμ hk
  refine ⟨hint, ?_⟩
  have hP := hasDerivAt_transform_primitive μ k hk hμk
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hP 0).continuousAt.continuousWithinAt
    (fun x hx => (hP x).congr_deriv (transform_integrand_eq μ k hk hx).symm) hint
    (tendsto_transform_primitive μ k hμ)
  rw [h]
  simp only [mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, one_mul, mul_one,
    zero_add, zero_sub]
  field_simp

/-- **The radial transform**, `k = 0`, with the factor one: `∫₀^∞ 4πr² G_μ(r) dr = 1/μ²` for
`μ > 0`. -/
theorem radial_transform_zero (μ : ℝ) (hμ : 0 < μ) :
    IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r = 1 / μ ^ 2 := by
  have heq : ∀ r ∈ Set.Ioi (0 : ℝ),
      r * Real.exp (-(μ * r)) = 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r := by
    intro r hr
    have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    unfold Recurrence.kernelG
    field_simp
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hP : ∀ x, HasDerivAt (fun s => -(Real.exp (-(μ * s)) * (μ * s + 1)) / μ ^ 2)
      (x * Real.exp (-(μ * x))) x := by
    intro x
    have hl : HasDerivAt (fun s => μ * s + 1) μ x := by
      simpa using ((hasDerivAt_id x).const_mul μ).add_const 1
    have h := (((hasDerivAt_exp_neg_mul μ x).mul hl).neg).div_const (μ ^ 2)
    convert h using 1
    field_simp
    ring
  have hlim : Tendsto (fun s => -(Real.exp (-(μ * s)) * (μ * s + 1)) / μ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => (μ * s) ^ 1 * Real.exp (-(μ * s))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (Tendsto.const_mul_atTop hμ tendsto_id)
    have h2 := tendsto_exp_neg_mul_atTop μ hμ
    have h3 := ((h1.add h2).neg).div_const (μ ^ 2)
    simp only [pow_one, add_zero, neg_zero, zero_div] at h3
    exact h3.congr (fun s => by ring)
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x * Real.exp (-(μ * x)) :=
    fun x hx => mul_nonneg (Set.mem_Ioi.mp hx).le (Real.exp_pos _).le
  have hint0 := integrableOn_Ioi_deriv_of_nonneg (hP 0).continuousAt.continuousWithinAt
    (fun x _ => hP x) hnn hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg (hP 0).continuousAt.continuousWithinAt
    (fun x _ => hP x) hnn hlim
  refine ⟨hint0.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, hval]
  simp
  ring

/-- At `k = 0` the literal factor `(sin 0r)/(0r)` is `0/0`, which is `0` by the convention of division;
hence the case `k = 0` is stated with the factor one. -/
theorem radial_transform_literal_zero (μ : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
      (Real.sin (0 * r) / (0 * r)) = 0 := by
  simp

/-- **The mean of a plane wave over the directions**, the cosine `c` uniform on
`[-1, 1]`: `(1/2) ∫₋₁¹ e^{iκc} dc = (sin κ)/κ` for `κ ≠ 0`. -/
theorem direction_mean (κ : ℝ) (hκ : κ ≠ 0) :
    (1 / 2 : ℂ) * ∫ c in (-1 : ℝ)..1, Complex.exp (Complex.I * κ * c) = (Real.sin κ / κ : ℝ) := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hc : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hκc
  rw [integral_exp_mul_complex hc]
  have e1 : Complex.exp (Complex.I * (κ : ℂ) * ((1 : ℝ) : ℂ)) =
      Complex.cos κ + Complex.sin κ * Complex.I := by
    rw [Complex.ofReal_one, mul_one, mul_comm, Complex.exp_mul_I]
  have e2 : Complex.exp (Complex.I * (κ : ℂ) * ((-1 : ℝ) : ℂ)) =
      Complex.cos κ - Complex.sin κ * Complex.I := by
    rw [show Complex.I * (κ : ℂ) * ((-1 : ℝ) : ℂ) = (-(κ : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-- **The mean over the directions**, `κ = 0`: the mean is `1`. -/
theorem direction_mean_zero :
    (1 / 2 : ℂ) * ∫ c in (-1 : ℝ)..1, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * c) = 1 := by
  norm_num

/-- **With `k = √(p·p)`** for a vector `p` (a formula in `p·p`): the value of the transform is
`1/(μ² + p·p)`. It is the transform at the wave vector `p` when `p` lies in three dimensions. -/
theorem radial_transform_wave (μ : ℝ) (hμ : 0 < μ) (p : Fin 5 → ℝ) (hp : p ⬝ᵥ p ≠ 0) :
    ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
      (Real.sin (Real.sqrt (p ⬝ᵥ p) * r) / (Real.sqrt (p ⬝ᵥ p) * r)) = 1 / (μ ^ 2 + p ⬝ᵥ p) := by
  have hnn : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg (fun i _ => mul_self_nonneg (p i))
  have hpos : 0 < p ⬝ᵥ p := lt_of_le_of_ne hnn (Ne.symm hp)
  have hk : Real.sqrt (p ⬝ᵥ p) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [(radial_transform μ _ hμ hk).2, Real.sq_sqrt hnn]

/-- As a formula in `p·p`, the transform is the inverse of the leading term of the pole of the walk at long
wavelength (`Recurrence.pole_expansion`: `1 - |u|λ = ε²(μ² + p·p)/6 - ε⁴μ²(p·p)/36`), up to the factor
`ε²/6`. -/
theorem pole_form (ε μ : ℝ) (hμ : 0 < μ) (p : Fin 5 → ℝ) (hp : p ⬝ᵥ p ≠ 0) :
    (1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * (4 - 2 / 3 * ε ^ 2 * (p ⬝ᵥ p)) +
        ε ^ 4 * μ ^ 2 * (p ⬝ᵥ p) / 36) *
      ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
        (Real.sin (Real.sqrt (p ⬝ᵥ p) * r) / (Real.sqrt (p ⬝ᵥ p) * r)) = ε ^ 2 / 6 := by
  have hnn : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg (fun i _ => mul_self_nonneg (p i))
  have hne : μ ^ 2 + p ⬝ᵥ p ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hμ 2) hnn).ne'
  rw [radial_transform_wave μ hμ p hp, (Recurrence.pole_expansion ε μ (p ⬝ᵥ p)).2]
  field_simp
  ring

/-! ## The radial solutions -/

/-- A function with zero derivative on `r > 0` is constant there. -/
theorem const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ r, 0 < r → HasDerivAt f 0 r) :
    ∃ a, ∀ r, 0 < r → f r = a := by
  obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv)
  exact ⟨a, fun r hr => ha r hr⟩

/-- A bounded `A e^{-μr} + B e^{μr}` on `r > 0`, `μ > 0`, has `B = 0`. -/
theorem bounded_growing_zero (μ A B C : ℝ) (hμ : 0 < μ)
    (h : ∀ r, 0 < r → |A * Real.exp (-(μ * r)) + B * Real.exp (μ * r)| ≤ C) : B = 0 := by
  by_contra hB
  have hBpos : 0 < |B| := abs_pos.mpr hB
  have hB0 : |B| ≠ 0 := hBpos.ne'
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (h 1 one_pos)
  set r := (C + |A| + 1) / (μ * |B|) with hr_def
  have hr : 0 < r := by positivity
  have h1 := h r hr
  have hEm : Real.exp (-(μ * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hEm0 : 0 < Real.exp (-(μ * r)) := Real.exp_pos _
  have hEp : μ * r + 1 ≤ Real.exp (μ * r) := Real.add_one_le_exp _
  have hA1 : |A * Real.exp (-(μ * r))| ≤ |A| := by
    rw [abs_mul, abs_of_pos hEm0]
    exact mul_le_of_le_one_right (abs_nonneg A) hEm
  have hB1 : |B| * Real.exp (μ * r) ≤ C + |A| := by
    have hBE : |B * Real.exp (μ * r)| = |B| * Real.exp (μ * r) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [← hBE, abs_le]
    have h1' := abs_le.mp h1
    have hA1' := abs_le.mp hA1
    constructor <;> linarith [h1'.1, h1'.2, hA1'.1, hA1'.2]
  have h3 : |B| * (μ * r) = C + |A| + 1 := by
    rw [hr_def]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hEp hBpos.le]

/-- A bounded `A + B r` on `r > 0` has `B = 0`. -/
theorem bounded_linear_zero (A B C : ℝ) (h : ∀ r, 0 < r → |A + B * r| ≤ C) : B = 0 := by
  by_contra hB
  have hBpos : 0 < |B| := abs_pos.mpr hB
  have hB0 : |B| ≠ 0 := hBpos.ne'
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (h 1 one_pos)
  set r := (C + |A| + 1) / |B| with hr_def
  have hr : 0 < r := by positivity
  have h1 := abs_le.mp (h r hr)
  have hBr : |B * r| ≤ C + |A| := by
    rw [abs_le]
    have ha1 := neg_abs_le A
    have ha2 := le_abs_self A
    constructor <;> linarith [h1.1, h1.2]
  rw [abs_mul, abs_of_pos hr] at hBr
  have h3 : |B| * r = C + |A| + 1 := by
    rw [hr_def]
    field_simp
  linarith

/-- Outside the source the radial Laplacian equation `φ'' + (2/r) φ' = μ² φ` is `y'' = μ² y` for
`y = r φ`, with `y' = φ + r φ'`. -/
theorem radial_of_laplacian (μ : ℝ) (φ φ' φ'' : ℝ → ℝ)
    (h1 : ∀ r, 0 < r → HasDerivAt φ (φ' r) r) (h2 : ∀ r, 0 < r → HasDerivAt φ' (φ'' r) r)
    (hL : ∀ r, 0 < r → φ'' r + 2 / r * φ' r = μ ^ 2 * φ r) :
    (∀ r, 0 < r → HasDerivAt (fun s => s * φ s) (φ r + r * φ' r) r) ∧
      (∀ r, 0 < r → HasDerivAt (fun s => φ s + s * φ' s) (μ ^ 2 * (r * φ r)) r) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h : HasDerivAt (fun s => s * φ s) (1 * φ r + r * φ' r) r :=
      (hasDerivAt_id' r).mul (h1 r hr)
    convert h using 1
    ring
  · have h : HasDerivAt (fun s => φ s + s * φ' s) (φ' r + (1 * φ' r + r * φ'' r)) r :=
      (h1 r hr).add ((hasDerivAt_id' r).mul (h2 r hr))
    have hrr : r * (2 / r) = 2 := by
      have hr0 : r ≠ 0 := hr.ne'
      field_simp
    convert h using 1
    linear_combination (-r) * hL r hr + φ' r * hrr

/-- **The radial solutions**, `μ > 0`: every solution of `y'' = μ² y` on `r > 0` is
`A e^{-μr} + B e^{μr}`, and a bounded one has `B = 0`. -/
theorem radial_solutions (μ : ℝ) (hμ : 0 < μ) (y y' : ℝ → ℝ)
    (hy : ∀ r, 0 < r → HasDerivAt y (y' r) r)
    (hy' : ∀ r, 0 < r → HasDerivAt y' (μ ^ 2 * y r) r) :
    ∃ A B : ℝ, (∀ r, 0 < r → y r = A * Real.exp (-(μ * r)) + B * Real.exp (μ * r)) ∧
      ((∃ C, ∀ r, 0 < r → |y r| ≤ C) → B = 0) := by
  have hS : ∀ r, 0 < r → HasDerivAt (fun s => Real.exp (-(μ * s)) * (y' s + μ * y s)) 0 r := by
    intro r hr
    have hsum : HasDerivAt (fun s => y' s + μ * y s) (μ ^ 2 * y r + μ * y' r) r :=
      (hy' r hr).add ((hy r hr).const_mul μ)
    have h := (hasDerivAt_exp_neg_mul μ r).mul hsum
    convert h using 1
    ring
  have hD : ∀ r, 0 < r → HasDerivAt (fun s => Real.exp (μ * s) * (y' s - μ * y s)) 0 r := by
    intro r hr
    have hdif : HasDerivAt (fun s => y' s - μ * y s) (μ ^ 2 * y r - μ * y' r) r :=
      (hy' r hr).sub ((hy r hr).const_mul μ)
    have h := (hasDerivAt_exp_mul μ r).mul hdif
    convert h using 1
    ring
  obtain ⟨σ, hσ⟩ := const_of_hasDerivAt_zero hS
  obtain ⟨δ, hδ⟩ := const_of_hasDerivAt_zero hD
  have h2μ : 2 * μ ≠ 0 := by positivity
  have hrep : ∀ r, 0 < r →
      y r = -δ / (2 * μ) * Real.exp (-(μ * r)) + σ / (2 * μ) * Real.exp (μ * r) := by
    intro r hr
    have e1 : Real.exp (-(μ * r)) * (y' r + μ * y r) = σ := hσ r hr
    have e2 : Real.exp (μ * r) * (y' r - μ * y r) = δ := hδ r hr
    have hp : Real.exp (μ * r) * Real.exp (-(μ * r)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have key : 2 * μ * y r = σ * Real.exp (μ * r) - δ * Real.exp (-(μ * r)) := by
      linear_combination Real.exp (μ * r) * e1 - Real.exp (-(μ * r)) * e2 - 2 * μ * y r * hp
    calc y r = 2 * μ * y r / (2 * μ) := by field_simp
      _ = (σ * Real.exp (μ * r) - δ * Real.exp (-(μ * r))) / (2 * μ) := by rw [key]
      _ = -δ / (2 * μ) * Real.exp (-(μ * r)) + σ / (2 * μ) * Real.exp (μ * r) := by ring
  refine ⟨-δ / (2 * μ), σ / (2 * μ), hrep, ?_⟩
  rintro ⟨C, hC⟩
  exact bounded_growing_zero μ (-δ / (2 * μ)) (σ / (2 * μ)) C hμ
    (fun r hr => by rw [← hrep r hr]; exact hC r hr)

/-- **The radial solutions**, `μ = 0` (the second derivative zero): `y = A + B r`, and a bounded one has
`B = 0`. -/
theorem radial_solutions_zero (y y' : ℝ → ℝ)
    (hy : ∀ r, 0 < r → HasDerivAt y (y' r) r) (hy' : ∀ r, 0 < r → HasDerivAt y' 0 r) :
    ∃ A B : ℝ, (∀ r, 0 < r → y r = A + B * r) ∧ ((∃ C, ∀ r, 0 < r → |y r| ≤ C) → B = 0) := by
  obtain ⟨B, hB⟩ := const_of_hasDerivAt_zero hy'
  have hz : ∀ r, 0 < r → HasDerivAt (fun s => y s - B * s) 0 r := by
    intro r hr
    have h := (hy r hr).sub ((hasDerivAt_id' r).const_mul B)
    convert h using 1
    rw [hB r hr]
    ring
  obtain ⟨A, hA⟩ := const_of_hasDerivAt_zero hz
  have hrep : ∀ r, 0 < r → y r = A + B * r := by
    intro r hr
    have h1 : y r - B * r = A := hA r hr
    linarith
  refine ⟨A, B, hrep, ?_⟩
  rintro ⟨C, hC⟩
  exact bounded_linear_zero A B C (fun r hr => by rw [← hrep r hr]; exact hC r hr)

/-! ## The flux fixes the constant -/

/-- **The flux.** For `φ = A e^{-μr}/r`, `-4πr² φ'(r) → 4πA` as `r → 0⁺`. -/
theorem flux_limit (A μ : ℝ) :
    Filter.Tendsto (fun r => -(4 * Real.pi * r ^ 2 * deriv (fun r => A * Real.exp (-(μ * r)) / r) r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * A)) := by
  have hφ : (fun r : ℝ => A * Real.exp (-(μ * r)) / r) =
      fun r => 4 * Real.pi * A * Recurrence.kernelG μ r := by
    funext r
    unfold Recurrence.kernelG
    rcases eq_or_ne r 0 with hr | hr
    · rw [hr]
      simp
    · have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
  have hderiv : ∀ r, r ≠ 0 → deriv (fun r => A * Real.exp (-(μ * r)) / r) r =
      4 * Real.pi * A * (-(Real.exp (-(μ * r)) * (1 + μ * r)) / (4 * Real.pi * r ^ 2)) := by
    intro r hr
    rw [hφ]
    exact ((Recurrence.kernel_flux μ r hr).const_mul (4 * Real.pi * A)).deriv
  have hlim : Tendsto (fun r => 4 * Real.pi * A * (Real.exp (-(μ * r)) * (1 + μ * r))) (𝓝 0)
      (𝓝 (4 * Real.pi * A)) := by
    have h := (Recurrence.kernel_flux_limit μ).const_mul (4 * Real.pi * A)
    rwa [mul_one] at h
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hderiv r hr0]
  field_simp

/-- **The flux fixes the constant**: the limit is one exactly when `A = 1/(4π)`, and then
`φ(r) = G_μ(r)` for every `r`. -/
theorem flux_fixes_constant (A μ : ℝ) :
    (Filter.Tendsto
        (fun r => -(4 * Real.pi * r ^ 2 * deriv (fun r => A * Real.exp (-(μ * r)) / r) r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ↔ A = 1 / (4 * Real.pi)) ∧
      (A = 1 / (4 * Real.pi) → ∀ r, A * Real.exp (-(μ * r)) / r = Recurrence.kernelG μ r) := by
  have hπ : (4 * Real.pi) ≠ 0 := by positivity
  refine ⟨⟨fun h => ?_, fun hA => ?_⟩, fun hA r => ?_⟩
  · have e := tendsto_nhds_unique (flux_limit A μ) h
    field_simp
    linarith
  · have e : 4 * Real.pi * A = 1 := by
      rw [hA]
      field_simp
    have h := flux_limit A μ
    rwa [e] at h
  · rw [hA, one_div_mul_eq_div, div_div]
    rfl

/-- The kernel is a radial solution outside the source: `y = r G_μ = e^{-μr}/(4π)` has
`y'' = μ² y` there, is bounded for `μ ≥ 0`, and the flux is one at the source. -/
theorem kernel_radial_solution (μ : ℝ) (hμ : 0 ≤ μ) :
    (∀ r, 0 < r → HasDerivAt (fun s => s * Recurrence.kernelG μ s)
        (-μ * Real.exp (-(μ * r)) / (4 * Real.pi)) r) ∧
    (∀ r, 0 < r → HasDerivAt (fun s => -μ * Real.exp (-(μ * s)) / (4 * Real.pi))
        (μ ^ 2 * (r * Recurrence.kernelG μ r)) r) ∧
    (∀ r, 0 < r → |r * Recurrence.kernelG μ r| ≤ 1 / (4 * Real.pi)) ∧
    Filter.Tendsto (fun r => -(4 * Real.pi * r ^ 2 * deriv (Recurrence.kernelG μ) r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_⟩
  · have heq : (fun s => s * Recurrence.kernelG μ s) =ᶠ[𝓝 r]
        fun s => Real.exp (-(μ * s)) / (4 * Real.pi) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact (Recurrence.kernel_radial μ s (Set.mem_Ioi.mp hs).ne').1
    exact (Recurrence.kernel_radial μ r hr.ne').2.1.congr_of_eventuallyEq heq
  · rw [(Recurrence.kernel_radial μ r hr.ne').1]
    exact (Recurrence.kernel_radial μ r hr.ne').2.2
  · have hπ : 0 < 4 * Real.pi := by positivity
    rw [(Recurrence.kernel_radial μ r hr.ne').1, abs_div, Real.abs_exp, abs_of_pos hπ]
    gcongr
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · refine ((Recurrence.kernel_flux_limit μ).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [(Recurrence.kernel_flux μ r hr0).deriv]
    field_simp

/-! ## The static kernel in one theorem -/

/-- If `φ = A e^{-μr}/r` on `r > 0` and the flux of `φ` tends to one at the source, then `φ = G_μ`
there: on the open half line the two flux functions agree, and the limit is unique. -/
theorem kernel_of_flux (μ A : ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ r, 0 < r → φ r = A * Real.exp (-(μ * r)) / r)
    (hflux : Filter.Tendsto (fun r => -(4 * Real.pi * r ^ 2 * deriv φ r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    ∀ r, 0 < r → φ r = Recurrence.kernelG μ r := by
  have hd : ∀ r, 0 < r → deriv φ r = deriv (fun r => A * Real.exp (-(μ * r)) / r) r := by
    intro r hr
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hφ s (Set.mem_Ioi.mp hs)
  have hlim2 : Filter.Tendsto (fun r => -(4 * Real.pi * r ^ 2 * deriv φ r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * A)) := by
    refine (flux_limit A μ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hd r (Set.mem_Ioi.mp hr)]
  have hA : 4 * Real.pi * A = 1 := tendsto_nhds_unique hlim2 hflux
  have hπ : (4 * Real.pi) ≠ 0 := by positivity
  have hA' : A = 1 / (4 * Real.pi) := by
    field_simp
    linarith
  intro r hr
  rw [hφ r hr]
  exact (flux_fixes_constant A μ).2 hA' r

/-- **Uniqueness.** A radial solution outside the source (`y = r φ` with
`y'' = μ² y`, `μ ≥ 0`), bounded times `r`, with unit flux, is the kernel. -/
theorem kernel_unique (μ : ℝ) (hμ : 0 ≤ μ) (φ y' : ℝ → ℝ)
    (hy : ∀ r, 0 < r → HasDerivAt (fun s => s * φ s) (y' r) r)
    (hy' : ∀ r, 0 < r → HasDerivAt y' (μ ^ 2 * (r * φ r)) r)
    (hb : ∃ C, ∀ r, 0 < r → |r * φ r| ≤ C)
    (hflux : Filter.Tendsto (fun r => -(4 * Real.pi * r ^ 2 * deriv φ r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    ∀ r, 0 < r → φ r = Recurrence.kernelG μ r := by
  rcases hμ.lt_or_eq with hpos | h0
  · obtain ⟨A, B, hrep, hB⟩ := radial_solutions μ hpos (fun s => s * φ s) y' hy hy'
    have hB0 : B = 0 := hB hb
    subst hB0
    refine kernel_of_flux μ A φ (fun r hr => ?_) hflux
    have h1 : r * φ r = A * Real.exp (-(μ * r)) + 0 * Real.exp (μ * r) := hrep r hr
    rw [zero_mul, add_zero] at h1
    rw [eq_div_iff hr.ne', mul_comm]
    exact h1
  · subst h0
    obtain ⟨A, B, hrep, hB⟩ := radial_solutions_zero (fun s => s * φ s) y' hy
      (fun r hr => (hy' r hr).congr_deriv (by ring))
    have hB0 : B = 0 := hB hb
    subst hB0
    refine kernel_of_flux 0 A φ (fun r hr => ?_) hflux
    have h1 : r * φ r = A + 0 * r := hrep r hr
    rw [zero_mul, add_zero] at h1
    rw [eq_div_iff hr.ne', mul_comm, h1]
    simp

/-- The same in the form of the radial Laplacian: a solution of `φ'' + (2/r) φ' = μ² φ` on `r > 0`,
bounded times `r`, with unit flux, is the kernel. -/
theorem kernel_unique_laplacian (μ : ℝ) (hμ : 0 ≤ μ) (φ φ' φ'' : ℝ → ℝ)
    (h1 : ∀ r, 0 < r → HasDerivAt φ (φ' r) r) (h2 : ∀ r, 0 < r → HasDerivAt φ' (φ'' r) r)
    (hL : ∀ r, 0 < r → φ'' r + 2 / r * φ' r = μ ^ 2 * φ r)
    (hb : ∃ C, ∀ r, 0 < r → |r * φ r| ≤ C)
    (hflux : Filter.Tendsto (fun r => -(4 * Real.pi * r ^ 2 * deriv φ r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    ∀ r, 0 < r → φ r = Recurrence.kernelG μ r :=
  kernel_unique μ hμ φ (fun s => φ s + s * φ' s) (radial_of_laplacian μ φ φ' φ'' h1 h2 hL).1
    (radial_of_laplacian μ φ φ' φ'' h1 h2 hL).2 hb hflux

/-- **The static kernel**, in one theorem: the point source against radial test functions, the radial
transform (with its value at `k = 0`), and the uniqueness of the kernel among the radial solutions
outside the source that are bounded times `r` and have unit flux. -/
theorem static_kernel :
    (∀ (μ : ℝ) (g : ℝ → ℝ) (R : ℝ), ContDiff ℝ 2 g → (∀ r, R ≤ r → g r = 0) →
      IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
          (μ ^ 2 * g r - (deriv (deriv g) r + 2 / r * deriv g r))) (Set.Ioi 0) ∧
        ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
          (μ ^ 2 * g r - (deriv (deriv g) r + 2 / r * deriv g r)) = g 0) ∧
    (∀ μ k : ℝ, 0 < μ → k ≠ 0 →
      IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
          (Real.sin (k * r) / (k * r))) (Set.Ioi 0) ∧
        ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r *
          (Real.sin (k * r) / (k * r)) = 1 / (μ ^ 2 + k ^ 2)) ∧
    (∀ μ : ℝ, 0 < μ →
      ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * Recurrence.kernelG μ r = 1 / μ ^ 2) ∧
    (∀ (μ : ℝ) (φ y' : ℝ → ℝ), 0 ≤ μ →
      (∀ r, 0 < r → HasDerivAt (fun s => s * φ s) (y' r) r) →
      (∀ r, 0 < r → HasDerivAt y' (μ ^ 2 * (r * φ r)) r) →
      (∃ C, ∀ r, 0 < r → |r * φ r| ≤ C) →
      Filter.Tendsto (fun r => -(4 * Real.pi * r ^ 2 * deriv φ r)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 1) →
      ∀ r, 0 < r → φ r = Recurrence.kernelG μ r) :=
  ⟨fun μ _ _ hg hR => point_source μ hg hR,
    fun μ k hμ hk => radial_transform μ k hμ hk,
    fun μ hμ => (radial_transform_zero μ hμ).2,
    fun μ φ y' hμ hy hy' hb hflux => kernel_unique μ hμ φ y' hy hy' hb hflux⟩

end ClosedDescription.StaticKernel
