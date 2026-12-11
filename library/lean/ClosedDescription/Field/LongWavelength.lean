import Mathlib
import ClosedDescription.History.Recurrence

/-!
# The pole at long wavelength

A step along the line `t` moves the position by `± ε v_t` from the one sheet of positions to the other, with
the five directions `v_t` of `Recurrence.stepDir`. On a plane wave of wave vector `p` the walk on the two sheets
is `Recurrence.twoSheetsP w`, with the phases `w_t = exp(i ε p·v_t)` (`phase`) and their sum `Z` (`phaseSum`).
This file takes the limit of long wavelength, `ε → 0`, of its largest eigenvalue and of its pole.

* **The phases.** `|w_t| = 1`, and `p·v_t = p_t` on the plane `Σ p = 0` (`phase_mul_star`,
  `dot_stepDir_of_sum`); `|Z|² = Σ_{s,t} cos(ε p·(v_s - v_t))` for every `p`, which is `25` at `ε = 0`
  (`normSq_phaseSum`, `normSq_phaseSum_zero`).
* **The sum at long wavelength.** `(25 - |Z|²)/ε² → 5|p|²` (`tendsto_deficit`: the Taylor bound of the cosine
  and `Σ_{s,t} (p·(v_s - v_t))² = 10|p|²`); `|Z| → 5`, so `|Z| > 4` near `ε = 0`, and `(5 - |Z|)/ε² → |p|²/2`
  (`tendsto_norm_phaseSum`, `eventually_four_lt`, `tendsto_norm_deficit`, together `norm_phaseSum_limits`).
* **The larger root.** `ρ(ζ) = (ζ + √(ζ² - 16))/2` (`branch`) solves `λ² - ζλ + 4 = 0` for `ζ ≥ 4`, is at
  least `2` and at least every real root (`branch_root_facts`); `ρ(5) = 4` and `ρ'(5) = 4/3` (`branch_five`,
  `hasDerivAt_branch`). A real root exists exactly when `ζ² ≥ 16` (`exists_root_iff`): there is none for
  `-4 < ζ < 4`, in particular for `0 ≤ ζ < 4` (`quadratic_ne_zero`, `quadratic_ne_zero_of_nonneg`), but
  `ζ = -5` has the root `-1` (`not_forall_below_four`).
* **The eigenvector.** For `|Z| > 4`, with `λ = ρ(|Z|)`, `y₀ = λZ`, `y₁ = λ² + 4`, the amplitudes
  `φ₀(t) = (λ w_t y₁ - y₀)/(λ² - 1)` and `φ₁(t) = (λ w̄_t y₀ - y₁)/(λ² - 1)` on the two sheets, constant in the
  joint outcome, form a nonzero vector `ψ` with `B_p ψ = λ ψ` (`eigenvector`, `branchVector_eigen`,
  `hasEigenvalue_branch`). Every positive eigenvalue on vectors constant in the joint outcome is a root, so it
  needs `|Z| ≥ 4` and is at most `λ` (`eigenvalue_le_branch`).
* **The limits.** `(4 - λ)/ε² → (2/3)|p|²` (`tendsto_branch_deficit`), from `(4 - λ)(λ + 4 - |Z|) = 4(5 - |Z|)`.
  With the weight `u` of a step, `4u = 1 - ε²μ²/6`: `(1 - uλ)/ε² → (μ² + |p|²)/6` and
  `ε²/(6(1 - uλ)) → 1/(μ² + |p|²)` (`tendsto_pole_inverse`, `tendsto_pole`): the pole of the walk, times
  `ε²/6`, tends to the response `1/(μ² + |p|²)` of the static law. At the weight `1/4` of a step, `μ = 0`, it is
  `1/|p|²` (`tendsto_pole_quarter`, `tendsto_pole_of_quarter`). All in one theorem: `long_wavelength`.

Thing: the walk on the two sheets of positions, on a plane wave.
Unknown: its pole at long wavelength.
Uses: `Recurrence.stepDir`, `Recurrence.dot_stepDir`, `Recurrence.stepDir_spread`, `Recurrence.twoSheetsP`, `Recurrence.twoSheetsP_lineConstant`, `Recurrence.twoSheet_eqs`, `Recurrence.twoSheet_branch`, `Recurrence.branch_root`, `Recurrence.mass_zero_of_quarter`; `Problem.Graph` (`Flag`, `vEmpty`); Mathlib (the complex exponential, `Real.cos_bound`, limits, the real square root, eigenvalues of a matrix).
Gives: `phase`, `phaseSum`, `branch`, `branchVector`; `phase_mul_star`, `dot_stepDir_of_sum` (1); `normSq_phaseSum`, `normSq_phaseSum_zero` (2); `tendsto_deficit` (3); `norm_phaseSum_limits` (4); `branch_root_facts`, `branch_five`, `hasDerivAt_branch`, `exists_root_iff`, `quadratic_ne_zero`, `quadratic_ne_zero_of_nonneg`, `not_forall_below_four` (5); `eigenvector`, `branchVector_eigen`, `hasEigenvalue_branch`, `eigenvalue_le_branch` (6); `tendsto_branch_deficit` (7); `tendsto_pole_inverse`, `tendsto_pole`, `tendsto_pole_quarter`, `tendsto_pole_of_quarter` (8); `long_wavelength` (9).
-/

namespace ClosedDescription.LongWavelength

open Filter Topology
open Problem.Graph

/-! ## The phases and their sum -/

/-- The phase of the line `t` on a plane wave of wave vector `p`, for the length `ε` of a step. -/
noncomputable def phase (p : Fin 5 → ℝ) (ε : ℝ) (t : Fin 5) : ℂ :=
  Complex.exp (Complex.I * (ε * (p ⬝ᵥ Recurrence.stepDir t)))

/-- The sum of the five phases. -/
noncomputable def phaseSum (p : Fin 5 → ℝ) (ε : ℝ) : ℂ := ∑ t, phase p ε t

/-- The larger root of `λ² - ζ λ + 4 = 0`. -/
noncomputable def branch (ζ : ℝ) : ℝ := (ζ + Real.sqrt (ζ ^ 2 - 16)) / 2

/-- `w_s w̄_t = exp(i ε p·(v_s - v_t))`. -/
theorem phase_mul_star_phase (p : Fin 5 → ℝ) (ε : ℝ) (s t : Fin 5) :
    phase p ε s * star (phase p ε t) =
      Complex.exp (((ε * (p ⬝ᵥ (Recurrence.stepDir s - Recurrence.stepDir t)) : ℝ) : ℂ) * Complex.I) := by
  simp only [phase]
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, dotProduct_sub]
  push_cast
  ring

/-- **The phases have modulus one**: `w_t w̄_t = 1`. -/
theorem phase_mul_star (p : Fin 5 → ℝ) (ε : ℝ) (t : Fin 5) : phase p ε t * star (phase p ε t) = 1 := by
  rw [phase_mul_star_phase, sub_self, dotProduct_zero, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero]

/-- On the plane `Σ p = 0` the projection on the direction `v_t` is the coordinate: `p·v_t = p_t`. -/
theorem dot_stepDir_of_sum (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (t : Fin 5) :
    p ⬝ᵥ Recurrence.stepDir t = p t := by
  rw [dotProduct_comm, Recurrence.dot_stepDir, hp, mul_zero, sub_zero]

/-- **The sum of the phases**: `|Z|² = Σ_{s,t} cos(ε p·(v_s - v_t))`, for every `p` and `ε`. -/
theorem normSq_phaseSum (p : Fin 5 → ℝ) (ε : ℝ) :
    Complex.normSq (phaseSum p ε) =
      ∑ s, ∑ t, Real.cos (ε * (p ⬝ᵥ (Recurrence.stepDir s - Recurrence.stepDir t))) := by
  have h : ((Complex.normSq (phaseSum p ε) : ℝ) : ℂ) = ∑ s, ∑ t, phase p ε s * star (phase p ε t) := by
    rw [← Complex.mul_conj, phaseSum, map_sum, Finset.sum_mul_sum]
    rfl
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at h2
  rw [h2]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [phase_mul_star_phase, Complex.exp_ofReal_mul_I_re]

/-- At `ε = 0` the five phases are one: `|Z|² = 25`. -/
theorem normSq_phaseSum_zero (p : Fin 5 → ℝ) : Complex.normSq (phaseSum p 0) = 25 := by
  rw [normSq_phaseSum]
  simp
  norm_num

/-! ## The sum at long wavelength -/

/-- `(1 - cos(ε d))/ε² → d²/2` as `ε → 0`, from `|cos x - (1 - x²/2)| ≤ (5/96)|x|⁴` for `|x| ≤ 1`. -/
theorem tendsto_one_sub_cos (d : ℝ) :
    Tendsto (fun ε : ℝ => (1 - Real.cos (ε * d)) / ε ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (d ^ 2 / 2)) := by
  have hcont : Continuous (fun ε : ℝ => 1 - |ε * d|) := by fun_prop
  have hc : Tendsto (fun ε : ℝ => 1 - |ε * d|) (nhds 0) (nhds 1) :=
    hcont.tendsto' 0 1 (by simp)
  have hsmall : ∀ᶠ ε in nhds (0 : ℝ), |ε * d| ≤ 1 :=
    (hc.eventually_const_lt (by norm_num : (0 : ℝ) < 1)).mono (fun ε h => by linarith)
  have key : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ,
      ‖(1 - Real.cos (ε * d)) / ε ^ 2 - d ^ 2 / 2‖ ≤ 5 / 96 * d ^ 4 * ε ^ 2 := by
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h1 h0
    have hε : ε ≠ 0 := h0
    have hε2 : 0 < ε ^ 2 := by positivity
    have e1 : (1 - Real.cos (ε * d)) / ε ^ 2 - d ^ 2 / 2 =
        -(Real.cos (ε * d) - (1 - (ε * d) ^ 2 / 2)) / ε ^ 2 := by
      rw [eq_div_iff hε2.ne']
      have hc2 : (1 - Real.cos (ε * d)) / ε ^ 2 * ε ^ 2 = 1 - Real.cos (ε * d) :=
        div_mul_cancel₀ _ hε2.ne'
      linear_combination hc2
    have h4 : |ε * d| ^ 4 = (ε * d) ^ 4 := Even.pow_abs ⟨2, by norm_num⟩ (ε * d)
    rw [Real.norm_eq_abs, e1, abs_div, abs_neg, abs_of_pos hε2, div_le_iff₀ hε2]
    calc |Real.cos (ε * d) - (1 - (ε * d) ^ 2 / 2)| ≤ |ε * d| ^ 4 * (5 / 96) := Real.cos_bound h1
      _ = 5 / 96 * d ^ 4 * ε ^ 2 * ε ^ 2 := by rw [h4]; ring
  have hlim : Tendsto (fun ε : ℝ => 5 / 96 * d ^ 4 * ε ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hq : Continuous (fun ε : ℝ => 5 / 96 * d ^ 4 * ε ^ 2) := by fun_prop
    exact (hq.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' key hlim)

/-- **The deficit of the sum**: for `Σ p = 0`, `(25 - |Z|²)/ε² → 5|p|²` as `ε → 0`. -/
theorem tendsto_deficit (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) :
    Tendsto (fun ε : ℝ => (25 - Complex.normSq (phaseSum p ε)) / ε ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (5 * (p ⬝ᵥ p))) := by
  have e : ∀ ε : ℝ, (25 - Complex.normSq (phaseSum p ε)) / ε ^ 2 =
      ∑ s, ∑ t, (1 - Real.cos (ε * (p ⬝ᵥ (Recurrence.stepDir s - Recurrence.stepDir t)))) / ε ^ 2 := by
    intro ε
    have h25 : (25 : ℝ) = ∑ s : Fin 5, ∑ t : Fin 5, (1 : ℝ) := by norm_num
    rw [normSq_phaseSum, h25, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
  have hlim : Tendsto
      (fun ε : ℝ => ∑ s, ∑ t, (1 - Real.cos (ε * (p ⬝ᵥ (Recurrence.stepDir s - Recurrence.stepDir t)))) /
        ε ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ s, ∑ t, (p ⬝ᵥ (Recurrence.stepDir s - Recurrence.stepDir t)) ^ 2 / 2)) := by
    refine tendsto_finsetSum _ (fun s _ => ?_)
    refine tendsto_finsetSum _ (fun t _ => ?_)
    exact tendsto_one_sub_cos _
  have hval : (∑ s, ∑ t, (p ⬝ᵥ (Recurrence.stepDir s - Recurrence.stepDir t)) ^ 2 / 2 : ℝ) =
      5 * (p ⬝ᵥ p) := by
    simp only [← Finset.sum_div]
    rw [Recurrence.stepDir_spread p hp]
    ring
  rw [hval] at hlim
  exact Filter.Tendsto.congr (fun ε => (e ε).symm) hlim

/-- The sum of the phases depends continuously on the length of a step. -/
theorem continuous_phaseSum (p : Fin 5 → ℝ) : Continuous (fun ε : ℝ => phaseSum p ε) := by
  simp only [phaseSum, phase]
  refine continuous_finsetSum _ (fun t _ => ?_)
  fun_prop

/-- At `ε = 0` the sum of the phases is `5`. -/
theorem phaseSum_zero (p : Fin 5 → ℝ) : phaseSum p 0 = 5 := by
  simp [phaseSum, phase]

/-- At `ε = 0`, `|Z| = 5`. -/
theorem norm_phaseSum_zero (p : Fin 5 → ℝ) : ‖phaseSum p 0‖ = 5 := by
  rw [phaseSum_zero]
  simp

/-- `|Z| → 5` as `ε → 0` (for every `p`). -/
theorem tendsto_norm_phaseSum (p : Fin 5 → ℝ) :
    Tendsto (fun ε : ℝ => ‖phaseSum p ε‖) (nhds 0) (nhds 5) :=
  ((continuous_phaseSum p).norm).tendsto' 0 5 (norm_phaseSum_zero p)

/-- Near `ε = 0`, `|Z| > 4` (for every `p`). -/
theorem eventually_four_lt (p : Fin 5 → ℝ) : ∀ᶠ ε in nhds (0 : ℝ), 4 < ‖phaseSum p ε‖ :=
  Filter.Tendsto.eventually_const_lt (by norm_num : (4 : ℝ) < 5) (tendsto_norm_phaseSum p)

/-- For `Σ p = 0`, `(5 - |Z|)/ε² → |p|²/2`. -/
theorem tendsto_norm_deficit (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) :
    Tendsto (fun ε : ℝ => (5 - ‖phaseSum p ε‖) / ε ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (p ⬝ᵥ p / 2)) := by
  have e : ∀ ε : ℝ, (5 - ‖phaseSum p ε‖) / ε ^ 2 =
      ((25 - Complex.normSq (phaseSum p ε)) / ε ^ 2) / (5 + ‖phaseSum p ε‖) := by
    intro ε
    have hpos : (5 + ‖phaseSum p ε‖) ≠ 0 := by positivity
    rw [Complex.normSq_eq_norm_sq, div_right_comm,
      show (25 : ℝ) - ‖phaseSum p ε‖ ^ 2 = (5 - ‖phaseSum p ε‖) * (5 + ‖phaseSum p ε‖) by ring,
      mul_div_assoc, div_self hpos, mul_one]
  have h2 : Tendsto (fun ε : ℝ => 5 + ‖phaseSum p ε‖) (nhdsWithin 0 {0}ᶜ) (nhds (5 + 5)) :=
    (tendsto_const_nhds.add (tendsto_norm_phaseSum p)).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun ε : ℝ => ((25 - Complex.normSq (phaseSum p ε)) / ε ^ 2) / (5 + ‖phaseSum p ε‖))
      (nhdsWithin 0 {0}ᶜ) (nhds (5 * (p ⬝ᵥ p) / (5 + 5))) :=
    (tendsto_deficit p hp).div h2 (by norm_num)
  have h4 : (5 * (p ⬝ᵥ p) / (5 + 5) : ℝ) = p ⬝ᵥ p / 2 := by ring
  rw [h4] at h3
  exact Filter.Tendsto.congr (fun ε => (e ε).symm) h3

/-- **The sum at long wavelength**: for `Σ p = 0`, `|Z| → 5`, `|Z| > 4` near `ε = 0`, and
`(5 - |Z|)/ε² → |p|²/2`. -/
theorem norm_phaseSum_limits (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) :
    Tendsto (fun ε : ℝ => ‖phaseSum p ε‖) (nhds 0) (nhds 5) ∧
      (∀ᶠ ε in nhds (0 : ℝ), 4 < ‖phaseSum p ε‖) ∧
      Tendsto (fun ε : ℝ => (5 - ‖phaseSum p ε‖) / ε ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (p ⬝ᵥ p / 2)) :=
  ⟨tendsto_norm_phaseSum p, eventually_four_lt p, tendsto_norm_deficit p hp⟩

/-! ## The branch -/

/-- For `ζ ≥ 4`, `ρ(ζ)` is a root of `λ² - ζλ + 4 = 0`. -/
theorem branch_sq (ζ : ℝ) (h : 4 ≤ ζ) : branch ζ ^ 2 - ζ * branch ζ + 4 = 0 := by
  have h16 : 0 ≤ ζ ^ 2 - 16 := by nlinarith
  have hs := Real.sq_sqrt h16
  unfold branch
  linear_combination hs / 4

/-- For `ζ ≥ 4`, `ρ(ζ) ≥ 2`. -/
theorem two_le_branch (ζ : ℝ) (h : 4 ≤ ζ) : 2 ≤ branch ζ := by
  have := Real.sqrt_nonneg (ζ ^ 2 - 16)
  unfold branch
  linarith

/-- For `ζ ≥ 4`, every real root of `x² - ζx + 4 = 0` is at most `ρ(ζ)`. -/
theorem le_branch (ζ x : ℝ) (h : 4 ≤ ζ) (hx : x ^ 2 - ζ * x + 4 = 0) : x ≤ branch ζ := by
  have h16 : 0 ≤ ζ ^ 2 - 16 := by nlinarith
  have hs := Real.sq_sqrt h16
  have hs0 := Real.sqrt_nonneg (ζ ^ 2 - 16)
  have hprod : (x - (ζ + Real.sqrt (ζ ^ 2 - 16)) / 2) * (x - (ζ - Real.sqrt (ζ ^ 2 - 16)) / 2) = 0 := by
    linear_combination hx - hs / 4
  unfold branch
  rcases mul_eq_zero.1 hprod with h1 | h1 <;> linarith

/-- **The larger root**: for `ζ ≥ 4`, a root, at least `2`, and at least every real root. -/
theorem branch_root_facts (ζ : ℝ) (h : 4 ≤ ζ) :
    branch ζ ^ 2 - ζ * branch ζ + 4 = 0 ∧ 2 ≤ branch ζ ∧
      ∀ x : ℝ, x ^ 2 - ζ * x + 4 = 0 → x ≤ branch ζ :=
  ⟨branch_sq ζ h, two_le_branch ζ h, fun x hx => le_branch ζ x h hx⟩

/-- `ρ(5) = 4`. -/
theorem branch_five : branch 5 = 4 := Recurrence.branch_root.1

/-- `dρ/dζ = 4/3` at `ζ = 5`. -/
theorem hasDerivAt_branch : HasDerivAt branch (4 / 3) 5 := Recurrence.branch_root.2

/-- A real root of `x² - ζx + 4 = 0` exists exactly when `ζ² ≥ 16`. -/
theorem exists_root_iff (ζ : ℝ) : (∃ x : ℝ, x ^ 2 - ζ * x + 4 = 0) ↔ 16 ≤ ζ ^ 2 := by
  constructor
  · rintro ⟨x, hx⟩
    nlinarith [sq_nonneg (2 * x - ζ)]
  · intro h
    refine ⟨(ζ + Real.sqrt (ζ ^ 2 - 16)) / 2, ?_⟩
    have hs := Real.sq_sqrt (by linarith : 0 ≤ ζ ^ 2 - 16)
    linear_combination hs / 4

/-- For `-4 < ζ < 4` the quadratic `x² - ζx + 4` has no real root. -/
theorem quadratic_ne_zero (ζ x : ℝ) (h1 : -4 < ζ) (h2 : ζ < 4) : x ^ 2 - ζ * x + 4 ≠ 0 := by
  intro h
  have h3 : 0 < (4 - ζ) * (4 + ζ) := mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg (2 * x - ζ)]

/-- For `0 ≤ ζ < 4`, as for `ζ = |Z|`, the quadratic has no real root. -/
theorem quadratic_ne_zero_of_nonneg (ζ x : ℝ) (h0 : 0 ≤ ζ) (h : ζ < 4) : x ^ 2 - ζ * x + 4 ≠ 0 :=
  quadratic_ne_zero ζ x (by linarith) h

/-- The clause "for `ζ < 4` the quadratic has no real root" fails below `-4`: `ζ = -5`, `x = -1`. -/
theorem not_forall_below_four : ¬ ∀ ζ : ℝ, ζ < 4 → ∀ x : ℝ, x ^ 2 - ζ * x + 4 ≠ 0 := by
  intro h
  exact h (-5) (by norm_num) (-1) (by norm_num)

/-! ## The eigenvector -/

/-- **The algebra of the eigenvector.** For phases of modulus one with the sum `Z`, `|Z|² = ζ²`, and a root
`λ` of `λ² + 4 = ζλ` with `λ² ≠ 1`, the amplitudes `φ₀(t) = (λ w_t y₁ - y₀)/(λ² - 1)` and
`φ₁(t) = (λ w̄_t y₀ - y₁)/(λ² - 1)`, `y₀ = λZ`, `y₁ = λ² + 4`, solve the equations of the two sheets. -/
theorem sheet_amplitudes (w : Fin 5 → ℂ) (hw : ∀ t, w t * star (w t) = 1) (Z : ℂ) (hZ : ∑ t, w t = Z)
    (lam ζ : ℂ) (hN : Z * star Z = ζ ^ 2) (hq : lam ^ 2 + 4 = ζ * lam) (hD : lam ^ 2 - 1 ≠ 0)
    (φ0 φ1 : Fin 5 → ℂ)
    (h0 : ∀ t, φ0 t = (lam * w t * (lam ^ 2 + 4) - lam * Z) / (lam ^ 2 - 1))
    (h1 : ∀ t, φ1 t = (lam * star (w t) * (lam * Z) - (lam ^ 2 + 4)) / (lam ^ 2 - 1)) :
    ∑ t, φ0 t = lam * Z ∧ ∑ t, φ1 t = lam ^ 2 + 4 ∧
      (∀ t, lam * φ0 t = w t * (∑ s, φ1 s - φ1 t)) ∧
      (∀ t, lam * φ1 t = star (w t) * (∑ s, φ0 s - φ0 t)) := by
  have hDinv : (lam ^ 2 - 1) * (lam ^ 2 - 1)⁻¹ = 1 := mul_inv_cancel₀ hD
  have hZs : ∑ t, star (w t) = star Z := by rw [← hZ, star_sum]
  have hs0 : ∑ t, φ0 t = lam * Z := by
    have e : ∀ t, φ0 t = (lam * (lam ^ 2 + 4) * (lam ^ 2 - 1)⁻¹) * w t - lam * Z * (lam ^ 2 - 1)⁻¹ := by
      intro t
      rw [h0, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl (fun t _ => e t), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hZ]
    push_cast
    linear_combination (lam * Z) * hDinv
  have hs1 : ∑ t, φ1 t = lam ^ 2 + 4 := by
    have e : ∀ t, φ1 t = (lam * (lam * Z) * (lam ^ 2 - 1)⁻¹) * star (w t) -
        (lam ^ 2 + 4) * (lam ^ 2 - 1)⁻¹ := by
      intro t
      rw [h1, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl (fun t _ => e t), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hZs]
    push_cast
    linear_combination (lam ^ 2 * (lam ^ 2 - 1)⁻¹) * hN -
      ((lam ^ 2 - 1)⁻¹ * (lam ^ 2 + 4 + ζ * lam)) * hq + (lam ^ 2 + 4) * hDinv
  refine ⟨hs0, hs1, fun t => ?_, fun t => ?_⟩
  · rw [hs1, h0, h1]
    simp only [div_eq_mul_inv]
    linear_combination ((lam ^ 2 - 1)⁻¹ * lam * (lam * Z)) * hw t + (w t * (lam ^ 2 + 4)) * hDinv
  · rw [hs0, h0, h1]
    simp only [div_eq_mul_inv]
    linear_combination ((lam ^ 2 - 1)⁻¹ * lam * (lam ^ 2 + 4)) * hw t + (star (w t) * (lam * Z)) * hDinv

/-- **The equations of the two sheets give an eigenvector**: on the vector `ψ(i, (S, t)) = φ_i(t)`, constant
in the joint outcome, `B_p ψ = λ ψ` (`Recurrence.twoSheetsP_lineConstant`). -/
theorem twoSheetsP_eigen (w : Fin 5 → ℂ) (lam : ℂ) (φ0 φ1 : Fin 5 → ℂ)
    (h0 : ∀ t, lam * φ0 t = w t * (∑ s, φ1 s - φ1 t))
    (h1 : ∀ t, lam * φ1 t = star (w t) * (∑ s, φ0 s - φ0 t)) (a : Fin 2 × Flag) :
    ∑ b, Recurrence.twoSheetsP w a b * (if b.1 = 0 then φ0 else φ1) b.2.2 =
      lam * (if a.1 = 0 then φ0 else φ1) a.2.2 := by
  obtain ⟨i, x⟩ := a
  obtain ⟨hL0, hL1⟩ := Recurrence.twoSheetsP_lineConstant w (fun i => if i = 0 then φ0 else φ1) x
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · have hr : (if ((0 : Fin 2), x).1 = 0 then φ0 else φ1) ((0 : Fin 2), x).2.2 = φ0 x.2 := by simp
    rw [hr, h0 x.2]
    exact hL0
  · have hr : (if ((1 : Fin 2), x).1 = 0 then φ0 else φ1) ((1 : Fin 2), x).2.2 = φ1 x.2 := by simp
    rw [hr, h1 x.2]
    exact hL1

/-- **The eigenvector.** For `|Z| > 4`, `λ = ρ(|Z|)` is an eigenvalue of the walk on the two
sheets at the momentum `p`, with the explicit eigenvector `ψ`, constant in the joint outcome. -/
theorem eigenvector (p : Fin 5 → ℝ) (ε : ℝ) (h4 : 4 < ‖phaseSum p ε‖) :
    let lam : ℂ := (branch ‖phaseSum p ε‖ : ℂ)
    let w : Fin 5 → ℂ := phase p ε
    let y0 : ℂ := lam * phaseSum p ε
    let y1 : ℂ := lam ^ 2 + 4
    let φ0 : Fin 5 → ℂ := fun t => (lam * w t * y1 - y0) / (lam ^ 2 - 1)
    let φ1 : Fin 5 → ℂ := fun t => (lam * star (w t) * y0 - y1) / (lam ^ 2 - 1)
    let ψ : Fin 2 × Flag → ℂ := fun b => (if b.1 = 0 then φ0 else φ1) b.2.2
    (∑ t, φ0 t = y0) ∧ (∑ t, φ1 t = y1) ∧ y1 ≠ 0 ∧
      (∀ t, lam * φ0 t = w t * (∑ s, φ1 s - φ1 t)) ∧
      (∀ t, lam * φ1 t = star (w t) * (∑ s, φ0 s - φ0 t)) ∧
      (∀ a, ∑ b, Recurrence.twoSheetsP w a b * ψ b = lam * ψ a) ∧ ψ ≠ 0 := by
  intro lam w y0 y1 φ0 φ1 ψ
  have hb : 2 ≤ branch ‖phaseSum p ε‖ := two_le_branch _ h4.le
  have hroot := branch_sq _ h4.le
  have hN : phaseSum p ε * star (phaseSum p ε) = ((‖phaseSum p ε‖ : ℝ) : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hq : lam ^ 2 + 4 = ((‖phaseSum p ε‖ : ℝ) : ℂ) * lam := by
    have hr : branch ‖phaseSum p ε‖ ^ 2 + 4 = ‖phaseSum p ε‖ * branch ‖phaseSum p ε‖ := by linarith
    show ((branch ‖phaseSum p ε‖ : ℝ) : ℂ) ^ 2 + 4 =
      ((‖phaseSum p ε‖ : ℝ) : ℂ) * ((branch ‖phaseSum p ε‖ : ℝ) : ℂ)
    exact_mod_cast hr
  have hD : lam ^ 2 - 1 ≠ 0 := by
    have hr : (0 : ℝ) < branch ‖phaseSum p ε‖ ^ 2 - 1 := by nlinarith
    show ((branch ‖phaseSum p ε‖ : ℝ) : ℂ) ^ 2 - 1 ≠ 0
    exact_mod_cast hr.ne'
  have hy1 : y1 ≠ 0 := by
    have hr : (0 : ℝ) < branch ‖phaseSum p ε‖ ^ 2 + 4 := by positivity
    show ((branch ‖phaseSum p ε‖ : ℝ) : ℂ) ^ 2 + 4 ≠ 0
    exact_mod_cast hr.ne'
  obtain ⟨hs0, hs1, he0, he1⟩ := sheet_amplitudes w (fun t => phase_mul_star p ε t) (phaseSum p ε) rfl
    lam ((‖phaseSum p ε‖ : ℝ) : ℂ) hN hq hD φ0 φ1 (fun t => rfl) (fun t => rfl)
  have hs1' : ∑ t, φ1 t = y1 := hs1
  refine ⟨hs0, hs1', hy1, he0, he1, fun a => twoSheetsP_eigen w lam φ0 φ1 he0 he1 a, ?_⟩
  intro hψ
  apply hy1
  rw [← hs1']
  refine Finset.sum_eq_zero (fun t _ => ?_)
  exact congrFun hψ ((1 : Fin 2), (vEmpty, t))

/-- The vector `ψ` of `eigenvector` on the two sheets: `ψ(0, (S, t)) = φ₀(t)`, `ψ(1, (S, t)) = φ₁(t)`. -/
noncomputable def branchVector (p : Fin 5 → ℝ) (ε : ℝ) : Fin 2 × Flag → ℂ :=
  let lam : ℂ := (branch ‖phaseSum p ε‖ : ℂ)
  let w : Fin 5 → ℂ := phase p ε
  let y0 : ℂ := lam * phaseSum p ε
  let y1 : ℂ := lam ^ 2 + 4
  let φ0 : Fin 5 → ℂ := fun t => (lam * w t * y1 - y0) / (lam ^ 2 - 1)
  let φ1 : Fin 5 → ℂ := fun t => (lam * star (w t) * y0 - y1) / (lam ^ 2 - 1)
  fun b => (if b.1 = 0 then φ0 else φ1) b.2.2

/-- For `|Z| > 4`, `branchVector p ε` is a nonzero eigenvector of `B_p` with the eigenvalue `ρ(|Z|)`. -/
theorem branchVector_eigen (p : Fin 5 → ℝ) (ε : ℝ) (h4 : 4 < ‖phaseSum p ε‖) :
    branchVector p ε ≠ 0 ∧ ∀ a, ∑ b, Recurrence.twoSheetsP (phase p ε) a b * branchVector p ε b =
      (branch ‖phaseSum p ε‖ : ℂ) * branchVector p ε a := by
  obtain ⟨-, -, -, -, -, hM, hψ⟩ := eigenvector p ε h4
  exact ⟨hψ, hM⟩

/-- For `|Z| > 4`, `ρ(|Z|)` is an eigenvalue of the walk on the two sheets at the momentum `p`. -/
theorem hasEigenvalue_branch (p : Fin 5 → ℝ) (ε : ℝ) (h4 : 4 < ‖phaseSum p ε‖) :
    Module.End.HasEigenvalue (Matrix.toLin' (Recurrence.twoSheetsP (phase p ε)))
      ((branch ‖phaseSum p ε‖ : ℝ) : ℂ) := by
  obtain ⟨hne, hM⟩ := branchVector_eigen p ε h4
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := branchVector p ε) ⟨?_, hne⟩
  rw [Module.End.mem_eigenspace_iff]
  funext a
  rw [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul, ← hM a]
  rfl

/-- **The branch is the largest.** A positive eigenvalue `λ` of the two sheets on vectors constant in the
joint outcome, with `Σ φ₀ ≠ 0` or `Σ φ₁ ≠ 0`, needs `|Z| ≥ 4` and is at most `ρ(|Z|)`
(`Recurrence.twoSheet_eqs`, `Recurrence.twoSheet_branch`). -/
theorem eigenvalue_le_branch (w : Fin 5 → ℂ) (hw : ∀ t, w t * star (w t) = 1) (lam : ℝ) (hlam : 0 < lam)
    (φ0 φ1 : Fin 5 → ℂ) (hy : ∑ s, φ0 s ≠ 0 ∨ ∑ s, φ1 s ≠ 0)
    (h0 : ∀ t, (lam : ℂ) * φ0 t = w t * (∑ s, φ1 s - φ1 t))
    (h1 : ∀ t, (lam : ℂ) * φ1 t = star (w t) * (∑ s, φ0 s - φ0 t)) :
    4 ≤ ‖∑ t, w t‖ ∧ lam ≤ branch ‖∑ t, w t‖ := by
  obtain ⟨-, e0, e1⟩ := Recurrence.twoSheet_eqs (lam : ℂ) w φ0 φ1 hw h0 h1
  have hstar : ∑ t, star (w t) = star (∑ t, w t) := by rw [star_sum]
  rw [hstar] at e1
  have hroot := Recurrence.twoSheet_branch lam hlam (∑ t, w t) (∑ s, φ0 s) (∑ s, φ1 s) hy e0 e1
  have h16 : 16 ≤ ‖∑ t, w t‖ ^ 2 := (exists_root_iff _).1 ⟨lam, hroot⟩
  have h4 : 4 ≤ ‖∑ t, w t‖ := by nlinarith [norm_nonneg (∑ t, w t)]
  exact ⟨h4, le_branch _ _ h4 hroot⟩

/-! ## The limits -/

/-- `ρ` is continuous. -/
theorem continuous_branch : Continuous branch := by
  show Continuous (fun ζ : ℝ => (ζ + Real.sqrt (ζ ^ 2 - 16)) / 2)
  fun_prop

/-- `ρ(|Z|) → 4` as `ε → 0` (for every `p`). -/
theorem tendsto_branch (p : Fin 5 → ℝ) :
    Tendsto (fun ε : ℝ => branch ‖phaseSum p ε‖) (nhds 0) (nhds 4) := by
  have h : Tendsto (fun ε : ℝ => branch ‖phaseSum p ε‖) (nhds 0) (nhds (branch 5)) :=
    (continuous_branch.tendsto 5).comp (tendsto_norm_phaseSum p)
  rwa [branch_five] at h

/-- **The larger root at long wavelength**: for `Σ p = 0`, `(4 - ρ(|Z|))/ε² → (2/3)|p|²`. -/
theorem tendsto_branch_deficit (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) :
    Tendsto (fun ε : ℝ => (4 - branch ‖phaseSum p ε‖) / ε ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (2 / 3 * (p ⬝ᵥ p))) := by
  have hden : Tendsto (fun ε : ℝ => branch ‖phaseSum p ε‖ + 4 - ‖phaseSum p ε‖) (nhdsWithin 0 {0}ᶜ)
      (nhds (4 + 4 - 5)) :=
    (((tendsto_branch p).add tendsto_const_nhds).sub (tendsto_norm_phaseSum p)).mono_left
      nhdsWithin_le_nhds
  have hnum : Tendsto (fun ε : ℝ => 4 * ((5 - ‖phaseSum p ε‖) / ε ^ 2)) (nhdsWithin 0 {0}ᶜ)
      (nhds (4 * (p ⬝ᵥ p / 2))) :=
    (tendsto_norm_deficit p hp).const_mul 4
  have hq : Tendsto (fun ε : ℝ => 4 * ((5 - ‖phaseSum p ε‖) / ε ^ 2) /
      (branch ‖phaseSum p ε‖ + 4 - ‖phaseSum p ε‖)) (nhdsWithin 0 {0}ᶜ)
      (nhds (4 * (p ⬝ᵥ p / 2) / (4 + 4 - 5))) :=
    hnum.div hden (by norm_num)
  have hval : (4 * (p ⬝ᵥ p / 2) / (4 + 4 - 5) : ℝ) = 2 / 3 * (p ⬝ᵥ p) := by ring
  rw [hval] at hq
  refine Filter.Tendsto.congr' ?_ hq
  filter_upwards [(eventually_four_lt p).filter_mono nhdsWithin_le_nhds] with ε hε
  generalize ‖phaseSum p ε‖ = ζ at hε ⊢
  have hroot := branch_sq ζ hε.le
  have hb := two_le_branch ζ hε.le
  have hpos : 0 < branch ζ + 4 - ζ := by nlinarith
  have key : (4 - branch ζ) * (branch ζ + 4 - ζ) = 4 * (5 - ζ) := by
    linear_combination (-1 : ℝ) * hroot
  rw [mul_div_assoc', div_right_comm, ← key, mul_div_cancel_right₀ _ hpos.ne']

/-- **The inverse of the pole**: for `Σ p = 0` and the weight
`u = (1 - ε²μ²/6)/4` of a step, `(1 - u ρ(|Z|))/ε² → (μ² + |p|²)/6`. -/
theorem tendsto_pole_inverse (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) :
    Tendsto (fun ε : ℝ => (1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((μ ^ 2 + p ⬝ᵥ p) / 6)) := by
  have h1 : Tendsto (fun ε : ℝ => 1 / 4 * ((4 - branch ‖phaseSum p ε‖) / ε ^ 2) +
      μ ^ 2 / 24 * branch ‖phaseSum p ε‖) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 / 4 * (2 / 3 * (p ⬝ᵥ p)) + μ ^ 2 / 24 * 4)) :=
    ((tendsto_branch_deficit p hp).const_mul (1 / 4)).add
      (((tendsto_branch p).const_mul (μ ^ 2 / 24)).mono_left nhdsWithin_le_nhds)
  have hval : (1 / 4 * (2 / 3 * (p ⬝ᵥ p)) + μ ^ 2 / 24 * 4 : ℝ) = (μ ^ 2 + p ⬝ᵥ p) / 6 := by ring
  rw [hval] at h1
  refine Filter.Tendsto.congr' ?_ h1
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := hε
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0
  rw [eq_div_iff hε2]
  have hc : (4 - branch ‖phaseSum p ε‖) / ε ^ 2 * ε ^ 2 = 4 - branch ‖phaseSum p ε‖ :=
    div_mul_cancel₀ _ hε2
  linear_combination (1 / 4 : ℝ) * hc

/-- **The pole**: for `Σ p = 0` and `μ² + |p|² ≠ 0`, `ε²/(6(1 - u ρ(|Z|))) → 1/(μ² + |p|²)`. -/
theorem tendsto_pole (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0) :
    Tendsto (fun ε : ℝ => ε ^ 2 / (6 * (1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖)))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / (μ ^ 2 + p ⬝ᵥ p))) := by
  have h6 : Tendsto (fun ε : ℝ => 6 * ((1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖) / ε ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (6 * ((μ ^ 2 + p ⬝ᵥ p) / 6))) :=
    (tendsto_pole_inverse p hp μ).const_mul 6
  have h66 : (6 * ((μ ^ 2 + p ⬝ᵥ p) / 6) : ℝ) = μ ^ 2 + p ⬝ᵥ p := by ring
  rw [h66] at h6
  have hinv := h6.inv₀ hm
  rw [← one_div] at hinv
  have e : ∀ ε : ℝ, (6 * ((1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖) / ε ^ 2))⁻¹ =
      ε ^ 2 / (6 * (1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖)) := by
    intro ε
    rw [mul_div_assoc', inv_div]
  exact Filter.Tendsto.congr e hinv

/-- **The pole at the weight `1/4` of a step** (`μ = 0`): for `Σ p = 0` and `p ≠ 0`,
`ε²/(6(1 - ρ(|Z|)/4)) → 1/|p|²`. -/
theorem tendsto_pole_quarter (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (hp0 : p ≠ 0) :
    Tendsto (fun ε : ℝ => ε ^ 2 / (6 * (1 - 1 / 4 * branch ‖phaseSum p ε‖))) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 / (p ⬝ᵥ p))) := by
  have hpp : p ⬝ᵥ p ≠ 0 := fun h => hp0 (dotProduct_self_eq_zero.1 h)
  have hm : (0 : ℝ) ^ 2 + p ⬝ᵥ p ≠ 0 := by rw [zero_pow two_ne_zero, zero_add]; exact hpp
  have h := tendsto_pole p hp 0 hm
  have e : ∀ ε : ℝ, ε ^ 2 / (6 * (1 - (1 - ε ^ 2 * (0 : ℝ) ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖)) =
      ε ^ 2 / (6 * (1 - 1 / 4 * branch ‖phaseSum p ε‖)) := by
    intro ε
    rw [show (1 - ε ^ 2 * (0 : ℝ) ^ 2 / 6) / 4 = 1 / 4 by ring]
  have h2 := Filter.Tendsto.congr e h
  rwa [zero_pow two_ne_zero, zero_add] at h2

/-- The same through `Recurrence.mass_zero_of_quarter`: if `4u = 1` at some `ε₀ ≠ 0`, then `μ = 0` and, for
`Σ p = 0` and `p ≠ 0`, the pole times `ε²/6` tends to `1/|p|²`. -/
theorem tendsto_pole_of_quarter (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (hp0 : p ≠ 0) (μ ε₀ : ℝ)
    (hε₀ : ε₀ ≠ 0) (hq : 4 * (1 / 4 : ℝ) = 1 - ε₀ ^ 2 * μ ^ 2 / 6) :
    Tendsto (fun ε : ℝ => ε ^ 2 / (6 * (1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖)))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / (p ⬝ᵥ p))) := by
  have hμ : μ = 0 := Recurrence.mass_zero_of_quarter ε₀ μ hε₀ hq
  have e : ∀ ε : ℝ, ε ^ 2 / (6 * (1 - 1 / 4 * branch ‖phaseSum p ε‖)) =
      ε ^ 2 / (6 * (1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖)) := by
    intro ε
    rw [hμ, show (1 - ε ^ 2 * (0 : ℝ) ^ 2 / 6) / 4 = 1 / 4 by ring]
  exact Filter.Tendsto.congr e (tendsto_pole_quarter p hp hp0)

/-! ## One statement -/

/-- **The pole at long wavelength.** For `Σ p = 0` and real `μ`: near `ε = 0`, `|Z| > 4` and all of
`eigenvector` holds, so `ρ(|Z|)` is an eigenvalue of the walk on the two sheets with the explicit nonzero
eigenvector `ψ`; `(4 - ρ(|Z|))/ε² → (2/3)|p|²`; with `4u = 1 - ε²μ²/6`, `(1 - u ρ(|Z|))/ε² → (μ² + |p|²)/6`
and, when `μ² + |p|² ≠ 0`, `ε²/(6(1 - u ρ(|Z|))) → 1/(μ² + |p|²)`. -/
theorem long_wavelength (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) :
    (∀ᶠ ε in nhds (0 : ℝ), 4 < ‖phaseSum p ε‖ ∧
      (let lam : ℂ := (branch ‖phaseSum p ε‖ : ℂ)
        let w : Fin 5 → ℂ := phase p ε
        let y0 : ℂ := lam * phaseSum p ε
        let y1 : ℂ := lam ^ 2 + 4
        let φ0 : Fin 5 → ℂ := fun t => (lam * w t * y1 - y0) / (lam ^ 2 - 1)
        let φ1 : Fin 5 → ℂ := fun t => (lam * star (w t) * y0 - y1) / (lam ^ 2 - 1)
        let ψ : Fin 2 × Flag → ℂ := fun b => (if b.1 = 0 then φ0 else φ1) b.2.2
        (∑ t, φ0 t = y0) ∧ (∑ t, φ1 t = y1) ∧ y1 ≠ 0 ∧
          (∀ t, lam * φ0 t = w t * (∑ s, φ1 s - φ1 t)) ∧
          (∀ t, lam * φ1 t = star (w t) * (∑ s, φ0 s - φ0 t)) ∧
          (∀ a, ∑ b, Recurrence.twoSheetsP w a b * ψ b = lam * ψ a) ∧ ψ ≠ 0)) ∧
    Tendsto (fun ε : ℝ => (4 - branch ‖phaseSum p ε‖) / ε ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (2 / 3 * (p ⬝ᵥ p))) ∧
    Tendsto (fun ε : ℝ => (1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((μ ^ 2 + p ⬝ᵥ p) / 6)) ∧
    (μ ^ 2 + p ⬝ᵥ p ≠ 0 →
      Tendsto (fun ε : ℝ => ε ^ 2 / (6 * (1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * branch ‖phaseSum p ε‖)))
        (nhdsWithin 0 {0}ᶜ) (nhds (1 / (μ ^ 2 + p ⬝ᵥ p)))) :=
  ⟨(eventually_four_lt p).mono (fun ε h => ⟨h, eigenvector p ε h⟩),
    tendsto_branch_deficit p hp, tendsto_pole_inverse p hp μ, tendsto_pole p hp μ⟩

end ClosedDescription.LongWavelength
