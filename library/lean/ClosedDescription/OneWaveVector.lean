import Mathlib

/-!
# One wave vector: the equations of the two massless linear responses

At long wavelength the exchange between two sources has the pole `1/k²` in the wave vector `k`. With a
quadratic work of the source that carries this pole, everything else at one wave vector is algebra in four
dimensions with the form `η = diag(1, -1, -1, -1)`. A derivative stands for a multiplication by `i k`: the
two factors of `i` in a second derivative give the sign `-k·k`, and the statements are written for real
amplitudes with that sign. Where a statement divides by `k·k`, it assumes `k·k ≠ 0`.

* **A conserved current** `j` (`k·j = 0`) with a coefficient `c`. The potential `A = -(c/k·k) j` solves
  `-(k·k) A = c j` (`wave_equation`) and satisfies the gauge condition `k·A = 0` (`gauge`). The field
  strength `F^{μν} = k^μ A^ν - k^ν A^μ` satisfies `k_μ F^{μν} = -c j^ν` (`field_equation`: with the
  derivative `i k` and the field strength `i F` this is `∂_μ F^{μν} = c j^ν`), and its lowered form
  satisfies the cyclic identity for every `A` (`cyclic_identity`). The work `(c/2)(-1/k·k) j·j` equals the
  quadratic form `(1/2c)(-k·k) A·A` at the potential (`action_potential`); `Σ η η F² = 2(k·k A·A - (k·A)²)`
  (`sum_sq_fieldStrength`), so that for `k·A = 0` the form is `-(1/4c) Σ η η F²`
  (`action_eq_fieldStrength_sq`). Of two currents the cross term of the work is `j₁·A₂`
  (`work_two_sources`). For a current that is not conserved the gauge condition and the field equation
  fail (`gauge_fails`, `field_equation_fails`, `control_current`).
* **A conserved stress** `T` (`k_μ T^{μν} = 0`) with a coefficient `c`. The perturbation
  `h = (c/k·k)(T - ½ η tr T)` has the trace reverse `h̄ = h - ½ η tr h = (c/k·k) T` (`tr_etaM`: `tr η = 4`;
  `traceReverse_perturbation`), which satisfies the gauge condition `k_μ h̄^{μν} = 0`
  (`gauge_traceReverse`) and the linearized equation `½ (k·k) h̄ = (c/2) T` (`linearized_equation`; with
  `c = 16πG` its right side is `8πG T`). The work on a second stress is
  `½ ⟨T', h⟩ = (c/2k·k)(⟨T', T⟩ - ½ tr T' tr T)` (`work_second_source`); for two sources at relative rest
  it is `(c/4k·k) ρ'ρ` (`work_rest`), and a wave vector with no time component has
  `k·k = -(k₁² + k₂² + k₃²)` (`mdot_static`). For two energy currents `E u ⊗ u` with `u·u = 1` and
  `χ = u_A·u_B`: `2(⟨T_A, T_B⟩ - ½ tr T_A tr T_B) = E_A E_B (2χ² - 1)` (`two_energy_currents`). Without its
  trace term the trace reverse is not `(c/k·k) T` (`perturbation_ne`, `control_trace`).
* `one_wave_vector`: the current and the stress at one wave vector in one statement.

Thing: a conserved source at one wave vector, with a quadratic work that has the pole `1/k²`.
Unknown: the equations of its field.
Uses: Mathlib.
Gives: `wave_equation` (1); `gauge` (2); `field_equation`, `fieldStrength_antisymm` (3); `cyclic_identity` (4); `action_potential`, `sum_sq_fieldStrength`, `action_eq_fieldStrength_sq` (5); `work_two_sources` (6); `gauge_fails`, `field_equation_fails`, `control_current` (7); `tr_etaM`, `traceReverse_perturbation` (8); `gauge_traceReverse`, `linearized_equation` (9); `work_second_source`, `work_rest`, `mdot_static` (10); `two_energy_currents` (11); `perturbation_ne`, `control_trace` (12); `one_wave_vector` (13).
-/

noncomputable section

namespace ClosedDescription.OneWaveVector

/-! ## The form, the product, lowering an index -/

/-- The Minkowski form `η = diag(1, -1, -1, -1)`. -/
def eta : Fin 4 → ℝ := ![1, -1, -1, -1]

/-- The Minkowski product of two vectors with upper indices, `u · v = Σ_μ η_μ u^μ v^μ`. -/
def mdot (u v : Fin 4 → ℝ) : ℝ := ∑ μ, eta μ * u μ * v μ

/-- Lowering the index of a vector: `v_μ = η_μ v^μ`. -/
def lower (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun μ => eta μ * v μ

theorem vec4_zero (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a := rfl

theorem vec4_one (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 1 = b := rfl

theorem vec4_two (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl

theorem vec4_three (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

@[simp] theorem eta_zero : eta 0 = 1 := rfl

@[simp] theorem eta_one : eta 1 = -1 := rfl

@[simp] theorem eta_two : eta 2 = -1 := rfl

@[simp] theorem eta_three : eta 3 = -1 := rfl

theorem index_one_ne_zero : (1 : Fin 4) ≠ 0 := by decide

theorem index_two_ne_zero : (2 : Fin 4) ≠ 0 := by decide

theorem index_three_ne_zero : (3 : Fin 4) ≠ 0 := by decide

/-- The product in components. -/
theorem mdot_apply (u v : Fin 4 → ℝ) :
    mdot u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  simp only [mdot, Fin.sum_univ_four, eta_zero, eta_one, eta_two, eta_three]
  ring

theorem mdot_comm (u v : Fin 4 → ℝ) : mdot u v = mdot v u := by
  unfold mdot
  exact Finset.sum_congr rfl fun μ _ => by ring

/-- A vector whose square is not zero has a component that is not zero. -/
theorem exists_ne_zero_of_mdot_ne_zero {k : Fin 4 → ℝ} (hk : mdot k k ≠ 0) : ∃ ν, k ν ≠ 0 := by
  by_contra h
  apply hk
  have h' : ∀ ν, k ν = 0 := fun ν => by
    by_contra hν
    exact h ⟨ν, hν⟩
  simp only [mdot, h', mul_zero, Finset.sum_const_zero]

/-! ## A conserved current at one wave vector -/

/-- The potential of a current `j` at the wave vector `k`: `A = -(c / k·k) j`. -/
def potential (c : ℝ) (k j : Fin 4 → ℝ) : Fin 4 → ℝ := fun μ => -(c / mdot k k) * j μ

/-- The field strength of a potential at the wave vector `k`: `F^{μν} = k^μ A^ν - k^ν A^μ`. -/
def fieldStrength (k A : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := k μ * A ν - k ν * A μ

/-- The field strength with both indices lowered: `F_{μν} = k_μ A_ν - k_ν A_μ`. -/
def loweredFieldStrength (k A : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  lower k μ * lower A ν - lower k ν * lower A μ

/-- The work of a current: `W = (c/2)(-1/k·k) j·j`. -/
def work (c : ℝ) (k j : Fin 4 → ℝ) : ℝ := c / 2 * (-(1 / mdot k k)) * mdot j j

/-- The quadratic form of a potential: `S = (1/2c)(-k·k) A·A`. -/
def action (c : ℝ) (k A : Fin 4 → ℝ) : ℝ := 1 / (2 * c) * (-(mdot k k)) * mdot A A

/-- **1. The wave equation**: `-(k·k) A = c j`. -/
theorem wave_equation (c : ℝ) (k j : Fin 4 → ℝ) (hk : mdot k k ≠ 0) (μ : Fin 4) :
    -(mdot k k) * potential c k j μ = c * j μ := by
  simp only [potential]
  linear_combination (c * j μ) * mul_inv_cancel₀ hk

/-- The product of a vector with the potential: `u·A = -(c/k·k) u·j`. -/
theorem mdot_potential (u : Fin 4 → ℝ) (c : ℝ) (k j : Fin 4 → ℝ) :
    mdot u (potential c k j) = -(c / mdot k k) * mdot u j := by
  have e : ∀ μ, potential c k j μ = -(c / mdot k k) * j μ := fun μ => rfl
  generalize mdot k k = m at e ⊢
  simp only [mdot, Fin.sum_univ_four, e]
  ring

/-- **2. The gauge condition**: for a conserved current, `k·A = 0`. -/
theorem gauge (c : ℝ) (k j : Fin 4 → ℝ) (hj : mdot k j = 0) : mdot k (potential c k j) = 0 := by
  rw [mdot_potential, hj, mul_zero]

/-- The field strength is antisymmetric. -/
theorem fieldStrength_antisymm (k A : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength k A ν μ = -fieldStrength k A μ ν := by
  unfold fieldStrength
  ring

/-- For every potential, `k_μ F^{μν} = (k·k) A^ν - (k·A) k^ν`. -/
theorem sum_lower_mul_fieldStrength (k A : Fin 4 → ℝ) (ν : Fin 4) :
    ∑ μ, lower k μ * fieldStrength k A μ ν = mdot k k * A ν - k ν * mdot k A := by
  simp only [lower, fieldStrength, mdot, Fin.sum_univ_four]
  ring

/-- **3. The field equation**: for a conserved current, `k_μ F^{μν} = -c j^ν`. -/
theorem field_equation (c : ℝ) (k j : Fin 4 → ℝ) (hk : mdot k k ≠ 0) (hj : mdot k j = 0)
    (ν : Fin 4) : ∑ μ, lower k μ * fieldStrength k (potential c k j) μ ν = -(c * j ν) := by
  rw [sum_lower_mul_fieldStrength, gauge c k j hj]
  simp only [potential]
  linear_combination (-(c * j ν)) * mul_inv_cancel₀ hk

/-- The lowered field strength is the field strength with `η` on both indices. -/
theorem loweredFieldStrength_eq (k A : Fin 4 → ℝ) (μ ν : Fin 4) :
    loweredFieldStrength k A μ ν = eta μ * eta ν * fieldStrength k A μ ν := by
  simp only [loweredFieldStrength, lower, fieldStrength]
  ring

/-- **4. The cyclic identity**, for every potential. -/
theorem cyclic_identity (k A : Fin 4 → ℝ) (κ μ ν : Fin 4) :
    lower k κ * loweredFieldStrength k A μ ν + lower k μ * loweredFieldStrength k A ν κ +
      lower k ν * loweredFieldStrength k A κ μ = 0 := by
  simp only [loweredFieldStrength]
  ring

/-- **5a.** At the potential the quadratic form equals the work. -/
theorem action_potential (c : ℝ) (k j : Fin 4 → ℝ) (hc : c ≠ 0) (hk : mdot k k ≠ 0) :
    action c k (potential c k j) = work c k j := by
  have hA : mdot (potential c k j) (potential c k j) = (c / mdot k k) ^ 2 * mdot j j := by
    rw [mdot_potential, mdot_comm (potential c k j) j, mdot_potential]
    ring
  unfold action work
  rw [hA]
  linear_combination
    (-(1 / 2) * mdot j j * c * (mdot k k)⁻¹ * mdot k k * (mdot k k)⁻¹) * mul_inv_cancel₀ hc +
      (-(1 / 2) * mdot j j * c * (mdot k k)⁻¹) * mul_inv_cancel₀ hk

/-- **5b.** For every potential, `Σ η_μ η_ν (F^{μν})² = 2 ((k·k)(A·A) - (k·A)²)`. -/
theorem sum_sq_fieldStrength (k A : Fin 4 → ℝ) :
    ∑ μ, ∑ ν, eta μ * eta ν * fieldStrength k A μ ν ^ 2 =
      2 * (mdot k k * mdot A A - mdot k A ^ 2) := by
  simp only [fieldStrength, mdot, Fin.sum_univ_four]
  ring

/-- **5c.** In the gauge `k·A = 0` the quadratic form is `-(1/4c) Σ η_μ η_ν (F^{μν})²`. -/
theorem action_eq_fieldStrength_sq (c : ℝ) (k A : Fin 4 → ℝ) (hA : mdot k A = 0) :
    action c k A = -(1 / (4 * c)) * ∑ μ, ∑ ν, eta μ * eta ν * fieldStrength k A μ ν ^ 2 := by
  rw [sum_sq_fieldStrength, hA]
  unfold action
  ring

/-- **6. Two sources**: the cross term of the work is `j₁·A₂`. -/
theorem work_two_sources (c : ℝ) (k j₁ j₂ : Fin 4 → ℝ) :
    work c k (j₁ + j₂) - work c k j₁ - work c k j₂ = mdot j₁ (potential c k j₂) := by
  rw [mdot_potential]
  unfold work
  generalize mdot k k = m
  simp only [mdot, Pi.add_apply, Fin.sum_univ_four]
  ring

/-- **7.** For a current that is not conserved the gauge condition fails. -/
theorem gauge_fails (c : ℝ) (k j : Fin 4 → ℝ) (hc : c ≠ 0) (hk : mdot k k ≠ 0)
    (hj : mdot k j ≠ 0) : mdot k (potential c k j) ≠ 0 := by
  rw [mdot_potential]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hc hk)) hj

/-- **7.** For a current that is not conserved the field equation fails at a component. -/
theorem field_equation_fails (c : ℝ) (k j : Fin 4 → ℝ) (hc : c ≠ 0) (hk : mdot k k ≠ 0)
    (hj : mdot k j ≠ 0) :
    ∃ ν, ∑ μ, lower k μ * fieldStrength k (potential c k j) μ ν ≠ -(c * j ν) := by
  obtain ⟨ν, hν⟩ := exists_ne_zero_of_mdot_ne_zero hk
  refine ⟨ν, fun h => ?_⟩
  rw [sum_lower_mul_fieldStrength, mdot_potential] at h
  simp only [potential] at h
  have key : c / mdot k k * mdot k j * k ν = 0 := by
    linear_combination h + (c * j ν) * mul_inv_cancel₀ hk
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hc hk) hj) hν key

/-- **7.** An instance: `k = j = (1, 0, 0, 0)`, `c = 1`. -/
theorem control_current :
    ∃ (c : ℝ) (k j : Fin 4 → ℝ), mdot k k ≠ 0 ∧ mdot k j ≠ 0 ∧ mdot k (potential c k j) ≠ 0 ∧
      ∃ ν, ∑ μ, lower k μ * fieldStrength k (potential c k j) μ ν ≠ -(c * j ν) := by
  have h1 : mdot ![1, 0, 0, 0] ![1, 0, 0, 0] = 1 := by
    rw [mdot_apply]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
    norm_num
  have h0 : mdot ![1, 0, 0, 0] ![1, 0, 0, 0] ≠ 0 := by
    rw [h1]
    exact one_ne_zero
  exact ⟨1, ![1, 0, 0, 0], ![1, 0, 0, 0], h0, h0, gauge_fails 1 _ _ one_ne_zero h0 h0,
    field_equation_fails 1 _ _ one_ne_zero h0 h0⟩

/-! ## A conserved stress at one wave vector -/

/-- The form as a matrix: `η_{μν} = δ_{μν} η_μ`. -/
def etaM (μ ν : Fin 4) : ℝ := if μ = ν then eta μ else 0

/-- The trace `tr T = Σ_μ η_μ T^{μμ}`. -/
def tr (T : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ μ, eta μ * T μ μ

/-- The contraction `⟨T', T⟩ = Σ_{μν} η_μ η_ν T'^{μν} T^{μν}`. -/
def contract (T' T : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ μ, ∑ ν, eta μ * eta ν * T' μ ν * T μ ν

/-- A stress is conserved at the wave vector `k` when `k_μ T^{μν} = 0` for every `ν`. -/
def Conserved (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) : Prop := ∀ ν, ∑ μ, lower k μ * T μ ν = 0

/-- The metric perturbation of a stress at the wave vector `k`: `h = (c/k·k)(T - ½ η tr T)`. -/
def perturbation (c : ℝ) (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  c / mdot k k * (T μ ν - 1 / 2 * etaM μ ν * tr T)

/-- The trace reverse `h - ½ η tr h`. -/
def traceReverse (h : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := h μ ν - 1 / 2 * etaM μ ν * tr h

theorem etaM_self (μ : Fin 4) : etaM μ μ = eta μ := by
  simp [etaM]

theorem etaM_of_ne {μ ν : Fin 4} (h : μ ≠ ν) : etaM μ ν = 0 := by
  simp [etaM, h]

theorem etaM_symm (μ ν : Fin 4) : etaM μ ν = etaM ν μ := by
  by_cases h : μ = ν
  · subst h
    rfl
  · rw [etaM_of_ne h, etaM_of_ne (Ne.symm h)]

/-- A sum against a row of `η`: `Σ_ν f_ν η_{μν} = f_μ η_μ`. -/
theorem sum_mul_etaM (f : Fin 4 → ℝ) (μ : Fin 4) : ∑ ν, f ν * etaM μ ν = f μ * eta μ := by
  rw [Finset.sum_eq_single μ, etaM_self]
  · intro ν _ hν
    rw [etaM_of_ne (Ne.symm hν), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ μ) h

/-- **8.** `tr η = 4`. -/
theorem tr_etaM : tr etaM = 4 := by
  simp only [tr, Fin.sum_univ_four, etaM_self, eta_zero, eta_one, eta_two, eta_three]
  norm_num

/-- `⟨T', η⟩ = tr T'`. -/
theorem contract_etaM (T' : Fin 4 → Fin 4 → ℝ) : contract T' etaM = tr T' := by
  simp only [contract, tr, sum_mul_etaM]
  simp only [Fin.sum_univ_four, eta_zero, eta_one, eta_two, eta_three]
  ring

/-- `tr h = -(c/k·k) tr T`. -/
theorem tr_perturbation (c : ℝ) (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) :
    tr (perturbation c k T) = -(c / mdot k k) * tr T := by
  simp only [tr, perturbation, Fin.sum_univ_four, etaM_self, eta_zero, eta_one, eta_two, eta_three]
  ring

/-- **8.** The trace reverse of the perturbation is `(c/k·k) T`. -/
theorem traceReverse_perturbation (c : ℝ) (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    traceReverse (perturbation c k T) μ ν = c / mdot k k * T μ ν := by
  have h := tr_perturbation c k T
  unfold traceReverse
  rw [h]
  unfold perturbation
  ring

/-- The perturbation of a symmetric stress is symmetric. -/
theorem perturbation_symm (c : ℝ) (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ)
    (hT : ∀ μ ν, T μ ν = T ν μ) (μ ν : Fin 4) :
    perturbation c k T μ ν = perturbation c k T ν μ := by
  unfold perturbation
  rw [hT μ ν, etaM_symm μ ν]

/-- **9. The gauge condition** of the trace-reversed perturbation of a conserved stress. -/
theorem gauge_traceReverse (c : ℝ) (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) (hT : Conserved k T)
    (ν : Fin 4) : ∑ μ, lower k μ * traceReverse (perturbation c k T) μ ν = 0 := by
  have h : ∑ μ, lower k μ * T μ ν = 0 := hT ν
  simp only [traceReverse_perturbation]
  simp only [Fin.sum_univ_four] at h ⊢
  linear_combination (c / mdot k k) * h

/-- **9. The linearized equation** at the wave vector: `½ (k·k) h̄ = (c/2) T`. -/
theorem linearized_equation (c : ℝ) (k : Fin 4 → ℝ) (hk : mdot k k ≠ 0)
    (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    1 / 2 * mdot k k * traceReverse (perturbation c k T) μ ν = c / 2 * T μ ν := by
  rw [traceReverse_perturbation]
  linear_combination (1 / 2 * c * T μ ν) * mul_inv_cancel₀ hk

/-- `⟨T', h⟩ = (c/k·k)(⟨T', T⟩ - ½ tr T' tr T)`. -/
theorem contract_perturbation (c : ℝ) (k : Fin 4 → ℝ) (T' T : Fin 4 → Fin 4 → ℝ) :
    contract T' (perturbation c k T) = c / mdot k k * (contract T' T - 1 / 2 * tr T' * tr T) := by
  have e : contract T' (perturbation c k T) =
      c / mdot k k * contract T' T - c / mdot k k * (1 / 2) * tr T * contract T' etaM := by
    simp only [contract, perturbation, Fin.sum_univ_four]
    ring
  rw [e, contract_etaM]
  ring

/-- **10. The work on a second source**: `½ ⟨T', h⟩ = (c/2k·k)(⟨T', T⟩ - ½ tr T' tr T)`. -/
theorem work_second_source (c : ℝ) (k : Fin 4 → ℝ) (T' T : Fin 4 → Fin 4 → ℝ) :
    1 / 2 * contract T' (perturbation c k T) =
      c / (2 * mdot k k) * (contract T' T - 1 / 2 * tr T' * tr T) := by
  rw [contract_perturbation]
  ring

/-- A source at rest: the stress with the energy density `ρ` as its only component. -/
def restStress (ρ : ℝ) (μ ν : Fin 4) : ℝ := if μ = 0 ∧ ν = 0 then ρ else 0

theorem restStress_zero (ρ : ℝ) : restStress ρ 0 0 = ρ := by
  simp [restStress]

theorem restStress_left {μ : Fin 4} (h : μ ≠ 0) (ρ : ℝ) (ν : Fin 4) : restStress ρ μ ν = 0 := by
  simp [restStress, h]

theorem restStress_right {ν : Fin 4} (h : ν ≠ 0) (ρ : ℝ) (μ : Fin 4) : restStress ρ μ ν = 0 := by
  simp [restStress, h]

theorem restStress_symm (ρ : ℝ) (μ ν : Fin 4) : restStress ρ μ ν = restStress ρ ν μ := by
  unfold restStress
  by_cases h1 : μ = 0 <;> by_cases h2 : ν = 0 <;> simp [h1, h2]

theorem tr_restStress (ρ : ℝ) : tr (restStress ρ) = ρ := by
  simp only [tr, Fin.sum_univ_four, restStress_zero, restStress_left index_one_ne_zero,
    restStress_left index_two_ne_zero, restStress_left index_three_ne_zero, eta_zero]
  ring

theorem contract_restStress (ρ' ρ : ℝ) : contract (restStress ρ') (restStress ρ) = ρ' * ρ := by
  simp only [contract, Fin.sum_univ_four, restStress_zero, restStress_left index_one_ne_zero,
    restStress_left index_two_ne_zero, restStress_left index_three_ne_zero,
    restStress_right index_one_ne_zero, restStress_right index_two_ne_zero,
    restStress_right index_three_ne_zero, eta_zero]
  ring

/-- For a wave vector with no time component the source at rest is conserved. -/
theorem restStress_conserved (ρ : ℝ) (k : Fin 4 → ℝ) (hk0 : k 0 = 0) :
    Conserved k (restStress ρ) := by
  unfold Conserved
  intro ν
  simp only [lower, Fin.sum_univ_four, restStress_left index_one_ne_zero,
    restStress_left index_two_ne_zero, restStress_left index_three_ne_zero, hk0]
  ring

/-- **10.** At relative rest the work is `(c/4k·k) ρ'ρ`. -/
theorem work_rest (c : ℝ) (k : Fin 4 → ℝ) (ρ' ρ : ℝ) :
    1 / 2 * contract (restStress ρ') (perturbation c k (restStress ρ)) =
      c / (4 * mdot k k) * (ρ' * ρ) := by
  rw [work_second_source, contract_restStress, tr_restStress, tr_restStress]
  ring

/-- **10.** A wave vector with no time component: `k·k = -(k₁² + k₂² + k₃²)`. -/
theorem mdot_static (k : Fin 4 → ℝ) (hk0 : k 0 = 0) :
    mdot k k = -(k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
  rw [mdot_apply, hk0]
  ring

/-- The stress of an energy current: `E u ⊗ u`, for a source of energy `E` with four-velocity `u`. -/
def particleStress (E : ℝ) (u : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := E * u μ * u ν

theorem contract_particleStress (E E' : ℝ) (u u' : Fin 4 → ℝ) :
    contract (particleStress E u) (particleStress E' u') = E * E' * mdot u u' ^ 2 := by
  simp only [contract, particleStress, mdot, Fin.sum_univ_four]
  ring

theorem tr_particleStress (E : ℝ) (u : Fin 4 → ℝ) : tr (particleStress E u) = E * mdot u u := by
  simp only [tr, particleStress, mdot, Fin.sum_univ_four]
  ring

/-- **11. Two energy currents**: `2(⟨T_A, T_B⟩ - ½ tr T_A tr T_B) = E_A E_B (2χ² - 1)`,
`χ = u_A·u_B`. -/
theorem two_energy_currents (EA EB χ : ℝ) (uA uB : Fin 4 → ℝ) (hA : mdot uA uA = 1)
    (hB : mdot uB uB = 1) (hχ : mdot uA uB = χ) :
    2 * (contract (particleStress EA uA) (particleStress EB uB) -
        1 / 2 * tr (particleStress EA uA) * tr (particleStress EB uB)) =
      EA * EB * (2 * χ ^ 2 - 1) := by
  rw [contract_particleStress, tr_particleStress, tr_particleStress, hA, hB, hχ]
  ring

/-- **12.** Without its trace term the trace reverse is not `(c/k·k) T`: `h^{00} ≠ (c/k·k) T^{00}`
whenever `tr T ≠ 0`. -/
theorem perturbation_ne (c : ℝ) (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) (hc : c ≠ 0)
    (hk : mdot k k ≠ 0) (hT : tr T ≠ 0) : perturbation c k T 0 0 ≠ c / mdot k k * T 0 0 := by
  intro h
  have h2 : c / mdot k k * (1 / 2 * tr T) = 0 := by
    simp only [perturbation, etaM_self, eta_zero] at h
    linear_combination -h
  exact mul_ne_zero (div_ne_zero hc hk) (mul_ne_zero (by norm_num) hT) h2

/-- **12.** An instance: `k = (0, 1, 0, 0)`, the source at rest with `ρ = 1`, `c = 1`; the stress is
symmetric and conserved. -/
theorem control_trace :
    ∃ (c : ℝ) (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ), mdot k k ≠ 0 ∧ tr T ≠ 0 ∧
      (∀ μ ν, T μ ν = T ν μ) ∧ Conserved k T ∧ perturbation c k T 0 0 ≠ c / mdot k k * T 0 0 := by
  have hk : mdot ![0, 1, 0, 0] ![0, 1, 0, 0] ≠ 0 := by
    rw [mdot_apply]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
    norm_num
  have htr : tr (restStress 1) ≠ 0 := by
    rw [tr_restStress]
    exact one_ne_zero
  exact ⟨1, ![0, 1, 0, 0], restStress 1, hk, htr, restStress_symm 1,
    restStress_conserved 1 _ (vec4_zero 0 1 0 0), perturbation_ne 1 _ _ one_ne_zero hk htr⟩

/-! ## One wave vector -/

/-- **13.** At one wave vector `k` with `k·k ≠ 0`: for every conserved current the gauge condition and
the field equation, and the cyclic identity for every potential; `tr η = 4`; for every stress the trace
reverse of its perturbation and the linearized equation, for a conserved stress the gauge condition; the
work on a second source, at relative rest, and the square of a wave vector with no time component. -/
theorem one_wave_vector (c : ℝ) (k : Fin 4 → ℝ) (hk : mdot k k ≠ 0) :
    (∀ j : Fin 4 → ℝ, mdot k j = 0 →
      mdot k (potential c k j) = 0 ∧
        ∀ ν, ∑ μ, lower k μ * fieldStrength k (potential c k j) μ ν = -(c * j ν)) ∧
    (∀ (A : Fin 4 → ℝ) (κ μ ν : Fin 4),
      lower k κ * loweredFieldStrength k A μ ν + lower k μ * loweredFieldStrength k A ν κ +
        lower k ν * loweredFieldStrength k A κ μ = 0) ∧
    tr etaM = 4 ∧
    (∀ (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4),
      traceReverse (perturbation c k T) μ ν = c / mdot k k * T μ ν ∧
        1 / 2 * mdot k k * traceReverse (perturbation c k T) μ ν = c / 2 * T μ ν) ∧
    (∀ T : Fin 4 → Fin 4 → ℝ, Conserved k T →
      ∀ ν, ∑ μ, lower k μ * traceReverse (perturbation c k T) μ ν = 0) ∧
    (∀ T' T : Fin 4 → Fin 4 → ℝ,
      1 / 2 * contract T' (perturbation c k T) =
        c / (2 * mdot k k) * (contract T' T - 1 / 2 * tr T' * tr T)) ∧
    (∀ ρ' ρ : ℝ,
      1 / 2 * contract (restStress ρ') (perturbation c k (restStress ρ)) =
        c / (4 * mdot k k) * (ρ' * ρ)) ∧
    (k 0 = 0 → mdot k k = -(k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)) :=
  ⟨fun j hj => ⟨gauge c k j hj, field_equation c k j hk hj⟩,
    fun A κ μ ν => cyclic_identity k A κ μ ν,
    tr_etaM,
    fun T μ ν => ⟨traceReverse_perturbation c k T μ ν, linearized_equation c k hk T μ ν⟩,
    fun T hT ν => gauge_traceReverse c k T hT ν,
    fun T' T => work_second_source c k T' T,
    fun ρ' ρ => work_rest c k ρ' ρ,
    mdot_static k⟩

end ClosedDescription.OneWaveVector

end
