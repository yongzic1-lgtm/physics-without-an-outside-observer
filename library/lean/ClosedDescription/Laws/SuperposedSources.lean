import Mathlib
import ClosedDescription.Laws.OneWaveVector

/-!
# Superposed sources: the two contractions are fixed by sources in uniform motion

The response between two sources solves a linear equation with the source on the right, so it is linear in
each of the two sources. On two sources in uniform motion it is known: with `u = (1, b)/√(1 - |b|²)` the unit
direction (four-velocity) of a source that moves with the velocity `b`, `|b| < 1`, and `χ = u_A · u_B`, two
currents `Q u` give `Q_A Q_B χ` and two stresses `E u ⊗ u` give `E_A E_B (2χ² - 1)`. Linearity then fixes the
response on every superposition of such sources.

* **The unit directions.** `u · u = 1` (`mdot_velocity_self`) and
  `u_A · u_B = (1 - b_A·b_B)/(√(1 - |b_A|²) √(1 - |b_B|²))` (`mdot_velocity`; it holds for every pair,
  `mdot_velocity_eq`). For `|b| ≥ 1` the root is `0`, `1/0 = 0` and the direction is `0`
  (`velocity_of_not_slow`). The unit directions span the four dimensions (`span_velocity`); the direction at
  rest alone spans a line (`span_rest_ne_top`).
* **Their squares.** A symmetric `S` with `Σ S_{μν} u^μ u^ν = 0` at every unit direction is `0`
  (`quadratic_eq_zero`; ten velocities suffice); an antisymmetric `S` vanishes on every `u ⊗ u`
  (`quadratic_antisymm`). The squares `u ⊗ u` span the symmetric tensors (`span_particleStress`) and no
  other tensor (`isSymm_of_mem_span`).
* **The response is fixed.** A bilinear form on currents equal to `u_A · u_B` on pairs of unit directions is
  the Minkowski product (`current_contraction_unique`); its value at rest alone does not fix it
  (`current_contraction_rest`). A bilinear form on stresses equal to `2χ² - 1` on pairs of squares is
  `2(⟨T, T'⟩ - ½ tr T tr T')` on symmetric tensors (`stress_contraction_unique`), and only on them
  (`stress_contraction_not_unique`).
* **Written with the field.** A response equal to `-(c/k·k) u_A · u_B` on unit directions is the work
  `j · A` of the second current on the potential `A` of the first (`response_is_potential`); one equal to
  `(c/4k·k)(2χ² - 1)` on squares is the work `½ ⟨T, h⟩` of the second stress on the perturbation `h` of the
  first (`response_is_perturbation`); with charges and energies (`response_two_charges`,
  `response_two_energies`). The formula for two charges holds at every velocity
  (`response_two_charges_of_any`); the one for two energies needs slow velocities, its `-1` being `u · u`
  (`response_two_energies_needs_slow`). These statements have their content for `k·k ≠ 0`: at `k·k = 0` the
  potential and the perturbation are `0` and both sides are `0` (`response_of_null_current`,
  `response_of_null_stress`).
* `superposed_sources`: the span of the unit directions, of their squares, and statements 5 to 8 in one.

Thing: sources in uniform motion (a current `Q u`, a stress `E u ⊗ u`) and their superpositions.
Unknown: the response between two sources, linear in each of them.
Uses: `OneWaveVector` (`mdot`, `mdot_apply`, `potential`, `mdot_potential`, `contract`, `tr`, `perturbation`, `contract_perturbation`, `particleStress`, `two_energy_currents`).
Gives: `mdot_velocity_self`, `mdot_velocity` (1); `span_velocity` (2); `quadratic_eq_zero` (3); `span_particleStress`, `isSymm_of_mem_span` (4); `current_contraction_unique` (5); `stress_contraction_unique` (6); `response_is_potential` (7); `response_is_perturbation` (8); `response_two_charges`, `response_two_energies` (9); `superposed_sources`.
-/

noncomputable section

namespace ClosedDescription.SuperposedSources

open ClosedDescription.OneWaveVector

/-! ## Sources in uniform motion -/

/-- A velocity below the speed of light: `|b|² < 1`. -/
def Slow (b : Fin 3 → ℝ) : Prop := ∑ i, b i ^ 2 < 1

/-- The unit direction (four-velocity) of a source that moves with the velocity `b`:
`u = (1, b)/√(1 - |b|²)`. -/
def velocity (b : Fin 3 → ℝ) : Fin 4 → ℝ := (1 / Real.sqrt (1 - ∑ i, b i ^ 2)) • ![1, b 0, b 1, b 2]

/-- A symmetric tensor: `T^{μν} = T^{νμ}`. -/
def IsSymm (T : Fin 4 → Fin 4 → ℝ) : Prop := ∀ μ ν, T μ ν = T ν μ

theorem vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl

theorem vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl

theorem vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

theorem cons4_zero {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl

theorem cons4_one {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl

theorem cons4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl

theorem cons4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- A vector in four dimensions is fixed by its four components. -/
theorem fun4_ext {f g : Fin 4 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) : f = g := by
  funext μ
  fin_cases μ <;> assumption

/-- A tensor in four dimensions is fixed by its sixteen components. -/
theorem fun44_ext {F G : Fin 4 → Fin 4 → ℝ}
    (h00 : F 0 0 = G 0 0) (h01 : F 0 1 = G 0 1) (h02 : F 0 2 = G 0 2) (h03 : F 0 3 = G 0 3)
    (h10 : F 1 0 = G 1 0) (h11 : F 1 1 = G 1 1) (h12 : F 1 2 = G 1 2) (h13 : F 1 3 = G 1 3)
    (h20 : F 2 0 = G 2 0) (h21 : F 2 1 = G 2 1) (h22 : F 2 2 = G 2 2) (h23 : F 2 3 = G 2 3)
    (h30 : F 3 0 = G 3 0) (h31 : F 3 1 = G 3 1) (h32 : F 3 2 = G 3 2) (h33 : F 3 3 = G 3 3) :
    F = G := by
  funext μ ν
  fin_cases μ <;> fin_cases ν <;> assumption

/-- A velocity with `x² + y² + z² < 1` is slow. -/
theorem slow_of (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 < 1) : Slow ![x, y, z] := by
  unfold Slow
  rw [Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two]
  exact h

theorem one_sub_pos_of_slow {b : Fin 3 → ℝ} (hb : Slow b) : 0 < 1 - ∑ i, b i ^ 2 := sub_pos.mpr hb

theorem sqrt_pos_of_slow {b : Fin 3 → ℝ} (hb : Slow b) : 0 < Real.sqrt (1 - ∑ i, b i ^ 2) :=
  Real.sqrt_pos.mpr (one_sub_pos_of_slow hb)

theorem velocity_apply (b : Fin 3 → ℝ) (μ : Fin 4) :
    velocity b μ = 1 / Real.sqrt (1 - ∑ i, b i ^ 2) * (![1, b 0, b 1, b 2] : Fin 4 → ℝ) μ := by
  rw [velocity, Pi.smul_apply, smul_eq_mul]

/-- At rest the unit direction is `(1, 0, 0, 0)`. -/
theorem velocity_zero : velocity 0 = ![1, 0, 0, 0] := by
  have h : ∑ i, (0 : Fin 3 → ℝ) i ^ 2 = 0 := by simp
  have e : (![1, (0 : Fin 3 → ℝ) 0, (0 : Fin 3 → ℝ) 1, (0 : Fin 3 → ℝ) 2] : Fin 4 → ℝ) =
      ![1, 0, 0, 0] := rfl
  rw [velocity, h, sub_zero, Real.sqrt_one, div_one, one_smul, e]

/-! ## 1. The unit directions -/

/-- The product of two unit directions, for every pair of velocities: where a velocity is not slow, the
root is `0`, `1/0 = 0`, and both sides are `0`. -/
theorem mdot_velocity_eq (a b : Fin 3 → ℝ) :
    mdot (velocity a) (velocity b) =
      (1 - ∑ i, a i * b i) / (Real.sqrt (1 - ∑ i, a i ^ 2) * Real.sqrt (1 - ∑ i, b i ^ 2)) := by
  simp only [mdot_apply, velocity_apply, cons4_zero, cons4_one, cons4_two, cons4_three,
    Fin.sum_univ_three]
  ring

/-- **1.** The product of two unit directions. The hypotheses are not used (`mdot_velocity_eq`). -/
theorem mdot_velocity (a b : Fin 3 → ℝ) (_ha : Slow a) (_hb : Slow b) :
    mdot (velocity a) (velocity b) =
      (1 - ∑ i, a i * b i) / (Real.sqrt (1 - ∑ i, a i ^ 2) * Real.sqrt (1 - ∑ i, b i ^ 2)) :=
  mdot_velocity_eq a b

/-- **1.** A unit direction has square one. -/
theorem mdot_velocity_self (b : Fin 3 → ℝ) (hb : Slow b) : mdot (velocity b) (velocity b) = 1 := by
  have hpos := one_sub_pos_of_slow hb
  have hs : Real.sqrt (1 - ∑ i, b i ^ 2) * Real.sqrt (1 - ∑ i, b i ^ 2) = 1 - ∑ i, b i ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hsum : ∑ i, b i * b i = ∑ i, b i ^ 2 := Finset.sum_congr rfl fun i _ => (sq (b i)).symm
  rw [mdot_velocity_eq, hsum, hs, div_self hpos.ne']

/-- **1, control.** For a velocity that is not slow the root is `0`, `1/0 = 0`, and the direction is `0`. -/
theorem velocity_of_not_slow (b : Fin 3 → ℝ) (hb : ¬ Slow b) : velocity b = 0 := by
  have h : 1 - ∑ i, b i ^ 2 ≤ 0 := by
    have h1 : 1 ≤ ∑ i, b i ^ 2 := not_lt.mp hb
    linarith
  rw [velocity, Real.sqrt_eq_zero'.mpr h, div_zero, zero_smul]

/-- **1, control.** There the square of the direction is `0`, not `1`. -/
theorem mdot_velocity_self_of_not_slow (b : Fin 3 → ℝ) (hb : ¬ Slow b) :
    mdot (velocity b) (velocity b) = 0 := by
  rw [velocity_of_not_slow b hb, mdot_apply]
  simp

/-- **1, control.** An instance: the velocity `(1, 0, 0)`. -/
theorem exists_not_slow :
    ¬ Slow ![1, 0, 0] ∧ mdot (velocity ![1, 0, 0]) (velocity ![1, 0, 0]) = 0 := by
  have h : ¬ Slow ![1, 0, 0] := by
    unfold Slow
    rw [Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two]
    norm_num
  exact ⟨h, mdot_velocity_self_of_not_slow _ h⟩

/-! ## 2. The unit directions span the four dimensions -/

/-- `√(1 - |b|²) u = (1, b)` for a slow `b`. -/
theorem sqrt_smul_velocity (b : Fin 3 → ℝ) (hb : Slow b) :
    Real.sqrt (1 - ∑ i, b i ^ 2) • velocity b = ![1, b 0, b 1, b 2] := by
  rw [velocity, smul_smul, mul_one_div_cancel (sqrt_pos_of_slow hb).ne', one_smul]

/-- `(1, b)` lies in the span of the unit directions for a slow `b`. -/
theorem mem_span_velocity (b : Fin 3 → ℝ) (hb : Slow b) :
    (![1, b 0, b 1, b 2] : Fin 4 → ℝ) ∈
      Submodule.span ℝ {u : Fin 4 → ℝ | ∃ b, Slow b ∧ u = velocity b} := by
  rw [← sqrt_smul_velocity b hb]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)

/-- **2.** The unit directions span the four dimensions. -/
theorem span_velocity : Submodule.span ℝ {u : Fin 4 → ℝ | ∃ b, Slow b ∧ u = velocity b} = ⊤ := by
  have h0 := mem_span_velocity ![0, 0, 0] (slow_of 0 0 0 (by norm_num))
  have h1 := mem_span_velocity ![1 / 2, 0, 0] (slow_of (1 / 2) 0 0 (by norm_num))
  have h2 := mem_span_velocity ![0, 1 / 2, 0] (slow_of 0 (1 / 2) 0 (by norm_num))
  have h3 := mem_span_velocity ![0, 0, 1 / 2] (slow_of 0 0 (1 / 2) (by norm_num))
  simp only [vec3_zero, vec3_one, vec3_two] at h0 h1 h2 h3
  rw [Submodule.eq_top_iff']
  intro v
  have hv : v = (v 0 - 2 * v 1 - 2 * v 2 - 2 * v 3) • (![1, 0, 0, 0] : Fin 4 → ℝ) +
      (2 * v 1) • (![1, 1 / 2, 0, 0] : Fin 4 → ℝ) + (2 * v 2) • (![1, 0, 1 / 2, 0] : Fin 4 → ℝ) +
      (2 * v 3) • (![1, 0, 0, 1 / 2] : Fin 4 → ℝ) := by
    apply fun4_ext <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons4_zero, cons4_one, cons4_two,
        cons4_three] <;>
      ring
  rw [hv]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)

/-- **2, control.** The direction at rest alone spans a line, not the four dimensions. -/
theorem span_rest_ne_top : Submodule.span ℝ {velocity 0} ≠ ⊤ := by
  intro h
  have hmem : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈ Submodule.span ℝ {velocity 0} := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h1 := congrFun hc 1
  rw [velocity_zero, Pi.smul_apply, smul_eq_mul, cons4_one, cons4_one] at h1
  norm_num at h1

/-! ## 3. A quadratic form on the unit directions -/

/-- The quadratic form at a unit direction is `(1/√(1 - |b|²))²` times the form at `(1, b)`. -/
theorem quadratic_velocity (S : Fin 4 → Fin 4 → ℝ) (b : Fin 3 → ℝ) :
    ∑ μ, ∑ ν, S μ ν * velocity b μ * velocity b ν =
      (1 / Real.sqrt (1 - ∑ i, b i ^ 2)) ^ 2 *
        ∑ μ, ∑ ν, S μ ν * (![1, b 0, b 1, b 2] : Fin 4 → ℝ) μ * (![1, b 0, b 1, b 2] : Fin 4 → ℝ) ν := by
  simp only [velocity_apply, Fin.sum_univ_four]
  ring

/-- The quadratic form at `(1, x, y, z)`, written out. -/
theorem quadratic_expand (S : Fin 4 → Fin 4 → ℝ) (x y z : ℝ) :
    ∑ μ, ∑ ν, S μ ν * (![1, x, y, z] : Fin 4 → ℝ) μ * (![1, x, y, z] : Fin 4 → ℝ) ν =
      S 0 0 + S 0 1 * x + S 0 2 * y + S 0 3 * z +
        (S 1 0 * x + S 1 1 * x * x + S 1 2 * x * y + S 1 3 * x * z) +
        (S 2 0 * y + S 2 1 * y * x + S 2 2 * y * y + S 2 3 * y * z) +
        (S 3 0 * z + S 3 1 * z * x + S 3 2 * z * y + S 3 3 * z * z) := by
  simp only [Fin.sum_univ_four, cons4_zero, cons4_one, cons4_two, cons4_three]
  ring

/-- **3.** A symmetric quadratic form that vanishes at every unit direction is zero. The ten velocities
`0`, `±½ e_j`, `½ (e_j + e_k)` suffice. -/
theorem quadratic_eq_zero (S : Fin 4 → Fin 4 → ℝ) (hS : IsSymm S)
    (h : ∀ b, Slow b → ∑ μ, ∑ ν, S μ ν * velocity b μ * velocity b ν = 0) : S = 0 := by
  have key : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 < 1 →
      S 0 0 + S 0 1 * x + S 0 2 * y + S 0 3 * z +
        (S 1 0 * x + S 1 1 * x * x + S 1 2 * x * y + S 1 3 * x * z) +
        (S 2 0 * y + S 2 1 * y * x + S 2 2 * y * y + S 2 3 * y * z) +
        (S 3 0 * z + S 3 1 * z * x + S 3 2 * z * y + S 3 3 * z * z) = 0 := by
    intro x y z hxyz
    have hb := slow_of x y z hxyz
    have h1 := h ![x, y, z] hb
    rw [quadratic_velocity] at h1
    have hs : (1 / Real.sqrt (1 - ∑ i, (![x, y, z] : Fin 3 → ℝ) i ^ 2)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (one_div_ne_zero (sqrt_pos_of_slow hb).ne')
    rw [← quadratic_expand]
    exact (mul_eq_zero.mp h1).resolve_left hs
  have e0 := key 0 0 0 (by norm_num)
  have e1 := key (1 / 2) 0 0 (by norm_num)
  have e1' := key (-1 / 2) 0 0 (by norm_num)
  have e2 := key 0 (1 / 2) 0 (by norm_num)
  have e2' := key 0 (-1 / 2) 0 (by norm_num)
  have e3 := key 0 0 (1 / 2) (by norm_num)
  have e3' := key 0 0 (-1 / 2) (by norm_num)
  have e12 := key (1 / 2) (1 / 2) 0 (by norm_num)
  have e13 := key (1 / 2) 0 (1 / 2) (by norm_num)
  have e23 := key 0 (1 / 2) (1 / 2) (by norm_num)
  have s10 := hS 1 0
  have s20 := hS 2 0
  have s30 := hS 3 0
  have s21 := hS 2 1
  have s31 := hS 3 1
  have s32 := hS 3 2
  refine fun44_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Pi.zero_apply]
  · linear_combination e0
  · linear_combination (1 / 2) * e1 - (1 / 2) * e1' - (1 / 2) * s10
  · linear_combination (1 / 2) * e2 - (1 / 2) * e2' - (1 / 2) * s20
  · linear_combination (1 / 2) * e3 - (1 / 2) * e3' - (1 / 2) * s30
  · linear_combination (1 / 2) * e1 - (1 / 2) * e1' + (1 / 2) * s10
  · linear_combination 2 * e1 + 2 * e1' - 4 * e0
  · linear_combination 2 * e12 - 2 * e1 - 2 * e2 + 2 * e0 - (1 / 2) * s21
  · linear_combination 2 * e13 - 2 * e1 - 2 * e3 + 2 * e0 - (1 / 2) * s31
  · linear_combination (1 / 2) * e2 - (1 / 2) * e2' + (1 / 2) * s20
  · linear_combination 2 * e12 - 2 * e1 - 2 * e2 + 2 * e0 + (1 / 2) * s21
  · linear_combination 2 * e2 + 2 * e2' - 4 * e0
  · linear_combination 2 * e23 - 2 * e2 - 2 * e3 + 2 * e0 - (1 / 2) * s32
  · linear_combination (1 / 2) * e3 - (1 / 2) * e3' + (1 / 2) * s30
  · linear_combination 2 * e13 - 2 * e1 - 2 * e3 + 2 * e0 + (1 / 2) * s31
  · linear_combination 2 * e23 - 2 * e2 - 2 * e3 + 2 * e0 + (1 / 2) * s32
  · linear_combination 2 * e3 + 2 * e3' - 4 * e0

/-- The antisymmetric tensor with `S^{01} = 1`, `S^{10} = -1` and every other component `0`. -/
def antisymmetricUnit : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- **3, control.** The antisymmetric tensor is not `0` and vanishes on every `u ⊗ u`. -/
theorem quadratic_antisymm :
    antisymmetricUnit 0 1 = 1 ∧ antisymmetricUnit 1 0 = -1 ∧ antisymmetricUnit ≠ 0 ∧
      ∀ u : Fin 4 → ℝ, ∑ μ, ∑ ν, antisymmetricUnit μ ν * u μ * u ν = 0 := by
  refine ⟨rfl, rfl, fun h => ?_, fun u => ?_⟩
  · have h01 := congrFun (congrFun h 0) 1
    rw [show antisymmetricUnit 0 1 = 1 from rfl, Pi.zero_apply, Pi.zero_apply] at h01
    norm_num at h01
  · simp only [antisymmetricUnit, Fin.sum_univ_four, cons4_zero, cons4_one, cons4_two, cons4_three]
    ring

theorem not_isSymm_antisymmetricUnit : ¬ IsSymm antisymmetricUnit := by
  intro h
  have h01 := h 0 1
  rw [show antisymmetricUnit 0 1 = 1 from rfl, show antisymmetricUnit 1 0 = -1 from rfl] at h01
  norm_num at h01

/-- **3, control.** Without the symmetry of `S` statement 3 is false. -/
theorem quadratic_needs_symm :
    ¬ ∀ S : Fin 4 → Fin 4 → ℝ,
      (∀ b, Slow b → ∑ μ, ∑ ν, S μ ν * velocity b μ * velocity b ν = 0) → S = 0 := by
  intro h
  obtain ⟨_, _, hne, hzero⟩ := quadratic_antisymm
  exact hne (h _ fun b _ => hzero (velocity b))

/-! ## 4. The squares span the symmetric tensors -/

theorem particleStress_smul (E c : ℝ) (u : Fin 4 → ℝ) :
    particleStress E (c • u) = c ^ 2 • particleStress E u := by
  funext μ ν
  simp only [particleStress, Pi.smul_apply, smul_eq_mul]
  ring

theorem particleStress_eq_smul (E : ℝ) (u : Fin 4 → ℝ) :
    particleStress E u = E • particleStress 1 u := by
  funext μ ν
  simp only [particleStress, Pi.smul_apply, smul_eq_mul]
  ring

theorem isSymm_particleStress (E : ℝ) (u : Fin 4 → ℝ) : IsSymm (particleStress E u) := by
  intro μ ν
  simp only [particleStress]
  ring

/-- `(1, x, y, z) ⊗ (1, x, y, z)` lies in the span of the squares for `x² + y² + z² < 1`. -/
theorem stress_point_mem (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 < 1) :
    particleStress 1 ![1, x, y, z] ∈
      Submodule.span ℝ {X : Fin 4 → Fin 4 → ℝ | ∃ b, Slow b ∧ X = particleStress 1 (velocity b)} := by
  have hb := slow_of x y z h
  have hs := (sqrt_pos_of_slow hb).ne'
  have e1 : particleStress 1 (velocity ![x, y, z]) =
      (1 / Real.sqrt (1 - ∑ i, (![x, y, z] : Fin 3 → ℝ) i ^ 2)) ^ 2 • particleStress 1 ![1, x, y, z] :=
    particleStress_smul 1 _ _
  have e2 : particleStress 1 ![1, x, y, z] =
      Real.sqrt (1 - ∑ i, (![x, y, z] : Fin 3 → ℝ) i ^ 2) ^ 2 •
        particleStress 1 (velocity ![x, y, z]) := by
    rw [e1, smul_smul, ← mul_pow, mul_one_div_cancel hs, one_pow, one_smul]
  rw [e2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hb, rfl⟩)

/-- **4.** Every symmetric tensor is a combination of squares of unit directions: of the ten squares at
`0`, `±½ e_j`, `½ (e_j + e_k)`. -/
theorem span_particleStress (T : Fin 4 → Fin 4 → ℝ) (hT : IsSymm T) :
    T ∈ Submodule.span ℝ {X : Fin 4 → Fin 4 → ℝ | ∃ b, Slow b ∧ X = particleStress 1 (velocity b)} := by
  have m0 := stress_point_mem 0 0 0 (by norm_num)
  have m1 := stress_point_mem (1 / 2) 0 0 (by norm_num)
  have m1' := stress_point_mem (-1 / 2) 0 0 (by norm_num)
  have m2 := stress_point_mem 0 (1 / 2) 0 (by norm_num)
  have m2' := stress_point_mem 0 (-1 / 2) 0 (by norm_num)
  have m3 := stress_point_mem 0 0 (1 / 2) (by norm_num)
  have m3' := stress_point_mem 0 0 (-1 / 2) (by norm_num)
  have m12 := stress_point_mem (1 / 2) (1 / 2) 0 (by norm_num)
  have m13 := stress_point_mem (1 / 2) 0 (1 / 2) (by norm_num)
  have m23 := stress_point_mem 0 (1 / 2) (1 / 2) (by norm_num)
  have e : T =
      (T 0 0 - 4 * (T 1 1 + T 2 2 + T 3 3) + 4 * (T 1 2 + T 1 3 + T 2 3)) •
          particleStress 1 ![1, 0, 0, 0] +
        (2 * T 1 1 + T 0 1 - 4 * (T 1 2 + T 1 3)) • particleStress 1 ![1, 1 / 2, 0, 0] +
        (2 * T 1 1 - T 0 1) • particleStress 1 ![1, -1 / 2, 0, 0] +
        (2 * T 2 2 + T 0 2 - 4 * (T 1 2 + T 2 3)) • particleStress 1 ![1, 0, 1 / 2, 0] +
        (2 * T 2 2 - T 0 2) • particleStress 1 ![1, 0, -1 / 2, 0] +
        (2 * T 3 3 + T 0 3 - 4 * (T 1 3 + T 2 3)) • particleStress 1 ![1, 0, 0, 1 / 2] +
        (2 * T 3 3 - T 0 3) • particleStress 1 ![1, 0, 0, -1 / 2] +
        (4 * T 1 2) • particleStress 1 ![1, 1 / 2, 1 / 2, 0] +
        (4 * T 1 3) • particleStress 1 ![1, 1 / 2, 0, 1 / 2] +
        (4 * T 2 3) • particleStress 1 ![1, 0, 1 / 2, 1 / 2] := by
    refine fun44_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, particleStress, cons4_zero, cons4_one,
        cons4_two, cons4_three] <;>
      first
        | ring1
        | linear_combination hT 1 0
        | linear_combination hT 2 0
        | linear_combination hT 2 1
        | linear_combination hT 3 0
        | linear_combination hT 3 1
        | linear_combination hT 3 2
  rw [e]
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (by assumption)

/-- The symmetric tensors, as a subspace. -/
def symmetricTensors : Submodule ℝ (Fin 4 → Fin 4 → ℝ) where
  carrier := {T | IsSymm T}
  add_mem' := by
    intro S T hS hT μ ν
    show S μ ν + T μ ν = S ν μ + T ν μ
    rw [hS μ ν, hT μ ν]
  zero_mem' := by
    intro μ ν
    rfl
  smul_mem' := by
    intro c T hT μ ν
    show c * T μ ν = c * T ν μ
    rw [hT μ ν]

/-- **4.** Every element of the span of the squares is symmetric. -/
theorem isSymm_of_mem_span (X : Fin 4 → Fin 4 → ℝ)
    (hX : X ∈ Submodule.span ℝ
      {X : Fin 4 → Fin 4 → ℝ | ∃ b, Slow b ∧ X = particleStress 1 (velocity b)}) :
    IsSymm X := by
  have hle : Submodule.span ℝ
      {X : Fin 4 → Fin 4 → ℝ | ∃ b, Slow b ∧ X = particleStress 1 (velocity b)} ≤
        symmetricTensors := by
    rw [Submodule.span_le]
    rintro _ ⟨b, _, rfl⟩
    exact isSymm_particleStress 1 (velocity b)
  exact hle hX

/-! ## 5. The contraction of two currents -/

/-- The Minkowski product as a bilinear map. -/
def mdotBilin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ mdot
    (fun _ _ _ => by simp only [mdot_apply, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [mdot_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [mdot_apply, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [mdot_apply, Pi.smul_apply, smul_eq_mul]; ring)

theorem mdotBilin_apply (u v : Fin 4 → ℝ) : mdotBilin u v = mdot u v := rfl

/-- Two bilinear maps on currents that agree on every pair of unit directions are equal. -/
theorem bilin_eq_of_velocity (B B' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ a b, Slow a → Slow b → B (velocity a) (velocity b) = B' (velocity a) (velocity b)) :
    B = B' := by
  refine LinearMap.ext_on span_velocity ?_
  rintro _ ⟨a, ha, rfl⟩
  refine LinearMap.ext_on span_velocity ?_
  rintro _ ⟨b, hb, rfl⟩
  exact h a b ha hb

/-- **5.** A bilinear map on currents that equals the product of the unit directions on every pair of
them is the Minkowski product. -/
theorem current_contraction_unique (B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ a b, Slow a → Slow b → B (velocity a) (velocity b) = mdot (velocity a) (velocity b))
    (j j' : Fin 4 → ℝ) : B j j' = mdot j j' := by
  rw [bilin_eq_of_velocity B mdotBilin fun a b ha hb => (hB a b ha hb).trans (mdotBilin_apply _ _).symm,
    mdotBilin_apply]

/-- The product of the time components, `j ↦ j' ↦ j⁰ j'⁰`. -/
def timeProduct : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun j j' => j 0 * j' 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem timeProduct_apply (j j' : Fin 4 → ℝ) : timeProduct j j' = j 0 * j' 0 := rfl

/-- At a slow velocity the product of the time components is `1/(1 - |b|²)`. -/
theorem timeProduct_velocity (b : Fin 3 → ℝ) (hb : Slow b) :
    timeProduct (velocity b) (velocity b) = 1 / (1 - ∑ i, b i ^ 2) := by
  rw [timeProduct_apply, velocity_apply, cons4_zero, mul_one, ← sq, div_pow, one_pow,
    Real.sq_sqrt (one_sub_pos_of_slow hb).le]

/-- **5, control.** The product of the time components agrees with the Minkowski product at rest, and
differs from it at the slow velocity `½ e_1` (`4/3` against `1`) and at `e_1` (`0` against `-1`): the
hypothesis at rest alone does not fix the bilinear map. -/
theorem current_contraction_rest :
    timeProduct (velocity 0) (velocity 0) = mdot (velocity 0) (velocity 0) ∧
      timeProduct (velocity ![1 / 2, 0, 0]) (velocity ![1 / 2, 0, 0]) = 4 / 3 ∧
      mdot (velocity ![1 / 2, 0, 0]) (velocity ![1 / 2, 0, 0]) = 1 ∧
      timeProduct ![0, 1, 0, 0] ![0, 1, 0, 0] ≠ mdot ![0, 1, 0, 0] ![0, 1, 0, 0] := by
  have hb := slow_of (1 / 2) 0 0 (by norm_num)
  refine ⟨?_, ?_, mdot_velocity_self _ hb, ?_⟩
  · rw [velocity_zero, timeProduct_apply, mdot_apply]
    simp only [cons4_zero, cons4_one, cons4_two, cons4_three]
    norm_num
  · rw [timeProduct_velocity _ hb, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two]
    norm_num
  · rw [timeProduct_apply, mdot_apply]
    simp only [cons4_zero, cons4_one, cons4_two, cons4_three]
    norm_num

/-! ## 6. The contraction of two stresses -/

/-- The contraction of two stresses with its trace term, `2(⟨T, T'⟩ - ½ tr T tr T')`, as a bilinear
map. -/
def stressForm : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun T T' => 2 * (contract T T' - 1 / 2 * tr T * tr T'))
    (fun _ _ _ => by simp only [contract, tr, Pi.add_apply, Fin.sum_univ_four]; ring)
    (fun _ _ _ => by simp only [contract, tr, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring)
    (fun _ _ _ => by simp only [contract, tr, Pi.add_apply, Fin.sum_univ_four]; ring)
    (fun _ _ _ => by simp only [contract, tr, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring)

theorem stressForm_apply (T T' : Fin 4 → Fin 4 → ℝ) :
    stressForm T T' = 2 * (contract T T' - 1 / 2 * tr T * tr T') := rfl

/-- On two squares of unit directions the form is `2χ² - 1`. -/
theorem stressForm_velocity (a b : Fin 3 → ℝ) (ha : Slow a) (hb : Slow b) :
    stressForm (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
      2 * mdot (velocity a) (velocity b) ^ 2 - 1 := by
  rw [stressForm_apply, two_energy_currents 1 1 _ (velocity a) (velocity b) (mdot_velocity_self a ha)
    (mdot_velocity_self b hb) rfl]
  ring

/-- Two bilinear maps on stresses that agree on every pair of squares agree on the span of the squares. -/
theorem bilin_eqOn_span (C C' : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ a b, Slow a → Slow b →
      C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
        C' (particleStress 1 (velocity a)) (particleStress 1 (velocity b)))
    (X Y : Fin 4 → Fin 4 → ℝ)
    (hX : X ∈ Submodule.span ℝ
      {X : Fin 4 → Fin 4 → ℝ | ∃ b, Slow b ∧ X = particleStress 1 (velocity b)})
    (hY : Y ∈ Submodule.span ℝ
      {X : Fin 4 → Fin 4 → ℝ | ∃ b, Slow b ∧ X = particleStress 1 (velocity b)}) :
    C X Y = C' X Y := by
  have h1 : ∀ a, Slow a →
      C (particleStress 1 (velocity a)) Y = C' (particleStress 1 (velocity a)) Y := by
    intro a ha
    refine LinearMap.eqOn_span ?_ hY
    rintro _ ⟨b, hb, rfl⟩
    exact h a b ha hb
  have h2 : C.flip Y X = C'.flip Y X := by
    refine LinearMap.eqOn_span ?_ hX
    rintro _ ⟨a, ha, rfl⟩
    simpa only [LinearMap.flip_apply] using h1 a ha
  simpa only [LinearMap.flip_apply] using h2

/-- **6.** A bilinear map on stresses that equals `2χ² - 1` on every pair of squares of unit directions is
`2(⟨T, T'⟩ - ½ tr T tr T')` on every pair of symmetric tensors. -/
theorem stress_contraction_unique (C : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hC : ∀ a b, Slow a → Slow b →
      C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
        2 * mdot (velocity a) (velocity b) ^ 2 - 1)
    (T T' : Fin 4 → Fin 4 → ℝ) (hT : IsSymm T) (hT' : IsSymm T') :
    C T T' = 2 * (contract T T' - 1 / 2 * tr T * tr T') := by
  rw [← stressForm_apply]
  exact bilin_eqOn_span C stressForm
    (fun a b ha hb => by rw [hC a b ha hb, stressForm_velocity a b ha hb])
    T T' (span_particleStress T hT) (span_particleStress T' hT')

/-- The product of the antisymmetric parts of the `01` components, `(T^{01} - T^{10})(T'^{01} - T'^{10})`. -/
def antisymmetricProduct : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun T T' => (T 0 1 - T 1 0) * (T' 0 1 - T' 1 0))
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem antisymmetricProduct_apply (T T' : Fin 4 → Fin 4 → ℝ) :
    antisymmetricProduct T T' = (T 0 1 - T 1 0) * (T' 0 1 - T' 1 0) := rfl

/-- The tensor with `N^{01} = 1` and every other component `0`. -/
def unitZeroOne : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem not_isSymm_unitZeroOne : ¬ IsSymm unitZeroOne := by
  intro h
  have h01 := h 0 1
  rw [show unitZeroOne 0 1 = 1 from rfl, show unitZeroOne 1 0 = 0 from rfl] at h01
  norm_num at h01

/-- **6, control.** Two bilinear maps, `2(⟨T, T'⟩ - ½ tr T tr T')` and the same plus
`(T^{01} - T^{10})(T'^{01} - T'^{10})`, take the value `2χ² - 1` on every pair of squares and differ at a
pair of tensors that are not symmetric. -/
theorem stress_contraction_not_unique :
    ∃ C₁ C₂ : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ,
      (∀ a b, Slow a → Slow b →
        C₁ (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
          2 * mdot (velocity a) (velocity b) ^ 2 - 1) ∧
      (∀ a b, Slow a → Slow b →
        C₂ (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
          2 * mdot (velocity a) (velocity b) ^ 2 - 1) ∧
      ∃ T T' : Fin 4 → Fin 4 → ℝ, ¬ IsSymm T ∧ ¬ IsSymm T' ∧ C₁ T T' ≠ C₂ T T' := by
  have hsq : ∀ u u' : Fin 4 → ℝ,
      antisymmetricProduct (particleStress 1 u) (particleStress 1 u') = 0 := by
    intro u u'
    rw [antisymmetricProduct_apply]
    simp only [particleStress]
    ring
  refine ⟨stressForm, stressForm + antisymmetricProduct, stressForm_velocity, ?_,
    unitZeroOne, unitZeroOne, not_isSymm_unitZeroOne, not_isSymm_unitZeroOne, ?_⟩
  · intro a b ha hb
    rw [LinearMap.add_apply, LinearMap.add_apply, stressForm_velocity a b ha hb, hsq, add_zero]
  · rw [LinearMap.add_apply, LinearMap.add_apply, antisymmetricProduct_apply,
      show unitZeroOne 0 1 = 1 from rfl, show unitZeroOne 1 0 = 0 from rfl]
    intro h
    linarith

/-- **6, control.** Without the symmetry of `T` and `T'` the conclusion of statement 6 is false. -/
theorem stress_contraction_needs_symm :
    ¬ ∀ C : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ,
      (∀ a b, Slow a → Slow b →
        C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
          2 * mdot (velocity a) (velocity b) ^ 2 - 1) →
      ∀ T T' : Fin 4 → Fin 4 → ℝ, C T T' = 2 * (contract T T' - 1 / 2 * tr T * tr T') := by
  intro h
  obtain ⟨C₁, C₂, h₁, h₂, T, T', _, _, hne⟩ := stress_contraction_not_unique
  exact hne ((h C₁ h₁ T T').trans (h C₂ h₂ T T').symm)

/-! ## 7, 8. The response written with the field -/

/-- **7.** A bilinear map on currents that equals `-(c/k·k) u_A · u_B` on every pair of unit directions is
the work `j · A` of the second current on the potential of the first. The statement has its content for
`k·k ≠ 0` (`response_of_null_current`). -/
theorem response_is_potential (c : ℝ) (k : Fin 4 → ℝ)
    (B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ a b, Slow a → Slow b →
      B (velocity a) (velocity b) = -(c / mdot k k) * mdot (velocity a) (velocity b))
    (j j' : Fin 4 → ℝ) : B j j' = mdot j (potential c k j') := by
  have hB' : B = (-(c / mdot k k)) • mdotBilin := by
    refine bilin_eq_of_velocity B _ fun a b ha hb => ?_
    rw [hB a b ha hb, LinearMap.smul_apply, LinearMap.smul_apply, mdotBilin_apply, smul_eq_mul]
  rw [hB', LinearMap.smul_apply, LinearMap.smul_apply, mdotBilin_apply, smul_eq_mul, mdot_potential]

/-- **8.** A bilinear map on stresses that equals `(c/4k·k)(2χ² - 1)` on every pair of squares is the work
`½ ⟨T, h⟩` of the second stress on the perturbation of the first, on symmetric tensors. The statement has
its content for `k·k ≠ 0` (`response_of_null_stress`). -/
theorem response_is_perturbation (c : ℝ) (k : Fin 4 → ℝ)
    (C : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hC : ∀ a b, Slow a → Slow b →
      C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
        c / (4 * mdot k k) * (2 * mdot (velocity a) (velocity b) ^ 2 - 1))
    (T T' : Fin 4 → Fin 4 → ℝ) (hT : IsSymm T) (hT' : IsSymm T') :
    C T T' = 1 / 2 * contract T (perturbation c k T') := by
  have h := bilin_eqOn_span C ((c / (4 * mdot k k)) • stressForm)
    (fun a b ha hb => by
      rw [hC a b ha hb, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        stressForm_velocity a b ha hb])
    T T' (span_particleStress T hT) (span_particleStress T' hT')
  rw [h, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, stressForm_apply,
    contract_perturbation]
  ring

/-- At `k·k = 0` the potential is `0`. -/
theorem potential_of_null (c : ℝ) (k j : Fin 4 → ℝ) (hk : mdot k k = 0) : potential c k j = 0 := by
  funext μ
  simp [potential, hk]

/-- At `k·k = 0` the perturbation is `0`. -/
theorem perturbation_of_null (c : ℝ) (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) (hk : mdot k k = 0) :
    perturbation c k T = 0 := by
  funext μ ν
  simp [perturbation, hk]

/-- **7** at `k·k = 0`: both sides are `0`. -/
theorem response_of_null_current (c : ℝ) (k : Fin 4 → ℝ) (hk : mdot k k = 0)
    (B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ a b, Slow a → Slow b →
      B (velocity a) (velocity b) = -(c / mdot k k) * mdot (velocity a) (velocity b))
    (j j' : Fin 4 → ℝ) : B j j' = 0 ∧ mdot j (potential c k j') = 0 := by
  have h0 : mdot j (potential c k j') = 0 := by
    rw [potential_of_null c k j' hk, mdot_apply]
    simp
  exact ⟨(response_is_potential c k B hB j j').trans h0, h0⟩

/-- **8** at `k·k = 0`: both sides are `0`. -/
theorem response_of_null_stress (c : ℝ) (k : Fin 4 → ℝ) (hk : mdot k k = 0)
    (C : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hC : ∀ a b, Slow a → Slow b →
      C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
        c / (4 * mdot k k) * (2 * mdot (velocity a) (velocity b) ^ 2 - 1))
    (T T' : Fin 4 → Fin 4 → ℝ) (hT : IsSymm T) (hT' : IsSymm T') :
    C T T' = 0 ∧ 1 / 2 * contract T (perturbation c k T') = 0 := by
  have h0 : 1 / 2 * contract T (perturbation c k T') = 0 := by
    rw [perturbation_of_null c k T' hk]
    simp [contract]
  exact ⟨(response_is_perturbation c k C hC T T' hT hT').trans h0, h0⟩

/-! ## 9. Charges and energies -/

/-- **9.** Two currents with charges `Q_A`, `Q_B`: `-(c/k·k) Q_A Q_B χ`. -/
theorem response_two_charges (c : ℝ) (k : Fin 4 → ℝ)
    (B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ a b, Slow a → Slow b →
      B (velocity a) (velocity b) = -(c / mdot k k) * mdot (velocity a) (velocity b))
    (a b : Fin 3 → ℝ) (ha : Slow a) (hb : Slow b) (QA QB : ℝ) :
    B (QA • velocity a) (QB • velocity b) =
      -(c / mdot k k) * (QA * QB * mdot (velocity a) (velocity b)) := by
  rw [LinearMap.map_smul₂, map_smul, hB a b ha hb, smul_eq_mul, smul_eq_mul]
  ring

/-- **9.** Two stresses with energies `E_A`, `E_B`: `(c/4k·k) E_A E_B (2χ² - 1)`. -/
theorem response_two_energies (c : ℝ) (k : Fin 4 → ℝ)
    (C : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hC : ∀ a b, Slow a → Slow b →
      C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
        c / (4 * mdot k k) * (2 * mdot (velocity a) (velocity b) ^ 2 - 1))
    (a b : Fin 3 → ℝ) (ha : Slow a) (hb : Slow b) (EA EB : ℝ) :
    C (particleStress EA (velocity a)) (particleStress EB (velocity b)) =
      c / (4 * mdot k k) * (EA * EB * (2 * mdot (velocity a) (velocity b) ^ 2 - 1)) := by
  rw [particleStress_eq_smul EA, particleStress_eq_smul EB, LinearMap.map_smul₂, map_smul,
    hC a b ha hb, smul_eq_mul, smul_eq_mul]
  ring

/-- **9**, written with the field: the work of the second charge on the potential of the first, and of
the second energy on the perturbation of the first (from 7 and 8). -/
theorem response_two_sources_field (c : ℝ) (k : Fin 4 → ℝ)
    (B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (C : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ a b, Slow a → Slow b →
      B (velocity a) (velocity b) = -(c / mdot k k) * mdot (velocity a) (velocity b))
    (hC : ∀ a b, Slow a → Slow b →
      C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
        c / (4 * mdot k k) * (2 * mdot (velocity a) (velocity b) ^ 2 - 1))
    (a b : Fin 3 → ℝ) (QA QB EA EB : ℝ) :
    B (QA • velocity a) (QB • velocity b) = mdot (QA • velocity a) (potential c k (QB • velocity b)) ∧
      C (particleStress EA (velocity a)) (particleStress EB (velocity b)) =
        1 / 2 * contract (particleStress EA (velocity a))
          (perturbation c k (particleStress EB (velocity b))) :=
  ⟨response_is_potential c k B hB _ _,
    response_is_perturbation c k C hC _ _ (isSymm_particleStress _ _) (isSymm_particleStress _ _)⟩

/-- **9** for two charges holds for every pair of velocities (by 7: where a velocity is not slow its
direction is `0` and both sides are `0`). -/
theorem response_two_charges_of_any (c : ℝ) (k : Fin 4 → ℝ)
    (B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ a b, Slow a → Slow b →
      B (velocity a) (velocity b) = -(c / mdot k k) * mdot (velocity a) (velocity b))
    (a b : Fin 3 → ℝ) (QA QB : ℝ) :
    B (QA • velocity a) (QB • velocity b) =
      -(c / mdot k k) * (QA * QB * mdot (velocity a) (velocity b)) := by
  rw [response_is_potential c k B hB, mdot_potential]
  simp only [mdot_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **9, control.** For two energies the slowness is needed: the form `2(⟨T, T'⟩ - ½ tr T tr T')`
satisfies the hypothesis of 8 with `c = 4`, `k = (1, 0, 0, 0)`; at the velocity `(1, 0, 0)`, which is not
slow, the direction is `0` and the response is `0`, while the formula gives `-1` (its `-1` is `u · u`). -/
theorem response_two_energies_needs_slow :
    ∃ (c : ℝ) (k : Fin 4 → ℝ) (C : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ),
      (∀ a b, Slow a → Slow b →
        C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
          c / (4 * mdot k k) * (2 * mdot (velocity a) (velocity b) ^ 2 - 1)) ∧
      ¬ Slow ![1, 0, 0] ∧
      C (particleStress 1 (velocity ![1, 0, 0])) (particleStress 1 (velocity 0)) = 0 ∧
      c / (4 * mdot k k) * (1 * 1 * (2 * mdot (velocity ![1, 0, 0]) (velocity 0) ^ 2 - 1)) = -1 := by
  have hk : mdot ![1, 0, 0, 0] ![1, 0, 0, 0] = 1 := by
    rw [mdot_apply]
    simp only [cons4_zero, cons4_one, cons4_two, cons4_three]
    norm_num
  have hv : velocity ![1, 0, 0] = 0 := velocity_of_not_slow _ exists_not_slow.1
  have h0 : mdot (0 : Fin 4 → ℝ) (velocity 0) = 0 := by
    rw [mdot_apply]
    simp
  refine ⟨4, ![1, 0, 0, 0], stressForm, fun a b ha hb => ?_, exists_not_slow.1, ?_, ?_⟩
  · rw [stressForm_velocity a b ha hb, hk]
    ring
  · rw [hv, stressForm_apply]
    simp [contract, tr, particleStress]
  · rw [hv, hk, h0]
    norm_num

/-! ## Superposed sources -/

/-- The unit directions span the four dimensions, their squares span exactly the symmetric tensors, and
statements 5 to 8. -/
theorem superposed_sources (c : ℝ) (k : Fin 4 → ℝ) :
    Submodule.span ℝ {u : Fin 4 → ℝ | ∃ b, Slow b ∧ u = velocity b} = ⊤ ∧
    (∀ T : Fin 4 → Fin 4 → ℝ, IsSymm T ↔
      T ∈ Submodule.span ℝ
        {X : Fin 4 → Fin 4 → ℝ | ∃ b, Slow b ∧ X = particleStress 1 (velocity b)}) ∧
    (∀ B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ,
      (∀ a b, Slow a → Slow b → B (velocity a) (velocity b) = mdot (velocity a) (velocity b)) →
        ∀ j j', B j j' = mdot j j') ∧
    (∀ C : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ,
      (∀ a b, Slow a → Slow b →
        C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
          2 * mdot (velocity a) (velocity b) ^ 2 - 1) →
        ∀ T T', IsSymm T → IsSymm T' → C T T' = 2 * (contract T T' - 1 / 2 * tr T * tr T')) ∧
    (∀ B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ,
      (∀ a b, Slow a → Slow b →
        B (velocity a) (velocity b) = -(c / mdot k k) * mdot (velocity a) (velocity b)) →
        ∀ j j', B j j' = mdot j (potential c k j')) ∧
    (∀ C : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ,
      (∀ a b, Slow a → Slow b →
        C (particleStress 1 (velocity a)) (particleStress 1 (velocity b)) =
          c / (4 * mdot k k) * (2 * mdot (velocity a) (velocity b) ^ 2 - 1)) →
        ∀ T T', IsSymm T → IsSymm T' → C T T' = 1 / 2 * contract T (perturbation c k T')) :=
  ⟨span_velocity, fun T => ⟨span_particleStress T, isSymm_of_mem_span T⟩,
    current_contraction_unique, stress_contraction_unique, response_is_potential c k,
    response_is_perturbation c k⟩

end ClosedDescription.SuperposedSources

end
