import Mathlib
import Problem.Tables

/-!
# Theorem 2 (the unit) under the page's names (Brief F)

Seat LC6. (E5): at a point, among `k ≥ 2` lines alike, amplitudes `Ξ ∈ M_k(ℂ)` with `Ξ†Ξ = 1`,
`Ξ² ∈ ℂ1`, `Ξ ∉ ℂ1`, and responses `X ∈ M_k(ℝ)` with `X_tt = 0` and rows adding up to one; each
commutes with every permutation matrix (`Problem.Tables.CommutesPerm`; `𝟙` is
`Problem.Tables.ones k`).

* `theorem2_amplitudes`: `Ξ = e^{iθ} (2/k 𝟙 − 1)` (the first seat's `P6a_reflection`).
* `theorem2_responses`: `X = 1/(k−1) (𝟙 − 1)`. The page does not ask `X ≥ 0`; the first seat's
  `P6b_stochastic` assumes it, so this statement is proved here directly, without it.
* `theorem2_free_angle`: without `Ξ² ∈ ℂ1`, `Ξ = e^{iθ} (1 + (e^{iφ} − 1)/k 𝟙)` (`P6a_unitary`), and
  conversely, for every `θ` and `φ` this matrix is unitary and commutes with every permutation matrix
  (`theorem2_free_angle_converse`): the angle `φ` is free.
-/

namespace Problem.Unit

open Problem.Tables

noncomputable section

/-- **Theorem 2, the amplitudes.** -/
theorem theorem2_amplitudes {k : ℕ} (hk : 2 ≤ k) (Ξ : Matrix (Fin k) (Fin k) ℂ)
    (hu : Ξ.conjTranspose * Ξ = 1) (hsq : IsScalar (Ξ * Ξ)) (hns : ¬ IsScalar Ξ)
    (hc : CommutesPerm Ξ) :
    ∃ θ : ℝ, Ξ = Complex.exp ((θ : ℂ) * Complex.I) • ((2 / (k : ℂ)) • ones k ℂ - 1) :=
  P6a_reflection hk Ξ hc hu hsq hns

/-- **Theorem 2, the responses**: `X = 1/(k−1) (𝟙 − 1)`. -/
theorem theorem2_responses {k : ℕ} (hk : 2 ≤ k) (X : Matrix (Fin k) (Fin k) ℝ)
    (hz : ∀ t, X t t = 0) (hrow : ∀ s, ∑ t, X s t = 1) (hc : CommutesPerm X) :
    X = (1 / ((k : ℝ) - 1)) • (ones k ℝ - 1) := by
  obtain ⟨d, b, -, hb⟩ := entry_orbits hk X hc
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) - 1 ≠ 0 := by linarith
  let s0 : Fin k := ⟨0, by omega⟩
  have hsum : ∑ t, X s0 t = ((k : ℝ) - 1) * b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0), hz s0, zero_add,
      Finset.sum_congr rfl (fun t ht => hb s0 t (Finset.ne_of_mem_erase ht).symm),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hb1 : b = 1 / ((k : ℝ) - 1) := by
    rw [hrow s0] at hsum
    rw [eq_div_iff hk0]
    linear_combination -hsum
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, ones, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [hz]
  · rw [hb i j hij, if_neg hij, hb1]
    ring

/-- The matrices of the free angle: `e^{iθ} (1 + (e^{iφ} − 1)/k 𝟙)`. -/
def freeXi (k : ℕ) (θ φ : ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) •
    (1 + ((Complex.exp ((φ : ℂ) * Complex.I) - 1) * (1 / (k : ℂ))) • ones k ℂ)

/-- **Theorem 2, without `Ξ² ∈ ℂ1`**: every unitary `Ξ` commuting with the permutation matrices is
`e^{iθ} (1 + (e^{iφ} − 1)/k 𝟙)` for some angles `θ`, `φ`. -/
theorem theorem2_free_angle {k : ℕ} (hk : 2 ≤ k) (Ξ : Matrix (Fin k) (Fin k) ℂ)
    (hu : Ξ.conjTranspose * Ξ = 1) (hc : CommutesPerm Ξ) :
    ∃ θ φ : ℝ, Ξ = freeXi k θ φ :=
  P6a_unitary hk Ξ hc hu

theorem ones_mul_ones (k : ℕ) : ones k ℂ * ones k ℂ = (k : ℂ) • ones k ℂ := by
  refine Matrix.ext fun i j => ?_
  simp [ones, Matrix.mul_apply]

theorem conjTranspose_ones (k : ℕ) : (ones k ℂ).conjTranspose = ones k ℂ := by
  refine Matrix.ext fun i j => ?_
  simp [ones]

theorem one_add_smul_ones_mul (k : ℕ) (x y : ℂ) :
    (1 + x • ones k ℂ) * (1 + y • ones k ℂ) = 1 + (x + y + x * y * (k : ℂ)) • ones k ℂ := by
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, ones_mul_ones,
    smul_smul]
  module

theorem exp_conj_mul (t : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) * Complex.exp ((t : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp

theorem commutesPerm_one_add_ones {k : ℕ} (a c : ℂ) : CommutesPerm (a • (1 + c • ones k ℂ)) := by
  intro σ
  refine Matrix.ext fun i j => ?_
  simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, id_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, ones,
    smul_eq_mul, Equiv.eq_symm_apply]

theorem unitary_one_add_ones {k : ℕ} (hk : 1 ≤ k) (a w : ℂ) (ha : (starRingEnd ℂ) a * a = 1)
    (hw : (starRingEnd ℂ) w * w = 1) :
    (a • (1 + ((w - 1) * (1 / (k : ℂ))) • ones k ℂ)).conjTranspose *
      (a • (1 + ((w - 1) * (1 / (k : ℂ))) • ones k ℂ)) = 1 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hcc : star ((w - 1) * (1 / (k : ℂ))) + (w - 1) * (1 / (k : ℂ)) +
      star ((w - 1) * (1 / (k : ℂ))) * ((w - 1) * (1 / (k : ℂ))) * (k : ℂ) = 0 := by
    have h1 : star ((w - 1) * (1 / (k : ℂ))) = ((starRingEnd ℂ) w - 1) * (1 / (k : ℂ)) := by
      rw [← starRingEnd_apply, map_mul, map_sub, map_one, map_div₀, map_one, map_natCast]
    rw [h1]
    have h2 : ((starRingEnd ℂ) w - 1) * (1 / (k : ℂ)) + (w - 1) * (1 / (k : ℂ)) +
        ((starRingEnd ℂ) w - 1) * (1 / (k : ℂ)) * ((w - 1) * (1 / (k : ℂ))) * (k : ℂ) =
        ((starRingEnd ℂ) w * w - 1) * (1 / (k : ℂ)) := by
      field_simp
      ring
    rw [h2, hw, sub_self, zero_mul]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, conjTranspose_ones, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    one_add_smul_ones_mul, hcc, zero_smul, add_zero, show star a * a = 1 from ha, one_smul]

/-- **Theorem 2, the angle is free**: for every `θ` and `φ` the matrix `e^{iθ} (1 + (e^{iφ} − 1)/k 𝟙)`
is unitary and commutes with every permutation matrix. -/
theorem theorem2_free_angle_converse {k : ℕ} (hk : 1 ≤ k) (θ φ : ℝ) :
    (freeXi k θ φ).conjTranspose * freeXi k θ φ = 1 ∧ CommutesPerm (freeXi k θ φ) :=
  ⟨unitary_one_add_ones hk _ _ (exp_conj_mul θ) (exp_conj_mul φ), commutesPerm_one_add_ones _ _⟩

end

end Problem.Unit
