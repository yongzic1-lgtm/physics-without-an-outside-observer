import Mathlib

/-!
# Problem 6: the two tables

Seat LC5. Matrices of order `m` are indexed by `Fin m`; `ones m R` is the all-ones matrix `𝐉_m`;
"commutes with every permutation matrix" is `CommutesPerm`, with Mathlib's permutation matrices
`Equiv.Perm.permMatrix`; `Aᴴ` is the conjugate transpose; `IsScalar A` is `A ∈ R·I`.

* `P6a_reflection`: Problem 6 (a), first sentence (all four conditions).
* `P6a_unitary`: Problem 6 (a), second sentence ("without the third condition"); proved with only the
  first two conditions (commuting with the permutation matrices and `Ξ†Ξ = I`), which is stronger.
* `P6b_stochastic`: Problem 6 (b).
* `P6c_five`: Problem 6 (c), for every `Ξ` of order five satisfying the hypotheses of 6 (a).

The proofs follow the draft of CXL1 (`../CXL1/Problem/Tables.lean`), repaired and restated with
Mathlib's permutation matrices.
-/

namespace Problem.Tables

open scoped ComplexConjugate

noncomputable section

/-- The all-ones matrix `𝐉_m`. -/
def ones (m : ℕ) (R : Type*) [One R] : Matrix (Fin m) (Fin m) R := fun _ _ => 1

/-- `A` commutes with every permutation matrix. -/
def CommutesPerm {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), A * σ.permMatrix R = σ.permMatrix R * A

/-- `A` is a multiple of the identity. -/
def IsScalar {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ c : R, A = c • (1 : Matrix (Fin m) (Fin m) R)

/-- Commuting with the permutation matrices means: the entries are invariant under every
simultaneous permutation of rows and columns. -/
theorem commutesPerm_apply {m : ℕ} {R : Type*} [CommRing R] {A : Matrix (Fin m) (Fin m) R}
    (h : CommutesPerm A) (σ : Equiv.Perm (Fin m)) (i j : Fin m) : A (σ i) (σ j) = A i j := by
  have h1 := congrFun (congrFun (h σ) i) (σ j)
  simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply] at h1
  exact h1.symm

private lemma two_indices {m : ℕ} (hm : 2 ≤ m) : ∃ p q : Fin m, p ≠ q := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  intro h
  have hval := congrArg Fin.val h
  change (0 : ℕ) = 1 at hval
  omega

/-- Under the permutation invariance the diagonal entries are all equal, and so are the
off-diagonal ones (`m ≥ 2`). -/
theorem entry_orbits {m : ℕ} {R : Type*} [CommRing R] (hm : 2 ≤ m) (A : Matrix (Fin m) (Fin m) R)
    (hc : CommutesPerm A) : ∃ d b : R, (∀ i, A i i = d) ∧ (∀ i j, i ≠ j → A i j = b) := by
  classical
  obtain ⟨p, q, hpq⟩ := two_indices hm
  have hinv := commutesPerm_apply hc
  refine ⟨A p p, A p q, ?_, ?_⟩
  · intro i
    simpa using hinv (Equiv.swap p i) p p
  · intro i j hij
    let τ := Equiv.swap p i
    have hτ : τ p = i := by simp [τ]
    have hqi : τ q ≠ i := by
      rw [← hτ]
      exact fun h => hpq (τ.injective h).symm
    let σ := Equiv.swap (τ q) j
    have hfix : σ i = i := Equiv.swap_apply_of_ne_of_ne (Ne.symm hqi) hij
    have hsend : σ (τ q) = j := by simp [σ]
    calc
      A i j = A (σ i) (σ (τ q)) := by rw [hfix, hsend]
      _ = A i (τ q) := hinv σ i (τ q)
      _ = A (τ p) (τ q) := by rw [hτ]
      _ = A p q := hinv τ p q

/-- `a I + b 𝐉`. -/
private def tableForm {R : Type*} [Zero R] [Add R] (m : ℕ) (a b : R) :
    Matrix (Fin m) (Fin m) R := fun i j => (if i = j then a else 0) + b

private lemma tableForm_scalar {R : Type*} [CommRing R] (m : ℕ) (a : R) :
    tableForm m a 0 = a • (1 : Matrix (Fin m) (Fin m) R) := by
  ext i j
  by_cases h : i = j <;> simp [tableForm, Matrix.smul_apply, Matrix.one_apply, h]

private lemma tableForm_coeffs {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    {a b c d : R} (h : tableForm m a b = tableForm m c d) : a = c ∧ b = d := by
  obtain ⟨p, q, hpq⟩ := two_indices hm
  have hb : b = d := by simpa [tableForm, hpq] using congrFun (congrFun h p) q
  have ha : a + d = c + d := by simpa [tableForm, hb] using congrFun (congrFun h p) p
  exact ⟨add_right_cancel ha, hb⟩

private lemma tableForm_mul {R : Type*} [CommRing R] (m : ℕ) (a b c d : R) :
    tableForm m a b * tableForm m c d =
      tableForm m (a * c) (a * d + b * c + (m : R) * b * d) := by
  classical
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.mul_apply, tableForm, add_mul, mul_add, ite_mul, mul_ite,
      Finset.sum_add_distrib, nsmul_eq_mul, h] <;> ring

private lemma tableForm_adj (m : ℕ) (a b : ℂ) :
    (tableForm m a b).conjTranspose = tableForm m (conj a) (conj b) := by
  ext i j
  change conj ((if j = i then a else 0) + b) = (if i = j then conj a else 0) + conj b
  by_cases h : i = j <;> simp [h, Ne.symm, *]

private lemma phase_norm {z : ℂ} (h : conj z * z = 1) : ‖z‖ = 1 := by
  have hsq : ‖z‖ * ‖z‖ = 1 := by
    simpa [norm_mul] using congrArg (fun x : ℂ => ‖x‖) h
  nlinarith [norm_nonneg z]

private lemma unit_parameters {m : ℕ} (hm : 2 ≤ m) (X : Matrix (Fin m) (Fin m) ℂ)
    (hc : CommutesPerm X) (hu : X.conjTranspose * X = 1) :
    ∃ a b : ℂ, X = tableForm m a b ∧ ‖a‖ = 1 ∧ ‖a + (m : ℂ) * b‖ = 1 := by
  obtain ⟨d, b, hd, hb⟩ := entry_orbits hm X hc
  let a := d - b
  have hX : X = tableForm m a b := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [tableForm, a, hd]
    · simp [tableForm, h, hb i j h]
  have hid : tableForm m (1 : ℂ) 0 = 1 := by simpa using tableForm_scalar m (1 : ℂ)
  have hprod : tableForm m (conj a * a) (conj a * b + conj b * a + (m : ℂ) * conj b * b) =
      tableForm m 1 0 := by
    rw [← tableForm_mul, ← tableForm_adj, ← hX, hid]
    exact hu
  obtain ⟨h1, h2⟩ := tableForm_coeffs hm hprod
  refine ⟨a, b, hX, phase_norm h1, phase_norm ?_⟩
  simp only [map_add, map_mul, map_natCast]
  linear_combination h1 + (m : ℂ) * h2

private lemma reflection {m : ℕ} (hm : 2 ≤ m) {X : Matrix (Fin m) (Fin m) ℂ}
    {a b : ℂ} (hX : X = tableForm m a b) (ha : ‖a‖ = 1)
    (hsq : IsScalar (X * X)) (hns : ¬ IsScalar X) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ X = z • ((2 / (m : ℂ)) • ones m ℂ - 1) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hb0 : b ≠ 0 := by
    intro h
    exact hns ⟨a, by simpa only [h, tableForm_scalar] using hX⟩
  obtain ⟨c, hsq⟩ := hsq
  rw [hX, tableForm_mul, ← tableForm_scalar] at hsq
  have hcoeff := (tableForm_coeffs hm hsq).2
  have hfactor : (2 * a + (m : ℂ) * b) * b = 0 := by linear_combination hcoeff
  have hsum := (mul_eq_zero.mp hfactor).resolve_right hb0
  have hb : b = (-2 * a) / (m : ℂ) := by
    apply (eq_div_iff hm0).2
    linear_combination hsum
  refine ⟨-a, by simpa using ha, ?_⟩
  rw [hX, hb]
  ext i j
  by_cases h : i = j <;>
    simp [tableForm, ones, Matrix.smul_apply, Matrix.one_apply, h] <;> ring

private lemma polar {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- **Problem 6 (a)**, first sentence. "Let `m ≥ 2`. If `Ξ ∈ M_m(ℂ)` commutes with every
permutation matrix, `Ξ†Ξ = I`, `Ξ² ∈ ℂI` and `Ξ ∉ ℂI`, then `Ξ = e^{iφ}(2/m 𝐉_m − I)`." -/
theorem P6a_reflection {m : ℕ} (hm : 2 ≤ m) (Ξ : Matrix (Fin m) (Fin m) ℂ)
    (hc : CommutesPerm Ξ) (hu : Ξ.conjTranspose * Ξ = 1) (hs : IsScalar (Ξ * Ξ))
    (hns : ¬ IsScalar Ξ) :
    ∃ φ : ℝ, Ξ = Complex.exp ((φ : ℂ) * Complex.I) • ((2 / (m : ℂ)) • ones m ℂ - 1) := by
  obtain ⟨a, b, hX, ha, _⟩ := unit_parameters hm Ξ hc hu
  obtain ⟨z, hz, heq⟩ := reflection hm hX ha hs hns
  exact ⟨z.arg, by rwa [polar hz]⟩

/-- **Problem 6 (a)**, second sentence. "Without the third condition:
`Ξ = e^{iφ₀}[I + (e^{iφ₁} − 1) (1/m) 𝐉_m]`." Proved from the first two conditions alone
(commuting with the permutation matrices, `Ξ†Ξ = I`); the fourth (`Ξ ∉ ℂI`) is not needed. -/
theorem P6a_unitary {m : ℕ} (hm : 2 ≤ m) (Ξ : Matrix (Fin m) (Fin m) ℂ)
    (hc : CommutesPerm Ξ) (hu : Ξ.conjTranspose * Ξ = 1) :
    ∃ φ₀ φ₁ : ℝ, Ξ = Complex.exp ((φ₀ : ℂ) * Complex.I) •
      (1 + ((Complex.exp ((φ₁ : ℂ) * Complex.I) - 1) * (1 / (m : ℂ))) • ones m ℂ) := by
  obtain ⟨a, b, hX, ha, hab⟩ := unit_parameters hm Ξ hc hu
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let u := (a + (m : ℂ) * b) / a
  have hu' : ‖u‖ = 1 := by simp [u, norm_div, hab, ha]
  refine ⟨a.arg, u.arg, ?_⟩
  rw [polar ha, polar hu', hX]
  ext i j
  by_cases h : i = j <;>
    simp [tableForm, ones, Matrix.smul_apply, Matrix.one_apply, h, u] <;>
    field_simp [hm0, ha0] <;> ring

/-- **Problem 6 (b)**. "If `X ∈ M_m(ℝ)` has non-negative entries, zero diagonal and commutes with
every permutation matrix, then `X = u(𝐉_m − I)`; its rows add up to one exactly for
`u = 1/(m−1)`, and then its columns do." (`u ≥ 0` is part of the conclusion.) -/
theorem P6b_stochastic {m : ℕ} (hm : 2 ≤ m) (X : Matrix (Fin m) (Fin m) ℝ)
    (hn : ∀ i j, 0 ≤ X i j) (hz : ∀ i, X i i = 0) (hc : CommutesPerm X) :
    ∃ u : ℝ, 0 ≤ u ∧ X = u • (ones m ℝ - 1) ∧
      ((∀ i, (∑ j, X i j) = 1) ↔ u = 1 / ((m : ℝ) - 1)) ∧
      ((∀ i, (∑ j, X i j) = 1) → ∀ j, (∑ i, X i j) = 1) := by
  obtain ⟨_, u, _, hoff⟩ := entry_orbits hm X hc
  obtain ⟨p, q, hpq⟩ := two_indices hm
  have hu : 0 ≤ u := by simpa only [hoff p q hpq] using hn p q
  have hentry (i j : Fin m) : X i j = u - (if i = j then u else 0) := by
    by_cases h : i = j
    · subst j
      simp [hz]
    · simp [h, hoff i j h]
  have hrow (i : Fin m) : (∑ j, X i j) = ((m : ℝ) - 1) * u := by
    simp [hentry, Finset.sum_sub_distrib, nsmul_eq_mul]
    ring
  have hcol (j : Fin m) : (∑ i, X i j) = ((m : ℝ) - 1) * u := by
    simp [hentry, Finset.sum_sub_distrib, nsmul_eq_mul]
    ring
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · ext i j
    by_cases h : i = j <;> simp [hentry, ones, Matrix.smul_apply, Matrix.one_apply, h]
  · constructor
    · intro h
      apply (eq_div_iff hm0).2
      rw [mul_comm, ← hrow p]
      exact h p
    · intro h i
      rw [hrow, h]
      field_simp [hm0]
  · intro h j
    rw [hcol, ← hrow p]
    exact h p

private lemma norm_sq_real (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Problem 6 (c)**. "For `m = 5`: `|Ξ_tt|² = 9/25`, `|Ξ_st|² = 4/25` (`s ≠ t`), and
`(4/25)/(1 − 9/25) = 1/4`", for every `Ξ` of order five with the four properties of 6 (a). -/
theorem P6c_five (Ξ : Matrix (Fin 5) (Fin 5) ℂ) (hc : CommutesPerm Ξ)
    (hu : Ξ.conjTranspose * Ξ = 1) (hs : IsScalar (Ξ * Ξ)) (hns : ¬ IsScalar Ξ) :
    (∀ t, ‖Ξ t t‖ ^ 2 = (9 / 25 : ℝ)) ∧
    (∀ s t, s ≠ t → ‖Ξ s t‖ ^ 2 = (4 / 25 : ℝ)) ∧
    (4 / 25 : ℝ) / (1 - 9 / 25) = 1 / 4 := by
  obtain ⟨φ, hΞ⟩ := P6a_reflection (by norm_num) Ξ hc hu hs hns
  have hph : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hd (t : Fin 5) : Ξ t t = Complex.exp ((φ : ℂ) * Complex.I) * (((-3 / 5 : ℝ)) : ℂ) := by
    rw [hΞ]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, ones, smul_eq_mul]
    push_cast
    ring
  have ho (s t : Fin 5) (hst : s ≠ t) :
      Ξ s t = Complex.exp ((φ : ℂ) * Complex.I) * (((2 / 5 : ℝ)) : ℂ) := by
    rw [hΞ]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hst, ones, smul_eq_mul]
    push_cast
    ring
  refine ⟨fun t => ?_, fun s t hst => ?_, by norm_num⟩
  · rw [hd t, norm_mul, mul_pow, hph, one_pow, one_mul, norm_sq_real]
    norm_num
  · rw [ho s t hst, norm_mul, mul_pow, hph, one_pow, one_mul, norm_sq_real]
    norm_num

end

end Problem.Tables
