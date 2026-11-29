import Mathlib

/-!
# Clifford relations in the abstract form: Problems 3 (c), 8 (a), 14 (b) (first half)

Seat LC5. `g : Fin 5 → R` in an arbitrary ring with `g_s g_t + g_t g_s = 2 δ_{st}` and `g_s² = 1`
(`CliffordRelations`; in characteristic two the relation does not give `g_s² = 1`, hence the separate
hypothesis, see `char_two_counterexample`). The square identities and the tensor commutation follow the
draft of CXL4 (`../CXL4/Problem/Clifford.lean`), which built unchanged.

* 3 (c): `P3c_weightedSquare` (`(∑ y_s g_s)² = ∑ y_s²` for central `y`).
* 8 (a): `P8a_sumSquare` (`𝖠² = 5`: `(∑ g_s)² = 5`).
* 14 (b), first half: `P14b_hamiltonianSquare` (`H(p)² = (m² + |p|²) I`); for two anticommuting
  involutions `a, b` of a `ℂ`-algebra the product `U = (cos μ − i sin μ a)(cos κ − i sin κ b)`
  (the closed form of `e^{−iμγ_h} e^{−iκγ_a}` when `γ² = I`) satisfies `U² − 2 cos μ cos κ U + 1 = 0`
  (`P14b_rotation_quadratic`), so every eigenvalue is `e^{±iω}` with `cos ω = cos μ cos κ`
  (`P14b_rotation_eigenvalues`, for matrices).
-/

namespace Problem.Clifford

open scoped BigOperators

/-- `g_s g_t + g_t g_s = 2 δ_{st}` (labels `Fin 5`; the numeral `2` is `2 · 1`). -/
def CliffordRelations {R : Type*} [Ring R] (g : Fin 5 → R) : Prop :=
  ∀ s t, g s * g t + g t * g s = if s = t then 2 else 0

private lemma cliffordOffDiag {R : Type*} [Ring R] {g : Fin 5 → R}
    (hg : CliffordRelations g) {s t : Fin 5} (hst : s ≠ t) :
    g s * g t + g t * g s = 0 := by
  simpa only [if_neg hst] using hg s t

private lemma regroupProduct {R : Type*} [Ring R] (a b c d : R)
    (hbc : b * c = c * b) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc
    (a * b) * (c * d) = a * ((b * c) * d) := by simp only [mul_assoc]
    _ = a * ((c * b) * d) := by rw [hbc]
    _ = (a * c) * (b * d) := by simp only [mul_assoc]

private lemma sumSquaresOfAnticommute {ι R : Type*} [Ring R] (x : ι → R)
    (hx : ∀ i j, i ≠ j → x i * x j + x j * x i = 0) (s : Finset ι) :
    (s.sum x) ^ 2 = s.sum (fun i => x i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hcross : x i * s.sum x + s.sum x * x i = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j hj
      apply hx i j
      rintro rfl
      exact hi hj
    simp only [Finset.sum_insert hi]
    calc
      (x i + s.sum x) ^ 2 =
          x i ^ 2 + (x i * s.sum x + s.sum x * x i) + (s.sum x) ^ 2 := by
        simp only [pow_two, add_mul, mul_add]
        abel
      _ = _ := by rw [hcross, add_zero, ih]

private lemma squareWithCentralCoefficients {ι R : Type*} [Fintype ι] [Ring R]
    (g y : ι → R) (hy : ∀ i (r : R), y i * r = r * y i)
    (hanti : ∀ i j, i ≠ j → g i * g j + g j * g i = 0)
    (hsq : ∀ i, g i ^ 2 = 1) :
    (∑ i, y i * g i) ^ 2 = ∑ i, y i ^ 2 := by
  have factor (i j : ι) : (y i * g i) * (y j * g j) = (y i * y j) * (g i * g j) :=
    regroupProduct _ _ _ _ (hy j (g i)).symm
  have pair (i j : ι) (hij : i ≠ j) :
      (y i * g i) * (y j * g j) + (y j * g j) * (y i * g i) = 0 := by
    rw [factor i j, factor j i, hy j (y i), ← mul_add, hanti i j hij, mul_zero]
  calc
    (∑ i, y i * g i) ^ 2 = ∑ i, (y i * g i) ^ 2 :=
      sumSquaresOfAnticommute (fun i => y i * g i) pair Finset.univ
    _ = ∑ i, y i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        (y i * g i) ^ 2 = y i ^ 2 * g i ^ 2 := by simpa only [pow_two] using factor i i
        _ = y i ^ 2 := by rw [hsq i, mul_one]

/-- **Problem 3 (c)**, abstract form of "`A² = (A, A) I` on `V₄`": `(∑ y_s g_s)² = ∑ y_s²` for
coefficients commuting with everything. -/
theorem P3c_weightedSquare {R : Type*} [Ring R] (g y : Fin 5 → R)
    (hg : CliffordRelations g) (hsq : ∀ s, g s ^ 2 = 1)
    (hy : ∀ s (r : R), y s * r = r * y s) :
    (∑ s, y s * g s) ^ 2 = ∑ s, y s ^ 2 :=
  squareWithCentralCoefficients g y hy (fun _ _ h => cliffordOffDiag hg h) hsq

/-- **Problem 8 (a)**, "`𝖠_a² = 5 I`" in the abstract form: `(g₁ + ⋯ + g₅)² = 5`. -/
theorem P8a_sumSquare {R : Type*} [Ring R] (g : Fin 5 → R)
    (hg : CliffordRelations g) (hsq : ∀ s, g s ^ 2 = 1) :
    (∑ s, g s) ^ 2 = 5 := by
  calc
    (∑ s, g s) ^ 2 = ∑ _s : Fin 5, (1 : R) ^ 2 := by
      simpa only [one_mul] using
        (squareWithCentralCoefficients g (fun _ => (1 : R))
          (fun _ r => by simp only [one_mul, mul_one])
          (fun _ _ h => cliffordOffDiag hg h) hsq)
    _ = 5 := by norm_num [Fin.sum_univ_succ]

/-- **Problem 14 (b)**, "`H(p)² = (m² + |p|²) I`" for `H(p) = m γ_h + ∑_a p_a γ_a` over three labels
`a ≠ h`: the embedding `a` lists `h, a₁, a₂, a₃`, and `w` lists `m, p₁, p₂, p₃` (central). -/
theorem P14b_hamiltonianSquare {R : Type*} [Ring R] (g : Fin 5 → R)
    (hg : CliffordRelations g) (a : Fin 4 ↪ Fin 5) (w : Fin 4 → R)
    (hsq : ∀ i, g (a i) ^ 2 = 1) (hw : ∀ i (r : R), w i * r = r * w i) :
    (w 0 * g (a 0) + w 1 * g (a 1) + w 2 * g (a 2) + w 3 * g (a 3)) ^ 2 =
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
  have h := squareWithCentralCoefficients (fun i => g (a i)) w hw
    (fun _ _ hij => cliffordOffDiag hg (fun he => hij (a.injective he))) hsq
  simpa [Fin.sum_univ_succ, add_assoc] using h

/-- **Problem 4 (a)**, abstract form of "the `T_s` commute": `g s` and `k t` stand for `γ_s ⊗ I` and
`I ⊗ γ_t` (commuting with each other); `T_s = g s * k s`. -/
theorem P4a_tensorCommute {R : Type*} [Ring R] (g k : Fin 5 → R)
    (hg : CliffordRelations g) (hk : CliffordRelations k)
    (hcross : ∀ i j, g i * k j = k j * g i) (s t : Fin 5) :
    Commute (g s * k s) (g t * k t) := by
  change (g s * k s) * (g t * k t) = (g t * k t) * (g s * k s)
  by_cases hst : s = t
  · subst t
    rfl
  · have swap (f : Fin 5 → R) (hf : CliffordRelations f) : f s * f t = -(f t * f s) := by
      calc
        f s * f t = (f s * f t + f t * f s) - f t * f s := by abel
        _ = -(f t * f s) := by rw [cliffordOffDiag hf hst, zero_sub]
    have regroup (i j : Fin 5) : (g i * k i) * (g j * k j) = (g i * g j) * (k i * k j) :=
      regroupProduct _ _ _ _ (hcross j i).symm
    rw [regroup s t, regroup t s, swap g hg, swap k hk, neg_mul_neg]

/-- Why `g_s² = 1` is a separate hypothesis: in `ZMod 2` the zero generators satisfy the relations,
and the three square identities fail. -/
theorem char_two_counterexample :
    ∃ g y : Fin 5 → ZMod 2,
      CliffordRelations g ∧ (∀ s (r : ZMod 2), y s * r = r * y s) ∧
      (∑ s, y s * g s) ^ 2 ≠ ∑ s, y s ^ 2 ∧
      (∑ s, g s) ^ 2 ≠ 5 ∧
      (1 * g 0 + 0 * g 1 + 0 * g 2 + 0 * g 3) ^ 2 ≠
        (1 : ZMod 2) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 := by
  refine ⟨fun _ => 0, fun _ => 1, ?_⟩
  unfold CliffordRelations
  decide

/-! ## Problem 14 (b), first half: the product of two rotations -/

/-- For anticommuting involutions `a, b` of a `ℂ`-algebra and `p, q, r, s ∈ ℂ`, the product
`U = (p + q a)(r + s b)` satisfies `U² − 2pr U + (p² − q²)(r² − s²) = 0`. -/
theorem rotation_quadratic {A : Type*} [Ring A] [Algebra ℂ A] (a b : A) (ha : a * a = 1)
    (hb : b * b = 1) (hab : a * b + b * a = 0) (p q r s : ℂ) :
    ((p • (1 : A) + q • a) * (r • 1 + s • b)) * ((p • (1 : A) + q • a) * (r • 1 + s • b)) -
        (2 * p * r) • ((p • (1 : A) + q • a) * (r • 1 + s • b)) +
        ((p ^ 2 - q ^ 2) * (r ^ 2 - s ^ 2)) • (1 : A) = 0 := by
  have hba : b * a = -(a * b) := eq_neg_of_add_eq_zero_right hab
  have e1 : (a * b) * (a * b) = -1 := by
    calc (a * b) * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
      _ = -1 := by rw [hba, mul_neg, neg_mul, ← mul_assoc, ha, one_mul, hb]
  have e2 : b * (a * b) = -a := by
    rw [← mul_assoc, hba, neg_mul, mul_assoc, hb, mul_one]
  have e3 : (a * b) * b = a := by rw [mul_assoc, hb, mul_one]
  have e4 : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
  have e5 : (a * b) * a = -b := by
    rw [mul_assoc, hba, mul_neg, ← mul_assoc, ha, one_mul]
  have hU : (p • (1 : A) + q • a) * (r • 1 + s • b) =
      (p * r) • (1 : A) + (p * s) • b + (q * r) • a + (q * s) • (a * b) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
    abel
  rw [hU]
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, ha, hb, hba, e1, e2, e3, e4,
    e5, smul_neg, smul_add, smul_smul]
  module

/-- **Problem 14 (b)**, first half: `U = (cos μ − i sin μ a)(cos κ − i sin κ b)` satisfies
`U² − 2 cos μ cos κ U + 1 = 0`. -/
theorem P14b_rotation_quadratic {A : Type*} [Ring A] [Algebra ℂ A] (a b : A) (ha : a * a = 1)
    (hb : b * b = 1) (hab : a * b + b * a = 0) (μ κ : ℝ) :
    let U := ((Real.cos μ : ℂ) • (1 : A) + (-(Complex.I * Real.sin μ)) • a) *
      ((Real.cos κ : ℂ) • (1 : A) + (-(Complex.I * Real.sin κ)) • b)
    U * U - (2 * (Real.cos μ : ℂ) * Real.cos κ) • U + (1 : A) = 0 := by
  intro U
  have h := rotation_quadratic a b ha hb hab (Real.cos μ) (-(Complex.I * Real.sin μ))
    (Real.cos κ) (-(Complex.I * Real.sin κ))
  have h1 : ((Real.cos μ : ℂ) ^ 2 - (-(Complex.I * Real.sin μ)) ^ 2) *
      ((Real.cos κ : ℂ) ^ 2 - (-(Complex.I * Real.sin κ)) ^ 2) = 1 := by
    have hm : (Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq μ
    have hk : (Real.cos κ : ℂ) ^ 2 + (Real.sin κ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq κ
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      ((Real.cos κ : ℂ) ^ 2 + (Real.sin κ : ℂ) ^ 2) * hm + hk +
        (-((Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2) * (Real.sin κ : ℂ) ^ 2 -
          (Real.sin μ : ℂ) ^ 2 * ((Real.cos κ : ℂ) ^ 2 + (Real.sin κ : ℂ) ^ 2) +
          (Complex.I ^ 2 + 1) * (Real.sin μ : ℂ) ^ 2 * (Real.sin κ : ℂ) ^ 2) * hI
  rw [h1, one_smul] at h
  exact h

/-- **Problem 14 (b)**, first half, eigenvalues: if a complex matrix `U` satisfies
`U² − 2c U + 1 = 0` with `c ∈ [−1, 1]` (here `c = cos μ cos κ`), every eigenvalue is `e^{±iω}` with
`cos ω = c`. -/
theorem P14b_rotation_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (c : ℝ) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (hU : U * U - (2 * (c : ℂ)) • U + 1 = 0) (l : ℂ)
    (v : n → ℂ) (hv : v ≠ 0) (h : U.mulVec v = l • v) :
    ∃ ω : ℝ, Real.cos ω = c ∧
      (l = Complex.exp (ω * Complex.I) ∨ l = Complex.exp (-ω * Complex.I)) := by
  have h2 : (l * l - 2 * (c : ℂ) * l + 1) • v = 0 := by
    have h3 := congrArg (fun M => M.mulVec v) hU
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, smul_smul] at h3
    rw [← h3]
    module
  have h3 : l * l - 2 * (c : ℂ) * l + 1 = 0 := (smul_eq_zero.1 h2).resolve_right hv
  refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
  have hsin : Real.sin (Real.arccos c) ^ 2 = 1 - c ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by
      nlinarith [mul_nonneg (sub_nonneg.2 hc2) (show (0 : ℝ) ≤ 1 + c by linarith)])]
  have e1 : Complex.exp (Real.arccos c * Complex.I) = c + Real.sin (Real.arccos c) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arccos hc1 hc2]
  have e2 : Complex.exp (-Real.arccos c * Complex.I) =
      c - Real.sin (Real.arccos c) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arccos hc1 hc2]
    push_cast
    ring
  have hs : ((Real.sin (Real.arccos c) : ℝ) : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by
    exact_mod_cast hsin
  have hfac : (l - Complex.exp (Real.arccos c * Complex.I)) *
      (l - Complex.exp (-Real.arccos c * Complex.I)) = 0 := by
    rw [e1, e2]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination h3 + hs - ((Real.sin (Real.arccos c) : ℝ) : ℂ) ^ 2 * hI
  rcases mul_eq_zero.1 hfac with h4 | h4
  · left
    linear_combination h4
  · right
    linear_combination h4

end Problem.Clifford
