import Mathlib

/-!
# The explicit frame over the Gaussian integers: definitions and the order-four facts

Seat LC5. Definitions of `Problem.Pair` (the frame `γ`, `J`, `T`, `L`, `F`, the sixteen vectors `u S`)
and the statements that only need `4 × 4` computations (Problem 3 (c) for this frame, Problem 4 (a)).
The statements about the sixteen vectors are in `Problem.Pair`.
-/

namespace Problem.Pair

open Matrix
open scoped Kronecker


/-- `i ∈ ℤ[i]`. -/
def iG : GaussianInt := ⟨0, 1⟩

/-- `J = I₂ ⊗ [[0, 1], [-1, 0]]`. -/
def J : Matrix (Fin 4) (Fin 4) GaussianInt := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- The frame `γ₁, …, γ₅`. -/
def γ : Fin 5 → Matrix (Fin 4) (Fin 4) GaussianInt :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, -iG; 0, 0, -iG, 0; 0, iG, 0, 0; iG, 0, 0, 0],
    !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0],
    !![0, 0, -iG, 0; 0, 0, 0, iG; iG, 0, 0, 0; 0, -iG, 0, 0]]

/-! ## Problem 3 (c) for this frame -/

/-- `J` is real antisymmetric and unitary, so `Θ² = -I`. -/
theorem J_facts : J.transpose = -J ∧ J * J.conjTranspose = 1 ∧ J * J = -1 := by
  decide +kernel

/-- The `γ_s` lie in `V₄`: Hermitian, commuting with `Θ` (`γ J = J γ̄`), traceless. -/
theorem P3c_frame_in_V4 :
    ∀ s : Fin 5, (γ s).conjTranspose = γ s ∧ γ s * J = J * (γ s).map star ∧ (γ s).trace = 0 := by
  decide +kernel

/-- **Problem 3 (c)**, the relations: `γ_s γ_t + γ_t γ_s = 2 δ_{st} I`. -/
theorem P3c_relations : ∀ s t : Fin 5, γ s * γ t + γ t * γ s = if s = t then 2 else 0 := by
  decide +kernel

/-- **Problem 3 (c)**, the product: `γ₁ γ₂ γ₃ γ₄ γ₅ = ± I` (here `-I`). -/
theorem P3c_product : γ 0 * γ 1 * γ 2 * γ 3 * γ 4 = -1 := by decide +kernel

/-- The frame is orthonormal for `(A, B) = ¼ Tr(AB)`: `Tr(γ_s γ_t) = 4 δ_{st}`. -/
theorem P3c_orthonormal : ∀ s t : Fin 5, (γ s * γ t).trace = if s = t then 4 else 0 := by
  decide +kernel

/-! ## Problem 4 -/

/-- `T_s = γ_s ⊗ γ_s`. -/
def T (s : Fin 5) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) GaussianInt := γ s ⊗ₖ γ s

/-- `L_t = γ_t ⊗ I`. -/
def L (t : Fin 5) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) GaussianInt :=
  γ t ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) GaussianInt)

/-- The swap `F (x ⊗ y) = y ⊗ x`. -/
def F : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) GaussianInt :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- `g_t = [5] \ {t}`. -/
def g (t : Fin 5) : Finset (Fin 5) := Finset.univ.erase t

/-- The eigenvalue of `T_s` on `|S⟩`: `-1` if `s ∈ S`, `1` otherwise. -/
def sgn (s : Fin 5) (S : Finset (Fin 5)) : GaussianInt := if s ∈ S then -1 else 1

/-- The even subsets of `[5]`. -/
def evens : Finset (Finset (Fin 5)) := Finset.univ.filter fun S => Even S.card

/-- A vector of `ℂ⁴ ⊗ ℂ⁴` from its sixteen coordinates in the order `4 i + k`. -/
def vec16 (l : Fin 16 → GaussianInt) : Fin 4 × Fin 4 → GaussianInt :=
  fun p => l ⟨4 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩

/-- The sixteen joint eigenvectors (unnormalized, `⟨u S, u S⟩ = 4`); `u S = (γ_{[5]∖S} ⊗ I) Om`. -/
def u (S : Finset (Fin 5)) : Fin 4 × Fin 4 → GaussianInt :=
  if S = ∅ then vec16 ![0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0] else
  if S = {0, 1} then vec16 ![0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0] else
  if S = {0, 2} then vec16 ![0, 0, -iG, 0, 0, 0, 0, iG, -iG, 0, 0, 0, 0, iG, 0, 0] else
  if S = {0, 3} then vec16 ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0] else
  if S = {0, 4} then vec16 ![0, 0, 0, iG, 0, 0, iG, 0, 0, iG, 0, 0, iG, 0, 0, 0] else
  if S = {1, 2} then vec16 ![-iG, 0, 0, 0, 0, iG, 0, 0, 0, 0, iG, 0, 0, 0, 0, -iG] else
  if S = {1, 3} then vec16 ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1] else
  if S = {1, 4} then vec16 ![0, iG, 0, 0, iG, 0, 0, 0, 0, 0, 0, -iG, 0, 0, -iG, 0] else
  if S = {2, 3} then vec16 ![0, iG, 0, 0, iG, 0, 0, 0, 0, 0, 0, iG, 0, 0, iG, 0] else
  if S = {2, 4} then vec16 ![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1] else
  if S = {3, 4} then vec16 ![-iG, 0, 0, 0, 0, iG, 0, 0, 0, 0, -iG, 0, 0, 0, 0, iG] else
  if S = {0, 1, 2, 3} then vec16 ![0, 0, 0, -iG, 0, 0, -iG, 0, 0, iG, 0, 0, iG, 0, 0, 0] else
  if S = {0, 1, 2, 4} then vec16 ![0, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 0, 0] else
  if S = {0, 1, 3, 4} then vec16 ![0, 0, iG, 0, 0, 0, 0, -iG, -iG, 0, 0, 0, 0, iG, 0, 0] else
  if S = {0, 2, 3, 4} then vec16 ![0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0, 0] else
  if S = {1, 2, 3, 4} then vec16 ![0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0] else
  0

/-- `Ω` (unnormalized: `Ω = u ∅ / 2` is the unit vector). -/
def Om : Fin 4 × Fin 4 → GaussianInt := u ∅

theorem gamma_sq : ∀ s : Fin 5, γ s * γ s = 1 := by decide +kernel

theorem gamma_anticomm (s t : Fin 5) (h : s ≠ t) : γ s * γ t = -(γ t * γ s) := by
  have h1 := P3c_relations s t
  rw [if_neg h] at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem T_mul (s t : Fin 5) : T s * T t = (γ s * γ t) ⊗ₖ (γ s * γ t) := by
  unfold T
  rw [Matrix.mul_kronecker_mul]

theorem neg_kron_neg (A : Matrix (Fin 4) (Fin 4) GaussianInt) : (-A) ⊗ₖ (-A) = A ⊗ₖ A := by
  rw [← neg_one_smul GaussianInt A, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  norm_num

theorem P4a_commute (s t : Fin 5) : T s * T t = T t * T s := by
  rw [T_mul, T_mul]
  by_cases h : s = t
  · subst h
    rfl
  · rw [gamma_anticomm s t h, neg_kron_neg]

theorem P4a_herm (s : Fin 5) : (T s).conjTranspose = T s := by
  unfold T
  rw [Matrix.conjTranspose_kronecker, (P3c_frame_in_V4 s).1]

theorem P4a_inv (s : Fin 5) : T s * T s = 1 := by
  rw [T_mul, gamma_sq, Matrix.one_kronecker_one]

theorem P4a_prod : T 0 * T 1 * T 2 * T 3 * T 4 = 1 := by
  unfold T
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, P3c_product, neg_kron_neg, Matrix.one_kronecker_one]

/-- **Problem 4 (a)**. "The `T_s` are commuting Hermitian involutions with `T₁T₂T₃T₄T₅ = I`." -/
theorem P4a :
    (∀ s t : Fin 5, T s * T t = T t * T s) ∧ (∀ s, (T s).conjTranspose = T s) ∧
    (∀ s, T s * T s = 1) ∧ T 0 * T 1 * T 2 * T 3 * T 4 = 1 :=
  ⟨P4a_commute, P4a_herm, P4a_inv, P4a_prod⟩


/-- The phase times four: `4 a_t(S) = ⟨u (S △ g_t), L_t u S⟩`. -/
def phase4 (t : Fin 5) (S : Finset (Fin 5)) : GaussianInt :=
  star (u (symmDiff S (g t))) ⬝ᵥ (L t *ᵥ u S)


/-- The sign `±1` of a line state. -/
def pm (a : Fin 2) : GaussianInt := if a = 0 then 1 else -1

end Problem.Pair
