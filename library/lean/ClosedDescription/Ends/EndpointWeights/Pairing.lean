import Mathlib
import Problem.Words
import Problem.PairDefs
import Problem.Pair
import ClosedDescription.Ends.EndpointWeights.Labels

/-!
# Endpoint and first-return weights, III: the participant pairing in a marked frame

In the marked frame the present and earlier states form `(γ_D ⊗ 1) Ω`. With the pairing `Θ w = J w̄`
(`J J̄ = -1`, the `γ_t` commuting with `Θ`), the marked pairing is `Θ_D w = K_D w̄`, `K_D = γ_D J`.

* `2⟨(γ_D ⊗ 1) Ω | v ⊗ w⟩ = ⟨Θ_D w | v⟩` (`theta_marked`).
* `Θ_D² = K_D K̄_D = -γ_D² = -(-1)^{d(d-1)/2}`: `+1` for `d = 2, 3`, `-1` for `d = 0, 1`
  (`thetaD_sq`, `thetaSign`, `thetaSign_values`).
* For unitary `K`: `K K̄ = η ⇔ Kᵀ = η K` (`conj_mul_eq_iff_transpose`), and the exchange of the two
  ends has the eigenvalue `η` exactly on the states with `Kᵀ = η K` (`swap_coeff_iff`).
* In the explicit frame, for all thirty-two `D`: `K_D K̄_D = Kᵀ_D K_D⁻¹ ...` (`explicit_events`), and
  `P₁₂ (γ_D ⊗ 1) Ω = η (γ_D ⊗ 1) Ω`: antisymmetric for `d = 0, 1`, symmetric for `d = 2, 3`
  (`explicit_swap`); `γ_C = ± γ_h γ_k` (`gammaC_eq`).
* `Θ_D² = -1` makes every `⟨Θ_D v, v⟩ = 0`; `Θ_D² = +1` fixes `v + Θ_D v`, or `i v` when
  `Θ_D v = -v`: a repeated ray is possible (`theta_orthogonal`, `theta_fixed`, `theta_fixed_i`).
* The lifts: `(γ_t ⊗ γ_t) e_s = (2δ_ts - 1) e_s`, `Θ ⊗ Θ` fixes `e₀` and negates `e_s`;
  `(γ_h γ_k)^{⊗2} = O_{hk}`, `(γ_h γ_k Θ)^{⊗2} ξ = O_C ξ̄` on the six antisymmetric coordinates
  (`lift_T`, `lift_theta`, `lift_hk`, `lift_C`); an antiunitary amplitude is bilinear
  (`antiunitary_amplitude`).
-/

namespace ClosedDescription.EndpointWeights

open Matrix
open scoped Kronecker

/-! ## The marked pairing, for any frame -/

section General

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The entrywise complex conjugate of a matrix. -/
def conjM (M : Matrix N N ℂ) : Matrix N N ℂ := M.map (starRingEnd ℂ)

theorem conjM_mul (A B : Matrix N N ℂ) : conjM (A * B) = conjM A * conjM B := by
  unfold conjM
  exact Matrix.map_mul

theorem conjM_conjM (A : Matrix N N ℂ) : conjM (conjM A) = A := by
  ext i j
  simp [conjM]

theorem conjM_one : conjM (1 : Matrix N N ℂ) = 1 := by
  ext i j
  simp [conjM, Matrix.one_apply]

theorem conjM_smul (c : ℂ) (A : Matrix N N ℂ) : conjM (c • A) = starRingEnd ℂ c • conjM A := by
  ext i j
  simp [conjM]

theorem conjM_neg (A : Matrix N N ℂ) : conjM (-A) = -conjM A := by
  ext i j
  simp [conjM]

theorem star_mulVec_conj (M : Matrix N N ℂ) (w : N → ℂ) : star (M *ᵥ w) = conjM M *ᵥ star w := by
  funext i
  simp [conjM, mulVec, dotProduct, star_sum]

/-- The pairing commutes with the ordered products: `J γ̄_D = γ_D J`. -/
theorem J_conj_prod {m : ℕ} (γ : Fin m → Matrix N N ℂ) (J : Matrix N N ℂ)
    (hγJ : ∀ t, γ t * J = J * conjM (γ t)) (l : List (Fin m)) :
    J * conjM (Problem.Words.P γ l) = Problem.Words.P γ l * J := by
  induction l with
  | nil => simp [Problem.Words.P, conjM_one]
  | cons a l ih =>
    rw [Problem.Words.P_cons, conjM_mul, ← Matrix.mul_assoc, ← hγJ a, Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

/-- **`Θ_D² = -γ_D²`**: `K_D K̄_D = -(γ_D)²` for `K_D = γ_D J`, `J J̄ = -1`. -/
theorem thetaD_sq_gamma {m : ℕ} (γ : Fin m → Matrix N N ℂ) (J : Matrix N N ℂ)
    (hJ : J * conjM J = -1) (hγJ : ∀ t, γ t * J = J * conjM (γ t)) (l : List (Fin m)) :
    (Problem.Words.P γ l * J) * conjM (Problem.Words.P γ l * J) =
      -(Problem.Words.P γ l * Problem.Words.P γ l) := by
  rw [conjM_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J, J_conj_prod γ J hγJ l, Matrix.mul_assoc,
    hJ, ← Matrix.mul_assoc, Matrix.mul_neg, Matrix.mul_one]

/-- The sign `-(-1)^{d(d-1)/2}`. -/
def thetaSign (d : ℕ) : ℤ := -(-1) ^ d.choose 2

theorem thetaSign_values : thetaSign 0 = -1 ∧ thetaSign 1 = -1 ∧ thetaSign 2 = 1 ∧ thetaSign 3 = 1 := by
  decide

/-- **`Θ_D² = -(-1)^{d(d-1)/2}`** for `d` distinct letters with the relations of the frame. -/
theorem thetaD_sq {m : ℕ} (γ : Fin m → Matrix N N ℂ) (J : Matrix N N ℂ)
    (hsq : ∀ s, γ s * γ s = 1) (hanti : ∀ s t, s ≠ t → γ s * γ t = -1 * (γ t * γ s))
    (hJ : J * conjM J = -1) (hγJ : ∀ t, γ t * J = J * conjM (γ t)) (l : List (Fin m))
    (hl : l.Nodup) :
    (Problem.Words.P γ l * J) * conjM (Problem.Words.P γ l * J) =
      ((thetaSign l.length : ℤ) : ℂ) • (1 : Matrix N N ℂ) := by
  have hrel : Problem.Words.Rel (-1 : Matrix N N ℂ) γ :=
    ⟨hsq, hanti, by simp, fun s => by simp⟩
  rw [thetaD_sq_gamma γ J hJ hγJ l, Problem.Words.sq_list hrel l hl]
  have hm1 : (-1 : Matrix N N ℂ) ^ (l.length.choose 2) =
      ((-1 : ℂ) ^ (l.length.choose 2)) • (1 : Matrix N N ℂ) := by
    rw [show (-1 : Matrix N N ℂ) = (-1 : ℂ) • (1 : Matrix N N ℂ) by simp, smul_pow, one_pow]
  rw [hm1, thetaSign]
  push_cast
  rw [neg_smul]

/-- **For a unitary `K`: `K K̄ = η 1 ⇔ Kᵀ = η K`** (`η = ±1`). -/
theorem conj_mul_eq_iff_transpose (K : Matrix N N ℂ) (hK : K * Kᴴ = 1) (η : ℂ)
    (hη : η = 1 ∨ η = -1) : K * conjM K = η • 1 ↔ Kᵀ = η • K := by
  have hK' : Kᴴ * K = 1 := mul_eq_one_comm.1 hK
  have hηη : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hηs : starRingEnd ℂ η = η := by rcases hη with rfl | rfl <;> simp
  have hct : Kᴴ = conjM Kᵀ := by ext i j; simp [conjM, Matrix.conjTranspose_apply]
  constructor
  · intro h
    have h1 : conjM K = η • Kᴴ := by
      have := congrArg (fun M => Kᴴ * M) h
      simp only [← Matrix.mul_assoc, hK', Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at this
      exact this
    have h2 := congrArg conjM h1
    rw [conjM_conjM, conjM_smul, hηs, hct, conjM_conjM] at h2
    conv_rhs => rw [h2]
    rw [smul_smul, hηη, one_smul]
  · intro h
    have h1 : conjM K = η • Kᴴ := by
      have h2 : K = η • Kᵀ := by rw [h, smul_smul, hηη, one_smul]
      rw [hct]
      conv_lhs => rw [h2]
      rw [conjM_smul, hηs]
    rw [h1, Matrix.mul_smul, hK]

/-- The vector of `Fin n × Fin n` with the coefficient matrix `c`. -/
def coeffVec {n : ℕ} {R : Type*} (c : Matrix (Fin n) (Fin n) R) : Fin n × Fin n → R :=
  fun p => c p.1 p.2

/-- **The exchange of the two ends transposes the coefficient matrix**; it has the eigenvalue `η`
exactly when `cᵀ = η c`. -/
theorem swap_coeff_iff {n : ℕ} {R : Type*} [CommRing R] (c : Matrix (Fin n) (Fin n) R) (η : R) :
    swapOp n R *ᵥ coeffVec c = η • coeffVec c ↔ cᵀ = η • c := by
  have h : swapOp n R *ᵥ coeffVec c = coeffVec cᵀ := by
    funext p
    simp only [mulVec, dotProduct]
    rw [sum_swap_mul p (coeffVec c)]
    rfl
  rw [h]
  constructor
  · intro e
    ext i j
    exact congrFun e (i, j)
  · intro e
    funext p
    exact congrFun (congrFun e p.1) p.2

/-- `(γ ⊗ 1)` acts on the coefficient matrix from the left. -/
theorem kron_one_mulVec_coeff {n : ℕ} {R : Type*} [CommRing R] (γ c : Matrix (Fin n) (Fin n) R) :
    (γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) *ᵥ coeffVec c = coeffVec (γ * c) := by
  funext p
  simp only [mulVec, dotProduct, coeffVec, Matrix.mul_apply, kron_apply', Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`2⟨(γ_D ⊗ 1) Ω | v ⊗ w⟩ = ⟨Θ_D w | v⟩`**, `Ω` with the coefficient matrix `J/2`,
`Θ_D w = (γ_D J) w̄`. -/
theorem theta_marked {n : ℕ} (γD J : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    2 * (star ((γD ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ coeffVec ((1 / 2 : ℂ) • J)) ⬝ᵥ
        fun p => v p.1 * w p.2) = star ((γD * J) *ᵥ star w) ⬝ᵥ v := by
  rw [kron_one_mulVec_coeff]
  simp only [dotProduct, coeffVec, Pi.star_apply, Matrix.mul_smul, Matrix.smul_apply, mulVec,
    star_sum, star_mul', star_star, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [star_div₀, star_one, star_ofNat]
  ring

/-- **`Θ_D² = -1` forbids a repeated ray**: `⟨Θ v, v⟩ = 0` for every `v`. -/
theorem theta_orthogonal (K : Matrix N N ℂ) (hu : K * Kᴴ = 1) (hK : K * conjM K = -1) (v : N → ℂ) :
    star (K *ᵥ star v) ⬝ᵥ v = 0 := by
  have hT : Kᵀ = (-1 : ℂ) • K :=
    (conj_mul_eq_iff_transpose K hu (-1) (Or.inr rfl)).1 (by rw [hK, neg_one_smul])
  have hanti : ∀ i j, K j i = -K i j := fun i j => by
    have := congrFun (congrFun hT i) j
    simpa using this
  have hS : star (K *ᵥ star v) ⬝ᵥ v = ∑ i, ∑ j, star (K i j) * v j * v i := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul]
  rw [hS]
  have h2 : ∑ i, ∑ j, star (K i j) * v j * v i = -∑ i, ∑ j, star (K i j) * v j * v i := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hanti i j, star_neg]
    ring
  have h3 : (2 : ℂ) * ∑ i, ∑ j, star (K i j) * v j * v i = 0 := by
    linear_combination h2
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

/-- **`Θ_D² = +1` fixes `v + Θ v`.** -/
theorem theta_fixed (K : Matrix N N ℂ) (hK : K * conjM K = 1) (v : N → ℂ) :
    K *ᵥ star (v + K *ᵥ star v) = v + K *ᵥ star v := by
  rw [star_add, Matrix.mulVec_add, star_mulVec_conj, star_star, Matrix.mulVec_mulVec, hK,
    Matrix.one_mulVec, add_comm]

/-- **… or `i v` when `Θ v = -v`.** -/
theorem theta_fixed_i (K : Matrix N N ℂ) (v : N → ℂ) (hv : K *ᵥ star v = -v) :
    K *ᵥ star (Complex.I • v) = Complex.I • v := by
  rw [star_smul, Matrix.mulVec_smul, hv, Complex.star_def, Complex.conj_I, smul_neg, neg_smul,
    neg_neg]

/-- **An antiunitary amplitude is bilinear**: `⟨A(μ w) | λ v⟩ = λ μ ⟨A w | v⟩`, `A w = K w̄`. -/
theorem antiunitary_amplitude (K : Matrix N N ℂ) (lam mu : ℂ) (v w : N → ℂ) :
    star (K *ᵥ star (mu • w)) ⬝ᵥ (lam • v) = lam * mu * (star (K *ᵥ star w) ⬝ᵥ v) := by
  rw [star_smul, Matrix.mulVec_smul, star_smul, star_star, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  ring

/-- … and its probability is the squared modulus. -/
theorem antiunitary_probability (K : Matrix N N ℂ) (lam mu : ℂ) (v w : N → ℂ) :
    Complex.normSq (star (K *ᵥ star (mu • w)) ⬝ᵥ (lam • v)) =
      Complex.normSq lam * Complex.normSq mu * Complex.normSq (star (K *ᵥ star w) ⬝ᵥ v) := by
  rw [antiunitary_amplitude, Complex.normSq_mul, Complex.normSq_mul]

end General

/-! ## The explicit frame -/

section Explicit

open Problem.Pair

/-- The lines of `D` in increasing order. -/
def orderedList (D : Finset (Fin 5)) : List (Fin 5) := (List.finRange 5).filter (· ∈ D)

/-- `γ_D`, the ordered product of the lines of `D` in the explicit frame. -/
def gammaD (D : Finset (Fin 5)) : Matrix (Fin 4) (Fin 4) GaussianInt :=
  Problem.Words.P γ (orderedList D)

/-- **The marked pairings of the explicit frame**: for all thirty-two `D`,
`K_D K̄_D = -(-1)^{d(d-1)/2}` and `K_Dᵀ = -(-1)^{d(d-1)/2} K_D`, `K_D = γ_D Problem.Pair.J`. -/
theorem explicit_events : ∀ D : Finset (Fin 5),
    (gammaD D * Problem.Pair.J) * (gammaD D * Problem.Pair.J).map star = ((thetaSign D.card : ℤ) : GaussianInt) • 1 ∧
      (gammaD D * Problem.Pair.J)ᵀ = ((thetaSign D.card : ℤ) : GaussianInt) • (gammaD D * Problem.Pair.J) := by
  decide +kernel

/-- **`P₁₂ (γ_D ⊗ 1) Ω = η (γ_D ⊗ 1) Ω`**: antisymmetric for `d = 0, 1`, symmetric for `d = 2, 3`. -/
theorem explicit_swap : ∀ D : Finset (Fin 5),
    F *ᵥ ((gammaD D ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) GaussianInt)) *ᵥ Om) =
      ((thetaSign D.card : ℤ) : GaussianInt) •
        ((gammaD D ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) GaussianInt)) *ᵥ Om) := by
  decide +kernel

/-- `γ_C = ± γ_h γ_k` (the product of the five letters is `-1`). -/
theorem gammaC_eq : ∀ h k : Fin 5, h ≠ k →
    gammaD (Finset.univ \ {h, k}) = γ h * γ k ∨ gammaD (Finset.univ \ {h, k}) = -(γ h * γ k) := by
  decide +kernel

/-- The coordinate states `e_t = i (γ_t ⊗ 1) Ω` (unnormalized, as `Om`). -/
def eLine (t : Fin 5) : Fin 4 × Fin 4 → GaussianInt := iG • (L t *ᵥ Om)

/-- **`(γ_t ⊗ γ_t) e_s = (2δ_ts - 1) e_s`** and `(γ_t ⊗ γ_t) e₀ = e₀`. -/
theorem lift_T : ∀ t s : Fin 5, T t *ᵥ eLine s = (if t = s then 1 else -1) • eLine s ∧
    T t *ᵥ Om = Om := by
  decide +kernel

/-- **`Θ ⊗ Θ` fixes `e₀` and negates `e_s`.** -/
theorem lift_theta : (Problem.Pair.J ⊗ₖ Problem.Pair.J) *ᵥ star Om = Om ∧ ∀ s : Fin 5, (Problem.Pair.J ⊗ₖ Problem.Pair.J) *ᵥ star (eLine s) = -eLine s := by
  decide +kernel

/-- **`(γ_h γ_k)^{⊗2} ξ = O_{hk} ξ`** on `e₀, …, e₅`. -/
theorem lift_hk : ∀ h k : Fin 5, h ≠ k →
    ((γ h * γ k) ⊗ₖ (γ h * γ k)) *ᵥ Om = Om ∧
      ∀ t, ((γ h * γ k) ⊗ₖ (γ h * γ k)) *ᵥ eLine t = (if t = h ∨ t = k then -1 else 1) • eLine t := by
  decide +kernel

/-- **`(γ_h γ_k Θ)^{⊗2} ξ = O_C ξ̄`** on `e₀, …, e₅`. -/
theorem lift_C : ∀ h k : Fin 5, h ≠ k →
    ((γ h * γ k * Problem.Pair.J) ⊗ₖ (γ h * γ k * Problem.Pair.J)) *ᵥ star Om = Om ∧
      ∀ t, ((γ h * γ k * Problem.Pair.J) ⊗ₖ (γ h * γ k * Problem.Pair.J)) *ᵥ star (eLine t) =
        (if t = h ∨ t = k then 1 else -1) • eLine t := by
  decide +kernel

end Explicit

end ClosedDescription.EndpointWeights
