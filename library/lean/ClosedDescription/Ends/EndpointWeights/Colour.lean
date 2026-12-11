import Mathlib
import ClosedDescription.Ends.EndpointWeights.Labels

/-!
# Endpoint and first-return weights, VII: opening the colour return

On the three lines `C` the two ends carry unresolved octets (the traceless part of
`End(ℂ³) ≃ ℂ³ ⊗ ℂ̄³`).

* On the two unresolved octets in `1₆₄/64` the equal-label projector has rank eight and the coherent
  pairing rank one: `Tr(Π₊ 1₆₄/64) = 8/64`, `⟨Ω₈|1₆₄/64|Ω₈⟩ = 1/64` (`trace_plus_octets`,
  `pairing_octets`).
* The contraction of the two singlets with `Ω₈` is `K_ret X = k P₈ X = k(X - (Tr X/3) 1)`,
  `k = 1/(3√8) = 1/√72`, `k² = a₃²/8 = Tr(T₃ᵀ T₃)` (`Kret`, `kOct_eq`, `kOct_sq`, `kOct_sq_eq_trace`).
* The endpoint response `⟨V|K_ret|U⟩ = k[Tr(V†U)/3 - \overline{Tr V} Tr U/9]` for `|U⟩ = U/√3`
  (`open_response`); on the tangents `U = 1 + i x A`, `V = 1 + i y B` (traceless) it is
  `k x y Tr(BA)/3`, `k δ_ab/6` for `Tr(t_a t_b) = δ_ab/2` (`open_tangent`, `open_tangent_generators`);
  the tangent `i t_a/√3` has squared norm `1/6` (`tangent_norm`).
* On an octet `K_ret` is `k`: the open branch weighs `k² Tr(Eρ)` (`open_branch`). The six marks
  `L_a = √(12/13) K_ret = 1/√78` and the stop `L_stop = √(12/13)` give `Pr(a, E) = Tr(Eρ)/78`,
  `Pr(stop, E) = (12/13) Tr(Eρ)`, are complete, and mark over stop is `k²` (`La_coeff`, `prob_mark`,
  `prob_stop`, `kraus_complete`, `mark_stop_ratio`).
-/

namespace ClosedDescription.EndpointWeights

open Matrix
open scoped Kronecker

noncomputable section

/-! ## The two unresolved octets -/

/-- **`Tr(Π₊ 1₆₄/64) = 8/64`**: the equal-label projector on two octets has rank eight. -/
theorem trace_plus_octets :
    trace (plusEffect 8 ℝ * ((1 / 64 : ℝ) • (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℝ))) =
      8 / 64 := by
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_plusEffect, smul_eq_mul]
  norm_num

/-- **`⟨Ω₈|1₆₄/64|Ω₈⟩ = 1/64`** for the unit pairing state. -/
theorem pairing_octets (Ω : Fin 8 × Fin 8 → ℂ) (hΩ : star Ω ⬝ᵥ Ω = 1) :
    star Ω ⬝ᵥ (((1 / 64 : ℂ) • (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)) *ᵥ Ω) = 1 / 64 := by
  have h1 : ((1 / 64 : ℂ) • (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)) *ᵥ Ω = (1 / 64 : ℂ) • Ω := by
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [h1, dotProduct_smul, hΩ, smul_eq_mul, mul_one]

/-! ## The contraction with the coherent pairing -/

/-- The traceless part, `P₈ X = X - (Tr X/3) 1`. -/
def P8 (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ := X - (trace X / 3) • 1

/-- `k = 1/(3√8)`. -/
def kOct : ℝ := 1 / (3 * Real.sqrt 8)

/-- **The return of the colour pairing**, `K_ret X = k P₈ X`. -/
def Kret (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ := (kOct : ℂ) • P8 X

theorem trace_P8 (X : Matrix (Fin 3) (Fin 3) ℂ) : trace (P8 X) = 0 := by
  rw [P8, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

theorem P8_of_traceless (X : Matrix (Fin 3) (Fin 3) ℂ) (h : trace X = 0) : P8 X = X := by
  rw [P8, h, zero_div, zero_smul, sub_zero]

theorem P8_one : P8 1 = 0 := by
  rw [P8, trace_one, Fintype.card_fin]
  push_cast
  norm_num

/-- **`k = 1/√72`.** -/
theorem kOct_eq : kOct = 1 / Real.sqrt 72 := by
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [kOct, show (72 : ℝ) = 9 * 8 by norm_num, Real.sqrt_mul (by norm_num), h9]

/-- **`k² = 1/72`.** -/
theorem kOct_sq : kOct ^ 2 = 1 / 72 := by
  rw [kOct, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem kOct_pos : 0 < kOct := by
  rw [kOct]
  have : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  positivity

/-- **`k² = a₃²/8 = Tr(T₃ᵀ T₃)`** with `T₃ = (a₃/8) 1₈`, `a₃ = 1/3`. -/
theorem kOct_sq_eq_trace :
    kOct ^ 2 = trace ((uniformEnd 8 (1 / 3))ᵀ * uniformEnd 8 (1 / 3)) ∧
      kOct ^ 2 = (1 / 3) ^ 2 / 8 := by
  rw [kOct_sq]
  refine ⟨?_, by norm_num⟩
  simp only [uniformEnd, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  norm_num

/-! ## The endpoint response -/

theorem star_inv_sqrt_three : star (1 / Real.sqrt 3 : ℂ) = (1 / Real.sqrt 3 : ℂ) := by
  rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]

theorem inv_sqrt_three_sq : (1 / Real.sqrt 3 : ℂ) * (1 / Real.sqrt 3 : ℂ) = 1 / 3 := by
  rw [div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- **The endpoint response**: `⟨V|K_ret|U⟩ = k[Tr(V†U)/3 - \overline{Tr V} Tr U/9]` for
`|U⟩ = U/√3`, `|V⟩ = V/√3`, with `⟨A, B⟩ = Tr(A†B)`. -/
theorem open_response (U V : Matrix (Fin 3) (Fin 3) ℂ) :
    trace (((1 / Real.sqrt 3 : ℂ) • V)ᴴ * Kret ((1 / Real.sqrt 3 : ℂ) • U)) =
      (kOct : ℂ) * (trace (Vᴴ * U) / 3 - star (trace V) * trace U / 9) := by
  have hc := star_inv_sqrt_three
  have hc2 := inv_sqrt_three_sq
  simp only [Kret, P8, Matrix.conjTranspose_smul, hc, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.mul_one, trace_smul, trace_sub, smul_eq_mul, trace_conjTranspose]
  linear_combination ((kOct : ℂ) * (trace (Vᴴ * U) - star (trace V) * trace U / 3)) * hc2

/-- **The response on the tangents**: for traceless `A`, `B` and `U = 1 + i x A`, `V = 1 + i y B`,
`⟨V|K_ret|U⟩ = k x y Tr(BA)/3`. -/
theorem open_tangent (A B : Matrix (Fin 3) (Fin 3) ℂ) (hA : trace A = 0) (hB : trace B = 0)
    (hBh : Bᴴ = B) (x y : ℝ) :
    trace (((1 / Real.sqrt 3 : ℂ) • (1 + ((y : ℂ) * Complex.I) • B))ᴴ *
        Kret ((1 / Real.sqrt 3 : ℂ) • (1 + ((x : ℂ) * Complex.I) • A))) =
      (kOct : ℂ) * x * y * trace (B * A) / 3 := by
  have hsI : star Complex.I = -Complex.I := Complex.conj_I
  have hsy : star (y : ℂ) = (y : ℂ) := Complex.conj_ofReal y
  have hV : (1 + ((y : ℂ) * Complex.I) • B)ᴴ = 1 - ((y : ℂ) * Complex.I) • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hBh,
      star_mul', hsy, hsI, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have t1 : trace ((1 - ((y : ℂ) * Complex.I) • B) * (1 + ((x : ℂ) * Complex.I) • A)) =
      3 + (x : ℂ) * y * trace (B * A) := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin, hA, hB,
      smul_eq_mul]
    push_cast
    linear_combination (-(x : ℂ) * y * trace (B * A)) * Complex.I_sq
  have t2 : trace (1 + ((y : ℂ) * Complex.I) • B) = 3 := by
    rw [trace_add, trace_smul, hB, trace_one, Fintype.card_fin, smul_zero]
    push_cast
    ring
  have t3 : trace (1 + ((x : ℂ) * Complex.I) • A) = 3 := by
    rw [trace_add, trace_smul, hA, trace_one, Fintype.card_fin, smul_zero]
    push_cast
    ring
  have s3 : star (3 : ℂ) = 3 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.conj_ofReal 3
  rw [open_response, hV, t1, t2, t3, s3]
  ring

/-- With `Tr(t_b t_a) = δ_ab/2` the mixed coefficient is `k δ_ab/6`. -/
theorem open_tangent_generators (δ : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hBA : trace (B * A) = (δ : ℂ) / 2) : (kOct : ℂ) * trace (B * A) / 3 = (kOct : ℂ) / 6 * δ := by
  rw [hBA]
  ring

/-- **The tangent `i t/√3` has squared norm `Tr(t²)/3`, `1/6` for `Tr(t²) = 1/2`.** -/
theorem tangent_norm (t : Matrix (Fin 3) (Fin 3) ℂ) (ht : tᴴ = t) (h2 : trace (t * t) = 1 / 2) :
    trace ((((1 / Real.sqrt 3 : ℂ) * Complex.I) • t)ᴴ * (((1 / Real.sqrt 3 : ℂ) * Complex.I) • t)) =
      1 / 6 := by
  have hsI : star Complex.I = -Complex.I := Complex.conj_I
  have hc2 := inv_sqrt_three_sq
  rw [Matrix.conjTranspose_smul, ht, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, h2,
    smul_eq_mul, smul_eq_mul, star_mul', star_inv_sqrt_three, hsI]
  linear_combination (-(1 / 2 : ℂ) * Complex.I ^ 2) * hc2 + (-(1 / 6 : ℂ)) * Complex.I_sq

/-! ## The marks and the stop on an octet -/

theorem prob_scalar (c : ℝ) (E ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    trace (E * ((c : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ)) * ρ *
        ((c : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))ᴴ) = ((c ^ 2 : ℝ) : ℂ) * trace (E * ρ) := by
  have hs : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hs]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul]
  push_cast
  ring

/-- **On an octet the open branch weighs `k² Tr(Eρ)`.** -/
theorem open_branch (E ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    trace (E * ((kOct : ℂ) • 1) * ρ * ((kOct : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))ᴴ) =
      ((kOct ^ 2 : ℝ) : ℂ) * trace (E * ρ) :=
  prob_scalar kOct E ρ

/-- The mark `L_a = √(12/13) K_ret` on an octet. -/
def La : Matrix (Fin 8) (Fin 8) ℂ := ((Real.sqrt (12 / 13) * kOct : ℝ) : ℂ) • 1

/-- The stop `L_stop = √(12/13)`. -/
def Lstop : Matrix (Fin 8) (Fin 8) ℂ := ((Real.sqrt (12 / 13) : ℝ) : ℂ) • 1

/-- **`L_a = 1/√78`.** -/
theorem La_coeff : Real.sqrt (12 / 13) * kOct = 1 / Real.sqrt 78 := by
  rw [kOct_eq, one_div, one_div, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num)]
  norm_num

theorem sq_La : (Real.sqrt (12 / 13) * kOct) ^ 2 = 1 / 78 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num), kOct_sq]
  norm_num

theorem sq_Lstop : Real.sqrt (12 / 13) ^ 2 = 12 / 13 := Real.sq_sqrt (by norm_num)

/-- **`Pr(a, E) = Tr(Eρ)/78`.** -/
theorem prob_mark (E ρ : Matrix (Fin 8) (Fin 8) ℂ) : trace (E * La * ρ * Laᴴ) = trace (E * ρ) / 78 := by
  rw [La, prob_scalar, sq_La]
  push_cast
  ring

/-- **`Pr(stop, E) = (12/13) Tr(Eρ)`.** -/
theorem prob_stop (E ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    trace (E * Lstop * ρ * Lstopᴴ) = 12 / 13 * trace (E * ρ) := by
  rw [Lstop, prob_scalar, sq_Lstop]
  push_cast
  ring

/-- **The six marks and the stop are complete**: `L_stop† L_stop + Σ_a L_a† L_a = 1₈`. -/
theorem kraus_complete : Lstopᴴ * Lstop + ∑ _a : Fin 6, Laᴴ * La = 1 := by
  have h : ∀ c : ℝ, ((c : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))ᴴ * ((c : ℂ) • 1) =
      ((c ^ 2 : ℝ) : ℂ) • 1 := by
    intro c
    have hs : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hs, Matrix.smul_mul, Matrix.one_mul,
      smul_smul]
    congr 1
    push_cast
    ring
  rw [Lstop, La, h (Real.sqrt (12 / 13)), h (Real.sqrt (12 / 13) * kOct), sq_La, sq_Lstop]
  ext i j
  rw [Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> push_cast <;> norm_num

/-- **Mark over stop is `k²`**: `(1/78)/(12/13) = 1/72`. -/
theorem mark_stop_ratio : (1 / 78 : ℝ) / (12 / 13) = kOct ^ 2 := by
  rw [kOct_sq]
  norm_num

end

end ClosedDescription.EndpointWeights
