import Mathlib
import Problem.OneSpace
import Problem.Main
import ClosedDescription.Unit.Pairing

/-!
# The smallest shared measurement: four amplitudes

This module is written in the description by amplitudes (`ClosedDescription.Pairing`). The smallest
unit that it defines is the same thing that the description by words calls a system (in
`Problem.Words`: the only words of square one that commute with a letter are the four built from that
letter and the sign), from which `Problem.words_main` derives five letters, thirty-two words and
sixteen points. By completeness the two are one statement in two sets of names.

Both systems of a pair apply the same binary test, with the effects `E` and `1 - E`. The answer `E` is
*shared* when the two readings never differ (`PairState.Shared`): either reading then identifies the
same event. A shared answer is *indivisible* when no shared answer lies strictly below it
(`PairState.Indivisible`): by A1 there is then no finer distinction on which the two systems agree.

`PairState.SmallestSharedMeasurement`: for every pure state of one system there is a binary shared
measurement with both answers indivisible and one of them certain on that state.

**Theorem** (`PairState.four_amplitudes`). A reciprocal pair with the smallest shared measurement has
`n = 4`; each system alone is in the uniform state `1/4`; the matrix of coefficients is antisymmetric.
Hence the pairing `Θ w = 2 B w̄` is antiunitary with `Θ Θ = -1` (`pairing_pairing`), every state is
orthogonal to its partner (`pairing_orthogonal`), and the joint probability of two pure outcomes is
`¼ |⟨Θ w, v⟩|²` (`jointProb_rays_pairing`).

With the two assumptions in place of reciprocity: `four_amplitudes_of_assumptions`. Such a pair
exists: `exists_smallest_shared_measurement`. The finite statements that follow from the two
conditions of `Problem.main` then hold for every such pair: `finite_part`.

The proof: a shared answer `E` satisfies `E B = B Eᵀ` (`Shared.mul_transpose`); reciprocity makes `B`
symmetric or antisymmetric (`transpose_eq_or_neg`); the smallest shared measurement gives full support
(`det_ne_zero_of_smallest`), so that shared answers are projectors; every indivisible answer contains an
eigenvector `x` of the marginal `B Bᴴ` (`exists_eigenvector_mem`); a symmetric `B` makes every
indivisible answer a projector on one state, which contradicts the smallest shared measurement
(`not_symm`); for an antisymmetric `B` the indivisible answer containing `x` is the projector on the
plane of `x` and `B x̄` (`indivisible_eq_planeProj`), so that the marginal is a multiple of the identity
and the two answers of a smallest shared measurement have trace two each.

Thing: a pair of systems, each the other's detector, in which every pure state has a binary shared test with both answers indivisible and one certain.
Unknown: the number of amplitudes and the pairing.
Uses: `Pairing`.
Gives: `PairState.four_amplitudes` (`n = 4`, `B Bᴴ = 1/4`, `Bᵀ = -B`); `PairState.pairing_pairing` (the pairing squares to `-1`); `PairState.shared_iff`, `PairState.indivisible_iff`; `exists_smallest_shared_measurement`.
-/

namespace ClosedDescription

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

namespace LinAlg

/-- Cancelling a nonzero complex factor. -/
theorem smul_cancel {c : ℂ} (hc : c ≠ 0) {x y : Fin n → ℂ} (h : c • x = c • y) : x = y := by
  have e := congrArg (fun z => c⁻¹ • z) h
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at e
  exact e

/-- A matrix for which every nonzero vector is an eigenvector is a multiple of the identity. -/
theorem eq_smul_one_of_eigen {D : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ v : Fin n → ℂ, v ≠ 0 → ∃ t : ℂ, D *ᵥ v = t • v) (i0 : Fin n) :
    D = D i0 i0 • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hcol : ∀ i j, (D *ᵥ Pi.single j 1) i = D i j := by
    intro i j
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have hsne : ∀ j : Fin n, (Pi.single j (1 : ℂ) : Fin n → ℂ) ≠ 0 := fun j h0 => by
    simpa using congrFun h0 j
  have hoff : ∀ i j, i ≠ j → D i j = 0 := by
    intro i j hij
    obtain ⟨t, ht⟩ := h _ (hsne j)
    have e := congrFun ht i
    rw [hcol, Pi.smul_apply, Pi.single_eq_of_ne hij, smul_zero] at e
    exact e
  have hdiag : ∀ i j, D i i = D j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨t, ht⟩ := h (Pi.single i 1 + Pi.single j 1) (fun h0 => by
      have e := congrFun h0 i
      simp [hij] at e)
    have ei := congrFun ht i
    have ej := congrFun ht j
    rw [Matrix.mulVec_add] at ei ej
    simp [hij, Ne.symm hij, hoff i j hij, hoff j i (Ne.symm hij)] at ei ej
    linear_combination ei - ej
  ext i j
  by_cases hij : i = j
  · rw [hij, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hdiag j i0]
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, hoff i j hij]

end LinAlg

namespace PairState

variable (Ω : PairState n)

/-- A shared answer: when both systems apply the binary test with the effect `E`, their two readings
never differ. -/
def Shared (E : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsEffect E ∧ Ω.jointProb E (1 - E) = 0 ∧ Ω.jointProb (1 - E) E = 0

/-- An indivisible shared answer: it is not zero, and no shared answer lies strictly between zero and
it. -/
def Indivisible (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Ω.Shared R ∧ R ≠ 0 ∧
    ∀ P : Matrix (Fin n) (Fin n) ℂ, Ω.Shared P → (R - P).PosSemidef → P = 0 ∨ P = R

/-- For every pure state there is a binary shared measurement with both answers indivisible and one of
them certain on that state. -/
def SmallestSharedMeasurement : Prop :=
  ∀ v : Fin n → ℂ, star v ⬝ᵥ v = 1 →
    ∃ R : Matrix (Fin n) (Fin n) ℂ,
      Ω.Indivisible R ∧ Ω.Indivisible (1 - R) ∧ star v ⬝ᵥ (R *ᵥ v) = 1

/-- The pairing of the two systems, `Θ w = 2 B w̄`. -/
noncomputable def pairing (w : Fin n → ℂ) : Fin n → ℂ :=
  ((2 : ℂ) • Ω.B) *ᵥ star w

theorem pairing_eq_theta (w : Fin n → ℂ) :
    Ω.pairing w = Problem.OneSpace.Theta ((2 : ℂ) • Ω.B) w :=
  rfl

/-! ## The steps of the proof -/

include Ω in
/-- A pair has at least one amplitude. -/
theorem pos_n : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have h1 := Ω.normalized
    simp [Matrix.trace] at h1
  · exact h

/-- For positive semidefinite `X`, `Y`, a vanishing joint probability forces `X B Yᵀ = 0`. -/
theorem mul_mul_transpose_eq_zero {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (h : Ω.jointProb X Y = 0) : X * Ω.B * Yᵀ = 0 := by
  obtain ⟨C, rfl⟩ := ClosedDescription.exists_eq_conjTranspose_mul_self hX
  obtain ⟨G, rfl⟩ := ClosedDescription.exists_eq_conjTranspose_mul_self hY
  have hN : C * Ω.B * Gᵀ = 0 := by
    apply LinAlg.eq_zero_of_re_trace
    rw [pair_trace]
    exact h
  calc Cᴴ * C * Ω.B * (Gᴴ * G)ᵀ = Cᴴ * (C * Ω.B * Gᵀ) * Gᵀᴴ := by
        rw [Matrix.transpose_mul, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]

/-- A shared answer satisfies `E B = B Eᵀ`. -/
theorem Shared.mul_transpose {E : Matrix (Fin n) (Fin n) ℂ} (hE : Ω.Shared E) :
    E * Ω.B = Ω.B * Eᵀ := by
  obtain ⟨⟨hE0, hE1⟩, h1, h2⟩ := hE
  have k1 : E * Ω.B * (1 - E)ᵀ = 0 := Ω.mul_mul_transpose_eq_zero hE0 hE1 h1
  have k2 : (1 - E) * Ω.B * Eᵀ = 0 := Ω.mul_mul_transpose_eq_zero hE1 hE0 h2
  rw [Matrix.transpose_sub, Matrix.transpose_one, mul_sub, mul_one] at k1
  rw [sub_mul, sub_mul, one_mul] at k2
  calc E * Ω.B = E * Ω.B * Eᵀ := sub_eq_zero.1 k1
    _ = Ω.B * Eᵀ := (sub_eq_zero.1 k2).symm

/-- A shared answer satisfies `E B = B Ē`. -/
theorem Shared.mul_coeff {E : Matrix (Fin n) (Fin n) ℂ} (hE : Ω.Shared E) :
    E * Ω.B = Ω.B * E.map star := by
  rw [Shared.mul_transpose Ω hE, LinAlg.transpose_eq_map_star hE.1.1.isHermitian]

/-- A shared answer commutes with the state of one system. -/
theorem Shared.commute_marginal {E : Matrix (Fin n) (Fin n) ℂ} (hE : Ω.Shared E) :
    E * Ω.marginal = Ω.marginal * E := by
  have hH : Eᴴ = E := hE.1.1.isHermitian
  have h1 := Shared.mul_transpose Ω hE
  have h2 : Ω.Bᴴ * E = Eᵀ * Ω.Bᴴ := by
    have e := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH, Matrix.transpose_conjTranspose]
      at e
    rw [e, LinAlg.transpose_eq_map_star hH]
  show E * (Ω.B * Ω.Bᴴ) = Ω.B * Ω.Bᴴ * E
  rw [← mul_assoc, h1, mul_assoc, mul_assoc, h2]

/-- A Hermitian projector `P` with `P B = B Pᵀ` is a shared answer. -/
theorem shared_of_proj {P : Matrix (Fin n) (Fin n) ℂ} (hH : Pᴴ = P) (hP : P * P = P)
    (hB : P * Ω.B = Ω.B * Pᵀ) : Ω.Shared P := by
  have hT : Pᵀ * Pᵀ = Pᵀ := by rw [← Matrix.transpose_mul, hP]
  refine ⟨isEffect_of_proj hH hP, ?_, ?_⟩
  · have h0 : Ω.Bᴴ * P * Ω.B * (1 - P)ᵀ = 0 := by
      rw [mul_assoc Ω.Bᴴ P Ω.B, hB, Matrix.transpose_sub, Matrix.transpose_one, mul_assoc,
        mul_assoc, mul_sub, mul_one, hT, sub_self, mul_zero, mul_zero]
    show (Ω.Bᴴ * P * Ω.B * (1 - P)ᵀ).trace.re = 0
    rw [h0, Matrix.trace_zero, Complex.zero_re]
  · have h0 : Ω.Bᴴ * (1 - P) * Ω.B * Pᵀ = 0 := by
      rw [mul_assoc Ω.Bᴴ (1 - P) Ω.B, sub_mul, one_mul, hB, mul_assoc, sub_mul,
        mul_assoc Ω.B Pᵀ Pᵀ, hT, sub_self, mul_zero]
    show (Ω.Bᴴ * (1 - P) * Ω.B * Pᵀ).trace.re = 0
    rw [h0, Matrix.trace_zero, Complex.zero_re]

/-- The answer `1 - E` of a shared answer `E` is shared. -/
theorem Shared.one_sub {E : Matrix (Fin n) (Fin n) ℂ} (hE : Ω.Shared E) : Ω.Shared (1 - E) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hE
  refine ⟨⟨h1, ?_⟩, ?_, ?_⟩
  · rw [sub_sub_cancel]; exact h0
  · rw [sub_sub_cancel]; exact h3
  · rw [sub_sub_cancel]; exact h2

/-- On full support a shared answer is a projector. -/
theorem Shared.isProjector {E : Matrix (Fin n) (Fin n) ℂ} (hE : Ω.Shared E) (hB : Ω.B.det ≠ 0) :
    E * E = E := by
  have k1 : E * Ω.B * (1 - E)ᵀ = 0 := Ω.mul_mul_transpose_eq_zero hE.1.1 hE.1.2 hE.2.1
  rw [Shared.mul_transpose Ω hE, mul_assoc] at k1
  have hU : IsUnit Ω.B.det := isUnit_iff_ne_zero.2 hB
  have k2 : Eᵀ * (1 - E)ᵀ = 0 := by
    calc Eᵀ * (1 - E)ᵀ = Ω.B⁻¹ * (Ω.B * (Eᵀ * (1 - E)ᵀ)) :=
          (Matrix.nonsing_inv_mul_cancel_left (A := Ω.B) (B := Eᵀ * (1 - E)ᵀ) hU).symm
      _ = 0 := by rw [k1, Matrix.mul_zero]
  have k3 : (1 - E) * E = 0 := by
    have e := congrArg Matrix.transpose k2
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.transpose_zero] at e
  rw [sub_mul, one_mul, sub_eq_zero] at k3
  exact k3.symm

/-- A shared answer moves the vector `B ȳ` as it moves `y`. -/
theorem shared_theta {R : Matrix (Fin n) (Fin n) ℂ} (hRB : R * Ω.B = Ω.B * Rᵀ) (hRH : Rᴴ = R)
    (y : Fin n → ℂ) : R *ᵥ (Ω.B *ᵥ star y) = Ω.B *ᵥ star (R *ᵥ y) := by
  rw [Matrix.mulVec_mulVec, hRB, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    Matrix.star_mulVec, hRH]

theorem inner_theta_eq (x y : Fin n → ℂ) :
    star (Ω.B *ᵥ star x) ⬝ᵥ y = x ⬝ᵥ (Ω.Bᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec, star_star, Matrix.dotProduct_mulVec]

/-- For an antisymmetric matrix of coefficients, `⟨B x̄, x⟩ = 0`. -/
theorem inner_theta_self (hT : Ω.Bᵀ = -Ω.B) (x : Fin n → ℂ) :
    star (Ω.B *ᵥ star x) ⬝ᵥ x = 0 := by
  have h : Ω.Bᴴᵀ = -Ω.Bᴴ := by
    rw [← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, hT,
      Matrix.conjTranspose_neg]
  rw [Ω.inner_theta_eq]
  exact (Problem.OneSpace.quad_eq_zero_iff Ω.Bᴴ).2 h x

theorem marginal_herm : (Ω.B * Ω.Bᴴ)ᴴ = Ω.B * Ω.Bᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- `Dᵀ x̄ = t x̄` for an eigenvector `x` of the marginal `D` with a real eigenvalue `t`. -/
theorem transpose_marginal_mulVec {x : Fin n → ℂ} {t : ℝ}
    (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) :
    (Ω.B * Ω.Bᴴ)ᵀ *ᵥ star x = (t : ℂ) • star x := by
  rw [Matrix.mulVec_transpose, ← Ω.marginal_herm, ← Matrix.star_mulVec, hx,
    LinAlg.star_real_smul]

/-- For `Bᵀ = ±B` the transposed marginal is `Bᴴ B`. -/
theorem transpose_marginal (hT : Ω.Bᵀ = Ω.B ∨ Ω.Bᵀ = -Ω.B) : (Ω.B * Ω.Bᴴ)ᵀ = Ω.Bᴴ * Ω.B := by
  rw [Matrix.transpose_mul, ← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  rcases hT with hT | hT
  · rw [hT]
  · rw [hT, Matrix.conjTranspose_neg, neg_mul_neg]

/-- For `Bᵀ = ±B` the marginal intertwines `B`: `D B = B Dᵀ`. -/
theorem marginal_mul_coeff (hT : Ω.Bᵀ = Ω.B ∨ Ω.Bᵀ = -Ω.B) :
    (Ω.B * Ω.Bᴴ) * Ω.B = Ω.B * (Ω.B * Ω.Bᴴ)ᵀ := by
  rw [Ω.transpose_marginal hT, mul_assoc]

/-- The marginal maps `B x̄` as it maps `x`. -/
theorem marginal_theta (hT : Ω.Bᵀ = Ω.B ∨ Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} {t : ℝ}
    (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) :
    (Ω.B * Ω.Bᴴ) *ᵥ (Ω.B *ᵥ star x) = (t : ℂ) • (Ω.B *ᵥ star x) := by
  rw [Matrix.mulVec_mulVec, Ω.marginal_mul_coeff hT, ← Matrix.mulVec_mulVec,
    Ω.transpose_marginal_mulVec hx, Matrix.mulVec_smul]

theorem theta_theta_of_symm (hT : Ω.Bᵀ = Ω.B) (x : Fin n → ℂ) :
    Ω.B *ᵥ star (Ω.B *ᵥ star x) = (Ω.B * Ω.Bᴴ) *ᵥ x := by
  rw [LinAlg.star_mulVec_star, ← Matrix.transpose_conjTranspose, hT, Matrix.mulVec_mulVec]

theorem theta_theta_of_antisymm (hT : Ω.Bᵀ = -Ω.B) (x : Fin n → ℂ) :
    Ω.B *ᵥ star (Ω.B *ᵥ star x) = -((Ω.B * Ω.Bᴴ) *ᵥ x) := by
  rw [LinAlg.star_mulVec_star, ← Matrix.transpose_conjTranspose, hT, Matrix.conjTranspose_neg,
    Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]

/-- `‖B x̄‖² = t` for a unit eigenvector `x` of the marginal, `B` antisymmetric. -/
theorem norm_theta (hT : Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} (hxu : star x ⬝ᵥ x = 1) {t : ℝ}
    (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) :
    star (Ω.B *ᵥ star x) ⬝ᵥ (Ω.B *ᵥ star x) = (t : ℂ) := by
  rw [Ω.inner_theta_eq, Matrix.mulVec_mulVec, ← Ω.transpose_marginal (Or.inr hT),
    Ω.transpose_marginal_mulVec hx, dotProduct_smul, smul_eq_mul, dotProduct_comm, hxu, mul_one]

/-- Inside every nonzero Hermitian projector commuting with the marginal there is a unit eigenvector
of the marginal with a nonzero real eigenvalue. -/
theorem exists_eigenvector_mem (hB : Ω.B.det ≠ 0) {R : Matrix (Fin n) (Fin n) ℂ}
    (hRH : Rᴴ = R) (hRR : R * R = R) (hDR : R * (Ω.B * Ω.Bᴴ) = (Ω.B * Ω.Bᴴ) * R)
    (hR0 : R ≠ 0) :
    ∃ x : Fin n → ℂ, star x ⬝ᵥ x = 1 ∧ R *ᵥ x = x ∧
      ∃ t : ℝ, t ≠ 0 ∧ (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x := by
  have hMH : ((Ω.B * Ω.Bᴴ) * R).IsHermitian := by
    show ((Ω.B * Ω.Bᴴ) * R)ᴴ = (Ω.B * Ω.Bᴴ) * R
    rw [Matrix.conjTranspose_mul, hRH, Ω.marginal_herm, hDR]
  have hdet : (Ω.B * Ω.Bᴴ).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero hB (star_ne_zero.2 hB)
  have hM0 : (Ω.B * Ω.Bᴴ) * R ≠ 0 := by
    intro h0
    apply hR0
    have hU : IsUnit (Ω.B * Ω.Bᴴ).det := isUnit_iff_ne_zero.2 hdet
    calc R = (Ω.B * Ω.Bᴴ)⁻¹ * ((Ω.B * Ω.Bᴴ) * R) :=
          (Matrix.nonsing_inv_mul_cancel_left (A := Ω.B * Ω.Bᴴ) (B := R) hU).symm
      _ = 0 := by rw [h0, Matrix.mul_zero]
  obtain ⟨v, t, ht, hv0, hv⟩ := hMH.exists_eigenvector_of_ne_zero hM0
  have hv' : ((Ω.B * Ω.Bᴴ) * R) *ᵥ v = (t : ℂ) • v := by
    rw [hv]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have hRv : R *ᵥ v = v := by
    have e : v = R *ᵥ (((t : ℂ)⁻¹) • ((Ω.B * Ω.Bᴴ) *ᵥ v)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hDR, hv', smul_smul, inv_mul_cancel₀ htc,
        one_smul]
    rw [e, Matrix.mulVec_mulVec, hRR]
  have hDv : (Ω.B * Ω.Bᴴ) *ᵥ v = (t : ℂ) • v := by
    calc (Ω.B * Ω.Bᴴ) *ᵥ v = (Ω.B * Ω.Bᴴ) *ᵥ (R *ᵥ v) := by rw [hRv]
      _ = (t : ℂ) • v := by rw [Matrix.mulVec_mulVec, hv']
  obtain ⟨c, -, hcu⟩ := Problem.OneSpace.exists_unit_smul v hv0
  refine ⟨(c : ℂ) • v, hcu, ?_, t, ht, ?_⟩
  · rw [Matrix.mulVec_smul, hRv]
  · rw [Matrix.mulVec_smul, hDv, smul_comm]

/-- The smallest shared measurement requires the state of one system to have full support. -/
theorem det_ne_zero_of_smallest (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) :
    Ω.B.det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (show Ω.Bᴴ.det = 0 by rw [Matrix.det_conjTranspose, hdet, star_zero])
  obtain ⟨c, -, hcu⟩ := Problem.OneSpace.exists_unit_smul w hw0
  obtain ⟨v, hvu, hBv⟩ : ∃ v : Fin n → ℂ, star v ⬝ᵥ v = 1 ∧ Ω.Bᴴ *ᵥ v = 0 :=
    ⟨(c : ℂ) • w, hcu, by rw [Matrix.mulVec_smul, hw, smul_zero]⟩
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hvu
    exact zero_ne_one hvu
  have hBTv : Ω.Bᵀ *ᵥ star v = 0 := by
    have e : star (Ω.Bᴴ *ᵥ v) = Ω.Bᵀ *ᵥ star v := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_transpose]
    rw [← e, hBv, star_zero]
  have hBv' : Ω.B *ᵥ star v = 0 := by
    rcases Ω.transpose_eq_or_neg hrec with hT | hT
    · rw [hT] at hBTv
      exact hBTv
    · rw [hT, Matrix.neg_mulVec, neg_eq_zero] at hBTv
      exact hBTv
  obtain ⟨R, hR, -, hRv⟩ := hmin v hvu
  have hRvv : R *ᵥ v = v := LinAlg.mulVec_eq_of_form_one hR.1.1.2 hvu hRv
  -- the answer `P = ½ v v†`
  obtain ⟨P, hPdef⟩ : ∃ P : Matrix (Fin n) (Fin n) ℂ,
      P = ((1 / 2 : ℝ) : ℂ) • vecMulVec v (star v) := ⟨_, rfl⟩
  have hP0 : P.PosSemidef := by
    rw [hPdef]
    exact (Matrix.posSemidef_vecMulVec_self_star v).smul
      (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hPP : P + P = vecMulVec v (star v) := by
    rw [hPdef, ← add_smul, ← Complex.ofReal_add]
    norm_num
  have hBP : Ω.Bᴴ * P = 0 := by
    rw [hPdef, Matrix.mul_smul, Matrix.mul_vecMulVec, hBv, Matrix.zero_vecMulVec, smul_zero]
  have hBPT : Ω.B * Pᵀ = 0 := by
    rw [hPdef, Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.mul_smul,
      Matrix.mul_vecMulVec, hBv', Matrix.zero_vecMulVec, smul_zero]
  have hPsh : Ω.Shared P := by
    refine ⟨⟨hP0, ?_⟩, ?_, ?_⟩
    · have e : (1 : Matrix (Fin n) (Fin n) ℂ) - P = (1 - vecMulVec v (star v)) + P := by
        rw [← hPP]; abel
      rw [e]
      exact (isEffect_vecMulVec hvu).2.add hP0
    · show (Ω.Bᴴ * P * Ω.B * (1 - P)ᵀ).trace.re = 0
      rw [hBP, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    · show (Ω.Bᴴ * (1 - P) * Ω.B * Pᵀ).trace.re = 0
      rw [mul_assoc (Ω.Bᴴ * (1 - P)) Ω.B Pᵀ, hBPT, Matrix.mul_zero, Matrix.trace_zero,
        Complex.zero_re]
  have hsub : (R - P).PosSemidef := by
    have e : R - P = (R - vecMulVec v (star v)) + P := by rw [← hPP]; abel
    rw [e]
    exact (LinAlg.sub_vecMulVec_posSemidef hR.1.1.1 hvu hRvv).add hP0
  have hPv : P *ᵥ v = ((1 / 2 : ℝ) : ℂ) • v := by
    rw [hPdef, Matrix.smul_mulVec, LinAlg.vecMulVec_mulVec, hvu, one_smul]
  have hhalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  rcases hR.2.2 P hPsh hsub with h0 | h0
  · rw [h0, Matrix.zero_mulVec] at hPv
    exact hv0 ((smul_eq_zero.1 hPv.symm).resolve_left hhalf)
  · rw [h0, hRvv] at hPv
    have e : (((1 / 2 : ℝ) : ℂ) - 1) • v = 0 := by rw [sub_smul, one_smul, ← hPv, sub_self]
    have h1 : ((1 / 2 : ℝ) : ℂ) - 1 ≠ 0 := by norm_num
    exact hv0 ((smul_eq_zero.1 e).resolve_left h1)

/-! ### A symmetric matrix of coefficients is impossible -/

/-- For a symmetric matrix of coefficients and full support, every indivisible answer is the projector
on one state. -/
theorem rankOne_of_symm (hB : Ω.B.det ≠ 0) (hT : Ω.Bᵀ = Ω.B) {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : Ω.Indivisible R) : ∃ z : Fin n → ℂ, star z ⬝ᵥ z = 1 ∧ R = vecMulVec z (star z) := by
  have hRH : Rᴴ = R := hR.1.1.1.isHermitian
  have hRR : R * R = R := Shared.isProjector Ω hR.1 hB
  have hRB : R * Ω.B = Ω.B * Rᵀ := Shared.mul_transpose Ω hR.1
  obtain ⟨x, hxu, hRx, t, -, hx⟩ :=
    Ω.exists_eigenvector_mem hB hRH hRR (Shared.commute_marginal Ω hR.1) hR.2.1
  have ht0 : 0 ≤ t := by
    have h := (Matrix.posSemidef_self_mul_conjTranspose Ω.B).dotProduct_mulVec_nonneg x
    rw [hx, dotProduct_smul, smul_eq_mul, hxu, mul_one] at h
    exact Complex.zero_le_real.1 h
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hxu
    exact zero_ne_one hxu
  -- a vector `z` in the range of `R` with `B z̄ = √t z`
  obtain ⟨z, hz0, hRz, hθz⟩ : ∃ z : Fin n → ℂ, z ≠ 0 ∧ R *ᵥ z = z ∧
      Ω.B *ᵥ star z = ((Real.sqrt t : ℝ) : ℂ) • z := by
    by_cases hz : ((Real.sqrt t : ℝ) : ℂ) • x + Ω.B *ᵥ star x = 0
    · have hθ : Ω.B *ᵥ star x = -(((Real.sqrt t : ℝ) : ℂ) • x) := by
        rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
        exact hz
      refine ⟨Complex.I • x, smul_ne_zero Complex.I_ne_zero hx0, ?_, ?_⟩
      · rw [Matrix.mulVec_smul, hRx]
      · rw [star_smul, Matrix.mulVec_smul, hθ,
          show star Complex.I = -Complex.I from Complex.conj_I, neg_smul_neg, smul_comm]
    · refine ⟨_, hz, ?_, ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hRx, Ω.shared_theta hRB hRH, hRx]
      · rw [star_add, Matrix.mulVec_add, LinAlg.star_real_smul, Matrix.mulVec_smul,
          Ω.theta_theta_of_symm hT, hx, smul_add, smul_smul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt ht0, add_comm]
  obtain ⟨c, -, hcu⟩ := Problem.OneSpace.exists_unit_smul z hz0
  obtain ⟨w, hwu, hRw, hθw⟩ : ∃ w : Fin n → ℂ, star w ⬝ᵥ w = 1 ∧ R *ᵥ w = w ∧
      Ω.B *ᵥ star w = ((Real.sqrt t : ℝ) : ℂ) • w :=
    ⟨(c : ℂ) • z, hcu, by rw [Matrix.mulVec_smul, hRz],
      by rw [LinAlg.star_real_smul, Matrix.mulVec_smul, hθz, smul_comm]⟩
  refine ⟨w, hwu, ?_⟩
  have hPH : (vecMulVec w (star w))ᴴ = vecMulVec w (star w) := by
    rw [Matrix.conjTranspose_vecMulVec, star_star]
  have hPP : vecMulVec w (star w) * vecMulVec w (star w) = vecMulVec w (star w) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hwu, one_smul]
  have hPB : vecMulVec w (star w) * Ω.B = Ω.B * (vecMulVec w (star w))ᵀ := by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hT, hθw, Matrix.transpose_vecMulVec,
      Matrix.mul_vecMulVec, hθw, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]
  rcases hR.2.2 _ (Ω.shared_of_proj hPH hPP hPB)
      (LinAlg.sub_vecMulVec_posSemidef hR.1.1.1 hwu hRw) with h0 | h0
  · exfalso
    have e : vecMulVec w (star w) *ᵥ w = w := by
      rw [LinAlg.vecMulVec_mulVec, hwu, one_smul]
    rw [h0, Matrix.zero_mulVec] at e
    rw [← e, dotProduct_zero] at hwu
    exact zero_ne_one hwu
  · exact h0.symm

/-- For a symmetric matrix of coefficients every state is mapped by `w ↦ B w̄` to a multiple of itself.
-/
theorem theta_eigen_of_symm (hB : Ω.B.det ≠ 0) (hT : Ω.Bᵀ = Ω.B)
    (hmin : Ω.SmallestSharedMeasurement) (v : Fin n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∃ μ : ℂ, Ω.B *ᵥ star v = μ • v := by
  obtain ⟨R, hR, -, hRv⟩ := hmin v hv
  have hRvv : R *ᵥ v = v := LinAlg.mulVec_eq_of_form_one hR.1.1.2 hv hRv
  have hRθ : R *ᵥ (Ω.B *ᵥ star v) = Ω.B *ᵥ star v := by
    rw [Ω.shared_theta (Shared.mul_transpose Ω hR.1) hR.1.1.1.isHermitian, hRvv]
  obtain ⟨z, -, hRz⟩ := Ω.rankOne_of_symm hB hT hR
  rw [hRz, LinAlg.vecMulVec_mulVec] at hRvv hRθ
  have h0 : star z ⬝ᵥ v ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hRvv
    rw [← hRvv, dotProduct_zero] at hv
    exact zero_ne_one hv
  refine ⟨(star z ⬝ᵥ (Ω.B *ᵥ star v)) / (star z ⬝ᵥ v), ?_⟩
  calc Ω.B *ᵥ star v = (star z ⬝ᵥ (Ω.B *ᵥ star v)) • z := hRθ.symm
    _ = ((star z ⬝ᵥ (Ω.B *ᵥ star v)) / (star z ⬝ᵥ v)) • ((star z ⬝ᵥ v) • z) := by
        rw [smul_smul, div_mul_cancel₀ _ h0]
    _ = ((star z ⬝ᵥ (Ω.B *ᵥ star v)) / (star z ⬝ᵥ v)) • v := by rw [hRvv]

/-- For a symmetric matrix of coefficients the smallest shared measurement forces `n = 2`. -/
theorem eq_two_of_symm (hB : Ω.B.det ≠ 0) (hT : Ω.Bᵀ = Ω.B)
    (hmin : Ω.SmallestSharedMeasurement) : n = 2 := by
  obtain ⟨R, hR, hR1, -⟩ :=
    hmin (Pi.single ⟨0, Ω.pos_n⟩ 1) (Problem.OneSpace.isUnitVec_single _)
  obtain ⟨z, hz, hRz⟩ := Ω.rankOne_of_symm hB hT hR
  obtain ⟨z', hz', hRz'⟩ := Ω.rankOne_of_symm hB hT hR1
  have h := congrArg Matrix.trace (sub_add_cancel (1 : Matrix (Fin n) (Fin n) ℂ) R)
  rw [Matrix.trace_add, hRz', hRz, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm z', dotProduct_comm z, hz, hz', Matrix.trace_one, Fintype.card_fin] at h
  have h2 : (n : ℂ) = 2 := by rw [← h]; norm_num
  exact_mod_cast h2

/-- A reciprocal pair with the smallest shared measurement does not have a symmetric matrix of
coefficients. -/
theorem not_symm (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) (hT : Ω.Bᵀ = Ω.B) :
    False := by
  have hB := Ω.det_ne_zero_of_smallest hrec hmin
  have hθ : ∀ v : Fin n → ℂ, v ≠ 0 → ∃ μ : ℂ, Ω.B *ᵥ star v = μ • v := by
    intro v hv0
    obtain ⟨c, hc, hcu⟩ := Problem.OneSpace.exists_unit_smul v hv0
    obtain ⟨μ, hμ⟩ := Ω.theta_eigen_of_symm hB hT hmin ((c : ℂ) • v) hcu
    refine ⟨μ, ?_⟩
    rw [LinAlg.star_real_smul, Matrix.mulVec_smul, smul_comm μ] at hμ
    exact LinAlg.smul_cancel (Complex.ofReal_ne_zero.2 hc.ne') hμ
  have hn : n = 2 := Ω.eq_two_of_symm hB hT hmin
  obtain ⟨i0, i1, hi⟩ : ∃ i0 i1 : Fin n, i0 ≠ i1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hsi : ∀ i : Fin n,
      star (Pi.single i (1 : ℂ) : Fin n → ℂ) = (Pi.single i (1 : ℂ) : Fin n → ℂ) := fun i => by
    rw [← Pi.single_star, star_one]
  have he0 : (Pi.single i0 (1 : ℂ) : Fin n → ℂ) ≠ 0 := fun h0 => by
    simpa using congrFun h0 i0
  have he1 : (Pi.single i1 (1 : ℂ) : Fin n → ℂ) ≠ 0 := fun h0 => by
    simpa using congrFun h0 i1
  have he01 : (Pi.single i0 (1 : ℂ) + Pi.single i1 1 : Fin n → ℂ) ≠ 0 := fun h0 => by
    have e := congrFun h0 i0
    simp [hi] at e
  have he0I : (Pi.single i0 (1 : ℂ) + Complex.I • Pi.single i1 1 : Fin n → ℂ) ≠ 0 := fun h0 => by
    have e := congrFun h0 i0
    simp [hi] at e
  obtain ⟨μa, hμa⟩ := hθ _ he0
  obtain ⟨μb, hμb⟩ := hθ _ he1
  obtain ⟨μ, hμ⟩ := hθ _ he01
  obtain ⟨μ', hμ'⟩ := hθ _ he0I
  rw [star_add, Matrix.mulVec_add, hμa, hμb] at hμ
  rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hμa, hμb,
    show star Complex.I = -Complex.I from Complex.conj_I] at hμ'
  have e1 := congrFun hμ i0
  have e2 := congrFun hμ i1
  have e3 := congrFun hμ' i0
  have e4 := congrFun hμ' i1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi.symm] at e1 e2 e3 e4
  have hμa0 : μa = 0 := by
    linear_combination (1 / 2 : ℂ) * (e1 - e2 + e3 + Complex.I * e4 + (μb + μ') * Complex.I_mul_I)
  rw [hμa0, zero_smul, hsi] at hμa
  exact hB (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, he0, hμa⟩)

/-- A reciprocal pair with the smallest shared measurement has an antisymmetric matrix of
coefficients. -/
theorem transpose_eq_neg (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) :
    Ω.Bᵀ = -Ω.B :=
  (Ω.transpose_eq_or_neg hrec).resolve_left (Ω.not_symm hrec hmin)

/-! ### The plane of a state and its partner -/

/-- The projector on the plane of `x` and `B x̄`, for a unit eigenvector `x` of the marginal with the
eigenvalue `t`. -/
noncomputable def planeProj (t : ℝ) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  vecMulVec x (star x) + ((t⁻¹ : ℝ) : ℂ) • vecMulVec (Ω.B *ᵥ star x) (star (Ω.B *ᵥ star x))

theorem planeProj_mulVec (t : ℝ) (x w : Fin n → ℂ) :
    Ω.planeProj t x *ᵥ w = (star x ⬝ᵥ w) • x +
      ((t⁻¹ : ℝ) : ℂ) • ((star (Ω.B *ᵥ star x) ⬝ᵥ w) • (Ω.B *ᵥ star x)) := by
  rw [planeProj, Matrix.add_mulVec, Matrix.smul_mulVec, LinAlg.vecMulVec_mulVec,
    LinAlg.vecMulVec_mulVec]

theorem planeProj_herm (t : ℝ) (x : Fin n → ℂ) : (Ω.planeProj t x)ᴴ = Ω.planeProj t x := by
  rw [planeProj, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_vecMulVec, Matrix.conjTranspose_vecMulVec, star_star, star_star,
    show star ((t⁻¹ : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal _]

theorem planeProj_x (hT : Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} (hxu : star x ⬝ᵥ x = 1) (t : ℝ) :
    Ω.planeProj t x *ᵥ x = x := by
  rw [Ω.planeProj_mulVec, hxu, Ω.inner_theta_self hT, one_smul, zero_smul, smul_zero, add_zero]

theorem planeProj_y (hT : Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} (hxu : star x ⬝ᵥ x = 1) {t : ℝ}
    (ht : t ≠ 0) (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) :
    Ω.planeProj t x *ᵥ (Ω.B *ᵥ star x) = Ω.B *ᵥ star x := by
  have hxy : star x ⬝ᵥ (Ω.B *ᵥ star x) = 0 := by
    rw [star_dotProduct (v := x) (w := Ω.B *ᵥ star x), Ω.inner_theta_self hT, star_zero]
  have hst : ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ ht, Complex.ofReal_one]
  rw [Ω.planeProj_mulVec, hxy, Ω.norm_theta hT hxu hx, zero_smul, zero_add, smul_smul, hst,
    one_smul]

theorem planeProj_idem (hT : Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} (hxu : star x ⬝ᵥ x = 1) {t : ℝ}
    (ht : t ≠ 0) (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) :
    Ω.planeProj t x * Ω.planeProj t x = Ω.planeProj t x := by
  refine Matrix.ext_iff_mulVec.2 fun w => ?_
  rw [← Matrix.mulVec_mulVec, Ω.planeProj_mulVec t x w, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Ω.planeProj_x hT hxu t, Ω.planeProj_y hT hxu ht hx]

theorem planeProj_mul_coeff (hT : Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} {t : ℝ} (ht : t ≠ 0)
    (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) :
    Ω.planeProj t x * Ω.B = Ω.B * (Ω.planeProj t x)ᵀ := by
  have hst : ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ ht, Complex.ofReal_one]
  have h1 : star x ᵥ* Ω.B = -(Ω.B *ᵥ star x) := by
    rw [← Matrix.mulVec_transpose, hT, Matrix.neg_mulVec]
  have h3 : Ω.B *ᵥ star (Ω.B *ᵥ star x) = -((t : ℂ) • x) := by
    rw [Ω.theta_theta_of_antisymm hT, hx]
  have h2 : star (Ω.B *ᵥ star x) ᵥ* Ω.B = (t : ℂ) • x := by
    rw [← Matrix.mulVec_transpose, hT, Matrix.neg_mulVec, h3, neg_neg]
  rw [planeProj, add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, h1, h2,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec, mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec,
    Matrix.mul_vecMulVec, h3]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination ((Ω.B *ᵥ star x) i * x j + x i * (Ω.B *ᵥ star x) j) * hst

theorem planeProj_shared (hT : Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} (hxu : star x ⬝ᵥ x = 1) {t : ℝ}
    (ht : t ≠ 0) (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) : Ω.Shared (Ω.planeProj t x) :=
  Ω.shared_of_proj (Ω.planeProj_herm t x) (Ω.planeProj_idem hT hxu ht hx)
    (Ω.planeProj_mul_coeff hT ht hx)

theorem planeProj_le {x : Fin n → ℂ} (t : ℝ) {R : Matrix (Fin n) (Fin n) ℂ} (hRH : Rᴴ = R)
    (hRB : R * Ω.B = Ω.B * Rᵀ) (hRx : R *ᵥ x = x) : R * Ω.planeProj t x = Ω.planeProj t x := by
  have hRy : R *ᵥ (Ω.B *ᵥ star x) = Ω.B *ᵥ star x := by rw [Ω.shared_theta hRB hRH, hRx]
  rw [planeProj, mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hRx, hRy]

theorem planeProj_marginal (hT : Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} {t : ℝ}
    (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) :
    (Ω.B * Ω.Bᴴ) * Ω.planeProj t x = (t : ℂ) • Ω.planeProj t x := by
  rw [planeProj, mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hx,
    Ω.marginal_theta (Or.inr hT) hx, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec, smul_add,
    smul_comm (t : ℂ) ((t⁻¹ : ℝ) : ℂ)]

theorem planeProj_trace (hT : Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} (hxu : star x ⬝ᵥ x = 1) {t : ℝ}
    (ht : t ≠ 0) (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) : (Ω.planeProj t x).trace = 2 := by
  have hst : ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ ht, Complex.ofReal_one]
  rw [planeProj, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm x, dotProduct_comm (Ω.B *ᵥ star x), hxu,
    Ω.norm_theta hT hxu hx, smul_eq_mul, hst]
  norm_num

theorem planeProj_ne_zero (hT : Ω.Bᵀ = -Ω.B) {x : Fin n → ℂ} (hxu : star x ⬝ᵥ x = 1) (t : ℝ) :
    Ω.planeProj t x ≠ 0 := by
  intro h0
  have e := Ω.planeProj_x hT hxu t
  rw [h0, Matrix.zero_mulVec] at e
  rw [← e, dotProduct_zero] at hxu
  exact zero_ne_one hxu

/-- For an antisymmetric matrix of coefficients and full support, an indivisible answer that fixes a
unit eigenvector `x` of the marginal is the projector on the plane of `x` and `B x̄`. -/
theorem indivisible_eq_planeProj (hB : Ω.B.det ≠ 0) (hT : Ω.Bᵀ = -Ω.B)
    {R : Matrix (Fin n) (Fin n) ℂ} (hR : Ω.Indivisible R) {x : Fin n → ℂ}
    (hxu : star x ⬝ᵥ x = 1) {t : ℝ} (ht : t ≠ 0) (hx : (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x)
    (hRx : R *ᵥ x = x) : R = Ω.planeProj t x := by
  have hRH : Rᴴ = R := hR.1.1.1.isHermitian
  have hRR : R * R = R := Shared.isProjector Ω hR.1 hB
  have hRB : R * Ω.B = Ω.B * Rᵀ := Shared.mul_transpose Ω hR.1
  have hle := Ω.planeProj_le t hRH hRB hRx
  have hsub := LinAlg.sub_proj_posSemidef hRH hRR (Ω.planeProj_herm t x)
    (Ω.planeProj_idem hT hxu ht hx) hle
  rcases hR.2.2 _ (Ω.planeProj_shared hT hxu ht hx) hsub with h | h
  · exact absurd h (Ω.planeProj_ne_zero hT hxu t)
  · exact h.symm

/-- For an antisymmetric matrix of coefficients and a marginal `t • 1`, every shared answer of trace
two is indivisible. -/
theorem indivisible_of_trace_two (hB : Ω.B.det ≠ 0) (hT : Ω.Bᵀ = -Ω.B) {t : ℝ} (ht : t ≠ 0)
    (hD : ∀ x : Fin n → ℂ, (Ω.B * Ω.Bᴴ) *ᵥ x = (t : ℂ) • x) {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : Ω.Shared R) (htr : R.trace = 2) : Ω.Indivisible R := by
  have hRH : Rᴴ = R := hR.1.1.isHermitian
  have hRR : R * R = R := Shared.isProjector Ω hR hB
  have hRB : R * Ω.B = Ω.B * Rᵀ := Shared.mul_transpose Ω hR
  refine ⟨hR, ?_, ?_⟩
  · intro h0
    rw [h0, Matrix.trace_zero] at htr
    norm_num at htr
  · intro P hP hRP
    have hPH : Pᴴ = P := hP.1.1.isHermitian
    have hPP : P * P = P := Shared.isProjector Ω hP hB
    have hPB : P * Ω.B = Ω.B * Pᵀ := Shared.mul_transpose Ω hP
    have hle : R * P = P := LinAlg.mul_eq_of_sub_posSemidef hRH hRR hPH hP.1.1 hRP
    by_cases hP0 : P = 0
    · exact Or.inl hP0
    · right
      obtain ⟨x, hxu, hPx⟩ := LinAlg.exists_unit_fixed hPP hP0
      have hRx : R *ᵥ x = x := by rw [← hPx, Matrix.mulVec_mulVec, hle]
      have hPPx : P * Ω.planeProj t x = Ω.planeProj t x := Ω.planeProj_le t hPH hPB hPx
      have hRPx : R * Ω.planeProj t x = Ω.planeProj t x := Ω.planeProj_le t hRH hRB hRx
      have hsub := LinAlg.sub_proj_posSemidef hRH hRR (Ω.planeProj_herm t x)
        (Ω.planeProj_idem hT hxu ht (hD x)) hRPx
      have htr0 : (R - Ω.planeProj t x).trace = 0 := by
        rw [Matrix.trace_sub, htr, Ω.planeProj_trace hT hxu ht (hD x), sub_self]
      have hRe : R = Ω.planeProj t x := sub_eq_zero.1 (hsub.trace_eq_zero_iff.1 htr0)
      have hPR : P * R = P := by
        have e := congrArg Matrix.conjTranspose hle
        rwa [Matrix.conjTranspose_mul, hRH, hPH] at e
      rw [← hRe] at hPPx
      exact hPR.symm.trans hPPx

/-- With the smallest shared measurement each system alone is in the uniform state. -/
theorem marginal_uniform (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) :
    Ω.B * Ω.Bᴴ = (1 / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hB := Ω.det_ne_zero_of_smallest hrec hmin
  have hT := Ω.transpose_eq_neg hrec hmin
  have heig : ∀ v : Fin n → ℂ, v ≠ 0 → ∃ t : ℂ, (Ω.B * Ω.Bᴴ) *ᵥ v = t • v := by
    intro v hv0
    obtain ⟨c, hc, hcu⟩ := Problem.OneSpace.exists_unit_smul v hv0
    obtain ⟨R, hR, -, hRv⟩ := hmin ((c : ℂ) • v) hcu
    have hRvv : R *ᵥ ((c : ℂ) • v) = (c : ℂ) • v :=
      LinAlg.mulVec_eq_of_form_one hR.1.1.2 hcu hRv
    obtain ⟨x, hxu, hRx, t, ht, hx⟩ := Ω.exists_eigenvector_mem hB hR.1.1.1.isHermitian
      (Shared.isProjector Ω hR.1 hB) (Shared.commute_marginal Ω hR.1) hR.2.1
    have hRP := Ω.indivisible_eq_planeProj hB hT hR hxu ht hx hRx
    have hDR : (Ω.B * Ω.Bᴴ) * R = (t : ℂ) • R := by
      rw [hRP]
      exact Ω.planeProj_marginal hT hx
    have h1 : (Ω.B * Ω.Bᴴ) *ᵥ ((c : ℂ) • v) = (t : ℂ) • ((c : ℂ) • v) := by
      calc (Ω.B * Ω.Bᴴ) *ᵥ ((c : ℂ) • v) = (Ω.B * Ω.Bᴴ) *ᵥ (R *ᵥ ((c : ℂ) • v)) := by
            rw [hRvv]
        _ = ((Ω.B * Ω.Bᴴ) * R) *ᵥ ((c : ℂ) • v) := by rw [Matrix.mulVec_mulVec]
        _ = (t : ℂ) • (R *ᵥ ((c : ℂ) • v)) := by rw [hDR, Matrix.smul_mulVec]
        _ = (t : ℂ) • ((c : ℂ) • v) := by rw [hRvv]
    refine ⟨(t : ℂ), ?_⟩
    rw [Matrix.mulVec_smul, smul_comm] at h1
    exact LinAlg.smul_cancel (Complex.ofReal_ne_zero.2 hc.ne') h1
  have hn0 := Ω.pos_n
  have hD := LinAlg.eq_smul_one_of_eigen heig ⟨0, hn0⟩
  have htr := Ω.normalized
  rw [hD, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
  rw [hD]
  congr 1
  rw [eq_div_iff hnC]
  exact htr

/-- With the smallest shared measurement each system has four amplitudes. -/
theorem n_eq_four (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) : n = 4 := by
  have hB := Ω.det_ne_zero_of_smallest hrec hmin
  have hT := Ω.transpose_eq_neg hrec hmin
  have hn0 := Ω.pos_n
  have hD := Ω.marginal_uniform hrec hmin
  have hc0 : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 hn0.ne')
  have hDx : ∀ x : Fin n → ℂ, (Ω.B * Ω.Bᴴ) *ᵥ x = ((1 / (n : ℝ) : ℝ) : ℂ) • x := by
    intro x
    rw [hD, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
  obtain ⟨R, hR, hR1, hRv⟩ :=
    hmin (Pi.single ⟨0, hn0⟩ 1) (Problem.OneSpace.isUnitVec_single _)
  have hvu : star (Pi.single ⟨0, hn0⟩ (1 : ℂ)) ⬝ᵥ (Pi.single ⟨0, hn0⟩ 1 : Fin n → ℂ) = 1 :=
    Problem.OneSpace.isUnitVec_single _
  have hRvv := LinAlg.mulVec_eq_of_form_one hR.1.1.2 hvu hRv
  have hRP := Ω.indivisible_eq_planeProj hB hT hR hvu hc0 (hDx _) hRvv
  have hRR : R * R = R := Shared.isProjector Ω hR.1 hB
  have hR1R : (1 - R) * (1 - R) = 1 - R := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hRR, sub_self, sub_zero]
  obtain ⟨u, huu, hRu⟩ := LinAlg.exists_unit_fixed hR1R hR1.2.1
  have hR1P := Ω.indivisible_eq_planeProj hB hT hR1 huu hc0 (hDx u) hRu
  have htr := congrArg Matrix.trace (sub_add_cancel (1 : Matrix (Fin n) (Fin n) ℂ) R)
  rw [Matrix.trace_add, hR1P, hRP, Ω.planeProj_trace hT huu hc0 (hDx u),
    Ω.planeProj_trace hT hvu hc0 (hDx _), Matrix.trace_one, Fintype.card_fin] at htr
  have h4 : (n : ℂ) = 4 := by rw [← htr]; norm_num
  exact_mod_cast h4

/-- With the smallest shared measurement every state is orthogonal to its partner. -/
theorem pairing_orthogonal (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (v : Fin n → ℂ) : star (Ω.pairing v) ⬝ᵥ v = 0 := by
  rw [pairing, Matrix.smul_mulVec, star_smul, smul_dotProduct,
    Ω.inner_theta_self (Ω.transpose_eq_neg hrec hmin), smul_zero]

/-! ## The theorem -/

/-- **Four amplitudes.** A reciprocal pair with the smallest shared measurement has `n = 4`, each
system alone in the uniform state, and an antisymmetric matrix of coefficients. -/
theorem four_amplitudes (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) :
    n = 4 ∧ Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ Ω.Bᵀ = -Ω.B := by
  have h4 := Ω.n_eq_four hrec hmin
  refine ⟨h4, ?_, Ω.transpose_eq_neg hrec hmin⟩
  have h4C : (n : ℂ) = 4 := by exact_mod_cast h4
  rw [Ω.marginal_uniform hrec hmin, h4C]

/-- **Four amplitudes, from the two assumptions.** If no record of one system alone tells the two
systems apart, A2 holds for the description of the pair, and the smallest shared measurement exists,
then `n = 4`. -/
theorem four_amplitudes_of_assumptions
    (hA1 : (Ω.description Bool).detectors.Indistinguishable Participant.first Participant.second)
    (hA2 : (Ω.description Bool).A2) (hmin : Ω.SmallestSharedMeasurement) :
    n = 4 ∧ Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ Ω.Bᵀ = -Ω.B :=
  Ω.four_amplitudes (Ω.reciprocal_of_A2 hA1 hA2) hmin

/-- The coefficients doubled form a unitary matrix. -/
theorem two_B_unitary (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) :
    (2 : ℂ) • Ω.B ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, h2,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, (Ω.four_amplitudes hrec hmin).2.1, smul_smul]
  norm_num

/-- The pairing keeps the norm. -/
theorem pairing_norm (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) (w : Fin n → ℂ) :
    star (Ω.pairing w) ⬝ᵥ Ω.pairing w = star w ⬝ᵥ w :=
  Problem.OneSpace.norm_Theta ((2 : ℂ) • Ω.B) (Ω.two_B_unitary hrec hmin) w

/-- The joint probability of two pure outcomes is a quarter of the squared overlap of the one with the
partner of the other. -/
theorem jointProb_rays_pairing (v w : Fin n → ℂ) :
    Ω.jointProb (vecMulVec v (star v)) (vecMulVec w (star w)) =
      (1 / 4 : ℝ) * Complex.normSq (star v ⬝ᵥ Ω.pairing w) := by
  rw [Ω.jointProb_rays, pairing, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.normSq_mul]
  have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [h2]
  ring

/-- The marginal of such a pair is `¼ · 1`. -/
theorem marginal_quarter (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (x : Fin n → ℂ) : (Ω.B * Ω.Bᴴ) *ᵥ x = ((1 / 4 : ℝ) : ℂ) • x := by
  rw [(Ω.four_amplitudes hrec hmin).2.1, Matrix.smul_mulVec, Matrix.one_mulVec,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- For the eigenvalue `¼` the plane projector is `v v† + (Θ v)(Θ v)†`. -/
theorem planeProj_quarter (v : Fin n → ℂ) :
    Ω.planeProj (1 / 4) v =
      vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v)) := by
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [planeProj, pairing, Matrix.smul_mulVec, star_smul, h2, Matrix.smul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul]
  congr 2
  norm_num

/-- On such a pair the shared answers are exactly the projectors that commute with the pairing. -/
theorem shared_iff (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (E : Matrix (Fin n) (Fin n) ℂ) :
    Ω.Shared E ↔ (Eᴴ = E ∧ E * E = E ∧ ∀ w : Fin n → ℂ, E *ᵥ Ω.pairing w = Ω.pairing (E *ᵥ w)) := by
  have hB := Ω.det_ne_zero_of_smallest hrec hmin
  constructor
  · intro hE
    refine ⟨hE.1.1.isHermitian, Shared.isProjector Ω hE hB, fun w => ?_⟩
    rw [pairing, pairing, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Ω.shared_theta (Shared.mul_transpose Ω hE) hE.1.1.isHermitian]
  · rintro ⟨hH, hP, hc⟩
    refine Ω.shared_of_proj hH hP (Matrix.ext_iff_mulVec.2 fun u => ?_)
    have h := hc (star u)
    rw [pairing, pairing, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, star_star]
      at h
    have h2 := LinAlg.smul_cancel (two_ne_zero : (2 : ℂ) ≠ 0) h
    rw [← Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec, LinAlg.star_mulVec_star,
      ← LinAlg.transpose_eq_map_star hH]

/-- On such a pair the indivisible shared answers are exactly the projectors on the planes spanned by
a state and its partner. -/
theorem indivisible_iff (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (R : Matrix (Fin n) (Fin n) ℂ) :
    Ω.Indivisible R ↔ ∃ v : Fin n → ℂ, star v ⬝ᵥ v = 1 ∧
      R = vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v)) := by
  have hB := Ω.det_ne_zero_of_smallest hrec hmin
  have hT := Ω.transpose_eq_neg hrec hmin
  have hq : (1 / 4 : ℝ) ≠ 0 := by norm_num
  constructor
  · intro hR
    obtain ⟨x, hxu, hRx⟩ := LinAlg.exists_unit_fixed (Shared.isProjector Ω hR.1 hB) hR.2.1
    refine ⟨x, hxu, ?_⟩
    rw [Ω.indivisible_eq_planeProj hB hT hR hxu hq (Ω.marginal_quarter hrec hmin x) hRx,
      Ω.planeProj_quarter]
  · rintro ⟨v, hvu, rfl⟩
    rw [← Ω.planeProj_quarter]
    exact Ω.indivisible_of_trace_two hB hT hq (Ω.marginal_quarter hrec hmin)
      (Ω.planeProj_shared hT hvu hq (Ω.marginal_quarter hrec hmin v))
      (Ω.planeProj_trace hT hvu hq (Ω.marginal_quarter hrec hmin v))

/-- The two conditions of `Problem.main` hold for the pairing, so that every finite statement of its
conclusion follows from reciprocity and the smallest shared measurement. -/
theorem finite_part (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) :
    Problem.Answer n ((2 : ℂ) • Ω.B) := by
  have hB := Ω.det_ne_zero_of_smallest hrec hmin
  have hT := Ω.transpose_eq_neg hrec hmin
  have h4 := Ω.n_eq_four hrec hmin
  have hq : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have horth : ∀ v : Fin n → ℂ, star v ⬝ᵥ v = 1 →
      Problem.OneSpace.IsOrthProjOnto
        (vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v)))
        v (Problem.OneSpace.Theta ((2 : ℂ) • Ω.B) v) := by
    intro v hv
    have hθ : star (Ω.pairing v) ⬝ᵥ Ω.pairing v = 1 := by
      rw [Ω.pairing_norm hrec hmin v]
      exact hv
    have hθv : star (Ω.pairing v) ⬝ᵥ v = 0 := Ω.pairing_orthogonal hrec hmin v
    have hvθ : star v ⬝ᵥ Ω.pairing v = 0 := by
      rw [star_dotProduct (v := v) (w := Ω.pairing v), hθv, star_zero]
    exact Problem.OneSpace.isOrthProjOnto_of_orthonormal v (Ω.pairing v) hv hθ hvθ hθv
  refine Problem.main n (by omega) _ (Ω.two_B_unitary hrec hmin)
    ⟨0, fun v _ => by
      show ‖star (Ω.pairing v) ⬝ᵥ v‖ = 0
      rw [Ω.pairing_orthogonal hrec hmin v, norm_zero]⟩ ?_
  intro v hv
  obtain ⟨R, hR, hR1, hRv⟩ := hmin v hv
  have hRvv := LinAlg.mulVec_eq_of_form_one hR.1.1.2 hv hRv
  have hRP : R = vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v)) := by
    rw [Ω.indivisible_eq_planeProj hB hT hR hv hq (Ω.marginal_quarter hrec hmin v) hRvv,
      Ω.planeProj_quarter]
  obtain ⟨u, huu, hRu⟩ := (Ω.indivisible_iff hrec hmin (1 - R)).1 hR1
  refine ⟨u, huu, R, 1 - R, ?_, ?_, by abel⟩
  · rw [hRP]
    exact horth v hv
  · rw [hRu]
    exact horth u huu

/-- The pairing applied twice is `-1`. -/
theorem pairing_pairing (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (w : Fin n → ℂ) : Ω.pairing (Ω.pairing w) = -w :=
  (Ω.finite_part hrec hmin).Theta_sq w

/-- A pair with an antisymmetric matrix of coefficients is reciprocal. -/
theorem reciprocal_of_antisymm (hT : Ω.Bᵀ = -Ω.B) : Ω.Reciprocal := by
  intro E F _ _
  have hBH : Ω.Bᴴᵀ = -Ω.Bᴴ := by
    rw [← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, hT,
      Matrix.conjTranspose_neg]
  have key : (Ω.Bᴴ * F * Ω.B * Eᵀ).trace = (Ω.Bᴴ * E * Ω.B * Fᵀ).trace := by
    calc (Ω.Bᴴ * F * Ω.B * Eᵀ).trace = ((Ω.Bᴴ * F * Ω.B * Eᵀ)ᵀ).trace :=
          (Matrix.trace_transpose _).symm
      _ = (E * (Ω.Bᵀ * (Fᵀ * Ω.Bᴴᵀ))).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose]
      _ = ((E * Ω.B * Fᵀ) * Ω.Bᴴ).trace := by
          rw [hT, hBH]
          simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc]
      _ = (Ω.Bᴴ * (E * Ω.B * Fᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Ω.Bᴴ * E * Ω.B * Fᵀ).trace := by simp only [Matrix.mul_assoc]
  show (Ω.Bᴴ * E * Ω.B * Fᵀ).trace.re = (Ω.Bᴴ * F * Ω.B * Eᵀ).trace.re
  rw [key]

end PairState

/-! ## The pair studied exists -/

/-- The matrix `Problem.Pair.J = 1₂ ⊗ [[0, 1], [-1, 0]]` as a complex matrix. -/
noncomputable def frameJ : Matrix (Fin 4) (Fin 4) ℂ := Problem.Pair.J.map GaussianInt.toComplex

theorem frameJ_transpose : frameJᵀ = -frameJ := by
  ext i j
  have e := congrFun (congrFun Problem.Pair.J_facts.1 i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at e
  simp only [frameJ, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply, e, map_neg]

theorem frameJ_mul_conjTranspose : frameJ * frameJᴴ = 1 := by
  have hstar : ∀ a : GaussianInt,
      star (GaussianInt.toComplex a) = GaussianInt.toComplex (star a) :=
    fun a => (GaussianInt.toComplex_star a).symm
  have h : frameJᴴ = Problem.Pair.J.conjTranspose.map GaussianInt.toComplex := by
    ext i j
    simp only [frameJ, Matrix.conjTranspose_apply, Matrix.map_apply, hstar]
  rw [h, frameJ, ← Matrix.map_mul, Problem.Pair.J_facts.2.1,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The pair with the matrix of coefficients `½ J`. -/
noncomputable def examplePair : PairState 4 where
  B := ((1 / 2 : ℝ) : ℂ) • frameJ
  normalized := by
    have hs : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul,
      frameJ_mul_conjTranspose, smul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num

theorem examplePair_transpose : examplePair.Bᵀ = -examplePair.B := by
  show (((1 / 2 : ℝ) : ℂ) • frameJ)ᵀ = -(((1 / 2 : ℝ) : ℂ) • frameJ)
  rw [Matrix.transpose_smul, frameJ_transpose, smul_neg]

theorem examplePair_marginal :
    examplePair.B * examplePair.Bᴴ = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  show (((1 / 2 : ℝ) : ℂ) • frameJ) * (((1 / 2 : ℝ) : ℂ) • frameJ)ᴴ = _
  have hs : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, frameJ_mul_conjTranspose,
    smul_smul, ← Complex.ofReal_mul]
  norm_num

theorem examplePair_det_ne_zero : examplePair.B.det ≠ 0 := by
  intro h0
  have e := congrArg Matrix.det examplePair_marginal
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at e
  exact pow_ne_zero _ (by norm_num) e.symm

/-- **The pair studied exists.** There is a pair of systems with four amplitudes each that is
reciprocal and has the smallest shared measurement. -/
theorem exists_smallest_shared_measurement :
    ∃ Ω : PairState 4, Ω.Reciprocal ∧ Ω.SmallestSharedMeasurement := by
  refine ⟨examplePair, examplePair.reciprocal_of_antisymm examplePair_transpose, ?_⟩
  intro v hv
  have hT := examplePair_transpose
  have hB := examplePair_det_ne_zero
  have hq : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hDx : ∀ x : Fin 4 → ℂ,
      (examplePair.B * examplePair.Bᴴ) *ᵥ x = ((1 / 4 : ℝ) : ℂ) • x := by
    intro x
    rw [examplePair_marginal, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨examplePair.planeProj (1 / 4) v, ?_, ?_, ?_⟩
  · exact examplePair.indivisible_of_trace_two hB hT hq hDx
      (examplePair.planeProj_shared hT hv hq (hDx v))
      (examplePair.planeProj_trace hT hv hq (hDx v))
  · refine examplePair.indivisible_of_trace_two hB hT hq hDx
      (PairState.Shared.one_sub examplePair (examplePair.planeProj_shared hT hv hq (hDx v))) ?_
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      examplePair.planeProj_trace hT hv hq (hDx v)]
    norm_num
  · rw [examplePair.planeProj_x hT hv]
    exact hv

end ClosedDescription
