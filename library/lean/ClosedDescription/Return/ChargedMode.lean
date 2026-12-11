import Mathlib
import ClosedDescription.Ends.Markings
import ClosedDescription.Laws.Motion
import ClosedDescription.Return.RecurrencePhase
import ClosedDescription.Return.ThreeOperations

/-!
# The charged mode

The charges of the five lines and the transfers along a word (`Motion`), the charge as an operator on the
joint outcomes of the pair (`Markings.chargeOp`), and the turn coupled to its own field with its level
(`ThreeOperations`) are joined here.

On the joint vectors of the pair (a joint vector is its matrix of coefficients `C`; an operation `X` of the
first system acts as `C ↦ X C`, of the second as `C ↦ C Xᵀ`; `⟨A, C⟩ = Tr(Aᴴ C)`), with the origin `Ω`, the
other end `(γ_h ⊗ 1) Ω` of the line `h` and the far end `F = (γ_h γ_k ⊗ 1) Ω` of the turn:

* the shared phase of the line `h`, `G_h = (γ_h ⊗ 1 + 1 ⊗ γ_h)/2`, is `±1` on the even and the odd
  combination `o_± = (Ω ± (γ_h ⊗ 1) Ω)/√2` (`sharedPhase_originState`) and `0` on `F`
  (`sharedPhase_farState`);
* the charge `Q` is `0` on `Ω`, on `(γ_h ⊗ 1) Ω` and on every `o_σ`, and `1` on `F` (`charge_states`);
* both are Hermitian for `⟨A, C⟩`, so the transition `d C = ⟨o₋, C⟩ F` carries one unit of each:
  `[Q, d] = d` and `[G_h, d] = d` (`commutators`).

Only the relations of the frame enter (`γ_s² = 1`, `γ_s γ_t = −γ_t γ_s` for `s ≠ t`, `γ_s` Hermitian,
`Ω γ_tᵀ = γ_t Ω`); the pairing hypothesis of these statements is not used.

On the sixteen even subsets of the five lines, `F` the vertex of a turn (two lines), `s̄ = step ∅ s`:

* the field of the source `x_t = ((7 − t) b + A b)/((4 − t)(8 − t))` vanishes at `s̄` for each line `s` of the
  turn and every `t`: `s̄` is neither end and is joined to both (`sourceField_other_end`); for a line outside
  the turn it is `−1/((4 − t)(8 − t))` (`sourceField_other_line`);
* so the eigenvector of the level vanishes at `s̄` and the projector `P` of the level has the column `s̄`
  zero (`level_other_end`): `P` joins `F` with `(e_o + σ e_s̄)/√2` as with the origin, up to `1/√2`, and not
  with zero (`levelProjector_originVec`);
* `ψ_F = −ψ_o` and `P_FF > 0` (`levelVector_far`); on the two ends with the relative phase `θ`,
  `⟨ξ_θ, P ξ_θ⟩ = P_FF (1 − cos θ)` (`level_rotatedEnds`).

The one function `e^{iθ} A(v)` of the two phases, `A` the amplitude of a recurrence, has the rate one in the
phase `θ` of the charge and the rate of the rest energy in the phase `v` of the recurrence at zero
(`charge_and_rest_phase`); the transfers of a return multiply as `1, −1, 1` (`transfer_products`); the mixed
derivative of `e^{i(θ₁ Q₁ + θ₂ Q₂)} G` at zero is `−Q₁ Q₂ G` (`mixed_derivative`). `charged_mode` gathers the
statements on the pair and on the joint outcomes for the turn of the lines `h`, `k`.

Thing: the transition between the far end of the turn and the origin taken with the other end of the line `h`.
Unknown: the charge and the shared phase that it carries, and its amplitude on the level.
Uses: `Markings` (`omega`, `flip_one`, `gamma_sq`, `gamma_anticomm`, `complLines`, `numberOp`, `chargeOp`, `inv_sqrt_two_sq`); `ThreeOperations` (`sourceR_eq`, `mulVec_sourceR`, `sourceField`, `sourceField_apply_self`, `sourceField_apply_origin`, `sourceField_apply_self_eq`, `response_pos`, `fieldCoupling`, `levelVector`, `levelProjector`, `levelProjectorC`, `levelVector_dot_pos`, `levelProjector_ends_neg`); `Motion` (`transfers`, `closing_transfer`); `RecurrencePhase` (`amplitude`, `hasDerivAt_amplitude`); `RestEnergy` (`level`, `level_neg`, `response`, `transmissionLog`); `IsPairing`, `IsFrame`; `Problem.Graph` (`Vtx`, `step`, `vEmpty`, `G`); Mathlib.
Gives: `sharedPhase_originState` (1), `sharedPhase_farState` (2), `charge_states` (3), `commutators` (4), `sourceField_other_end`, `sourceField_other_line` (5), `level_other_end` (6), `levelProjector_originVec` (7), `levelVector_far` (8), `level_rotatedEnds` (9), `charge_and_rest_phase` (10), `transfer_products` (11), `mixed_derivative` (12), `charged_mode` (13).
-/

noncomputable section

namespace ClosedDescription.ChargedMode

open Matrix Problem.Graph

/-! ## 1. The pair: the shared phase, the charge and the transition -/

section Pair

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The shared phase of the line `h` on joint vectors, `G_h = (γ_h ⊗ 1 + 1 ⊗ γ_h)/2`. -/
def sharedPhase (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h : Fin 5) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (γ h * C + C * (γ h)ᵀ)

/-- The origin taken with the other end of the line `h`: `o_σ = (Ω + σ (γ_h ⊗ 1) Ω)/√2`. -/
def originState (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h : Fin 5) (σ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Markings.omega J + σ • (γ h * Markings.omega J))

/-- The far end of the turn: `F = (γ_h γ_k ⊗ 1) Ω`. -/
def farState (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  γ h * γ k * Markings.omega J

/-- The transition from the odd combination to the far end: `d C = ⟨o₋, C⟩ F`, `⟨A, C⟩ = Tr(Aᴴ C)`. -/
def transition (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5)
    (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((originState J γ h (-1))ᴴ * C).trace • farState J γ h k

/-! ### The relations of the frame in the form used here -/

/-- The lines of a frame are Hermitian. -/
theorem gamma_herm (hγ : IsFrame J γ) (s : Fin 5) : (γ s)ᴴ = γ s := (hγ.shared s).1

theorem gamma_transpose_herm (hγ : IsFrame J γ) (s : Fin 5) : ((γ s)ᵀ)ᴴ = (γ s)ᵀ := by
  calc ((γ s)ᵀ)ᴴ = ((γ s)ᴴ)ᵀ := by ext i j; rfl
    _ = (γ s)ᵀ := by rw [gamma_herm hγ s]

theorem gamma_mul_gamma_mul (hγ : IsFrame J γ) (s : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    γ s * (γ s * X) = X := by
  rw [← Matrix.mul_assoc, Markings.gamma_sq hγ, Matrix.one_mul]

theorem gamma_anticomm_mul (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    γ s * (γ t * X) = -(γ t * (γ s * X)) := by
  rw [← Matrix.mul_assoc, Markings.gamma_anticomm hγ hst, neg_mul, Matrix.mul_assoc]

theorem star_half : star (1 / 2 : ℂ) = 1 / 2 := by
  rw [Complex.star_def, map_div₀, map_one, map_ofNat]

theorem star_third : star (1 / 3 : ℂ) = 1 / 3 := by
  rw [Complex.star_def, map_div₀, map_one, map_ofNat]

/-! ### Linearity -/

theorem sharedPhase_add (h : Fin 5) (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedPhase γ h (X + Y) = sharedPhase γ h X + sharedPhase γ h Y := by
  simp only [sharedPhase, Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

theorem sharedPhase_smul (h : Fin 5) (a : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedPhase γ h (a • X) = a • sharedPhase γ h X := by
  simp only [sharedPhase, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  rw [smul_comm (1 / 2 : ℂ) a (γ h * X), smul_comm (1 / 2 : ℂ) a (X * (γ h)ᵀ)]

theorem numberOp_add (s : Fin 5) (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    Markings.numberOp γ s (X + Y) = Markings.numberOp γ s X + Markings.numberOp γ s Y := by
  simp only [Markings.numberOp, Matrix.mul_add, Matrix.add_mul, smul_sub, smul_add]
  abel

theorem numberOp_smul (s : Fin 5) (a : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    Markings.numberOp γ s (a • X) = a • Markings.numberOp γ s X := by
  simp only [Markings.numberOp, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  rw [smul_comm (1 / 2 : ℂ) a X, smul_comm (1 / 2 : ℂ) a (γ s * X * (γ s)ᵀ)]

theorem chargeOp_add (h k : Fin 5) (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    Markings.chargeOp γ h k (X + Y) = Markings.chargeOp γ h k X + Markings.chargeOp γ h k Y := by
  simp only [Markings.chargeOp, numberOp_add, Finset.sum_add_distrib, smul_add]
  abel

theorem chargeOp_smul (h k : Fin 5) (a : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    Markings.chargeOp γ h k (a • X) = a • Markings.chargeOp γ h k X := by
  simp only [Markings.chargeOp, numberOp_smul, ← Finset.smul_sum, smul_sub]
  rw [smul_comm (1 / 3 : ℂ) a]

/-! ### The shared phase on the three vectors -/

/-- `G_h Ω = (γ_h ⊗ 1) Ω`. -/
theorem sharedPhase_omega (hγ : IsFrame J γ) (h : Fin 5) :
    sharedPhase γ h (Markings.omega J) = γ h * Markings.omega J := by
  unfold sharedPhase
  rw [Markings.flip_one hγ, ← two_smul ℂ (γ h * Markings.omega J), smul_smul]
  norm_num

/-- `G_h (γ_h ⊗ 1) Ω = Ω`. -/
theorem sharedPhase_step (hγ : IsFrame J γ) (h : Fin 5) :
    sharedPhase γ h (γ h * Markings.omega J) = Markings.omega J := by
  unfold sharedPhase
  rw [Matrix.mul_assoc, Markings.flip_one hγ, gamma_mul_gamma_mul hγ, ← two_smul ℂ (Markings.omega J),
    smul_smul]
  norm_num

/-- `G_h o_σ = σ o_σ` whenever `σ² = 1`. -/
theorem sharedPhase_originState_of_sq (hγ : IsFrame J γ) (h : Fin 5) {σ : ℂ} (hσ : σ * σ = 1) :
    sharedPhase γ h (originState J γ h σ) = σ • originState J γ h σ := by
  unfold originState
  rw [sharedPhase_smul, sharedPhase_add, sharedPhase_smul, sharedPhase_omega hγ, sharedPhase_step hγ,
    smul_comm σ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]
  congr 1
  rw [smul_add, smul_smul, hσ, one_smul, add_comm]

/-- `G_h F = 0`. -/
theorem sharedPhase_far (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k) :
    sharedPhase γ h (farState J γ h k) = 0 := by
  unfold sharedPhase farState
  simp only [Matrix.mul_assoc, Markings.flip_one hγ, gamma_mul_gamma_mul hγ]
  rw [gamma_anticomm_mul hγ (Ne.symm hk), mul_neg, gamma_mul_gamma_mul hγ]
  simp

/-! ### The charge on the three vectors -/

/-- `n̂_s Ω = 0`. -/
theorem numberOp_omega (hγ : IsFrame J γ) (s : Fin 5) : Markings.numberOp γ s (Markings.omega J) = 0 := by
  unfold Markings.numberOp
  rw [Matrix.mul_assoc, Markings.flip_one hγ, gamma_mul_gamma_mul hγ, sub_self, smul_zero]

/-- `n̂_s (γ_t ⊗ 1) Ω = (γ_t ⊗ 1) Ω` for `s ≠ t`. -/
theorem numberOp_step_ne (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) :
    Markings.numberOp γ s (γ t * Markings.omega J) = γ t * Markings.omega J := by
  unfold Markings.numberOp
  simp only [Matrix.mul_assoc, Markings.flip_one hγ]
  rw [gamma_anticomm_mul hγ (Ne.symm hst), mul_neg, gamma_mul_gamma_mul hγ, sub_neg_eq_add,
    ← two_smul ℂ (γ t * Markings.omega J), smul_smul]
  norm_num

/-- `n̂_k F = F`. -/
theorem numberOp_far_k (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k) :
    Markings.numberOp γ k (farState J γ h k) = farState J γ h k := by
  unfold Markings.numberOp farState
  simp only [Matrix.mul_assoc, Markings.flip_one hγ, gamma_mul_gamma_mul hγ]
  rw [gamma_anticomm_mul hγ (Ne.symm hk), sub_neg_eq_add,
    ← two_smul ℂ (γ h * (γ k * Markings.omega J)), smul_smul]
  norm_num

/-- `n̂_s F = 0` for the three other lines. -/
theorem numberOp_far_other (hγ : IsFrame J γ) {h k s : Fin 5} (hsh : s ≠ h) (hsk : s ≠ k) :
    Markings.numberOp γ s (farState J γ h k) = 0 := by
  unfold Markings.numberOp farState
  simp only [Matrix.mul_assoc, Markings.flip_one hγ]
  rw [gamma_anticomm_mul hγ (Ne.symm hsk), mul_neg, gamma_anticomm_mul hγ (Ne.symm hsh), mul_neg, mul_neg,
    neg_neg, gamma_mul_gamma_mul hγ, sub_self, smul_zero]

theorem card_complLines : ∀ h k : Fin 5, h ≠ k → (Markings.complLines h k).card = 3 := by
  decide +kernel

theorem mem_complLines {h k s : Fin 5} (hs : s ∈ Markings.complLines h k) : s ≠ h ∧ s ≠ k := by
  rw [Markings.complLines, Finset.mem_erase, Finset.mem_erase] at hs
  exact ⟨hs.2.1, hs.1⟩

theorem chargeOp_omega (hγ : IsFrame J γ) (h k : Fin 5) : Markings.chargeOp γ h k (Markings.omega J) = 0 := by
  unfold Markings.chargeOp
  simp only [numberOp_omega hγ, Finset.sum_const_zero, smul_zero, sub_zero]

theorem chargeOp_step (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k) :
    Markings.chargeOp γ h k (γ h * Markings.omega J) = 0 := by
  unfold Markings.chargeOp
  have hsum : ∑ s ∈ Markings.complLines h k, Markings.numberOp γ s (γ h * Markings.omega J) =
      ∑ _s ∈ Markings.complLines h k, γ h * Markings.omega J :=
    Finset.sum_congr rfl fun s hs => numberOp_step_ne hγ (mem_complLines hs).1
  rw [hsum, Finset.sum_const, card_complLines h k hk, numberOp_step_ne hγ (Ne.symm hk),
    ← Nat.cast_smul_eq_nsmul (R := ℂ), smul_smul]
  norm_num

theorem chargeOp_far (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k) :
    Markings.chargeOp γ h k (farState J γ h k) = farState J γ h k := by
  unfold Markings.chargeOp
  have hsum : ∑ s ∈ Markings.complLines h k, Markings.numberOp γ s (farState J γ h k) = 0 :=
    Finset.sum_eq_zero fun s hs => numberOp_far_other hγ (mem_complLines hs).1 (mem_complLines hs).2
  rw [hsum, smul_zero, sub_zero, numberOp_far_k hγ hk]

theorem chargeOp_originState (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k) (σ : ℂ) :
    Markings.chargeOp γ h k (originState J γ h σ) = 0 := by
  unfold originState
  rw [chargeOp_smul, chargeOp_add, chargeOp_smul, chargeOp_omega hγ, chargeOp_step hγ hk, smul_zero, add_zero,
    smul_zero]

/-! ### The two operators are Hermitian for `⟨A, C⟩ = Tr(Aᴴ C)` -/

/-- `Tr(Aᴴ X C Y) = Tr((Xᴴ A Yᴴ)ᴴ C)`. -/
theorem trace_adjoint (A X Y C : Matrix (Fin 4) (Fin 4) ℂ) :
    (Aᴴ * (X * C * Y)).trace = ((Xᴴ * A * Yᴴ)ᴴ * C).trace := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, show Aᴴ * (X * C * Y) = Aᴴ * X * C * Y by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem trace_numberOp (hγ : IsFrame J γ) (s : Fin 5) (A C : Matrix (Fin 4) (Fin 4) ℂ) :
    (Aᴴ * Markings.numberOp γ s C).trace = ((Markings.numberOp γ s A)ᴴ * C).trace := by
  unfold Markings.numberOp
  rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, trace_adjoint A (γ s) (γ s)ᵀ C,
    gamma_herm hγ, gamma_transpose_herm hγ, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, star_half]

theorem trace_sharedPhase (hγ : IsFrame J γ) (h : Fin 5) (A C : Matrix (Fin 4) (Fin 4) ℂ) :
    (Aᴴ * sharedPhase γ h C).trace = ((sharedPhase γ h A)ᴴ * C).trace := by
  have e1 : (Aᴴ * (γ h * C)).trace = ((γ h * A)ᴴ * C).trace := by
    have := trace_adjoint A (γ h) 1 C
    rwa [Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one, gamma_herm hγ] at this
  have e2 : (Aᴴ * (C * (γ h)ᵀ)).trace = ((A * (γ h)ᵀ)ᴴ * C).trace := by
    have := trace_adjoint A 1 (γ h)ᵀ C
    rwa [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.one_mul, gamma_transpose_herm hγ] at this
  unfold sharedPhase
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, e1, e2, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, star_half]

theorem trace_chargeOp (hγ : IsFrame J γ) (h k : Fin 5) (A C : Matrix (Fin 4) (Fin 4) ℂ) :
    (Aᴴ * Markings.chargeOp γ h k C).trace = ((Markings.chargeOp γ h k A)ᴴ * C).trace := by
  simp only [Markings.chargeOp, Matrix.mul_sub, Matrix.mul_smul, Finset.mul_sum, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_sum, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, Matrix.sub_mul, Matrix.smul_mul, Finset.sum_mul, star_third, trace_numberOp hγ]

/-! ### The transition -/

theorem transition_chargeOp (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    transition J γ h k (Markings.chargeOp γ h k C) = 0 := by
  unfold transition
  rw [trace_chargeOp hγ, chargeOp_originState hγ hk, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Matrix.trace_zero, zero_smul]

theorem transition_sharedPhase (hγ : IsFrame J γ) {h k : Fin 5} (C : Matrix (Fin 4) (Fin 4) ℂ) :
    transition J γ h k (sharedPhase γ h C) = -transition J γ h k C := by
  unfold transition
  rw [trace_sharedPhase hγ, sharedPhase_originState_of_sq (σ := -1) hγ h (by norm_num),
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
  simp

/-! ### The statements on the pair -/

/-- **1.** The shared phase of the line `h` is `+1` on the even and `−1` on the odd combination of the origin
with the other end of the line `h`. -/
theorem sharedPhase_originState (hJ : IsPairing J) (hγ : IsFrame J γ) (h : Fin 5) :
    sharedPhase γ h (originState J γ h 1) = (1 : ℂ) • originState J γ h 1 ∧
      sharedPhase γ h (originState J γ h (-1)) = (-1 : ℂ) • originState J γ h (-1) :=
  ⟨sharedPhase_originState_of_sq hγ h (by norm_num), sharedPhase_originState_of_sq hγ h (by norm_num)⟩

/-- **2.** The shared phase of the line `h` vanishes on the far end of the turn. -/
theorem sharedPhase_farState (hJ : IsPairing J) (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k) :
    sharedPhase γ h (farState J γ h k) = 0 :=
  sharedPhase_far hγ hk

/-- **3.** The charge is `0` on the origin, on the other end of the line `h` and on every combination of the
two, and `1` on the far end of the turn. -/
theorem charge_states (hJ : IsPairing J) (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k) :
    Markings.chargeOp γ h k (Markings.omega J) = 0 ∧
      Markings.chargeOp γ h k (γ h * Markings.omega J) = 0 ∧
      (∀ σ : ℂ, Markings.chargeOp γ h k (originState J γ h σ) = 0) ∧
      Markings.chargeOp γ h k (farState J γ h k) = farState J γ h k :=
  ⟨chargeOp_omega hγ h k, chargeOp_step hγ hk, chargeOp_originState hγ hk, chargeOp_far hγ hk⟩

/-- **4.** The transition from the odd combination to the far end carries one unit of charge and one unit
of the shared phase of `h`: `[Q, d] = d`, `[G_h, d] = d`. -/
theorem commutators (hJ : IsPairing J) (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k)
    (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Markings.chargeOp γ h k (transition J γ h k C) - transition J γ h k (Markings.chargeOp γ h k C) =
        transition J γ h k C ∧
      sharedPhase γ h (transition J γ h k C) - transition J γ h k (sharedPhase γ h C) =
        transition J γ h k C := by
  refine ⟨?_, ?_⟩
  · rw [transition_chargeOp hγ hk, sub_zero]
    unfold transition
    rw [chargeOp_smul, chargeOp_far hγ hk]
  · rw [transition_sharedPhase hγ, sub_neg_eq_add]
    have h0 : sharedPhase γ h (transition J γ h k C) = 0 := by
      unfold transition
      rw [sharedPhase_smul, sharedPhase_far hγ hk, smul_zero]
    rw [h0, zero_add]

end Pair

/-! ## 2. The sixteen joint outcomes: the field of the source and the level at the other end of a line -/

section Turn

/-- The finite facts at the other end `s̄ = step ∅ s` of the line `s`, for a vertex `F` of two lines: `s̄` is
neither `F` nor the origin, it is joined to the origin, and it is joined to `F` exactly when `s ∈ F`. -/
theorem other_end_facts : ∀ F : Vtx, F.1.card = 2 → ∀ s : Fin 5,
    step vEmpty s ≠ F ∧ step vEmpty s ≠ vEmpty ∧ G.Adj (step vEmpty s) vEmpty ∧
      (G.Adj (step vEmpty s) F ↔ s ∈ F.1) := by
  decide +kernel

theorem sourceR_other_end (F : Vtx) (hF : F.1.card = 2) (s : Fin 5) :
    ThreeOperations.sourceR F (step vEmpty s) = 0 := by
  obtain ⟨hne, hno, -, -⟩ := other_end_facts F hF s
  rw [ThreeOperations.sourceR_eq, Pi.sub_apply, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hno, sub_zero]

theorem adj_sourceR_other_end (F : Vtx) (hF : F.1.card = 2) (s : Fin 5) :
    (G.adjMatrix ℝ).mulVec (ThreeOperations.sourceR F) (step vEmpty s) = if s ∈ F.1 then 0 else -1 := by
  obtain ⟨-, -, hAo, hAF⟩ := other_end_facts F hF s
  rw [ThreeOperations.mulVec_sourceR, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply, ite_eq_left hAo]
  by_cases hs : s ∈ F.1
  · rw [ite_eq_left (hAF.2 hs), ite_eq_left hs, sub_self]
  · rw [ite_eq_right (fun hA => hs (hAF.1 hA)), ite_eq_right hs, zero_sub]

/-- **5.** The field of the source of the turn vanishes at the other end of each of its two lines, for every
`t`. -/
theorem sourceField_other_end (F : Vtx) (hF : F.1.card = 2) {s : Fin 5} (hs : s ∈ F.1) (t : ℝ) :
    ThreeOperations.sourceField F t (step vEmpty s) = 0 := by
  simp only [ThreeOperations.sourceField, sourceR_other_end F hF s, adj_sourceR_other_end F hF s, ite_eq_left hs,
    mul_zero, add_zero, zero_div]

/-- **5, the control.** At the other end of a line outside the turn the field is `−1/((4 − t)(8 − t))`, for
every `t` (at the poles `t = 4, 8` both sides are zero). -/
theorem sourceField_other_line (F : Vtx) (hF : F.1.card = 2) {s : Fin 5} (hs : s ∉ F.1) (t : ℝ) :
    ThreeOperations.sourceField F t (step vEmpty s) = -1 / ((4 - t) * (8 - t)) := by
  simp only [ThreeOperations.sourceField, sourceR_other_end F hF s, adj_sourceR_other_end F hF s,
    ite_eq_right hs, mul_zero, zero_add]

theorem levelVector_other_end (F : Vtx) (hF : F.1.card = 2) {s : Fin 5} (hs : s ∈ F.1) :
    ThreeOperations.levelVector F (Sum.inr (step vEmpty s)) = 0 := by
  simp only [ThreeOperations.levelVector, Sum.elim_inr, sourceField_other_end F hF hs, mul_zero, neg_zero]

theorem levelProjector_other_end (F : Vtx) (hF : F.1.card = 2) {s : Fin 5} (hs : s ∈ F.1)
    (x : Unit ⊕ Vtx) : ThreeOperations.levelProjector F x (Sum.inr (step vEmpty s)) = 0 := by
  rw [ThreeOperations.levelProjector, Matrix.smul_apply, Matrix.vecMulVec_apply,
    levelVector_other_end F hF hs, mul_zero, smul_zero]

/-- **6.** The eigenvector of the level vanishes at the other end of each line of the turn, and so does every
entry of the projector of the level in that column. -/
theorem level_other_end (F : Vtx) (hF : F.1.card = 2) {s : Fin 5} (hs : s ∈ F.1) :
    ThreeOperations.levelVector F (Sum.inr (step vEmpty s)) = 0 ∧
      ∀ x, ThreeOperations.levelProjector F x (Sum.inr (step vEmpty s)) = 0 :=
  ⟨levelVector_other_end F hF hs, levelProjector_other_end F hF hs⟩

/-- The origin taken with the other end of the line `s` on the joint outcomes: `(e_o + σ e_s̄)/√2`. -/
def originVec (s : Fin 5) (σ : ℝ) : Unit ⊕ Vtx → ℝ :=
  (Real.sqrt 2)⁻¹ • (Pi.single (Sum.inr vEmpty) 1 + σ • Pi.single (Sum.inr (step vEmpty s)) 1)

/-- **7.** The projector of the level joins the far end with the origin taken with the other end of a line of
the turn as it joins it with the origin, up to the factor `1/√2`; this is not zero. -/
theorem levelProjector_originVec (F : Vtx) (hF : F.1.card = 2) {s : Fin 5} (hs : s ∈ F.1) (σ : ℝ) :
    (ThreeOperations.levelProjector F *ᵥ originVec s σ) (Sum.inr F) =
        ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr vEmpty) / Real.sqrt 2 ∧
      ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr vEmpty) / Real.sqrt 2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [originVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one]
    simp only [Pi.smul_apply, Pi.add_apply, Matrix.col_apply, levelProjector_other_end F hF hs, smul_eq_mul,
      mul_zero, add_zero]
    rw [div_eq_inv_mul]
  · exact (div_neg_of_neg_of_pos (ThreeOperations.levelProjector_ends_neg F hF)
      (Real.sqrt_pos.2 (by norm_num))).ne

theorem levelVector_far_eq (F : Vtx) (hF : F.1.card = 2) :
    ThreeOperations.levelVector F (Sum.inr F) = -ThreeOperations.levelVector F (Sum.inr vEmpty) := by
  simp only [ThreeOperations.levelVector, Sum.elim_inr, ThreeOperations.sourceField_apply_self F hF,
    ThreeOperations.sourceField_apply_origin F hF]
  ring

theorem levelVector_far_pos (F : Vtx) (hF : F.1.card = 2) : 0 < ThreeOperations.levelVector F (Sum.inr F) := by
  have hs := RestEnergy.level_neg
  have h4 : RestEnergy.level ≠ 4 := (by linarith : RestEnergy.level < 4).ne
  have h8 : RestEnergy.level ≠ 8 := (by linarith : RestEnergy.level < 8).ne
  have hR : 0 < RestEnergy.response RestEnergy.level := ThreeOperations.response_pos _ (by linarith)
  have key : ThreeOperations.levelVector F (Sum.inr F) =
      (5 / 38) ^ 3 * (RestEnergy.response RestEnergy.level / 2) := by
    simp only [ThreeOperations.levelVector, Sum.elim_inr, ThreeOperations.sourceField_apply_self_eq F hF _ h4 h8,
      ThreeOperations.fieldCoupling]
    ring
  rw [key]
  exact mul_pos (by norm_num) (div_pos hR (by norm_num))

/-- **8.** The eigenvector of the level is opposite at the two ends of the turn, and the projector of the level
is positive at the far end. -/
theorem levelVector_far (F : Vtx) (hF : F.1.card = 2) :
    ThreeOperations.levelVector F (Sum.inr F) = -ThreeOperations.levelVector F (Sum.inr vEmpty) ∧
      0 < ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr F) := by
  refine ⟨levelVector_far_eq F hF, ?_⟩
  have hψ := levelVector_far_pos F hF
  rw [ThreeOperations.levelProjector, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact mul_pos (inv_pos.2 (ThreeOperations.levelVector_dot_pos F)) (mul_pos hψ hψ)

theorem levelProjector_ends_relations (F : Vtx) (hF : F.1.card = 2) :
    ThreeOperations.levelProjector F (Sum.inr vEmpty) (Sum.inr vEmpty) =
        ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr F) ∧
      ThreeOperations.levelProjector F (Sum.inr vEmpty) (Sum.inr F) =
        -ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr F) ∧
      ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr vEmpty) =
        -ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr F) := by
  have hψ := levelVector_far_eq F hF
  have e : ∀ x y : Unit ⊕ Vtx, ThreeOperations.levelProjector F x y =
      (ThreeOperations.levelVector F ⬝ᵥ ThreeOperations.levelVector F)⁻¹ *
        (ThreeOperations.levelVector F x * ThreeOperations.levelVector F y) := by
    intro x y
    rw [ThreeOperations.levelProjector, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  simp only [e, hψ]
  exact ⟨by ring, by ring, by ring⟩

/-- The two ends of the turn with the relative phase `θ`: `ξ_θ = (e_o + e^{iθ} e_F)/√2`. -/
def rotatedEnds (F : Vtx) (θ : ℝ) : Unit ⊕ Vtx → ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Pi.single (Sum.inr vEmpty) 1 + Complex.exp (θ * Complex.I) • Pi.single (Sum.inr F) 1)

theorem star_rotatedEnds_dotProduct (F : Vtx) (θ : ℝ) (w : Unit ⊕ Vtx → ℂ) :
    star (rotatedEnds F θ) ⬝ᵥ w = star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
      (w (Sum.inr vEmpty) + star (Complex.exp (θ * Complex.I)) * w (Sum.inr F)) := by
  rw [rotatedEnds, star_smul, star_add, star_smul, Pi.star_single, Pi.star_single, star_one, smul_dotProduct,
    add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, smul_eq_mul, smul_eq_mul, one_mul,
    one_mul]

theorem mulVec_rotatedEnds (M : Matrix (Unit ⊕ Vtx) (Unit ⊕ Vtx) ℂ) (F : Vtx) (θ : ℝ) (j : Unit ⊕ Vtx) :
    (M *ᵥ rotatedEnds F θ) j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (M j (Sum.inr vEmpty) + Complex.exp (θ * Complex.I) * M j (Sum.inr F)) := by
  rw [rotatedEnds, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one]
  simp only [Pi.smul_apply, Pi.add_apply, Matrix.col_apply, smul_eq_mul]

theorem star_inv_sqrt_two_mul : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← sq, Markings.inv_sqrt_two_sq]

theorem star_exp_mul_exp (θ : ℝ) : star (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
    show (θ : ℂ) * -Complex.I + θ * Complex.I = 0 by ring, Complex.exp_zero]

theorem exp_add_star_exp (θ : ℝ) :
    Complex.exp (θ * Complex.I) + star (Complex.exp (θ * Complex.I)) = 2 * (Real.cos θ : ℂ) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_cos,
    Complex.two_cos, neg_mul, mul_neg]

theorem ends_algebra (c u a K : ℂ) (hc : star c * c = 1 / 2) (hu : star u * u = 1) (hK : u + star u = 2 * K) :
    star c * (c * (a + u * -a) + star u * (c * (-a + u * a))) = a * (1 - K) := by
  linear_combination (a * (1 - u - star u + star u * u)) * hc + (a / 2) * hu - (a / 2) * hK

/-- **9.** On the two ends of the turn taken with the relative phase `θ`, the projector of the level has the
expectation `P_FF (1 − cos θ)`. -/
theorem level_rotatedEnds (F : Vtx) (hF : F.1.card = 2) (θ : ℝ) :
    star (rotatedEnds F θ) ⬝ᵥ (ThreeOperations.levelProjectorC F *ᵥ rotatedEnds F θ) =
      ((ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr F) * (1 - Real.cos θ) : ℝ) : ℂ) := by
  obtain ⟨hoo, hoF, hFo⟩ := levelProjector_ends_relations F hF
  rw [star_rotatedEnds_dotProduct, mulVec_rotatedEnds, mulVec_rotatedEnds]
  simp only [ThreeOperations.levelProjectorC, Matrix.map_apply, hoo, hoF, hFo, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  exact ends_algebra _ _ _ _ star_inv_sqrt_two_mul (star_exp_mul_exp θ) (exp_add_star_exp θ)

end Turn

/-! ## 3. The two phases, the transfers, and a mixed derivative -/

section Phases

/-- **10.** The one function of the two phases: its rate in the phase of the charge is one unit, its rate in
the phase of the recurrence at zero is the rest energy of the recurrence. -/
theorem charge_and_rest_phase {h k : Fin 5} (hk : h ≠ k) (s θ v : ℝ) :
    HasDerivAt (fun θ : ℝ => Complex.exp (Complex.I * θ) * RecurrencePhase.amplitude h k hk s v)
        (Complex.I * (Complex.exp (Complex.I * θ) * RecurrencePhase.amplitude h k hk s v)) θ ∧
      HasDerivAt (fun v : ℝ => Complex.exp (Complex.I * θ) * RecurrencePhase.amplitude h k hk s v)
        (-(Complex.I * (1836 + RestEnergy.transmissionLog + s)) * Complex.exp (Complex.I * θ)) 0 := by
  refine ⟨?_, ?_⟩
  · have d := ((((hasDerivAt_id' θ).ofReal_comp).const_mul Complex.I).cexp).mul_const
      (RecurrencePhase.amplitude h k hk s v)
    convert d using 1
    simp only [Complex.ofReal_one, mul_one]
    ring
  · have d := (RecurrencePhase.hasDerivAt_amplitude h k hk s).const_mul (Complex.exp (Complex.I * θ))
    convert d using 1
    ring

/-- **11.** The transfers of a return from `h` through `k` back to `h` multiply as `1, −1, 1`. -/
theorem transfer_products {h k : Fin 5} (hk : h ≠ k) (w w' : List (Fin 5)) :
    Motion.transfers h k [k, h] * Motion.transfers h k [k, h] = 1 ∧
      Motion.transfers h k [k, h] * Motion.transfers h k (h :: (w ++ [k])) = -1 ∧
      Motion.transfers h k (h :: (w ++ [k])) * Motion.transfers h k (h :: (w' ++ [k])) = 1 := by
  obtain ⟨h1, h2⟩ := Motion.closing_transfer h k hk w
  obtain ⟨-, h3⟩ := Motion.closing_transfer h k hk w'
  rw [h1, h2, h3]
  norm_num

/-- **12.** The mixed derivative at zero of `e^{i(θ₁ Q₁ + θ₂ Q₂)} G` is `−Q₁ Q₂ G`. -/
theorem mixed_derivative (Q₁ Q₂ : ℝ) (G : ℂ) :
    deriv (fun θ₁ : ℝ => deriv (fun θ₂ : ℝ => Complex.exp (Complex.I * (θ₁ * Q₁ + θ₂ * Q₂)) * G) 0) 0 =
      -(Q₁ * Q₂) * G := by
  have hinner : ∀ θ₁ : ℝ,
      deriv (fun θ₂ : ℝ => Complex.exp (Complex.I * (θ₁ * Q₁ + θ₂ * Q₂)) * G) 0 =
        Complex.exp (Complex.I * (θ₁ * Q₁)) * (Complex.I * Q₂) * G := by
    intro θ₁
    have d := (((((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const (Q₂ : ℂ)).const_add
      ((θ₁ : ℂ) * Q₁)).const_mul Complex.I).cexp.mul_const G
    rw [d.deriv]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul]
  have houter := (((((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const (Q₁ : ℂ)).const_mul
    Complex.I).cexp.mul_const (Complex.I * Q₂)).mul_const G
  simp only [hinner]
  rw [houter.deriv]
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, Complex.ofReal_one, one_mul]
  linear_combination (↑Q₁ * ↑Q₂ * G) * Complex.I_sq

end Phases

/-! ## 4. The charged mode -/

section Gathered

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **13. The charged mode.** For a pairing, a frame, two different lines `h`, `k` and the vertex `F` of the
two lines: the statements 1 to 7. -/
theorem charged_mode (hJ : IsPairing J) (hγ : IsFrame J γ) {h k : Fin 5} (hk : h ≠ k) (F : Vtx)
    (hF : F.1 = {h, k}) :
    (sharedPhase γ h (originState J γ h 1) = (1 : ℂ) • originState J γ h 1 ∧
      sharedPhase γ h (originState J γ h (-1)) = (-1 : ℂ) • originState J γ h (-1)) ∧
    sharedPhase γ h (farState J γ h k) = 0 ∧
    (Markings.chargeOp γ h k (Markings.omega J) = 0 ∧
      Markings.chargeOp γ h k (γ h * Markings.omega J) = 0 ∧
      (∀ σ : ℂ, Markings.chargeOp γ h k (originState J γ h σ) = 0) ∧
      Markings.chargeOp γ h k (farState J γ h k) = farState J γ h k) ∧
    (∀ C : Matrix (Fin 4) (Fin 4) ℂ,
      Markings.chargeOp γ h k (transition J γ h k C) - transition J γ h k (Markings.chargeOp γ h k C) =
          transition J γ h k C ∧
        sharedPhase γ h (transition J γ h k C) - transition J γ h k (sharedPhase γ h C) =
          transition J γ h k C) ∧
    (∀ s ∈ F.1, ∀ t : ℝ, ThreeOperations.sourceField F t (step vEmpty s) = 0) ∧
    (∀ s : Fin 5, s ∉ F.1 → ∀ t : ℝ, t ≠ 4 → t ≠ 8 →
      ThreeOperations.sourceField F t (step vEmpty s) = -1 / ((4 - t) * (8 - t))) ∧
    (∀ s ∈ F.1, ThreeOperations.levelVector F (Sum.inr (step vEmpty s)) = 0 ∧
      ∀ x, ThreeOperations.levelProjector F x (Sum.inr (step vEmpty s)) = 0) ∧
    (∀ s ∈ F.1, ∀ σ : ℝ, (ThreeOperations.levelProjector F *ᵥ originVec s σ) (Sum.inr F) =
        ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr vEmpty) / Real.sqrt 2 ∧
      ThreeOperations.levelProjector F (Sum.inr F) (Sum.inr vEmpty) / Real.sqrt 2 ≠ 0) := by
  have hF2 : F.1.card = 2 := by
    rw [hF]
    exact Finset.card_pair_eq_two_iff.2 hk
  exact ⟨sharedPhase_originState hJ hγ h, sharedPhase_farState hJ hγ hk, charge_states hJ hγ hk,
    fun C => commutators hJ hγ hk C, fun s hs t => sourceField_other_end F hF2 hs t,
    fun s hs t _ _ => sourceField_other_line F hF2 hs t, fun s hs => level_other_end F hF2 hs,
    fun s hs σ => levelProjector_originVec F hF2 hs σ⟩

end Gathered

end ClosedDescription.ChargedMode
