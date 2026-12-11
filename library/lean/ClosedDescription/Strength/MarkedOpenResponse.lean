import Mathlib
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.History.Recurrence

/-!
# The marked open response

A chain on a finite set of `m` states with unit row and column sums, `P 𝟙 = 𝟙` and `𝟙ᵀ P = 𝟙ᵀ`; its uniform
projector is `Q = 𝟙𝟙ᵀ/m`, and its unit eigenvalue is simple when `N(1)`, `N(z) = 1 - z(P - Q)`, is
invertible. A mark on a set `T` of states is the diagonal matrix `D_T` (`markOf`); a marked step is a step of
`P_T = P D_T`. Between two ends `j_A`, `j_B` the response with one marked step between two resolvents is
`j_B · (1 - zP)⁻¹ (z P_T) (1 - zP)⁻¹ j_A`.

* The resolvent splits as `(1 - zP)⁻¹ = (1 - z)⁻¹ Q + R(z)`, `R(z) = N(z)⁻¹ (1 - Q)`, and between two uniform
  projectors a marked step counts the fraction of the marked states, `Q P_T Q = (|T|/m) Q`
  (`Qproj_marked_Qproj`). Hence, exactly,
  `(1 - zP)⁻¹ (z P_T) (1 - zP)⁻¹ = z (|T|/m) (1 - z)⁻² Q + z (1 - z)⁻¹ (Q P_T R + R P_T Q) + z R P_T R`
  (`marked_open_response`); between two ends the first term is `z (|T|/m) (1 - z)⁻² (Σ j_B)(Σ j_A)/m`
  (`ends_Qproj`, `marked_open_ends`).
* Over the reals, when `N(1)` is invertible, `R(z)` is continuous at `z = 1` (`Rreg_continuousAt`) and the
  double pole at `z = 1` has the coefficient `(|T|/m) (Σ j_B)(Σ j_A)/m`:
  `(1 - z)² j_B · (1 - zP)⁻¹ (z P_T) (1 - zP)⁻¹ j_A` tends to it as `z → 1`, `z ≠ 1` (`marked_open_limit`): the
  fraction of the marked states, times what each end has of the uniform state.
* On the walk of the `320` turns `m = 320` (`marked_open_response_turns`, `marked_open_limit_turns`); on the
  traced chain of the `296` retained turns `m = 296` (`marked_open_response_retained`,
  `marked_open_limit_retained`); the `60` retained turns that leave along `h` give the fraction `60/296`
  (`card_retainedAlong`, `marked_open_limit_along`).
* The closed form of the same mark, `Tr(B_T (1 - zB)⁻¹)`, has a simple pole with the coefficient `|T|/320`; the
  open form between two ends has a double pole with `|T|/320` times `(Σ j_B)(Σ j_A)/320` (`same_fraction`).
* Two controls: the empty mark gives zero (`response_empty_mark`); with every state marked the double pole has
  the coefficient `z (1 - z)⁻² Q` and the simple pole vanishes, since `Q R = R Q = 0` (`response_all_marked`).

Thing: a chain whose unit eigenvalue is simple, with a mark on a set of its states, between two ends.
Unknown: the coefficient of the double pole of the response with one marked step.
Uses: `EndpointWeights` (`onesM`, `Qproj`, `Nmat`, `Rreg`, `resolvent_split`, `Q_mul_Q`, `P_mul_Q`, `Q_mul_P`, `card_ne_zero'`, `markedWalk`, `trace_marked_resolvent`, `turnWalk_mul_onesM`, `onesM_mul_turnWalk`, `full_N_one`, `Retained`, `traced`, `card_retained`, `traced_mul_onesM`, `onesM_mul_traced`, `traced_N_one`); `RestEnergy` (`Turn`, `turnWalk`, `card_turn`, `sourceArrivals`); `Recurrence` (`Retained`, `retainedTurns`, `markedTurns`, `card_markedTurns`); Mathlib.
Gives: `MarkedOpenResponse.markOf`, `MarkedOpenResponse.markedWalk_eq_mul_markOf` (1); `MarkedOpenResponse.Qproj_marked_Qproj` (2); `MarkedOpenResponse.ends_Qproj` (3); `MarkedOpenResponse.marked_open_response` (4); `MarkedOpenResponse.marked_open_ends` (5); `MarkedOpenResponse.marked_open_limit` (6); `MarkedOpenResponse.marked_open_response_turns`, `MarkedOpenResponse.marked_open_limit_turns` (7); `MarkedOpenResponse.marked_open_response_retained`, `MarkedOpenResponse.marked_open_limit_retained`, `MarkedOpenResponse.card_retainedAlong` (8); `MarkedOpenResponse.same_fraction` (9); `MarkedOpenResponse.response_empty_mark`, `MarkedOpenResponse.response_all_marked` (10); `MarkedOpenResponse.marked_open` (11).
-/

set_option linter.constructorNameAsVariable false

namespace ClosedDescription.MarkedOpenResponse

open scoped Matrix
open ClosedDescription.EndpointWeights ClosedDescription.RestEnergy

universe u v

/-! ## The mark -/

section Mark

variable {ι : Type u} [DecidableEq ι] {K : Type v} [Field K]

/-- **The mark** on a set `T` of states: the diagonal matrix with `1` on the states of `T` and `0` on the
others. A step of `P D_T` is a step that leaves a marked state. -/
def markOf (T : Finset ι) : Matrix ι ι K := Matrix.diagonal fun α => if α ∈ T then 1 else 0

/-- The empty mark is zero. -/
theorem markOf_empty : (markOf (∅ : Finset ι) : Matrix ι ι K) = 0 := by
  simp [markOf]

/-- With every state marked the mark is the identity. -/
theorem markOf_univ [Fintype ι] : (markOf (Finset.univ : Finset ι) : Matrix ι ι K) = 1 := by
  simp [markOf]

end Mark

/-- **The marked walk of the turns is the walk times the mark**: `B_T = B D_T`. -/
theorem markedWalk_eq_mul_markOf (T : Finset Turn) :
    markedWalk T = turnWalk * (markOf T : Matrix Turn Turn ℚ) := rfl

/-! ## The uniform projector, the mark and the ends -/

section General

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [Field K] [CharZero K]
variable (P : Matrix ι ι K)

omit [DecidableEq ι] [CharZero K] in
/-- An entry of the uniform projector: `Q_ij = 1/m`. -/
theorem Qproj_entry (i j : ι) : (Qproj : Matrix ι ι K) i j = (Fintype.card ι : K)⁻¹ := by
  simp [Qproj, onesM]

omit [DecidableEq ι] [CharZero K] in
/-- `Q P = Q` when the columns of `P` add up to one. -/
theorem Qproj_mul_of_col (hcol : onesM * P = onesM) : (Qproj : Matrix ι ι K) * P = Qproj := by
  rw [Qproj, Matrix.smul_mul, hcol]

omit [CharZero K] in
/-- `Q D_T Q = (|T|/m) Q`. -/
theorem Qproj_mark_Qproj (T : Finset ι) :
    (Qproj : Matrix ι ι K) * markOf T * Qproj =
      ((T.card : K) / (Fintype.card ι : K)) • (Qproj : Matrix ι ι K) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [markOf, Matrix.mul_diagonal, Qproj_entry, Matrix.smul_apply, smul_eq_mul]
  have e : ∀ k, (Fintype.card ι : K)⁻¹ * (if k ∈ T then (1 : K) else 0) * (Fintype.card ι : K)⁻¹ =
      if k ∈ T then (Fintype.card ι : K)⁻¹ * (Fintype.card ι : K)⁻¹ else 0 := by
    intro k
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  ring

omit [CharZero K] in
/-- **Statement 2: `Q P_T Q = (|T|/m) Q`.** Between two uniform projectors a marked step counts the
fraction of the marked states (the columns of `P` add up to one). -/
theorem Qproj_marked_Qproj (hcol : onesM * P = onesM) (T : Finset ι) :
    Qproj * (P * markOf T) * Qproj =
      ((T.card : K) / (Fintype.card ι : K)) • (Qproj : Matrix ι ι K) := by
  rw [← Matrix.mul_assoc, Qproj_mul_of_col P hcol, Qproj_mark_Qproj]

omit [DecidableEq ι] [CharZero K] in
/-- **Statement 3: the ends on the uniform projector**, `j_B · Q j_A = (Σ j_B)(Σ j_A)/m`. -/
theorem ends_Qproj (jA jB : ι → K) :
    jB ⬝ᵥ ((Qproj : Matrix ι ι K) *ᵥ jA) = (∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : K) := by
  have h : (Qproj : Matrix ι ι K) *ᵥ jA = fun _ => (Fintype.card ι : K)⁻¹ * ∑ i, jA i := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Qproj_entry, Finset.mul_sum]
  rw [h]
  simp only [dotProduct]
  rw [← Finset.sum_mul]
  ring

omit [CharZero K] in
/-- **Control: the empty mark gives the response zero.** -/
theorem response_empty_mark (z : K) :
    (1 - z • P)⁻¹ * (z • (P * markOf (∅ : Finset ι))) * (1 - z • P)⁻¹ = 0 := by
  rw [markOf_empty, Matrix.mul_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The split of the resolvent, with the regular part `R(z)` named: `(1 - zP)⁻¹ = (1 - z)⁻¹ Q + R(z)`. -/
theorem resolvent_eq [Nonempty ι] (hrow : P * onesM = onesM) (hcol : onesM * P = onesM) (z : K)
    (hz : z ≠ 1) (hN : IsUnit (Nmat P z).det) : (1 - z • P)⁻¹ = (1 - z)⁻¹ • Qproj + Rreg P z :=
  resolvent_split P hrow hcol z hz hN

/-- **Statement 4: the marked open response.** One marked step between two resolvents of a chain with unit
row and column sums: the double pole `z (|T|/m) (1 - z)⁻² Q`, the simple pole
`z (1 - z)⁻¹ (Q P_T R + R P_T Q)` and the regular part `z R P_T R`, exactly. -/
theorem marked_open_response (hrow : P * onesM = onesM) (hcol : onesM * P = onesM) (z : K)
    (hz : z ≠ 1) (hN : IsUnit (Nmat P z).det) (T : Finset ι) :
    (1 - z • P)⁻¹ * (z • (P * markOf T)) * (1 - z • P)⁻¹ =
      (z * ((T.card : K) / (Fintype.card ι : K)) * ((1 - z)⁻¹) ^ 2) • (Qproj : Matrix ι ι K) +
        (z * (1 - z)⁻¹) • (Qproj * (P * markOf T) * Rreg P z + Rreg P z * (P * markOf T) * Qproj) +
          z • (Rreg P z * (P * markOf T) * Rreg P z) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · ext i j
    exact isEmptyElim i
  have hQAQ : (Qproj : Matrix ι ι K) * (P * (markOf T * Qproj)) =
      ((T.card : K) / (Fintype.card ι : K)) • (Qproj : Matrix ι ι K) := by
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc]
    exact Qproj_marked_Qproj P hcol T
  rw [resolvent_eq P hrow hcol z hz hN]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hQAQ,
    smul_add]
  module

/-- **Statement 5: between two ends.** The double pole carries `(|T|/m) (Σ j_B)(Σ j_A)/m`; the other two
terms of the response are applied to the ends. -/
theorem marked_open_ends (hrow : P * onesM = onesM) (hcol : onesM * P = onesM) (z : K) (hz : z ≠ 1)
    (hN : IsUnit (Nmat P z).det) (T : Finset ι) (jA jB : ι → K) :
    jB ⬝ᵥ (((1 - z • P)⁻¹ * (z • (P * markOf T)) * (1 - z • P)⁻¹) *ᵥ jA) =
      z * ((T.card : K) / (Fintype.card ι : K)) * ((1 - z)⁻¹) ^ 2 *
          ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : K)) +
        z * (1 - z)⁻¹ *
          (jB ⬝ᵥ ((Qproj * (P * markOf T) * Rreg P z + Rreg P z * (P * markOf T) * Qproj) *ᵥ jA)) +
        z * (jB ⬝ᵥ ((Rreg P z * (P * markOf T) * Rreg P z) *ᵥ jA)) := by
  rw [marked_open_response P hrow hcol z hz hN T, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, ends_Qproj, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Statement 5 times `(1 - z)²`: the double pole becomes the value `z (|T|/m) (Σ j_B)(Σ j_A)/m`, the rest
carries a factor `1 - z`. -/
theorem marked_open_ends_mul (hrow : P * onesM = onesM) (hcol : onesM * P = onesM) (z : K) (hz : z ≠ 1)
    (hN : IsUnit (Nmat P z).det) (T : Finset ι) (jA jB : ι → K) :
    (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • P)⁻¹ * (z • (P * markOf T)) * (1 - z • P)⁻¹) *ᵥ jA)) =
      z * ((T.card : K) / (Fintype.card ι : K)) * ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : K)) +
        z * (1 - z) *
          (jB ⬝ᵥ ((Qproj * (P * markOf T) * Rreg P z + Rreg P z * (P * markOf T) * Qproj) *ᵥ jA)) +
        z * (1 - z) ^ 2 * (jB ⬝ᵥ ((Rreg P z * (P * markOf T) * Rreg P z) *ᵥ jA)) := by
  rw [marked_open_ends P hrow hcol z hz hN T jA jB]
  have h1z : (1 - z) ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have e1 : (1 - z) ^ 2 * ((1 - z)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h1z, one_pow]
  have e2 : (1 - z) ^ 2 * (1 - z)⁻¹ = 1 - z := by
    rw [sq, mul_assoc, mul_inv_cancel₀ h1z, mul_one]
  linear_combination
    (z * ((T.card : K) / (Fintype.card ι : K)) * ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : K))) * e1 +
      (z * (jB ⬝ᵥ ((Qproj * (P * markOf T) * Rreg P z + Rreg P z * (P * markOf T) * Qproj) *ᵥ jA))) * e2

/-- `Q R(z) = 0`: the regular part has no component along the uniform state. -/
theorem Qproj_mul_Rreg [Nonempty ι] (hcol : onesM * P = onesM) (z : K) (hN : IsUnit (Nmat P z).det) :
    (Qproj : Matrix ι ι K) * Rreg P z = 0 := by
  have hQN : (Qproj : Matrix ι ι K) * Nmat P z = Qproj := by
    rw [Nmat, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub, Q_mul_P P hcol, Q_mul_Q,
      sub_self, smul_zero, sub_zero]
  have hQNinv : (Qproj : Matrix ι ι K) * (Nmat P z)⁻¹ = Qproj := by
    calc (Qproj : Matrix ι ι K) * (Nmat P z)⁻¹ = Qproj * Nmat P z * (Nmat P z)⁻¹ := by rw [hQN]
      _ = Qproj := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hN, Matrix.mul_one]
  rw [Rreg, ← Matrix.mul_assoc, hQNinv, Matrix.mul_sub, Matrix.mul_one, Q_mul_Q, sub_self]

/-- `R(z) Q = 0`. -/
theorem Rreg_mul_Qproj [Nonempty ι] (z : K) : Rreg P z * (Qproj : Matrix ι ι K) = 0 := by
  rw [Rreg, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Q_mul_Q, sub_self, Matrix.mul_zero]

/-- **Control: every state marked.** The double pole has the coefficient `z (1 - z)⁻² Q`, and the simple
pole vanishes (`Q P R = Q R = 0`, `R P Q = R Q = 0`). -/
theorem response_all_marked (hrow : P * onesM = onesM) (hcol : onesM * P = onesM) (z : K) (hz : z ≠ 1)
    (hN : IsUnit (Nmat P z).det) :
    (1 - z • P)⁻¹ * (z • (P * markOf (Finset.univ : Finset ι))) * (1 - z • P)⁻¹ =
      (z * ((1 - z)⁻¹) ^ 2) • (Qproj : Matrix ι ι K) + z • (Rreg P z * P * Rreg P z) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · ext i j
    exact isEmptyElim i
  have h1 : (Qproj : Matrix ι ι K) * P * Rreg P z = 0 := by
    rw [Q_mul_P P hcol, Qproj_mul_Rreg P hcol z hN]
  have h2 : Rreg P z * P * (Qproj : Matrix ι ι K) = 0 := by
    rw [Matrix.mul_assoc, P_mul_Q P hrow, Rreg_mul_Qproj]
  rw [marked_open_response P hrow hcol z hz hN Finset.univ, markOf_univ, Matrix.mul_one, h1, h2, add_zero,
    smul_zero, add_zero, Finset.card_univ, div_self (card_ne_zero' (ι := ι) (K := K)), mul_one]

end General

/-! ## The limit at `z = 1` -/

section Limit

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- `z ↦ N(z) = 1 - z (P - Q)` is continuous. -/
theorem Nmat_continuous (P : Matrix ι ι ℝ) : Continuous fun z : ℝ => Nmat P z := by
  unfold Nmat
  fun_prop

/-- **Near `z = 1` the determinant of `N(z)` stays away from zero.** -/
theorem Nmat_det_eventually_ne (P : Matrix ι ι ℝ) (hN1 : (Nmat P 1).det ≠ 0) :
    ∀ᶠ z in nhds (1 : ℝ), (Nmat P z).det ≠ 0 :=
  (Nmat_continuous P).matrix_det.continuousAt.eventually_ne hN1

/-- **The regular part `R(z) = N(z)⁻¹ (1 - Q)` is continuous at `z = 1`** when `N(1)` is invertible. -/
theorem Rreg_continuousAt (P : Matrix ι ι ℝ) (hN1 : (Nmat P 1).det ≠ 0) :
    ContinuousAt (fun z : ℝ => Rreg P z) 1 := by
  have h1 : ContinuousAt Ring.inverse (Nmat P 1).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hN1
  have hinv : ContinuousAt (fun z : ℝ => (Nmat P z)⁻¹) 1 :=
    (continuousAt_matrix_inv (Nmat P 1) h1).comp (Nmat_continuous P).continuousAt
  exact hinv.mul continuousAt_const

/-- **Statement 6: the coefficient of the double pole.** For a real chain with unit row and column sums
whose unit eigenvalue is simple (`N(1)` invertible),
`(1 - z)² j_B · (1 - zP)⁻¹ (z P_T) (1 - zP)⁻¹ j_A → (|T|/m) (Σ j_B)(Σ j_A)/m` as `z → 1`, `z ≠ 1`. -/
theorem marked_open_limit (P : Matrix ι ι ℝ) (hrow : P * onesM = onesM) (hcol : onesM * P = onesM)
    (hN1 : (Nmat P 1).det ≠ 0) (T : Finset ι) (jA jB : ι → ℝ) :
    Filter.Tendsto
      (fun z : ℝ => (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • P)⁻¹ * (z • (P * markOf T)) * (1 - z • P)⁻¹) *ᵥ jA)))
      (nhdsWithin 1 {1}ᶜ)
      (nhds ((T.card : ℝ) / (Fintype.card ι : ℝ) * ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ)))) := by
  have hR := Rreg_continuousAt P hN1
  have hX : ContinuousAt (fun z : ℝ =>
      jB ⬝ᵥ ((Qproj * (P * markOf T) * Rreg P z + Rreg P z * (P * markOf T) * Qproj) *ᵥ jA)) 1 := by
    have hF : Continuous (fun M : Matrix ι ι ℝ =>
        jB ⬝ᵥ ((Qproj * (P * markOf T) * M + M * (P * markOf T) * Qproj) *ᵥ jA)) := by
      fun_prop
    exact hF.continuousAt.comp hR
  have hY : ContinuousAt (fun z : ℝ => jB ⬝ᵥ ((Rreg P z * (P * markOf T) * Rreg P z) *ᵥ jA)) 1 := by
    have hF : Continuous (fun M : Matrix ι ι ℝ => jB ⬝ᵥ ((M * (P * markOf T) * M) *ᵥ jA)) := by
      fun_prop
    exact hF.continuousAt.comp hR
  have hg : ContinuousAt (fun z : ℝ =>
      z * ((T.card : ℝ) / (Fintype.card ι : ℝ)) * ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ)) +
        z * (1 - z) *
          (jB ⬝ᵥ ((Qproj * (P * markOf T) * Rreg P z + Rreg P z * (P * markOf T) * Qproj) *ᵥ jA)) +
        z * (1 - z) ^ 2 * (jB ⬝ᵥ ((Rreg P z * (P * markOf T) * Rreg P z) *ᵥ jA))) 1 := by
    have h1 : Continuous (fun z : ℝ =>
        z * ((T.card : ℝ) / (Fintype.card ι : ℝ)) * ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ))) := by
      fun_prop
    have h2 : Continuous (fun z : ℝ => z * (1 - z)) := by fun_prop
    have h3 : Continuous (fun z : ℝ => z * (1 - z) ^ 2) := by fun_prop
    exact (h1.continuousAt.add (h2.continuousAt.mul hX)).add (h3.continuousAt.mul hY)
  have hev : ∀ᶠ z in nhdsWithin (1 : ℝ) {1}ᶜ,
      z * ((T.card : ℝ) / (Fintype.card ι : ℝ)) * ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ)) +
          z * (1 - z) *
            (jB ⬝ᵥ ((Qproj * (P * markOf T) * Rreg P z + Rreg P z * (P * markOf T) * Qproj) *ᵥ jA)) +
          z * (1 - z) ^ 2 * (jB ⬝ᵥ ((Rreg P z * (P * markOf T) * Rreg P z) *ᵥ jA)) =
        (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • P)⁻¹ * (z • (P * markOf T)) * (1 - z • P)⁻¹) *ᵥ jA)) := by
    have e1 : ∀ᶠ z in nhdsWithin (1 : ℝ) {1}ᶜ, (Nmat P z).det ≠ 0 :=
      (Nmat_det_eventually_ne P hN1).filter_mono nhdsWithin_le_nhds
    have e2 : ∀ᶠ z in nhdsWithin (1 : ℝ) {1}ᶜ, z ∈ ({1} : Set ℝ)ᶜ := eventually_mem_nhdsWithin
    filter_upwards [e1, e2] with z hz1 hz2
    exact (marked_open_ends_mul P hrow hcol z (Set.mem_compl_singleton_iff.1 hz2)
      (isUnit_iff_ne_zero.2 hz1) T jA jB).symm
  have hlim := Filter.Tendsto.congr' hev (tendsto_nhdsWithin_of_tendsto_nhds hg)
  convert hlim using 2
  simp

end Limit

/-! ## Real entries -/

section Transfer

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The row sums of a rational chain, read in the reals. -/
theorem map_mul_onesM (P : Matrix ι ι ℚ) (hrow : P * onesM = onesM) :
    P.map (Rat.cast : ℚ → ℝ) * onesM = onesM := by
  ext i j
  have h := congrFun (congrFun hrow i) j
  simp only [onesM, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, mul_one] at h ⊢
  exact_mod_cast h

omit [DecidableEq ι] in
/-- The column sums of a rational chain, read in the reals. -/
theorem onesM_mul_map (P : Matrix ι ι ℚ) (hcol : onesM * P = onesM) :
    onesM * P.map (Rat.cast : ℚ → ℝ) = onesM := by
  ext i j
  have h := congrFun (congrFun hcol i) j
  simp only [onesM, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, one_mul] at h ⊢
  exact_mod_cast h

/-- `N(z)` of a rational chain, read in the reals. -/
theorem Nmat_map (P : Matrix ι ι ℚ) (z : ℚ) :
    Nmat (P.map (Rat.cast : ℚ → ℝ)) (z : ℝ) = (Nmat P z).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp only [Nmat, Qproj, onesM, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- **A simple unit eigenvalue stays simple in the reals**: `det N(1)` is the image of the rational one. -/
theorem det_Nmat_map_one (P : Matrix ι ι ℚ) (hN1 : (Nmat P 1).det ≠ 0) :
    (Nmat (P.map (Rat.cast : ℚ → ℝ)) 1).det ≠ 0 := by
  have h := Nmat_map P 1
  rw [Rat.cast_one] at h
  have e : ((Nmat P 1).map (Rat.cast : ℚ → ℝ)).det = ((Nmat P 1).det : ℝ) := by
    have := (RingHom.map_det (Rat.castHom ℝ) (Nmat P 1)).symm
    rw [RingHom.mapMatrix_apply] at this
    exact this
  rw [h, e]
  exact_mod_cast hN1

end Transfer

/-! ## The 320 turns -/

/-- **Statement 7 (the identity): on the walk of the `320` turns**, `m = 320`. -/
theorem marked_open_response_turns (z : ℚ) (hz : z ≠ 1) (hN : IsUnit (Nmat turnWalk z).det)
    (T : Finset Turn) :
    (1 - z • turnWalk)⁻¹ * (z • (turnWalk * markOf T)) * (1 - z • turnWalk)⁻¹ =
      (z * ((T.card : ℚ) / 320) * ((1 - z)⁻¹) ^ 2) • (Qproj : Matrix Turn Turn ℚ) +
        (z * (1 - z)⁻¹) • (Qproj * (turnWalk * markOf T) * Rreg turnWalk z +
          Rreg turnWalk z * (turnWalk * markOf T) * Qproj) +
        z • (Rreg turnWalk z * (turnWalk * markOf T) * Rreg turnWalk z) := by
  rw [marked_open_response turnWalk turnWalk_mul_onesM onesM_mul_turnWalk z hz hN T, card_turn,
    Nat.cast_ofNat]

/-- **Statement 7 (the limit): on the walk of the `320` turns with real entries** the double pole has the
coefficient `(|T|/320) (Σ j_B)(Σ j_A)/320`. -/
theorem marked_open_limit_turns (T : Finset Turn) (jA jB : Turn → ℝ) :
    Filter.Tendsto
      (fun z : ℝ => (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • turnWalk.map (Rat.cast : ℚ → ℝ))⁻¹ *
        (z • (turnWalk.map (Rat.cast : ℚ → ℝ) * markOf T)) *
          (1 - z • turnWalk.map (Rat.cast : ℚ → ℝ))⁻¹) *ᵥ jA)))
      (nhdsWithin 1 {1}ᶜ) (nhds ((T.card : ℝ) / 320 * ((∑ i, jB i) * (∑ i, jA i) / 320))) := by
  have hl := marked_open_limit (turnWalk.map (Rat.cast : ℚ → ℝ))
    (map_mul_onesM turnWalk turnWalk_mul_onesM) (onesM_mul_map turnWalk onesM_mul_turnWalk)
    (det_Nmat_map_one turnWalk full_N_one) T jA jB
  rw [card_turn, Nat.cast_ofNat] at hl
  exact hl

/-- **Statement 9: the same fraction.** On the `320` turns, the closed form of a mark (the trace) has a
simple pole with the coefficient `|T|/320`, and the open form between two ends has a double pole with the
coefficient `|T|/320` times `(Σ j_B)(Σ j_A)/320`. -/
theorem same_fraction (T : Finset Turn) (z : ℚ) (hz : z ≠ 1) (hN : IsUnit (Nmat turnWalk z).det)
    (jA jB : Turn → ℚ) :
    Matrix.trace (markedWalk T * (1 - z • turnWalk)⁻¹) =
        ((T.card : ℚ) / 320) * (1 - z)⁻¹ + Matrix.trace (markedWalk T * Rreg turnWalk z) ∧
      jB ⬝ᵥ (((1 - z • turnWalk)⁻¹ * (z • markedWalk T) * (1 - z • turnWalk)⁻¹) *ᵥ jA) =
        z * ((T.card : ℚ) / 320) * ((1 - z)⁻¹) ^ 2 * ((∑ i, jB i) * (∑ i, jA i) / 320) +
          z * (1 - z)⁻¹ * (jB ⬝ᵥ ((Qproj * markedWalk T * Rreg turnWalk z +
            Rreg turnWalk z * markedWalk T * Qproj) *ᵥ jA)) +
          z * (jB ⬝ᵥ ((Rreg turnWalk z * markedWalk T * Rreg turnWalk z) *ᵥ jA)) := by
  refine ⟨trace_marked_resolvent T z hz hN, ?_⟩
  rw [markedWalk_eq_mul_markOf,
    marked_open_ends turnWalk turnWalk_mul_onesM onesM_mul_turnWalk z hz hN T jA jB, card_turn,
    Nat.cast_ofNat]

/-! ## The 296 retained turns -/

/-- **Statement 8 (the identity): on the traced chain of the `296` retained turns**, `m = 296`. -/
theorem marked_open_response_retained (h : Fin 5) (z : ℚ) (hz : z ≠ 1)
    (hN : IsUnit (Nmat (traced h) z).det) (T : Finset (Retained h)) :
    (1 - z • traced h)⁻¹ * (z • (traced h * markOf T)) * (1 - z • traced h)⁻¹ =
      (z * ((T.card : ℚ) / 296) * ((1 - z)⁻¹) ^ 2) • (Qproj : Matrix (Retained h) (Retained h) ℚ) +
        (z * (1 - z)⁻¹) • (Qproj * (traced h * markOf T) * Rreg (traced h) z +
          Rreg (traced h) z * (traced h * markOf T) * Qproj) +
        z • (Rreg (traced h) z * (traced h * markOf T) * Rreg (traced h) z) := by
  rw [marked_open_response (traced h) (traced_mul_onesM h) (onesM_mul_traced h) z hz hN T, card_retained,
    Nat.cast_ofNat]

/-- **Statement 8 (the limit): on the traced chain with real entries** the double pole has the coefficient
`(|T|/296) (Σ j_B)(Σ j_A)/296`. -/
theorem marked_open_limit_retained (h : Fin 5) (T : Finset (Retained h)) (jA jB : Retained h → ℝ) :
    Filter.Tendsto
      (fun z : ℝ => (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹ *
        (z • ((traced h).map (Rat.cast : ℚ → ℝ) * markOf T)) *
          (1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹) *ᵥ jA)))
      (nhdsWithin 1 {1}ᶜ) (nhds ((T.card : ℝ) / 296 * ((∑ i, jB i) * (∑ i, jA i) / 296))) := by
  have hl := marked_open_limit ((traced h).map (Rat.cast : ℚ → ℝ))
    (map_mul_onesM (traced h) (traced_mul_onesM h)) (onesM_mul_map (traced h) (onesM_mul_traced h))
    (det_Nmat_map_one (traced h) (traced_N_one h)) T jA jB
  rw [card_retained, Nat.cast_ofNat] at hl
  exact hl

/-- The retained turns that leave along `h`. -/
def retainedAlong (h : Fin 5) : Finset (Retained h) := Finset.univ.filter fun α => α.1.1.2 = h

/-- A turn is retained exactly when it does not start at a recorded arrival. -/
theorem retained_iff_not_recorded (h : Fin 5) (τ : Turn) :
    Recurrence.Retained h τ ↔ τ.1.1 ∉ sourceArrivals h := by
  simp [Recurrence.Retained, sourceArrivals]

/-- The retained turns along `h` are the marked turns `T_h` of the library, read on the retained turns. -/
theorem retainedAlong_eq_subtype (h : Fin 5) :
    retainedAlong h = (Recurrence.markedTurns h).subtype fun τ => τ.1.1 ∉ sourceArrivals h := by
  ext α
  rw [Finset.mem_subtype]
  simp only [retainedAlong, Recurrence.markedTurns, Recurrence.retainedTurns, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun hα => ⟨(retained_iff_not_recorded h α.1).2 α.2, hα⟩, fun hα => hα.2⟩

/-- **Sixty retained turns leave along `h`** (`Recurrence.card_markedTurns`): the fraction `60/296`. -/
theorem card_retainedAlong (h : Fin 5) : (retainedAlong h).card = 60 := by
  rw [retainedAlong_eq_subtype, Finset.card_subtype, Finset.filter_true_of_mem,
    Recurrence.card_markedTurns]
  intro τ hτ
  simp only [Recurrence.markedTurns, Recurrence.retainedTurns, Finset.mem_filter, Finset.mem_univ,
    true_and] at hτ
  exact (retained_iff_not_recorded h τ).1 hτ.1

/-- **The fraction of the retained turns along `h` is `60/296`** (both counts of the library). -/
theorem fraction_retainedAlong (h : Fin 5) :
    ((retainedAlong h).card : ℝ) / (Fintype.card (Retained h) : ℝ) = 60 / 296 := by
  rw [card_retainedAlong, card_retained]
  norm_num

/-- **Statement 8 (the sixty turns along `h`)**: the double pole has the coefficient
`(60/296) (Σ j_B)(Σ j_A)/296`. -/
theorem marked_open_limit_along (h : Fin 5) (jA jB : Retained h → ℝ) :
    Filter.Tendsto
      (fun z : ℝ => (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹ *
        (z • ((traced h).map (Rat.cast : ℚ → ℝ) * markOf (retainedAlong h))) *
          (1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹) *ᵥ jA)))
      (nhdsWithin 1 {1}ᶜ) (nhds (60 / 296 * ((∑ i, jB i) * (∑ i, jA i) / 296))) := by
  have hl := marked_open_limit_retained h (retainedAlong h) jA jB
  rw [card_retainedAlong, Nat.cast_ofNat] at hl
  exact hl

/-! ## The four statements in one -/

/-- **Statement 11: the marked open response**, statements 4, 6, 7 and 8 in one theorem. -/
theorem marked_open :
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [Field K] [CharZero K]
        (P : Matrix ι ι K), P * onesM = onesM → onesM * P = onesM → ∀ z : K, z ≠ 1 →
        IsUnit (Nmat P z).det → ∀ T : Finset ι,
        (1 - z • P)⁻¹ * (z • (P * markOf T)) * (1 - z • P)⁻¹ =
          (z * ((T.card : K) / (Fintype.card ι : K)) * ((1 - z)⁻¹) ^ 2) • (Qproj : Matrix ι ι K) +
            (z * (1 - z)⁻¹) • (Qproj * (P * markOf T) * Rreg P z + Rreg P z * (P * markOf T) * Qproj) +
              z • (Rreg P z * (P * markOf T) * Rreg P z)) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ),
        P * onesM = onesM → onesM * P = onesM → (Nmat P 1).det ≠ 0 →
        ∀ (T : Finset ι) (jA jB : ι → ℝ),
        Filter.Tendsto
          (fun z : ℝ => (1 - z) ^ 2 *
            (jB ⬝ᵥ (((1 - z • P)⁻¹ * (z • (P * markOf T)) * (1 - z • P)⁻¹) *ᵥ jA)))
          (nhdsWithin 1 {1}ᶜ)
          (nhds ((T.card : ℝ) / (Fintype.card ι : ℝ) *
            ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ))))) ∧
    (∀ z : ℚ, z ≠ 1 → IsUnit (Nmat turnWalk z).det → ∀ T : Finset Turn,
        (1 - z • turnWalk)⁻¹ * (z • (turnWalk * markOf T)) * (1 - z • turnWalk)⁻¹ =
          (z * ((T.card : ℚ) / 320) * ((1 - z)⁻¹) ^ 2) • (Qproj : Matrix Turn Turn ℚ) +
            (z * (1 - z)⁻¹) • (Qproj * (turnWalk * markOf T) * Rreg turnWalk z +
              Rreg turnWalk z * (turnWalk * markOf T) * Qproj) +
            z • (Rreg turnWalk z * (turnWalk * markOf T) * Rreg turnWalk z)) ∧
    (∀ (T : Finset Turn) (jA jB : Turn → ℝ),
        Filter.Tendsto
          (fun z : ℝ => (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • turnWalk.map (Rat.cast : ℚ → ℝ))⁻¹ *
            (z • (turnWalk.map (Rat.cast : ℚ → ℝ) * markOf T)) *
              (1 - z • turnWalk.map (Rat.cast : ℚ → ℝ))⁻¹) *ᵥ jA)))
          (nhdsWithin 1 {1}ᶜ) (nhds ((T.card : ℝ) / 320 * ((∑ i, jB i) * (∑ i, jA i) / 320)))) ∧
    (∀ (h : Fin 5) (z : ℚ), z ≠ 1 → IsUnit (Nmat (traced h) z).det → ∀ T : Finset (Retained h),
        (1 - z • traced h)⁻¹ * (z • (traced h * markOf T)) * (1 - z • traced h)⁻¹ =
          (z * ((T.card : ℚ) / 296) * ((1 - z)⁻¹) ^ 2) • (Qproj : Matrix (Retained h) (Retained h) ℚ) +
            (z * (1 - z)⁻¹) • (Qproj * (traced h * markOf T) * Rreg (traced h) z +
              Rreg (traced h) z * (traced h * markOf T) * Qproj) +
            z • (Rreg (traced h) z * (traced h * markOf T) * Rreg (traced h) z)) ∧
    (∀ (h : Fin 5) (T : Finset (Retained h)) (jA jB : Retained h → ℝ),
        Filter.Tendsto
          (fun z : ℝ => (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹ *
            (z • ((traced h).map (Rat.cast : ℚ → ℝ) * markOf T)) *
              (1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹) *ᵥ jA)))
          (nhdsWithin 1 {1}ᶜ) (nhds ((T.card : ℝ) / 296 * ((∑ i, jB i) * (∑ i, jA i) / 296)))) ∧
    (∀ h : Fin 5, (retainedAlong h).card = 60 ∧
      ((retainedAlong h).card : ℝ) / (Fintype.card (Retained h) : ℝ) = 60 / 296 ∧
      ∀ jA jB : Retained h → ℝ,
        Filter.Tendsto
          (fun z : ℝ => (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹ *
            (z • ((traced h).map (Rat.cast : ℚ → ℝ) * markOf (retainedAlong h))) *
              (1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹) *ᵥ jA)))
          (nhdsWithin 1 {1}ᶜ) (nhds (60 / 296 * ((∑ i, jB i) * (∑ i, jA i) / 296)))) :=
  ⟨fun P hrow hcol z hz hN T => marked_open_response P hrow hcol z hz hN T,
    fun P hrow hcol hN1 T jA jB => marked_open_limit P hrow hcol hN1 T jA jB,
    fun z hz hN T => marked_open_response_turns z hz hN T,
    fun T jA jB => marked_open_limit_turns T jA jB,
    fun h z hz hN T => marked_open_response_retained h z hz hN T,
    fun h T jA jB => marked_open_limit_retained h T jA jB,
    fun h => ⟨card_retainedAlong h, fraction_retainedAlong h, fun jA jB => marked_open_limit_along h jA jB⟩⟩

end ClosedDescription.MarkedOpenResponse
