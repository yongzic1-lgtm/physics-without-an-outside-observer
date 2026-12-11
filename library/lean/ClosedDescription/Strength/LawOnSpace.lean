import Mathlib
import ClosedDescription.Strength.ResponseBetweenEnds
import ClosedDescription.Equations.Kernel
import ClosedDescription.Ends.KeptTurns
import ClosedDescription.Strength.MarkedOpenResponse
import ClosedDescription.Ends.EndpointWeights

/-!
# The law on space: the coefficient of the pole between two ends is the strength

On the two sheets of positions at the wave vector `p`, the walk on the 160 arrivals is
`B_p = Recurrence.twoSheetsP w`, with the phases `w = LongWavelength.phase p ε`; the walk on the 640 turns of
the two sheets is `turnsP w`. A matrix acts from its column to its row. Both walks are products of the same two
factors: `up` (a turn starts at an arrival, on its own sheet) and `down w` (a turn ends at an arrival of the
other sheet, with the phase of the line of that arrival).

* **Two products of the same two factors.** `endAt * startAt = B` and `startAt * endAt = 4 turnWalk`
  (`endAt_mul_startAt`, `startAt_mul_endAt`); hence `down w * up = twoSheetsP w` (`down_mul_up`), and
  `turnsP w = up * down w` has the entry `[i ≠ j] w_i(τ') [τ' starts where τ ends]` (`turnsP_apply`); at the
  phases one it is `4 turnWalk` between the sheets (`turnsP_one_apply`).
* **The inverse pushed through.** For matrices `U`, `D` over a commutative ring, `1 - z UD` is invertible
  exactly when `1 - z DU` is, and then `(1 - z UD)⁻¹ = 1 + z U (1 - z DU)⁻¹ D` (`inv_push`,
  `isUnit_push_iff`; not without the invertibility, `inv_push_needs_unit`). The response between two ends on
  the turns is the contact term `b · a` plus the response on the arrivals between the ends `down w a` and
  `b up` (`turnsResponse_eq`); at `ε = 0` neither kernel is invertible and the identity fails
  (`turnsResponse_eq_needs_unit`).
* **The limit on the turns.** The limit of the response on the arrivals holds also for an end that moves with
  `ε` (`response_tendsto_family`). The columns of `down 1` and the rows of `up` add up to one, so
  `(ε²/6) b·(1 - u turnsP)⁻¹a → (Σ b)(Σ a)/640 · 1/(μ² + |p|²)` (`turns_tendsto`); an end whose entries add up
  to zero has no pole (`turns_tendsto_zero`).
* **The turns of the reference of a source eliminated.** On the kept and the eliminated turns of the two
  sheets the walk has four blocks; two eliminated turns in succession are never followed by a third
  (`goneGone_sq`). Between ends on the kept turns the response through the first returns is the response
  through the whole walk, the ends extended by zero (`kept_response`); it has the same limit (`kept_tendsto`).
* **The coefficient is the strength.** The stationary state gives `1/592` to each of the 592 kept turns of the
  two sheets (`sum_stationary`); a step marked along `h` carries the mark `c` on the 120 of them that leave
  along `h` (`sum_marked`: `c · 60/296`). One first return after the marked turns is a source whose response,
  over the response to the unit source, tends to `c · 60/296` for every reading with `Σ b ≠ 0`
  (`coefficient_is_strength`); for `c = (9/250) x` this is the registered weight `weightTwo x`
  (`coefficient_registered`). A reading whose entries add up to zero has no pole
  (`coefficient_zero_reading`); with every kept turn marked the ratio tends to `c`
  (`coefficient_all_marked`).

Thing: the walk on the turns of the two sheets of positions at a wave vector; a source at its reference.
Unknown: the coefficient of the pole between a registered source and any reading.
Uses: `Problem.Graph.B`; `RestEnergy.Turn`, `RestEnergy.turnWalk`, `RestEnergy.sum_turn`;
  `Recurrence.twoSheetsP`; `LongWavelength.phase`; `ResponseBetweenEnds` (`stepWeightAt`, `law`, `response`,
  `response_tendsto`, `phase_zero`, `continuous_phase`, `stepWeightAt_zero`, `law_zero`,
  `twoSheetsP_one_mulVec`, `tendsto_step_sq`); `Kernel.kernel_def`, `Kernel.firstReturn`, `Kernel.det_kernel`,
  `Kernel.inv_kept`; `KeptTurns` (`Kept`, `Gone`, `sides`, `card_kept`); `EndpointWeights` (`inO`, `BOO_point`,
  `weightTwo`, `weightTwo_eq`); `MarkedOpenResponse` (`retainedAlong`, `card_retainedAlong`); Mathlib (matrices
  and their inverses, block matrices, limits).
Gives: `down_mul_up`, `turnsP_apply`; `inv_push`; `turnsResponse_eq`; `response_tendsto_family`;
  `turns_tendsto`; `goneGone_sq`, `kept_response`; `kept_tendsto`; `marked_source_tendsto`;
  `coefficient_is_strength`, `coefficient_registered`.
-/

namespace ClosedDescription.LawOnSpace

open Filter Topology
open Problem.Graph (Flag B)
open scoped Matrix

noncomputable section

/-! ## The two factors -/

/-- A turn starts at an arrival: the entry `(τ, x)` is one when the turn `τ` starts at the arrival `x`. -/
def startAt : Matrix RestEnergy.Turn Flag ℂ := fun τ x => if τ.1.1 = x then 1 else 0

/-- A turn ends at an arrival: the entry `(x, τ)` is one when the turn `τ` leads to the arrival `x`. -/
def endAt : Matrix Flag RestEnergy.Turn ℂ := fun x τ => if τ.target = x then 1 else 0

/-- The phase of the line `t` on the sheet `i`: `w t` on the first sheet, its conjugate on the second. -/
def sheetPhase (w : Fin 5 → ℂ) (i : Fin 2) (t : Fin 5) : ℂ := if i = 0 then w t else star (w t)

/-- From a turn on one sheet to the arrival where it ends, on the other sheet, with the phase of the line of
that arrival. -/
def down (w : Fin 5 → ℂ) : Matrix (Fin 2 × Flag) (Fin 2 × RestEnergy.Turn) ℂ :=
  fun a b => if a.1 = b.1 then 0 else sheetPhase w a.1 a.2.2 * endAt a.2 b.2

/-- From an arrival to the turns that start there, on the same sheet. -/
def up : Matrix (Fin 2 × RestEnergy.Turn) (Fin 2 × Flag) ℂ :=
  fun a b => if a.1 = b.1 then startAt a.2 b.2 else 0

/-- The walk on the turns of the two sheets at the phases `w`. -/
def turnsP (w : Fin 5 → ℂ) : Matrix (Fin 2 × RestEnergy.Turn) (Fin 2 × RestEnergy.Turn) ℂ := up * down w

/-! ## Statement 1: the arrivals and the turns -/

/-- **Statement 1 (a).** The turns that start at the arrival `y` and lead to the arrival `x` are counted by
`B x y`: `endAt * startAt = B`. -/
theorem endAt_mul_startAt : endAt * startAt = Problem.Graph.B.map (fun n : ℕ => (n : ℂ)) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.map_apply]
  calc ∑ τ : RestEnergy.Turn, endAt x τ * startAt τ y
      = ∑ τ : RestEnergy.Turn, (fun (z : Flag) (s : Fin 5) =>
          (if ((Problem.Graph.step z.1 s, s) : Flag) = x then (1 : ℂ) else 0) *
            (if z = y then (1 : ℂ) else 0)) τ.1.1 τ.1.2 := rfl
    _ = ∑ z : Flag, ∑ s : Fin 5, if s ≠ z.2 then
          (if ((Problem.Graph.step z.1 s, s) : Flag) = x then (1 : ℂ) else 0) *
            (if z = y then (1 : ℂ) else 0) else 0 :=
        RestEnergy.sum_turn (fun (z : Flag) (s : Fin 5) =>
          (if ((Problem.Graph.step z.1 s, s) : Flag) = x then (1 : ℂ) else 0) *
            (if z = y then (1 : ℂ) else 0))
    _ = ∑ s : Fin 5, if s ≠ y.2 then
          (if ((Problem.Graph.step y.1 s, s) : Flag) = x then (1 : ℂ) else 0) else 0 := by
        rw [Fintype.sum_eq_single y]
        · simp
        · intro z hz
          simp [hz]
    _ = if x.2 ≠ y.2 then
          (if ((Problem.Graph.step y.1 x.2, x.2) : Flag) = x then (1 : ℂ) else 0) else 0 :=
        Fintype.sum_eq_single x.2 fun s hs => by
          have hx : ((Problem.Graph.step y.1 s, s) : Flag) ≠ x := fun h => hs (congrArg Prod.snd h)
          simp [hx]
    _ = ((B x y : ℕ) : ℂ) := by
        by_cases h12 : x.2 = y.2
        · have hB : B x y = 0 := by simp [Problem.Graph.B, h12]
          simp [hB, h12]
        · by_cases h4 : x.1.1 = symmDiff y.1.1 (Problem.Graph.g x.2)
          · have hx : ((Problem.Graph.step y.1 x.2, x.2) : Flag) = x :=
              Prod.ext (Subtype.ext h4.symm) rfl
            have hB : B x y = 1 := by simp [Problem.Graph.B, h12, h4]
            simp [hB, h12, hx]
          · have hx : ((Problem.Graph.step y.1 x.2, x.2) : Flag) ≠ x :=
              fun h => h4 (congrArg (fun z : Flag => z.1.1) h).symm
            have hB : B x y = 0 := by simp [Problem.Graph.B, h4]
            simp [hB, h12, hx]

/-- **Statement 1 (b).** A turn followed by the turns that start where it ends: `startAt * endAt` is four
times the walk on the turns. -/
theorem startAt_mul_endAt :
    startAt * endAt = (4 : ℂ) • RestEnergy.turnWalk.map (fun q : ℚ => (q : ℂ)) := by
  ext τ' τ
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fintype.sum_eq_single τ'.1.1]
  · have e1 : startAt τ' τ'.1.1 = 1 := ite_eq_left rfl
    by_cases h : τ'.1.1 = τ.target
    · have e2 : endAt τ'.1.1 τ = 1 := ite_eq_left h.symm
      have e3 : RestEnergy.turnWalk τ' τ = 1 / 4 := ite_eq_left h
      rw [e1, e2, e3]
      norm_num
    · have e2 : endAt τ'.1.1 τ = 0 := ite_eq_right (Ne.symm h)
      have e3 : RestEnergy.turnWalk τ' τ = 0 := ite_eq_right h
      rw [e1, e2, e3]
      norm_num
  · intro x hx
    have hs : startAt τ' x = 0 := ite_eq_right (Ne.symm hx)
    rw [hs, zero_mul]

/-- Statement 1 (a), entry by entry. -/
theorem sum_endAt_mul_startAt (x y : Flag) :
    ∑ τ : RestEnergy.Turn, endAt x τ * startAt τ y = (B x y : ℂ) := by
  have e := congrFun (congrFun endAt_mul_startAt x) y
  rw [Matrix.mul_apply, Matrix.map_apply] at e
  exact e

/-! ## Statement 2: the two products of the same two factors -/

/-- **Statement 2 (a).** The walk on the arrivals of the two sheets is `down w * up`. -/
theorem down_mul_up (w : Fin 5 → ℂ) : down w * up = Recurrence.twoSheetsP w := by
  ext ⟨i, x⟩ ⟨k, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hB := sum_endAt_mul_startAt x y
  fin_cases i <;> fin_cases k <;>
    simp [down, up, Recurrence.twoSheetsP, sheetPhase, mul_assoc, ← Finset.mul_sum, hB]

/-- **Statement 2 (b).** The entries of the walk on the turns of the two sheets: zero on one sheet; from the
turn `τ` to the turn `τ'` that starts where `τ` ends, the phase of the line in of `τ'` on its sheet. -/
theorem turnsP_apply (w : Fin 5 → ℂ) (i j : Fin 2) (τ' τ : RestEnergy.Turn) :
    turnsP w (i, τ') (j, τ) =
      if i = j then 0 else sheetPhase w i τ'.1.1.2 * (if τ'.1.1 = τ.target then 1 else 0) := by
  have hx : ∀ k : Fin 2, ∑ x : Flag, up (i, τ') (k, x) * down w (k, x) (j, τ) =
      up (i, τ') (k, τ'.1.1) * down w (k, τ'.1.1) (j, τ) := by
    intro k
    refine Fintype.sum_eq_single τ'.1.1 fun x hx => ?_
    have hs : startAt τ' x = 0 := ite_eq_right (Ne.symm hx)
    simp [up, hs]
  rw [turnsP, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hx]
  rw [Fin.sum_univ_two]
  have hst : startAt τ' τ'.1.1 = 1 := ite_eq_left rfl
  by_cases ht : τ'.1.1 = τ.target
  · have he : endAt τ'.1.1 τ = 1 := ite_eq_left ht.symm
    rw [ite_eq_left ht]
    fin_cases i <;> fin_cases j <;> simp [up, down, sheetPhase, hst, he]
  · have he : endAt τ'.1.1 τ = 0 := ite_eq_right (Ne.symm ht)
    rw [ite_eq_right ht]
    fin_cases i <;> fin_cases j <;> simp [up, down, sheetPhase, hst, he]

/-- **Statement 2 (c).** At the phases one the walk on the turns is four times the walk on the turns between
the sheets. -/
theorem turnsP_one_apply (i j : Fin 2) (τ' τ : RestEnergy.Turn) :
    turnsP (fun _ => 1) (i, τ') (j, τ) = if i = j then 0 else 4 * (RestEnergy.turnWalk τ' τ : ℂ) := by
  rw [turnsP_apply]
  have hs : sheetPhase (fun _ => (1 : ℂ)) i τ'.1.1.2 = 1 := by
    unfold sheetPhase
    split_ifs <;> simp
  rw [hs, one_mul]
  by_cases ht : τ'.1.1 = τ.target
  · have e3 : RestEnergy.turnWalk τ' τ = 1 / 4 := ite_eq_left ht
    rw [ite_eq_left ht, e3]
    norm_num
  · have e3 : RestEnergy.turnWalk τ' τ = 0 := ite_eq_right ht
    rw [ite_eq_right ht, e3]
    simp

/-! ## Statement 3: the inverse pushed through a product -/

/-- **Statement 3.** For matrices `U : m × n` and `D : n × m` over a commutative ring: if `1 - z DU` is
invertible, so is `1 - z UD`, with `(1 - z UD)⁻¹ = 1 + z U (1 - z DU)⁻¹ D`. -/
theorem inv_push {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (U : Matrix m n R) (D : Matrix n m R) (z : R) (h : IsUnit (1 - z • (D * U))) :
    IsUnit (1 - z • (U * D)) ∧ (1 - z • (U * D))⁻¹ = 1 + z • (U * (1 - z • (D * U))⁻¹ * D) := by
  have hdet : IsUnit (1 - z • (D * U)).det := (Matrix.isUnit_iff_isUnit_det _).1 h
  have hN : (1 - z • (D * U)) * (1 - z • (D * U))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  set N := (1 - z • (D * U))⁻¹ with hNdef
  have e : U * N * D - z • (U * D * (U * N * D)) = U * D := by
    have h1 : U * ((1 - z • (D * U)) * N) * D = U * D := by rw [hN, Matrix.mul_one]
    refine Eq.trans ?_ h1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have key : (1 - z • (U * D)) * (1 + z • (U * N * D)) = 1 := by
    have e2 : z • (U * N * D) - (z * z) • (U * D * (U * N * D)) = z • (U * D) := by
      rw [← smul_smul, ← smul_sub, e]
    calc (1 - z • (U * D)) * (1 + z • (U * N * D))
        = 1 + (z • (U * N * D) - (z * z) • (U * D * (U * N * D))) - z • (U * D) := by
          rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          abel
      _ = 1 := by rw [e2, add_sub_cancel_right]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse key),
    Matrix.inv_eq_right_inv key⟩

/-- `1 - z DU` is invertible exactly when `1 - z UD` is. -/
theorem isUnit_push_iff {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (U : Matrix m n R) (D : Matrix n m R) (z : R) :
    IsUnit (1 - z • (D * U)) ↔ IsUnit (1 - z • (U * D)) :=
  ⟨fun h => (inv_push U D z h).1, fun h => (inv_push D U z h).1⟩

/-- The control: without the invertibility of `1 - z DU` the right side is not the inverse. With
`U = D = 1` and `z = 1` on one index, `1 - z DU = 0`; the inverse of `0` is `0`, the right side is `1`. -/
theorem inv_push_needs_unit :
    ∃ (U D : Matrix Unit Unit ℚ) (z : ℚ), ¬ IsUnit (1 - z • (D * U)) ∧
      (1 - z • (U * D))⁻¹ ≠ 1 + z • (U * (1 - z • (D * U))⁻¹ * D) := by
  refine ⟨1, 1, 1, ?_, ?_⟩
  · simp
  · simp

/-! ## Statement 4: the response on the turns through the response on the arrivals -/

/-- The response between the ends `a` and `b` on the turns of the two sheets at the wave vector `p`:
`b · (1 - u turnsP)⁻¹ a`, the pairing without conjugation. -/
def turnsResponse (p : Fin 5 → ℝ) (μ ε : ℝ) (a b : Fin 2 × RestEnergy.Turn → ℂ) : ℂ :=
  b ⬝ᵥ ((1 - ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ) • turnsP (LongWavelength.phase p ε))⁻¹ *ᵥ a)

/-- The law of the walk on the arrivals of the two sheets, `1 - u down up`. -/
theorem law_eq_down_up (p : Fin 5 → ℝ) (μ ε : ℝ) :
    ResponseBetweenEnds.law p μ ε =
      1 - ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ) • (down (LongWavelength.phase p ε) * up) := by
  rw [ResponseBetweenEnds.law, down_mul_up]

/-- **Statement 4.** Where the law on the arrivals is invertible, the response on the turns is the contact
term `b · a` plus `u` times the response on the arrivals between the ends `down w a` and `b up`. -/
theorem turnsResponse_eq (p : Fin 5 → ℝ) (μ ε : ℝ) (hK : IsUnit (ResponseBetweenEnds.law p μ ε))
    (a b : Fin 2 × RestEnergy.Turn → ℂ) :
    turnsResponse p μ ε a b = b ⬝ᵥ a + ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ) *
      ResponseBetweenEnds.response p μ ε (down (LongWavelength.phase p ε) *ᵥ a) (b ᵥ* up) := by
  rw [law_eq_down_up] at hK
  have hinv := (inv_push up (down (LongWavelength.phase p ε)) _ hK).2
  rw [turnsResponse, turnsP, hinv, ResponseBetweenEnds.response, law_eq_down_up, Matrix.add_mulVec,
    Matrix.one_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec b up]

/-- At `ε = 0` the law on the arrivals is not invertible: it sends the vector of ones to zero. -/
theorem law_zero_not_isUnit (p : Fin 5 → ℝ) (μ : ℝ) : ¬ IsUnit (ResponseBetweenEnds.law p μ 0) := by
  intro hu
  have hdet : (ResponseBetweenEnds.law p μ 0).det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  apply hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ => 1, fun h => ?_, ?_⟩
  · have h1 := congrFun h (0, (Problem.Graph.vEmpty, 0))
    simp at h1
  · rw [ResponseBetweenEnds.law_zero, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ResponseBetweenEnds.twoSheetsP_one_mulVec, smul_smul]
    norm_num

/-- At `ε = 0` the kernel of the walk on the turns is not invertible either (statement 3). -/
theorem turns_zero_not_isUnit (p : Fin 5 → ℝ) (μ : ℝ) :
    ¬ IsUnit (1 - ((ResponseBetweenEnds.stepWeightAt μ 0 : ℝ) : ℂ) • turnsP (LongWavelength.phase p 0)) := by
  intro hu
  apply law_zero_not_isUnit p μ
  rw [law_eq_down_up]
  exact (isUnit_push_iff up (down (LongWavelength.phase p 0)) _).2 hu

/-- **Statement 4, the control.** Without the invertibility of the law the identity fails: at `ε = 0` both
inverses are `0`, the left side is `0` and the right side is `b · a`, which is `1` for the unit end at one turn. -/
theorem turnsResponse_eq_needs_unit (p : Fin 5 → ℝ) (μ : ℝ) :
    ¬ IsUnit (ResponseBetweenEnds.law p μ 0) ∧
      ∃ a b : Fin 2 × RestEnergy.Turn → ℂ, turnsResponse p μ 0 a b ≠ b ⬝ᵥ a +
        ((ResponseBetweenEnds.stepWeightAt μ 0 : ℝ) : ℂ) *
          ResponseBetweenEnds.response p μ 0 (down (LongWavelength.phase p 0) *ᵥ a) (b ᵥ* up) := by
  refine ⟨law_zero_not_isUnit p μ, ?_⟩
  let τ₀ : RestEnergy.Turn := ⟨((Problem.Graph.vEmpty, 0), 1), by decide⟩
  refine ⟨Pi.single (0, τ₀) 1, Pi.single (0, τ₀) 1, ?_⟩
  have hT : turnsResponse p μ 0 (Pi.single (0, τ₀) 1) (Pi.single (0, τ₀) 1) = 0 := by
    rw [turnsResponse, Matrix.nonsing_inv_apply_not_isUnit _ (fun h => turns_zero_not_isUnit p μ
      ((Matrix.isUnit_iff_isUnit_det _).2 h)), Matrix.zero_mulVec, dotProduct_zero]
  have hR : ∀ a b : Fin 2 × Flag → ℂ, ResponseBetweenEnds.response p μ 0 a b = 0 := by
    intro a b
    rw [ResponseBetweenEnds.response, Matrix.nonsing_inv_apply_not_isUnit _ (fun h =>
      law_zero_not_isUnit p μ ((Matrix.isUnit_iff_isUnit_det _).2 h)), Matrix.zero_mulVec, dotProduct_zero]
  rw [hT, hR, mul_zero, add_zero, dotProduct_single, Pi.single_eq_same, mul_one]
  exact zero_ne_one

/-! ## Statement 5: the limit on the arrivals for an end that moves with `ε` -/

theorem mulVec_eq {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℂ) (v : κ → ℂ) (i : ι) :
    (M *ᵥ v) i = ∑ j, M i j * v j := rfl

theorem vecMul_eq {ι κ : Type*} [Fintype ι] (v : ι → ℂ) (M : Matrix ι κ ℂ) (j : κ) :
    (v ᵥ* M) j = ∑ i, v i * M i j := rfl

theorem dotProduct_eq {ι : Type*} [Fintype ι] (v w : ι → ℂ) : v ⬝ᵥ w = ∑ i, v i * w i := rfl

/-- The response is linear in the end `a`: it is the sum of the responses to the unit ends. -/
theorem response_eq_sum (p : Fin 5 → ℝ) (μ ε : ℝ) (a b : Fin 2 × Flag → ℂ) :
    ResponseBetweenEnds.response p μ ε a b =
      ∑ x, a x * ResponseBetweenEnds.response p μ ε (Pi.single x 1) b := by
  simp only [ResponseBetweenEnds.response, Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
  rw [dotProduct_eq]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **Statement 5.** For `Σ p = 0` and `μ² + |p|² ≠ 0`, and an end `a_ε` that tends to `a₀` entry by entry:
`(ε²/6) b · K⁻¹ a_ε → (Σ b)(Σ a₀)/160 · 1/(μ² + |p|²)`. -/
theorem response_tendsto_family (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (aε : ℝ → Fin 2 × Flag → ℂ) (a₀ : Fin 2 × Flag → ℂ)
    (ha : ∀ x, Tendsto (fun ε => aε ε x) (nhdsWithin 0 {0}ᶜ) (nhds (a₀ x))) (b : Fin 2 × Flag → ℂ) :
    Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * ResponseBetweenEnds.response p μ ε (aε ε) b)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((∑ x, b x) * (∑ x, a₀ x) / 160 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ))) := by
  have hx : ∀ x : Fin 2 × Flag, Tendsto (fun ε => aε ε x *
      (((ε ^ 2 / 6 : ℝ) : ℂ) * ResponseBetweenEnds.response p μ ε (Pi.single x 1) b))
      (nhdsWithin 0 {0}ᶜ) (nhds (a₀ x * ((∑ y, b y) * (∑ y, (Pi.single x (1 : ℂ) : Fin 2 × Flag → ℂ) y) /
        160 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ)))) :=
    fun x => (ha x).mul (ResponseBetweenEnds.response_tendsto p hp μ hm (Pi.single x 1) b).2
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 2 × Flag)) fun x _ => hx x
  have h1 : ∀ x : Fin 2 × Flag, ∑ y, (Pi.single x (1 : ℂ) : Fin 2 × Flag → ℂ) y = 1 :=
    fun x => Fintype.sum_pi_single' x 1
  have hval : ∑ x, a₀ x * ((∑ y, b y) * (∑ y, (Pi.single x (1 : ℂ) : Fin 2 × Flag → ℂ) y) / 160 *
      ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ)) =
      (∑ x, b x) * (∑ x, a₀ x) / 160 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) := by
    simp only [h1, mul_one]
    rw [← Finset.sum_mul]
    ring
  rw [hval] at hsum
  refine Filter.Tendsto.congr (fun ε => ?_) hsum
  rw [response_eq_sum p μ ε (aε ε) b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-! ## Statement 6: the limit on the turns -/

theorem continuous_sheetPhase (p : Fin 5 → ℝ) (i : Fin 2) (t : Fin 5) :
    Continuous fun ε : ℝ => sheetPhase (LongWavelength.phase p ε) i t := by
  unfold sheetPhase
  exact continuous_if_const _ (fun _ => ResponseBetweenEnds.continuous_phase p t)
    (fun _ => (ResponseBetweenEnds.continuous_phase p t).star)

theorem continuous_down_apply (p : Fin 5 → ℝ) (x : Fin 2 × Flag) (y : Fin 2 × RestEnergy.Turn) :
    Continuous fun ε : ℝ => down (LongWavelength.phase p ε) x y := by
  show Continuous fun ε : ℝ => if x.1 = y.1 then (0 : ℂ) else
    sheetPhase (LongWavelength.phase p ε) x.1 x.2.2 * endAt x.2 y.2
  exact continuous_if_const _ (fun _ => continuous_const)
    (fun _ => (continuous_sheetPhase p x.1 x.2.2).mul continuous_const)

/-- The projected end `down w a` tends to `down 1 a` at long wavelength. -/
theorem tendsto_down_mulVec (p : Fin 5 → ℝ) (a : Fin 2 × RestEnergy.Turn → ℂ) (x : Fin 2 × Flag) :
    Tendsto (fun ε : ℝ => (down (LongWavelength.phase p ε) *ᵥ a) x) (nhdsWithin 0 {0}ᶜ)
      (nhds ((down (fun _ => 1) *ᵥ a) x)) := by
  have hc : Continuous fun ε : ℝ => (down (LongWavelength.phase p ε) *ᵥ a) x := by
    simp only [mulVec_eq]
    exact continuous_finsetSum _ fun y _ => (continuous_down_apply p x y).mul continuous_const
  have h0 : (down (LongWavelength.phase p 0) *ᵥ a) x = (down (fun _ => 1) *ᵥ a) x := by
    rw [show LongWavelength.phase p 0 = fun _ => (1 : ℂ) from funext (ResponseBetweenEnds.phase_zero p)]
  exact (hc.tendsto' 0 _ h0).mono_left nhdsWithin_le_nhds

/-- The weight of a step tends to `1/4`. -/
theorem tendsto_stepWeight (μ : ℝ) :
    Tendsto (fun ε : ℝ => ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ)) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 / 4)) := by
  have hc : Continuous fun ε : ℝ => ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (show Continuous fun ε : ℝ => ResponseBetweenEnds.stepWeightAt μ ε by
      unfold ResponseBetweenEnds.stepWeightAt
      fun_prop)
  have h0 : ((ResponseBetweenEnds.stepWeightAt μ 0 : ℝ) : ℂ) = 1 / 4 := by
    rw [ResponseBetweenEnds.stepWeightAt_zero]
    norm_num
  exact (hc.tendsto' 0 _ h0).mono_left nhdsWithin_le_nhds

/-- A turn ends at one arrival. -/
theorem sum_endAt (τ : RestEnergy.Turn) : ∑ x, endAt x τ = 1 := by
  rw [Fintype.sum_eq_single τ.target]
  · exact ite_eq_left rfl
  · intro x hx
    exact ite_eq_right (Ne.symm hx)

/-- A turn starts at one arrival. -/
theorem sum_startAt (τ : RestEnergy.Turn) : ∑ x, startAt τ x = 1 := by
  rw [Fintype.sum_eq_single τ.1.1]
  · exact ite_eq_left rfl
  · intro x hx
    exact ite_eq_right (Ne.symm hx)

/-- Every column of `down 1` adds up to one. -/
theorem sum_down_one (y : Fin 2 × RestEnergy.Turn) : ∑ x, down (fun _ => (1 : ℂ)) x y = 1 := by
  obtain ⟨j, τ⟩ := y
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hs : ∀ (i : Fin 2) (t : Fin 5), sheetPhase (fun _ => (1 : ℂ)) i t = 1 := by
    intro i t
    unfold sheetPhase
    split_ifs <;> simp
  fin_cases j <;> simp [down, hs, sum_endAt]

/-- Every row of `up` adds up to one. -/
theorem sum_up (y : Fin 2 × RestEnergy.Turn) : ∑ x, up y x = 1 := by
  obtain ⟨j, τ⟩ := y
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases j <;> simp [up, sum_startAt]

/-- The projected end `down 1 a` has the total of `a`. -/
theorem sum_down_one_mulVec (a : Fin 2 × RestEnergy.Turn → ℂ) :
    ∑ x, (down (fun _ => (1 : ℂ)) *ᵥ a) x = ∑ x, a x := by
  simp only [mulVec_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, sum_down_one, one_mul]

/-- The projected end `b up` has the total of `b`. -/
theorem sum_vecMul_up (b : Fin 2 × RestEnergy.Turn → ℂ) : ∑ x, (b ᵥ* up) x = ∑ x, b x := by
  simp only [vecMul_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, sum_up, mul_one]

/-- **Statement 6.** For `Σ p = 0` and `μ² + |p|² ≠ 0`, on the turns of the two sheets:
`(ε²/6) b · (1 - u turnsP)⁻¹ a → (Σ b)(Σ a)/640 · 1/(μ² + |p|²)`. -/
theorem turns_tendsto (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (a b : Fin 2 × RestEnergy.Turn → ℂ) :
    Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * turnsResponse p μ ε a b) (nhdsWithin 0 {0}ᶜ)
      (nhds ((∑ x, b x) * (∑ x, a x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ))) := by
  have hev := (ResponseBetweenEnds.response_tendsto p hp μ hm 0 0).1
  have hfam := response_tendsto_family p hp μ hm (fun ε => down (LongWavelength.phase p ε) *ᵥ a)
    (down (fun _ => 1) *ᵥ a) (tendsto_down_mulVec p a) (b ᵥ* up)
  rw [sum_vecMul_up, sum_down_one_mulVec] at hfam
  have hlim := (ResponseBetweenEnds.tendsto_step_sq.mul
    (tendsto_const_nhds (x := b ⬝ᵥ a))).add ((tendsto_stepWeight μ).mul hfam)
  have hval : (0 : ℂ) * (b ⬝ᵥ a) + 1 / 4 * ((∑ x, b x) * (∑ x, a x) / 160 *
      ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ)) =
      (∑ x, b x) * (∑ x, a x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) := by ring
  rw [hval] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [hev] with ε hε
  rw [turnsResponse_eq p μ ε hε a b]
  ring

/-- **Statement 6, the control.** An end whose entries add up to zero has no pole. -/
theorem turns_tendsto_zero (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (a b : Fin 2 × RestEnergy.Turn → ℂ) (hab : ∑ x, a x = 0 ∨ ∑ x, b x = 0) :
    Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * turnsResponse p μ ε a b) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have h := turns_tendsto p hp μ hm a b
  have h0 : (∑ x, b x) * (∑ x, a x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) = 0 := by
    rcases hab with hab | hab <;> rw [hab] <;> ring
  rw [h0] at h
  exact h

/-! ## Elimination of a part of the index set, for ends extended by zero -/

theorem sum_equiv_sum {X m n : Type*} [Fintype X] [Fintype m] [Fintype n] (E : X ≃ m ⊕ n)
    (F : X → ℂ) : ∑ x, F x = ∑ i, F (E.symm (Sum.inl i)) + ∑ j, F (E.symm (Sum.inr j)) :=
  (Equiv.sum_comp E.symm F).symm.trans (Fintype.sum_sum_type _)

/-- Between ends on the kept part, the kept block of a matrix is the whole matrix between the ends extended
by zero. -/
theorem dotProduct_toBlocks₁₁ {X m n : Type*} [Fintype X] [Fintype m] [Fintype n] (E : X ≃ m ⊕ n)
    (N : Matrix X X ℂ) (a b : m → ℂ) :
    b ⬝ᵥ ((Matrix.reindex E E N).toBlocks₁₁ *ᵥ a) =
      (fun x => Sum.elim b (fun _ => (0 : ℂ)) (E x)) ⬝ᵥ
        (N *ᵥ fun x => Sum.elim a (fun _ => (0 : ℂ)) (E x)) := by
  have inner : ∀ x : X, (N *ᵥ fun y => Sum.elim a (fun _ => (0 : ℂ)) (E y)) x =
      ∑ j, N x (E.symm (Sum.inl j)) * a j := by
    intro x
    rw [mulVec_eq, sum_equiv_sum E]
    simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
      add_zero]
  have hR : (fun x => Sum.elim b (fun _ => (0 : ℂ)) (E x)) ⬝ᵥ
      (N *ᵥ fun x => Sum.elim a (fun _ => (0 : ℂ)) (E x)) =
        ∑ i, b i * ∑ j, N (E.symm (Sum.inl i)) (E.symm (Sum.inl j)) * a j := by
    rw [dotProduct_eq, sum_equiv_sum E]
    simp only [inner, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hL : b ⬝ᵥ ((Matrix.reindex E E N).toBlocks₁₁ *ᵥ a) =
      ∑ i, b i * ∑ j, N (E.symm (Sum.inl i)) (E.symm (Sum.inl j)) * a j := by
    rw [dotProduct_eq]
    exact Finset.sum_congr rfl fun i _ => rfl
  rw [hL, hR]

/-- `1 - u D` is invertible when `D D = 0`, with the inverse `1 + u D`. -/
theorem isUnit_one_sub_smul_of_sq {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n R) (hD : D * D = 0) (u : R) : IsUnit (1 - u • D) := by
  have key : (1 - u • D) * (1 + u • D) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hD, smul_zero, smul_zero]
    abel
  exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse key)

theorem reindex_one_sub_smul {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (E : X ≃ Y) (T : Matrix X X ℂ) (u : ℂ) :
    Matrix.reindex E E (1 - u • T) = 1 - u • Matrix.reindex E E T := by
  have h1 : Matrix.reindex E E (1 : Matrix X X ℂ) = 1 := by
    rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  calc Matrix.reindex E E (1 - u • T) = Matrix.reindex E E 1 - u • Matrix.reindex E E T := rfl
    _ = 1 - u • Matrix.reindex E E T := by rw [h1]

/-- **Elimination for ends on the kept part.** Let the matrix `T` be, in blocks, `fromBlocks A B C D` with
`D D = 0`. Where `1 - u T` is invertible, `1 - firstReturn A B C D u` is invertible, and between ends on the
kept part the response through the first returns is the response through `T`, the ends extended by zero. -/
theorem kept_block_response {X m n : Type*} [Fintype X] [DecidableEq X] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (E : X ≃ m ⊕ n) (T : Matrix X X ℂ)
    (A : Matrix m m ℂ) (B' : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (hT : Matrix.fromBlocks A B' C D = Matrix.reindex E E T) (hD : D * D = 0) (u : ℂ)
    (hu : IsUnit (1 - u • T)) :
    IsUnit (1 - Kernel.firstReturn A B' C D u) ∧
      ∀ a b : m → ℂ, b ⬝ᵥ ((1 - Kernel.firstReturn A B' C D u)⁻¹ *ᵥ a) =
        (fun x => Sum.elim b (fun _ => (0 : ℂ)) (E x)) ⬝ᵥ
          ((1 - u • T)⁻¹ *ᵥ fun x => Sum.elim a (fun _ => (0 : ℂ)) (E x)) := by
  have hD' : IsUnit (1 - u • D) := isUnit_one_sub_smul_of_sq D hD u
  have hK : Kernel.kernel (Matrix.fromBlocks A B' C D) u = Matrix.reindex E E (1 - u • T) := by
    rw [Kernel.kernel_def, hT, reindex_one_sub_smul]
  have hdetK : IsUnit (Kernel.kernel (Matrix.fromBlocks A B' C D) u).det := by
    rw [hK, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det _).1 hu
  rw [Kernel.det_kernel A B' C D u hD'] at hdetK
  have hF : IsUnit (1 - Kernel.firstReturn A B' C D u) :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul (isUnit_iff_ne_zero.1 hdetK)))
  refine ⟨hF, fun a b => ?_⟩
  have hinv := (Kernel.inv_kept A B' C D u hD' hF).2
  rw [hK, Matrix.inv_reindex] at hinv
  rw [← hinv]
  exact dotProduct_toBlocks₁₁ E (1 - u • T)⁻¹ a b

/-! ## Statement 7: the turns of the reference of a source eliminated -/

/- The matrices on the kept turns of the two sheets carry their ring structure through instances of the
product of two index types and a subtype of the turns; the search for them needs more than the default
number of instances. -/
set_option synthInstance.maxSize 1024

/-- The walk from a kept turn to a kept turn, on the two sheets. -/
def keptKept (w : Fin 5 → ℂ) (h : Fin 5) :
    Matrix (Fin 2 × KeptTurns.Kept h) (Fin 2 × KeptTurns.Kept h) ℂ :=
  fun a b => turnsP w (a.1, a.2.1) (b.1, b.2.1)

/-- The walk from an eliminated turn to a kept turn, on the two sheets. -/
def keptGone (w : Fin 5 → ℂ) (h : Fin 5) :
    Matrix (Fin 2 × KeptTurns.Kept h) (Fin 2 × KeptTurns.Gone h) ℂ :=
  fun a b => turnsP w (a.1, a.2.1) (b.1, b.2.1)

/-- The walk from a kept turn to an eliminated turn, on the two sheets. -/
def goneKept (w : Fin 5 → ℂ) (h : Fin 5) :
    Matrix (Fin 2 × KeptTurns.Gone h) (Fin 2 × KeptTurns.Kept h) ℂ :=
  fun a b => turnsP w (a.1, a.2.1) (b.1, b.2.1)

/-- The walk from an eliminated turn to an eliminated turn, on the two sheets. -/
def goneGone (w : Fin 5 → ℂ) (h : Fin 5) :
    Matrix (Fin 2 × KeptTurns.Gone h) (Fin 2 × KeptTurns.Gone h) ℂ :=
  fun a b => turnsP w (a.1, a.2.1) (b.1, b.2.1)

/-- Three eliminated turns are never in succession. -/
theorem gone_chain (h : Fin 5) (β γ α : KeptTurns.Gone h) :
    ¬ (β.1.1.1 = γ.1.target ∧ γ.1.1.1 = α.1.target) := by
  rintro ⟨h1, h2⟩
  have key := EndpointWeights.BOO_point h β.1 γ.1 α.1
  have hβ : EndpointWeights.inO h β.1 = 1 := by simp [EndpointWeights.inO, β.2]
  have hγ : EndpointWeights.inO h γ.1 = 1 := by simp [EndpointWeights.inO, γ.2]
  have hα : EndpointWeights.inO h α.1 = 1 := by simp [EndpointWeights.inO, α.2]
  have w1 : RestEnergy.turnWalk β.1 γ.1 = 1 / 4 := ite_eq_left h1
  have w2 : RestEnergy.turnWalk γ.1 α.1 = 1 / 4 := ite_eq_left h2
  rw [hβ, hγ, hα, w1, w2] at key
  norm_num at key

/-- **Statement 7 (a).** Two eliminated turns in succession are never followed by a third: `D D = 0`. -/
theorem goneGone_sq (w : Fin 5 → ℂ) (h : Fin 5) : goneGone w h * goneGone w h = 0 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  show turnsP w (a.1, a.2.1) (b.1, b.2.1) * turnsP w (b.1, b.2.1) (c.1, c.2.1) = 0
  rw [turnsP_apply, turnsP_apply]
  by_cases h1 : a.2.1.1.1 = b.2.1.target
  · have h2 : ¬ b.2.1.1.1 = c.2.1.target := fun h2 => gone_chain h a.2 b.2 c.2 ⟨h1, h2⟩
    rw [ite_eq_right h2]
    simp
  · rw [ite_eq_right h1]
    simp

/-- The kept and the eliminated turns of the two sheets: a turn goes to itself on its side, on its sheet. -/
def twoSides (h : Fin 5) :
    Fin 2 × RestEnergy.Turn ≃ (Fin 2 × KeptTurns.Kept h) ⊕ (Fin 2 × KeptTurns.Gone h) :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) (KeptTurns.sides h)).trans
    (Equiv.prodSumDistrib (Fin 2) (KeptTurns.Kept h) (KeptTurns.Gone h))

/-- An end on the kept turns of the two sheets, extended by zero on the eliminated turns. -/
def extend (h : Fin 5) (a : Fin 2 × KeptTurns.Kept h → ℂ) : Fin 2 × RestEnergy.Turn → ℂ :=
  fun x => Sum.elim (fun β => a (x.1, β)) (fun _ => 0) (KeptTurns.sides h x.2)

theorem extend_eq (h : Fin 5) (a : Fin 2 × KeptTurns.Kept h → ℂ) :
    extend h a = fun x => Sum.elim a (fun _ => (0 : ℂ)) (twoSides h x) := by
  funext ⟨i, τ⟩
  show Sum.elim (fun β => a (i, β)) (fun _ => (0 : ℂ)) (KeptTurns.sides h τ) =
    Sum.elim a (fun _ => (0 : ℂ)) (Equiv.prodSumDistrib (Fin 2) (KeptTurns.Kept h) (KeptTurns.Gone h)
      (i, KeptTurns.sides h τ))
  cases KeptTurns.sides h τ with
  | inl β => simp
  | inr γ => simp

/-- **Statement 7 (b).** The extended end has the total of the end. -/
theorem sum_extend (h : Fin 5) (a : Fin 2 × KeptTurns.Kept h → ℂ) : ∑ x, extend h a x = ∑ x, a x := by
  rw [extend_eq, sum_equiv_sum (twoSides h)]
  simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]

/-- The walk on the turns of the two sheets, in blocks: the kept turns first. -/
theorem fromBlocks_eq (w : Fin 5 → ℂ) (h : Fin 5) :
    Matrix.fromBlocks (keptKept w h) (keptGone w h) (goneKept w h) (goneGone w h) =
      Matrix.reindex (twoSides h) (twoSides h) (turnsP w) := by
  ext (a | a) (b | b) <;> rfl

/-- **Statement 7 (c).** Where `1 - u turnsP` is invertible, the kernel of the first returns to the kept turns
is invertible, and between ends on the kept turns the response through the first returns is the response
through the whole walk, the ends extended by zero. -/
theorem kept_response (w : Fin 5 → ℂ) (h : Fin 5) (u : ℂ) (hu : IsUnit (1 - u • turnsP w)) :
    IsUnit (1 - Kernel.firstReturn (keptKept w h) (keptGone w h) (goneKept w h) (goneGone w h) u) ∧
      ∀ a b : Fin 2 × KeptTurns.Kept h → ℂ,
        b ⬝ᵥ ((1 - Kernel.firstReturn (keptKept w h) (keptGone w h) (goneKept w h) (goneGone w h) u)⁻¹ *ᵥ a) =
          extend h b ⬝ᵥ ((1 - u • turnsP w)⁻¹ *ᵥ extend h a) := by
  obtain ⟨hF, hab⟩ := kept_block_response (twoSides h) (turnsP w) (keptKept w h) (keptGone w h)
    (goneKept w h) (goneGone w h) (fromBlocks_eq w h) (goneGone_sq w h) u hu
  refine ⟨hF, fun a b => ?_⟩
  rw [hab a b, extend_eq, extend_eq]

/-! ## Statement 8: the limit on the kept turns -/

/-- The response between two ends on the kept turns of the two sheets, through the first returns. -/
def keptResponse (p : Fin 5 → ℝ) (μ ε : ℝ) (h : Fin 5) (a b : Fin 2 × KeptTurns.Kept h → ℂ) : ℂ :=
  b ⬝ᵥ ((1 - Kernel.firstReturn (keptKept (LongWavelength.phase p ε) h)
      (keptGone (LongWavelength.phase p ε) h) (goneKept (LongWavelength.phase p ε) h)
      (goneGone (LongWavelength.phase p ε) h) ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ))⁻¹ *ᵥ a)

/-- For `ε ≠ 0` near `0` the walk on the turns has an invertible kernel. -/
theorem eventually_isUnit_turns (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ,
      IsUnit (1 - ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ) • turnsP (LongWavelength.phase p ε)) := by
  filter_upwards [(ResponseBetweenEnds.response_tendsto p hp μ hm 0 0).1] with ε hε
  rw [law_eq_down_up] at hε
  exact (inv_push up (down (LongWavelength.phase p ε)) _ hε).1

/-- **Statement 8.** For `Σ p = 0` and `μ² + |p|² ≠ 0`, on the kept turns of the two sheets:
`(ε²/6) b · (1 - firstReturn)⁻¹ a → (Σ b)(Σ a)/640 · 1/(μ² + |p|²)`. -/
theorem kept_tendsto (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0) (h : Fin 5)
    (a b : Fin 2 × KeptTurns.Kept h → ℂ) :
    Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * keptResponse p μ ε h a b) (nhdsWithin 0 {0}ᶜ)
      (nhds ((∑ x, b x) * (∑ x, a x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ))) := by
  have ht := turns_tendsto p hp μ hm (extend h a) (extend h b)
  rw [sum_extend, sum_extend] at ht
  refine Filter.Tendsto.congr' ?_ ht
  filter_upwards [eventually_isUnit_turns p hp μ hm] with ε hε
  rw [turnsResponse, keptResponse, (kept_response _ h _ hε).2 a b]

/-! ## Statement 9: the source that a marked step makes of the stationary state -/

/-- The stationary state on the kept turns of the two sheets: `1/592` on each. -/
def stationary (h : Fin 5) : Fin 2 × KeptTurns.Kept h → ℂ := fun _ => 1 / 592

/-- The mark `c` on the kept turns that leave along `h`, on both sheets. -/
def markAlong (h : Fin 5) (c : ℂ) : Fin 2 × KeptTurns.Kept h → ℂ :=
  fun x => if x.2 ∈ MarkedOpenResponse.retainedAlong h then c else 0

/-- The source of a marked step: one first return to the kept turns after the marked turns of the stationary
state. -/
def markedSource (p : Fin 5 → ℝ) (μ ε : ℝ) (h : Fin 5) (c : ℂ) : Fin 2 × KeptTurns.Kept h → ℂ :=
  Kernel.firstReturn (keptKept (LongWavelength.phase p ε) h) (keptGone (LongWavelength.phase p ε) h)
      (goneKept (LongWavelength.phase p ε) h) (goneGone (LongWavelength.phase p ε) h)
      ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ) *ᵥ fun x => markAlong h c x * stationary h x

/-- There are `2 × 296 = 592` kept turns on the two sheets. -/
theorem card_two_kept (h : Fin 5) : Fintype.card (Fin 2 × KeptTurns.Kept h) = 592 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have hk : Fintype.card (KeptTurns.Kept h) = 296 := by convert KeptTurns.card_kept h
  simp [hk]

/-- **Statement 9 (a).** The stationary state has the total one. -/
theorem sum_stationary (h : Fin 5) : ∑ x, stationary h x = 1 := by
  simp only [stationary, Finset.sum_const, Finset.card_univ, card_two_kept, nsmul_eq_mul]
  norm_num

/-- **Statement 9 (b).** The marked stationary state has the total `c · 60/296`: the mark sits on the
`2 × 60` kept turns along `h`. -/
theorem sum_mark_row (h : Fin 5) (c : ℂ) :
    (∑ β : KeptTurns.Kept h, if β ∈ MarkedOpenResponse.retainedAlong h then c else 0) = 60 * c := by
  rw [Fintype.sum_ite_mem, Finset.sum_const, MarkedOpenResponse.card_retainedAlong, nsmul_eq_mul]
  norm_num

theorem sum_marked (h : Fin 5) (c : ℂ) : ∑ x, markAlong h c x * stationary h x = c * 60 / 296 := by
  have hx : ∀ x : Fin 2 × KeptTurns.Kept h,
      markAlong h c x * stationary h x = markAlong h c x * (1 / 592) := fun x => rfl
  rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.sum_mul, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin 2, ∑ β : KeptTurns.Kept h, markAlong h c (i, β) = 60 * c :=
    fun _ => sum_mark_row h c
  rw [Finset.sum_congr rfl fun i _ => hrow i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- With `F` the first return, `(1 - F)⁻¹ (F v) = (1 - F)⁻¹ v - v` where `1 - F` is invertible. -/
theorem inv_mulVec_mulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ)
    (hF : IsUnit (1 - F)) (v : ι → ℂ) : (1 - F)⁻¹ *ᵥ (F *ᵥ v) = (1 - F)⁻¹ *ᵥ v - v := by
  have hdet : IsUnit (1 - F).det := (Matrix.isUnit_iff_isUnit_det _).1 hF
  have e : (1 - F)⁻¹ * F = (1 - F)⁻¹ - 1 := by
    calc (1 - F)⁻¹ * F = (1 - F)⁻¹ * (1 - (1 - F)) := by rw [sub_sub_cancel]
      _ = (1 - F)⁻¹ - 1 := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet]
  rw [Matrix.mulVec_mulVec, e, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- A source made by one first return of a fixed vector `v`: its response has the limit of the response to
`v`. -/
theorem firstReturn_source_tendsto (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ)
    (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0) (h : Fin 5) (v b : Fin 2 × KeptTurns.Kept h → ℂ) :
    Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * keptResponse p μ ε h
      (Kernel.firstReturn (keptKept (LongWavelength.phase p ε) h) (keptGone (LongWavelength.phase p ε) h)
        (goneKept (LongWavelength.phase p ε) h) (goneGone (LongWavelength.phase p ε) h)
        ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ) *ᵥ v) b)
      (nhdsWithin 0 {0}ᶜ) (nhds ((∑ x, b x) * (∑ x, v x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ))) := by
  have h1 := kept_tendsto p hp μ hm h v b
  have h2 := ResponseBetweenEnds.tendsto_step_sq.mul (tendsto_const_nhds (x := b ⬝ᵥ v))
  have h3 := h1.sub h2
  rw [zero_mul, sub_zero] at h3
  refine Filter.Tendsto.congr' ?_ h3
  filter_upwards [eventually_isUnit_turns p hp μ hm] with ε hε
  have hF := (kept_response _ h _ hε).1
  rw [keptResponse, keptResponse, inv_mulVec_mulVec_self _ hF, dotProduct_sub]
  ring

/-- **Statement 9 (c).** The response to the unit source. -/
theorem unit_source_tendsto (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (h : Fin 5) (b : Fin 2 × KeptTurns.Kept h → ℂ) :
    Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * keptResponse p μ ε h (stationary h) b) (nhdsWithin 0 {0}ᶜ)
      (nhds ((∑ x, b x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ))) := by
  have h1 := kept_tendsto p hp μ hm h (stationary h) b
  rw [sum_stationary, mul_one] at h1
  exact h1

/-- **Statement 9 (d).** The response to the source of a marked step. -/
theorem marked_source_tendsto (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (h : Fin 5) (b : Fin 2 × KeptTurns.Kept h → ℂ) (c : ℂ) :
    Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * keptResponse p μ ε h (markedSource p μ ε h c) b)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((∑ x, b x) * (c * 60 / 296) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ))) := by
  have h1 := firstReturn_source_tendsto p hp μ hm h (fun x => markAlong h c x * stationary h x) b
  rw [sum_marked] at h1
  exact h1

/-! ## Statement 10: the coefficient is the strength -/

/-- The ratio of two responses whose scaled limits are `L₁` and `L₂ ≠ 0` tends to `L₁ / L₂`. -/
theorem tendsto_ratio {f g : ℝ → ℂ} {L₁ L₂ : ℂ}
    (hf : Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * f ε) (nhdsWithin 0 {0}ᶜ) (nhds L₁))
    (hg : Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * g ε) (nhdsWithin 0 {0}ᶜ) (nhds L₂)) (hL : L₂ ≠ 0) :
    Tendsto (fun ε => f ε / g ε) (nhdsWithin 0 {0}ᶜ) (nhds (L₁ / L₂)) := by
  refine Filter.Tendsto.congr' ?_ (hf.div hg hL)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := Set.mem_compl_singleton_iff.1 hε
  have hk : ((ε ^ 2 / 6 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_ne_zero (pow_ne_zero 2 hε0) (by norm_num))
  exact mul_div_mul_left _ _ hk

/-- **Statement 10.** For `Σ p = 0`, `μ² + |p|² ≠ 0`, every mark `c` and every reading `b` with `Σ b ≠ 0`, the
response to the source of the marked step over the response to the unit source tends to `c · 60/296`. -/
theorem coefficient_is_strength (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (h : Fin 5) (c : ℂ) (b : Fin 2 × KeptTurns.Kept h → ℂ) (hb : ∑ x, b x ≠ 0) :
    Tendsto (fun ε => keptResponse p μ ε h (markedSource p μ ε h c) b /
      keptResponse p μ ε h (stationary h) b) (nhdsWithin 0 {0}ᶜ) (nhds (c * 60 / 296)) := by
  have hpole : ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (one_div_ne_zero hm)
  have hne : (∑ x, b x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (div_ne_zero hb (by norm_num)) hpole
  have hq := tendsto_ratio (marked_source_tendsto p hp μ hm h b c) (unit_source_tendsto p hp μ hm h b) hne
  have hval : (∑ x, b x) * (c * 60 / 296) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) /
      ((∑ x, b x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ)) = c * 60 / 296 := by
    rw [div_eq_iff hne]
    ring
  rw [hval] at hq
  exact hq

/-- **Statement 10, the registered weight.** With the mark `c = (9/250) x` the limit is `weightTwo x`. -/
theorem coefficient_registered (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (h : Fin 5) (b : Fin 2 × KeptTurns.Kept h → ℂ) (hb : ∑ x, b x ≠ 0) (x : ℝ) :
    Tendsto (fun ε => keptResponse p μ ε h (markedSource p μ ε h ((9 / 250 * x : ℝ) : ℂ)) b /
      keptResponse p μ ε h (stationary h) b) (nhdsWithin 0 {0}ᶜ)
      (nhds ((EndpointWeights.weightTwo x : ℝ) : ℂ)) := by
  have h1 := coefficient_is_strength p hp μ hm h ((9 / 250 * x : ℝ) : ℂ) b hb
  have hval : ((9 / 250 * x : ℝ) : ℂ) * 60 / 296 = ((EndpointWeights.weightTwo x : ℝ) : ℂ) := by
    rw [EndpointWeights.weightTwo_eq]
    push_cast
    ring
  rw [hval] at h1
  exact h1

/-- **Statement 10, the control.** A reading whose entries add up to zero: both scaled responses tend to `0`. -/
theorem coefficient_zero_reading (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (h : Fin 5) (b : Fin 2 × KeptTurns.Kept h → ℂ) (hb : ∑ x, b x = 0) (c : ℂ) :
    Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * keptResponse p μ ε h (stationary h) b) (nhdsWithin 0 {0}ᶜ)
        (nhds 0) ∧
      Tendsto (fun ε => ((ε ^ 2 / 6 : ℝ) : ℂ) * keptResponse p μ ε h (markedSource p μ ε h c) b)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have h1 := unit_source_tendsto p hp μ hm h b
  have h2 := marked_source_tendsto p hp μ hm h b c
  rw [hb, zero_div, zero_mul] at h1
  rw [hb, zero_mul, zero_div, zero_mul] at h2
  exact ⟨h1, h2⟩

/-- **Statement 10, the control.** The mark zero makes no source. -/
theorem markedSource_zero (p : Fin 5 → ℝ) (μ ε : ℝ) (h : Fin 5) : markedSource p μ ε h 0 = 0 := by
  have hz : (fun x => markAlong h 0 x * stationary h x) = 0 := by
    funext x
    have hm : markAlong h 0 x = 0 := by
      unfold markAlong
      split_ifs <;> rfl
    rw [hm, zero_mul]
    rfl
  rw [markedSource, hz, Matrix.mulVec_zero]

/-- **Statement 10, the control.** With every kept turn marked by `c`, the ratio tends to `c`. -/
theorem coefficient_all_marked (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (h : Fin 5) (c : ℂ) (b : Fin 2 × KeptTurns.Kept h → ℂ) (hb : ∑ x, b x ≠ 0) :
    Tendsto (fun ε => keptResponse p μ ε h
      (Kernel.firstReturn (keptKept (LongWavelength.phase p ε) h) (keptGone (LongWavelength.phase p ε) h)
        (goneKept (LongWavelength.phase p ε) h) (goneGone (LongWavelength.phase p ε) h)
        ((ResponseBetweenEnds.stepWeightAt μ ε : ℝ) : ℂ) *ᵥ fun x => c * stationary h x) b /
      keptResponse p μ ε h (stationary h) b) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
  have hpole : ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (one_div_ne_zero hm)
  have hne : (∑ x, b x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (div_ne_zero hb (by norm_num)) hpole
  have hs : ∑ x, c * stationary h x = c := by
    rw [← Finset.mul_sum, sum_stationary, mul_one]
  have h1 := firstReturn_source_tendsto p hp μ hm h (fun x => c * stationary h x) b
  rw [hs] at h1
  have hq := tendsto_ratio h1 (unit_source_tendsto p hp μ hm h b) hne
  have hval : (∑ x, b x) * c / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) /
      ((∑ x, b x) / 640 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ)) = c := by
    rw [div_eq_iff hne]
    ring
  rw [hval] at hq
  exact hq

end

end ClosedDescription.LawOnSpace
