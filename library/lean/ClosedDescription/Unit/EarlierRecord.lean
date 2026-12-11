import Mathlib
import Problem.Graph
import ClosedDescription.Unit.Pairing
import ClosedDescription.Turns.Step
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Unit.SharedRecords
import ClosedDescription.Ends.Reference

/-!
# A system and its own earlier record: the count of a turn as a signed mean of records

A system and its own earlier record are taken as the two systems of the pair: by the second assumption the
earlier record can stand in the place of the detector. On the pair the first system reads one line
and the second another, each by its one-sided reading `(1 ± γ)/2`, and the two readings are multiplied with
their signs. The count of a turn (`turnCount`) is defined as a sum of such signed means (`lineCorr`), with
no number in the definition: the record itself, the five lines each read at both ends, and the recorded line
`h` read by the first system with the line `s` of the turn read by the second.

* The two one-sided readings of the lines `h` and `s` have the probabilities `1/2, 0` (equal and unequal
  readings) for `h = s`, and `1/4` each for `h ≠ s` (`prob_two_lines`); their signed mean is `[h = s]`
  (`lineCorr_nil`); the count is `6 + [s = h]` (`turnCount_nil`). Only the frame is used: it alone fixes
  `B Bᴴ = 1/4` (`B_mul_conjTranspose`).
* The table of detections of `RestEnergy` is this count on the turns that start outside the reference of
  the turn at the origin, and nothing inside (`detections_eq_turnCount`); for every turn the count summed
  over the turns outside its reference is `1836` (`sum_turnCount`).
* What the rule is not. On the pair after the first system has applied one line `t0` (a record of
  probability one, `prob_after_line`) the same sum is `-2 + [s = h] (±1)` (`turnCount_after_line`): the
  count is a mean on the pair before the arrival, not on the state of the arrival. Counting agreements in the
  place of signed means gives `1/2` for two different lines (`agreements_ne`) and `13/2` in all
  (`agreementCount_ne`), not `6`.
* The share of the endpoint. For every turn, `24` turns start in its reference and `4` of them end in it:
  those that arrive at its point off its line and leave along it (`endpoint_share`). The two counts are
  decided at the origin and carried to every turn by the translations.

Thing: a system and its own earlier record, as the two systems of the pair.
Unknown: the count of a turn; the share of the turns of the reference that end in it.
Uses: `PairState`, `Instrument`, `PairState.description`, `PairState.after`, `PairState.after_append_first`, `operationOf_nil`; `IsFrame`, `IsFrame.eq_smul_one_of_commute`, `trace_mul_of_rel`; `lineInst` (`lineInst_val`, `lineInst_true`, `lineInst_false`), `applyInst` (`applyInst_true`), `lineDir`, `lineSum_lineDir`, `pairNorm` (`pairNorm_mul_left`, `pairNorm_B`), `description_prob_two`, `B_mul_lineProj_transpose`, `lineProj_idem`, `half_plus_herm`, `half_minus_herm`, `IsFrame.B_mul_transpose`, `IsFrame.line_herm`, `IsFrame.line_transpose_herm`, `IsFrame.line_sq`, `IsFrame.line_anti`, `IsFrame.line_unitary`, `step_injective`; `Step.readSign` (`readSign_true`, `readSign_false`); `RestEnergy.Turn`, `Turn.target`, `sourceArrivals`, `detections`; `Reference.reference`, `reference_eq`, `mem_atPoint`, `mem_alongLine`, `originTurn`, `reference_originTurn`, `card_reference`, `detections_eq_reference`, `sum_reference`, `translate`, `translateTurn`, `translateTurnPerm`, `mem_reference_translateTurn`, `target_translateTurn`, `exists_translateTurn_originTurn`, `step_step`; `Problem.Graph` (`Vtx`, `Flag`, `g`, `step`); Mathlib.
Gives: `lineCorr`, `turnCount`; `prob_two_lines`, `lineCorr_nil`, `turnCount_nil`, `detections_eq_turnCount`, `sum_turnCount`, `turnCount_after_line`, `agreements_ne`, `endpoint_share`.
-/

namespace ClosedDescription.EarlierRecord

open ClosedDescription
open Matrix

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-! ## The definitions -/

/-- The signed mean of the product of two one-sided readings after the record `l`: the first system reads
the line `h`, the second the line `s`. -/
noncomputable def lineCorr (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (l : List (Participant × Instrument 4 Bool × Bool)) (h s : Fin 5) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, Step.readSign a * Step.readSign b *
    (Ω.description Bool).prob
      (l ++ [(Participant.first, lineInst γ hγ h, a), (Participant.second, lineInst γ hγ s, b)])

/-- The count of a turn that leaves along `s`, with the recorded line `h`, on the pair after the record
`l`: the record itself, the five lines each read at both ends, and the recorded line read by the first
system with the line of the turn read by the second; signed means. -/
noncomputable def turnCount (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (l : List (Participant × Instrument 4 Bool × Bool)) (h s : Fin 5) : ℝ :=
  (Ω.description Bool).prob l + ∑ t, lineCorr Ω hγ l t t + lineCorr Ω hγ l h s

/-! ## The pair seen through a frame -/

/-- **The frame fixes the pair on every line**: `B Bᴴ = 1/4`. A line passes through the pairing, so
`B Bᴴ` commutes with the five lines and is a multiple of one. -/
theorem B_mul_conjTranspose (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hc : ∀ s, Ω.B * Ω.Bᴴ * γ s = γ s * (Ω.B * Ω.Bᴴ) := by
    intro s
    have h1 : Ω.B * (γ s)ᵀ = γ s * Ω.B := hγ.B_mul_transpose s
    have h2 : (γ s)ᵀ * Ω.Bᴴ = Ω.Bᴴ * γ s := by
      have e := congrArg Matrix.conjTranspose h1
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hγ.line_transpose_herm s,
        hγ.line_herm s] at e
    calc Ω.B * Ω.Bᴴ * γ s = Ω.B * (Ω.Bᴴ * γ s) := Matrix.mul_assoc _ _ _
      _ = Ω.B * ((γ s)ᵀ * Ω.Bᴴ) := by rw [h2]
      _ = Ω.B * (γ s)ᵀ * Ω.Bᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = γ s * Ω.B * Ω.Bᴴ := by rw [h1]
      _ = γ s * (Ω.B * Ω.Bᴴ) := Matrix.mul_assoc _ _ _
  have h := hγ.eq_smul_one_of_commute hc
  rw [Ω.normalized] at h
  exact h

/-- The squared norm of `N B` is a quarter of the trace of `N Nᴴ`. -/
theorem pairNorm_mul_B (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (N : Matrix (Fin 4) (Fin 4) ℂ) : pairNorm (N * Ω.B) = (1 / 4 : ℝ) * (N * Nᴴ).trace.re := by
  have e : N * Ω.B * (N * Ω.B)ᴴ = (1 / 4 : ℂ) • (N * Nᴴ) := by
    rw [Matrix.conjTranspose_mul,
      show N * Ω.B * (Ω.Bᴴ * Nᴴ) = N * (Ω.B * Ω.Bᴴ) * Nᴴ by simp only [Matrix.mul_assoc],
      B_mul_conjTranspose Ω hγ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  unfold pairNorm
  rw [e, Matrix.trace_smul, smul_eq_mul, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul]

/-- The pair after the empty record. -/
theorem after_nil (Ω : PairState 4) :
    Ω.after ([] : List (Participant × Instrument 4 Bool × Bool)) = Ω.B := by
  simp [PairState.after, operationOf_nil]

/-- **Two one-sided readings after a record whose pair is `M B`**: the first system reads the line `h`, the
second the line `s`; the probability is a quarter of the trace of `N Nᴴ`, `N = P_h M P_s`. -/
theorem prob_readings (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (l : List (Participant × Instrument 4 Bool × Bool)) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hl : Ω.after l = M * Ω.B) (h s : Fin 5) (a b : Bool) :
    (Ω.description Bool).prob
        (l ++ [(Participant.first, lineInst γ hγ h, a), (Participant.second, lineInst γ hγ s, b)]) =
      (1 / 4 : ℝ) * (((lineInst γ hγ h).1 a * M * (lineInst γ hγ s).1 b) *
        ((lineInst γ hγ h).1 a * M * (lineInst γ hγ s).1 b)ᴴ).trace.re := by
  have e : (lineInst γ hγ h).1 a * Ω.after l * ((lineInst γ hγ s).1 b)ᵀ =
      (lineInst γ hγ h).1 a * M * (lineInst γ hγ s).1 b * Ω.B := by
    rw [hl, Matrix.mul_assoc, Matrix.mul_assoc M, B_mul_lineProj_transpose hγ s b]
    simp only [Matrix.mul_assoc]
  rw [description_prob_two, e, pairNorm_mul_B Ω hγ]

/-! ## The one-sided readings of the lines -/

/-- A one-sided reading of a line is Hermitian. -/
theorem lineProj_herm (hγ : IsFrame J γ) (s : Fin 5) (a : Bool) :
    ((lineInst γ hγ s).1 a)ᴴ = (lineInst γ hγ s).1 a := by
  cases a
  · rw [lineInst_false]
    exact half_minus_herm hγ s
  · rw [lineInst_true]
    exact half_plus_herm hγ s

/-- For two Hermitian idempotents, `Tr((P Q)(P Q)ᴴ) = Tr(P Q)`. -/
theorem trace_mul_proj {P Q : Matrix (Fin 4) (Fin 4) ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) : ((P * Q) * (P * Q)ᴴ).trace = (P * Q).trace := by
  rw [Matrix.conjTranspose_mul, hP, hQ]
  calc (P * Q * (Q * P)).trace = (P * (Q * Q) * P).trace := by simp only [Matrix.mul_assoc]
    _ = (P * Q * P).trace := by rw [hQQ]
    _ = (P * (P * Q)).trace := Matrix.trace_mul_comm _ _
    _ = (P * Q).trace := by rw [← Matrix.mul_assoc, hPP]

/-- **The trace of two line projectors**: `Tr((1 + c γ_h)/2 · (1 + d γ_s)/2) = 1 + c d [h = s]`. -/
theorem trace_halves (hγ : IsFrame J γ) (h s : Fin 5) (c d : ℂ) :
    (((1 / 2 : ℂ) • (1 + c • γ h)) * ((1 / 2 : ℂ) • (1 + d • γ s))).trace =
      1 + c * d * (if h = s then 1 else 0) := by
  have e : ((1 / 2 : ℂ) • (1 + c • γ h)) * ((1 / 2 : ℂ) • (1 + d • γ s)) =
      (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + ((1 / 4 : ℂ) * d) • γ s +
        ((1 / 4 : ℂ) * c) • γ h + ((1 / 4 : ℂ) * (c * d)) • (γ h * γ s) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, smul_add, smul_smul]
    module
  rw [e]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    (hγ.shared s).2.1, (hγ.shared h).2.1, trace_mul_of_rel hγ.rel h s, smul_eq_mul, mul_zero,
    add_zero, Nat.cast_ofNat]
  split_ifs <;> ring

/-- A quarter of the trace of two one-sided readings: `[a = b]/2` on one line, `1/4` on two. -/
theorem quarter_trace_lineProj (hγ : IsFrame J γ) (h s : Fin 5) (a b : Bool) :
    (1 / 4 : ℝ) * ((lineInst γ hγ h).1 a * (lineInst γ hγ s).1 b).trace.re =
      if h = s then (if a = b then 1 / 2 else 0) else 1 / 4 := by
  rw [lineInst_val hγ h a, lineInst_val hγ s b, trace_halves hγ]
  by_cases hs : h = s
  · rw [ite_eq_left hs, ite_eq_left hs]
    cases a <;> cases b <;> norm_num
  · rw [ite_eq_right hs, ite_eq_right hs]
    norm_num

/-! ## The count on the pair -/

/-- **ONE-SIDED READINGS OF TWO LINES.** The first system reads the line `h`, the second the line `s`:
`1/2` for equal readings and `0` for unequal ones on one line, `1/4` each on two. -/
theorem prob_two_lines (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (h s : Fin 5)
    (a b : Bool) :
    (Ω.description Bool).prob
        [(Participant.first, lineInst γ hγ h, a), (Participant.second, lineInst γ hγ s, b)] =
      if h = s then (if a = b then 1 / 2 else 0) else 1 / 4 := by
  have hl : Ω.after ([] : List (Participant × Instrument 4 Bool × Bool)) = 1 * Ω.B := by
    rw [Matrix.one_mul]
    exact after_nil Ω
  have e := prob_readings Ω hγ [] 1 hl h s a b
  rw [List.nil_append, Matrix.mul_one,
    trace_mul_proj (lineProj_herm hγ h a) (lineProj_idem hγ h a) (lineProj_herm hγ s b)
      (lineProj_idem hγ s b)] at e
  rw [e]
  exact quarter_trace_lineProj hγ h s a b

/-- **The signed mean of two lines** is `[h = s]`. -/
theorem lineCorr_nil (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (h s : Fin 5) :
    lineCorr Ω hγ [] h s = if h = s then 1 else 0 := by
  unfold lineCorr
  simp only [List.nil_append, prob_two_lines Ω hγ, Fintype.sum_bool, Step.readSign_true,
    Step.readSign_false]
  by_cases hs : h = s
  · simp only [ite_eq_left hs]
    norm_num
  · simp only [ite_eq_right hs]
    norm_num

/-- **THE COUNT**: `6 + [s = h]`. -/
theorem turnCount_nil (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (h s : Fin 5) :
    turnCount Ω hγ [] h s = 6 + if s = h then 1 else 0 := by
  have h5 : ∑ t, lineCorr Ω hγ [] t t = 5 := by
    rw [Finset.sum_congr rfl fun t _ => (lineCorr_nil Ω hγ t t).trans (ite_eq_left rfl)]
    simp
  unfold turnCount
  rw [(Ω.description Bool).prob_nil, h5, lineCorr_nil Ω hγ h s]
  by_cases hs : s = h
  · rw [ite_eq_left hs.symm, ite_eq_left hs]
    norm_num
  · rw [ite_eq_right (Ne.symm hs), ite_eq_right hs]
    norm_num

/-! ## The table of the library is this count outside the reference -/

/-- **THE TABLE OF THE LIBRARY IS THIS COUNT OUTSIDE THE REFERENCE.** -/
theorem detections_eq_turnCount (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (k h : Fin 5)
    (hkh : h ≠ k) (τ : RestEnergy.Turn) :
    (RestEnergy.detections h τ : ℝ) =
      if τ.1.1 ∈ Reference.reference (Reference.originTurn k h hkh) then 0
      else turnCount Ω hγ [] h τ.1.2 := by
  rw [Reference.detections_eq_reference k h hkh τ, Reference.card_reference, turnCount_nil Ω hγ]
  split_ifs <;> norm_num

/-- **For every turn the count summed over the turns outside its reference is `1836`.** -/
theorem sum_turnCount (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (e : RestEnergy.Turn) :
    ∑ τ : RestEnergy.Turn, (if τ.1.1 ∈ Reference.reference e then 0
      else turnCount Ω hγ [] e.1.2 τ.1.2) = 1836 := by
  have hN : ∑ τ : RestEnergy.Turn, (if τ.1.1 ∈ Reference.reference e then (0 : ℕ)
      else 6 + (if τ.1.2 = e.1.2 then 1 else 0)) = 1836 := by
    have h0 := Reference.sum_reference e
    rw [Reference.card_reference] at h0
    exact h0
  have hR : ∑ τ : RestEnergy.Turn, (if τ.1.1 ∈ Reference.reference e then (0 : ℝ)
      else 6 + (if τ.1.2 = e.1.2 then 1 else 0)) = 1836 := by
    have h1 := congrArg (fun n : ℕ => (n : ℝ)) hN
    push_cast at h1
    exact h1
  rw [← hR]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [turnCount_nil Ω hγ]

/-! ## What the rule is not: a mean on the state of the arrival -/

/-- The pair after the first system has applied the line `t0`. -/
theorem after_line (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (t0 : Fin 5) :
    Ω.after [(Participant.first, applyInst γ hγ (lineDir t0), true)] = γ t0 * Ω.B := by
  have e : [(Participant.first, applyInst γ hγ (lineDir t0), true)] =
      ([] : List (Participant × Instrument 4 Bool × Bool)) ++
        [(Participant.first, applyInst γ hγ (lineDir t0), true)] := rfl
  rw [e, Ω.after_append_first, applyInst_true, lineSum_lineDir, after_nil]

/-- The record of one line applied by the first system has the probability one. -/
theorem prob_after_line (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (t0 : Fin 5) :
    (Ω.description Bool).prob [(Participant.first, applyInst γ hγ (lineDir t0), true)] = 1 := by
  show pairNorm (Ω.after [(Participant.first, applyInst γ hγ (lineDir t0), true)]) = 1
  rw [after_line Ω hγ t0, pairNorm_mul_left _ _ (hγ.line_unitary t0), pairNorm_B]

/-- A line moved through a one-sided reading of a line: the reading is kept on the same line and
reversed on another. -/
theorem line_mul_lineProj (hγ : IsFrame J γ) (t s : Fin 5) (b : Bool) :
    γ t * (lineInst γ hγ s).1 b = (lineInst γ hγ s).1 (if s = t then b else !b) * γ t := by
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, lineInst_val]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul]
  · rw [ite_eq_right hst]
    have ha : γ t * γ s = -(γ s * γ t) := hγ.line_anti (Ne.symm hst)
    cases b
    · rw [Bool.not_false, lineInst_false, lineInst_true]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, ha]
      module
    · rw [Bool.not_true, lineInst_true, lineInst_false]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, ha]
      module

/-- The trace after one line applied: the line passes through the reading of the second system. -/
theorem line_conj_trace (hγ : IsFrame J γ) (t0 h s : Fin 5) (a b : Bool) :
    (((lineInst γ hγ h).1 a * γ t0 * (lineInst γ hγ s).1 b) *
        ((lineInst γ hγ h).1 a * γ t0 * (lineInst γ hγ s).1 b)ᴴ).trace =
      ((lineInst γ hγ h).1 a * (lineInst γ hγ s).1 (if s = t0 then b else !b)).trace := by
  have e1 : (lineInst γ hγ h).1 a * γ t0 * (lineInst γ hγ s).1 b =
      (lineInst γ hγ h).1 a * (lineInst γ hγ s).1 (if s = t0 then b else !b) * γ t0 := by
    rw [Matrix.mul_assoc, line_mul_lineProj hγ t0 s b, Matrix.mul_assoc]
  have e2 : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, X * γ t0 * (X * γ t0)ᴴ = X * Xᴴ := by
    intro X
    rw [Matrix.conjTranspose_mul, hγ.line_herm t0, Matrix.mul_assoc, ← Matrix.mul_assoc (γ t0),
      hγ.line_sq t0, Matrix.one_mul]
  rw [e1, e2, trace_mul_proj (lineProj_herm hγ h a) (lineProj_idem hγ h a)
    (lineProj_herm hγ s (if s = t0 then b else !b)) (lineProj_idem hγ s (if s = t0 then b else !b))]

/-- The two one-sided readings after one line applied: the readings of `prob_two_lines`, with the reading
of the second system reversed on every line other than `t0`. -/
theorem prob_after_line_readings (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (t0 h s : Fin 5) (a b : Bool) :
    (Ω.description Bool).prob ([(Participant.first, applyInst γ hγ (lineDir t0), true)] ++
        [(Participant.first, lineInst γ hγ h, a), (Participant.second, lineInst γ hγ s, b)]) =
      if h = s then (if a = (if s = t0 then b else !b) then 1 / 2 else 0) else 1 / 4 := by
  rw [prob_readings Ω hγ _ (γ t0) (after_line Ω hγ t0) h s a b, line_conj_trace hγ t0 h s a b]
  exact quarter_trace_lineProj hγ h s a (if s = t0 then b else !b)

/-- The signed mean of two lines after one line applied: `[h = s]` with the sign `+1` on `t0` and `-1`
on the four other lines. -/
theorem lineCorr_after_line (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (t0 h s : Fin 5) :
    lineCorr Ω hγ [(Participant.first, applyInst γ hγ (lineDir t0), true)] h s =
      if h = s then (if s = t0 then 1 else -1) else 0 := by
  unfold lineCorr
  simp only [prob_after_line_readings Ω hγ t0 h s, Fintype.sum_bool, Step.readSign_true,
    Step.readSign_false]
  by_cases hst : s = t0
  · simp only [ite_eq_left hst]
    by_cases hs : h = s
    · simp only [ite_eq_left hs]
      norm_num
    · simp only [ite_eq_right hs]
      norm_num
  · simp only [ite_eq_right hst, Bool.not_true, Bool.not_false]
    by_cases hs : h = s
    · simp only [ite_eq_left hs]
      norm_num
    · simp only [ite_eq_right hs]
      norm_num

/-- `+1` on one line and `-1` on the four others add up to `-3`. -/
theorem sum_sign_line (t0 : Fin 5) : ∑ t : Fin 5, (if t = t0 then (1 : ℝ) else -1) = -3 := by
  have e : ∀ t : Fin 5, (if t = t0 then (1 : ℝ) else -1) = -1 + (if t = t0 then 2 else 0) := by
    intro t
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ t0), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **NOT A MEAN ON THE STATE OF THE ARRIVAL.** After the first system has applied the line `t0` (a record
of probability one, `prob_after_line`) the same sum of signed means is `-2 + [s = h] (±1)`. -/
theorem turnCount_after_line (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (t0 h s : Fin 5) :
    turnCount Ω hγ [(Participant.first, applyInst γ hγ (lineDir t0), true)] h s =
      -2 + if s = h then (if h = t0 then 1 else -1) else 0 := by
  have h3 : ∑ t, lineCorr Ω hγ [(Participant.first, applyInst γ hγ (lineDir t0), true)] t t = -3 := by
    rw [Finset.sum_congr rfl fun t _ => (lineCorr_after_line Ω hγ t0 t t).trans (ite_eq_left rfl)]
    exact sum_sign_line t0
  unfold turnCount
  rw [prob_after_line Ω hγ t0, h3, lineCorr_after_line Ω hγ t0 h s]
  by_cases hs : s = h
  · rw [ite_eq_left hs.symm, ite_eq_left hs, hs]
    ring
  · rw [ite_eq_right (Ne.symm hs), ite_eq_right hs]
    norm_num

/-! ## What the rule is not: a count of agreements -/

/-- **NOT A COUNT OF AGREEMENTS.** For two different lines the agreements have the probability `1/2`. -/
theorem agreements_ne (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (h s : Fin 5) (hsh : s ≠ h) :
    ∑ a : Bool, (Ω.description Bool).prob
      [(Participant.first, lineInst γ hγ h, a), (Participant.second, lineInst γ hγ s, a)] = 1 / 2 := by
  simp only [prob_two_lines Ω hγ, ite_eq_right (Ne.symm hsh), Fintype.sum_bool]
  norm_num

/-- Agreements in the place of the signed means give `13/2` for two different lines, not `6`. -/
theorem agreementCount_ne (Ω : PairState 4) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (h s : Fin 5)
    (hsh : s ≠ h) :
    (Ω.description Bool).prob [] +
        ∑ t, ∑ a : Bool, (Ω.description Bool).prob
          [(Participant.first, lineInst γ hγ t, a), (Participant.second, lineInst γ hγ t, a)] +
        ∑ a : Bool, (Ω.description Bool).prob
          [(Participant.first, lineInst γ hγ h, a), (Participant.second, lineInst γ hγ s, a)] =
      13 / 2 := by
  have h1 : ∀ t : Fin 5, ∑ a : Bool, (Ω.description Bool).prob
      [(Participant.first, lineInst γ hγ t, a), (Participant.second, lineInst γ hγ t, a)] = 1 := by
    intro t
    rw [Fintype.sum_bool, prob_two_lines Ω hγ, prob_two_lines Ω hγ]
    norm_num
  rw [(Ω.description Bool).prob_nil, Finset.sum_congr rfl fun t _ => h1 t, agreements_ne Ω hγ h s hsh]
  norm_num

/-! ## The share of the endpoint, on the reference of every turn -/

/-- The reference of a turn: the arrivals at its point and the arrival to which it leads. -/
theorem mem_reference_iff (e : RestEnergy.Turn) (x : Problem.Graph.Flag) :
    x ∈ Reference.reference e ↔ x.1 = e.1.1.1 ∨ x = e.target := by
  rw [Reference.reference_eq, Finset.mem_union, Reference.mem_atPoint, Reference.mem_alongLine]
  constructor
  · rintro (hx | hx | hx)
    · exact Or.inl hx
    · have hx1 := congrArg Prod.fst hx
      exact Or.inl hx1
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)

/-- A step always leaves its point. -/
theorem step_ne_self : ∀ (S : Problem.Graph.Vtx) (t : Fin 5), Problem.Graph.step S t ≠ S := by
  decide +kernel

/-- **The four**: a turn that starts in the reference of `e` ends in it exactly when it arrives at the point
of `e` off its line and leaves along it. -/
theorem target_mem_reference_iff (e τ : RestEnergy.Turn) (hτ : τ.1.1 ∈ Reference.reference e) :
    τ.target ∈ Reference.reference e ↔
      τ.1.1.1 = e.1.1.1 ∧ τ.1.1.2 ≠ e.1.2 ∧ τ.1.2 = e.1.2 := by
  have key : τ.target ∈ Reference.reference e ↔
      (Problem.Graph.step τ.1.1.1 τ.1.2 = e.1.1.1 ∨
        (Problem.Graph.step τ.1.1.1 τ.1.2, τ.1.2) = (Problem.Graph.step e.1.1.1 e.1.2, e.1.2)) :=
    mem_reference_iff e τ.target
  rw [key]
  rw [mem_reference_iff] at hτ
  have hτ2 : τ.1.2 ≠ τ.1.1.2 := τ.2
  constructor
  · rintro (h1 | h1)
    · exfalso
      rcases hτ with h2 | h2
      · exact step_ne_self τ.1.1.1 τ.1.2 (h1.trans h2.symm)
      · have hQ : τ.1.1.1 = Problem.Graph.step e.1.1.1 e.1.2 := congrArg Prod.fst h2
        have hk : τ.1.1.2 = e.1.2 := congrArg Prod.snd h2
        rw [hQ] at h1
        have h3 : Problem.Graph.step e.1.1.1 e.1.2 = Problem.Graph.step e.1.1.1 τ.1.2 := by
          calc Problem.Graph.step e.1.1.1 e.1.2
              = Problem.Graph.step (Problem.Graph.step (Problem.Graph.step e.1.1.1 e.1.2) τ.1.2)
                  τ.1.2 := (Reference.step_step _ _).symm
            _ = Problem.Graph.step e.1.1.1 τ.1.2 := by rw [h1]
        exact hτ2 ((step_injective _ h3).symm.trans hk.symm)
    · have hs : τ.1.2 = e.1.2 := by
        have hs1 := congrArg Prod.snd h1
        exact hs1
      rcases hτ with h2 | h2
      · exact ⟨h2, fun hk => hτ2 (hs.trans hk.symm), hs⟩
      · exfalso
        have hk : τ.1.1.2 = e.1.2 := congrArg Prod.snd h2
        exact hτ2 (hs.trans hk.symm)
  · rintro ⟨h1, -, h3⟩
    right
    rw [h1, h3]

/-- At the origin: the turns that start in the six source arrivals, read off the arrival. -/
theorem card_from_source_aux : ∀ h : Fin 5,
    ((Finset.univ : Finset RestEnergy.Turn).filter fun τ =>
      τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = Problem.Graph.g h ∧ τ.1.1.2 = h)).card = 24 := by
  decide +kernel

/-- At the origin: twenty-four turns start in the source arrivals. -/
theorem card_from_source (h : Fin 5) :
    ((Finset.univ : Finset RestEnergy.Turn).filter fun τ =>
      τ.1.1 ∈ RestEnergy.sourceArrivals h).card = 24 := by
  have e : ((Finset.univ : Finset RestEnergy.Turn).filter fun τ =>
      τ.1.1 ∈ RestEnergy.sourceArrivals h) =
      (Finset.univ : Finset RestEnergy.Turn).filter fun τ =>
        τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = Problem.Graph.g h ∧ τ.1.1.2 = h) :=
    Finset.filter_congr fun τ _ => by simp [RestEnergy.sourceArrivals]
  rw [e]
  exact card_from_source_aux h

/-- At the origin: the turns that start and end in the source arrivals, read off the turn. -/
theorem card_within_source_aux : ∀ h : Fin 5,
    ((Finset.univ : Finset RestEnergy.Turn).filter fun τ =>
      (τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = Problem.Graph.g h ∧ τ.1.1.2 = h)) ∧
        ((Problem.Graph.step τ.1.1.1 τ.1.2).1 = ∅ ∨
          ((Problem.Graph.step τ.1.1.1 τ.1.2).1 = Problem.Graph.g h ∧ τ.1.2 = h))).card = 4 := by
  decide +kernel

/-- At the origin: four of them end in the source arrivals. -/
theorem card_within_source (h : Fin 5) :
    ((Finset.univ : Finset RestEnergy.Turn).filter fun τ =>
      τ.1.1 ∈ RestEnergy.sourceArrivals h ∧ τ.target ∈ RestEnergy.sourceArrivals h).card = 4 := by
  have e : ((Finset.univ : Finset RestEnergy.Turn).filter fun τ =>
      τ.1.1 ∈ RestEnergy.sourceArrivals h ∧ τ.target ∈ RestEnergy.sourceArrivals h) =
      (Finset.univ : Finset RestEnergy.Turn).filter fun τ =>
        (τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = Problem.Graph.g h ∧ τ.1.1.2 = h)) ∧
          ((Problem.Graph.step τ.1.1.1 τ.1.2).1 = ∅ ∨
            ((Problem.Graph.step τ.1.1.1 τ.1.2).1 = Problem.Graph.g h ∧ τ.1.2 = h)) :=
    Finset.filter_congr fun τ _ => by simp [RestEnergy.sourceArrivals, RestEnergy.Turn.target]
  rw [e]
  exact card_within_source_aux h

/-- The turns that start in the reference are carried by a translation. -/
theorem card_inside_translateTurn (a : Problem.Graph.Vtx) (e : RestEnergy.Turn) :
    (Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ Reference.reference (Reference.translateTurn a e)).card =
      (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference e).card := by
  rw [Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv (Reference.translateTurnPerm a) _ _ (fun τ => ?_)
  simp only [Reference.mem_reference_translateTurn]
  rfl

/-- The turns that start and end in the reference are carried by a translation. -/
theorem card_within_translateTurn (a : Problem.Graph.Vtx) (e : RestEnergy.Turn) :
    (Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ Reference.reference (Reference.translateTurn a e) ∧
          τ.target ∈ Reference.reference (Reference.translateTurn a e)).card =
      (Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ Reference.reference e ∧ τ.target ∈ Reference.reference e).card := by
  rw [Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv (Reference.translateTurnPerm a) _ _ (fun τ => ?_)
  have ht : (Reference.translateTurnPerm a τ).target = Reference.translate a τ.target :=
    Reference.target_translateTurn a τ
  simp only [Reference.mem_reference_translateTurn, ht]
  rfl

/-- Twenty-four turns start in the reference of every turn. -/
theorem card_inside (e : RestEnergy.Turn) :
    (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference e).card = 24 := by
  obtain ⟨a, k, h, hkh, rfl⟩ := Reference.exists_translateTurn_originTurn e
  rw [card_inside_translateTurn, Reference.reference_originTurn]
  exact card_from_source h

/-- Four of them end in it. -/
theorem card_within (e : RestEnergy.Turn) :
    (Finset.univ.filter fun τ : RestEnergy.Turn =>
      τ.1.1 ∈ Reference.reference e ∧ τ.target ∈ Reference.reference e).card = 4 := by
  obtain ⟨a, k, h, hkh, rfl⟩ := Reference.exists_translateTurn_originTurn e
  rw [card_within_translateTurn, Reference.reference_originTurn]
  exact card_within_source h

/-- **THE SHARE OF THE ENDPOINT, ON THE REFERENCE OF EVERY TURN.** `24` turns start in the reference, `4` of
them end in it, and the four are the turns that arrive at the point of `e` off its line and leave along
it. -/
theorem endpoint_share (e : RestEnergy.Turn) :
    (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference e).card = 24 ∧
    (Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ Reference.reference e ∧ τ.target ∈ Reference.reference e).card = 4 ∧
    ∀ τ : RestEnergy.Turn, τ.1.1 ∈ Reference.reference e →
      (τ.target ∈ Reference.reference e ↔
        τ.1.1.1 = e.1.1.1 ∧ τ.1.1.2 ≠ e.1.2 ∧ τ.1.2 = e.1.2) :=
  ⟨card_inside e, card_within e, fun τ hτ => target_mem_reference_iff e τ hτ⟩

end ClosedDescription.EarlierRecord
