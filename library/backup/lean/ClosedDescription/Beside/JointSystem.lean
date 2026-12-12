import Mathlib
import Problem
import ClosedDescription.Return.RestEnergy
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Strengths
import ClosedDescription.History.Recurrence
import ClosedDescription.Ends.Reference
import ClosedDescription.Ends.EndStates
import ClosedDescription.Ends.EndpointWeights.Labels
import ClosedDescription.Ends.EndpointWeights.Junction
import ClosedDescription.Ends.EndpointWeights.Frames
import ClosedDescription.Ends.Markings

/-!
# The joint system of two systems: sixty-eight unknowns, seventy-five equations, one solution

Two systems at rest, each the detector of the other and of itself as it was earlier. Every number that
a detection between them carries is an unknown with its own equation, whose coefficients are computed
on the walk of one system. `Unknowns` are the sixty-eight: the number `M` of the transitions that do
not start in the reference `O` of the system at rest; the mean number `N` of steps between two visits
to the origin; the probability `f` that two walks from the ten joint outcomes two steps from the origin
are on the same one after one step, and `ν`, the same for one step of a return; the position `x - N`
of the step `h`; the overlap `H` of the two orientations of the frame; the repeated returns `𝒩`; the
norm `Z` between two occurrences of a transition; the recurrences `(1 - δ)⁻¹` and `W` of a detection;
`Υ = 5 M_k / M`; the mean `v̄` of the logarithm of the transferred amplitude and the exponent `ℓ`; the
repeated signed returns `y` for each arc of `O`; the logarithms of the four strengths; and the weights
`w₂`, `w₃` of two markings on the twenty-five pairs `(n', n)`. `Equations` are the seventy-five, one
conjunct each, with the coefficients of the library: the reference and the transitions outside it
(`Reference`), the stationary distribution and flow (`Problem.Fixed`, `RestEnergy`, `Recurrence`), the
law of destinations (`EndStates`), the ten separations (`Problem.System.dists`), the first-return series
and their restricted forms (`Problem.System`, `RepeatedReturns`), the amplitude kept at a joint outcome
of `n'` equivalent steps (`EndpointWeights.retModulus`), the two effects of the test of two labels and
the uniform end (`EndpointWeights`), the eight elements of `R₃` (`Markings`), the charge
(`Problem.Charges`).

* `exists_unique`: the system has exactly one solution. `solution`: its values; the overlap, the
  repeated returns, the history and the norm of one step are the library's; `Υ = 295/296`, `y = 1/72`;
  each weight is the indicator of one pair; the four strengths are `Strengths.strengthZero` to
  `Strengths.strengthThree`, inside the library's enclosures, and the one form of
  `Recurrence.strengths_one_form` at the derived pieces (`strengths_derived`).
* Seven equations follow from the other sixty-eight (`Kept`, `equations_iff_kept`, `existsUnique_kept`):
  the three further equations for `Υ`, the shares of the four steps other than `h` being alike
  (`upsilon_two_of_kept` and the two after it); the products at the two selected pairs, whose factor
  vanishes once `f` and `y` are known (`selection_two_of_kept`, `selection_three_of_kept`); the two
  quantities stated twice (`shares_twice`, `octet_twice_of_kept`).
* Among the twenty-five candidates `a(n')²/n = T_d` holds for one pair only: `(5, 10)` for `T₂ = f`,
  `(3, 8)` for `T₃ = y` (`candidate_eq_iff_two`, `candidate_eq_iff_three`, `unique_pairs`); at every
  solution the weight of every other pair is zero (`weight_two_off`, `weight_three_off`).

The names: the step that the system keeps is `h = 0`, the step before it `k = 1`, as in `Markings`.

Thing: two systems, each the detector of the other and of itself as it was earlier.
Unknown: the sixty-eight quantities of the joint system, among them the four strengths.
Uses: `Problem.Graph` (`Vtx`, `Flag`, `B`, `g`, `step`, `vEmpty`, `card_flag`, `row_sums`); `Problem.Fixed.P7d_fixed_vectors`; `Problem.System` (`dists`, `Fz`, `PhiC`, `neg_PhiC_cube`, `aw`, `nn`, `aw_eq_f_iff`, `aw_eq_o_iff`); `Problem.Unit.freeXi`, `Problem.Tables.ones`; `Problem.Charges.sixQ`; `RestEnergy` (`Turn`, `Turn.target`, `turnWalk`, `turnWalk_row_sum`, `card_turn`); `Reference` (`originTurn`, `reference`, `card_reference`, `counts_outside`); `Recurrence` (`stationary_turns`, `card_turns_along`, `markN`, `historyLength`, `recurrenceWeight`, `recurrenceFactor_eq`, `recurrenceFactor_enclosure`, `strengths_one_form`, `derivedPieces`); `RepeatedReturns` (`FneC`, `PhineC`, `gTrav`, `hasSum_gTrav`, `weight`, `weight_im`, `weight_quotient`, `stepWeight`, `spans`, `overlap`, `overlap_le_one`, `repeatedReturns`, `repeatedReturns_enclosure`); `Strengths` (`stepNorm`, `stepNorm_enclosure`, `framePassage`, `sectorStrength_true_one`, `strengthZero` to `strengthThree` with their equations and enclosures); `EndStates` (`destWeight`, `sum_sq_destWeight_two`, `card_two_lines`); `EndpointWeights` (`retModulus`, `retAmp_pi`, `retModulus_values`, `plusEffect`, `uniformEnd`, `trace_plus_uniform`, `trace_minus_uniform`, `lineC`, `card_lineC`, `marking`); `Markings` (`R3`, `finrank_R`); Mathlib.
Gives: `Unknowns`, `Equations`, `exists_unique`, `solution`, `strengths_derived`; `Kept`, `equations_iff_kept`, `existsUnique_kept`, `upsilon_two_of_kept`, `upsilon_three_of_kept`, `upsilon_four_of_kept`, `selection_two_of_kept`, `selection_three_of_kept`, `shares_twice`, `octet_twice_of_kept`; `candidate_eq_iff_two`, `candidate_eq_iff_three`, `unique_pairs`, `weight_two_off`, `weight_three_off`.
-/

namespace ClosedDescription.JointSystem

open Problem.Graph
open scoped Kronecker

noncomputable section

/-! ## The names, the system at rest and the transitions outside its reference -/

/-- The step that the system at rest keeps, `h`. -/
abbrev lineH : Fin 5 := 0

/-- The step before it, `k`. -/
abbrev lineK : Fin 5 := 1

/-- The system at rest: the transition at the origin that arrives along `k` and leaves along `h`. -/
def restTurn : RestEnergy.Turn := Reference.originTurn lineK lineH (by decide)

/-- The transitions that do not start in the reference `O` of the system at rest. -/
def outside : Finset RestEnergy.Turn :=
  Finset.univ.filter fun τ => τ.1.1 ∉ Reference.reference restTurn

/-- `|O| = 6`. -/
theorem card_reference_restTurn : (Reference.reference restTurn).card = 6 :=
  Reference.card_reference restTurn

/-- `M = 296`. -/
theorem card_outside : outside.card = 296 :=
  (Reference.counts_outside restTurn).1

/-- `M_h = 60`. -/
theorem card_outside_along_h : (outside.filter fun τ => τ.1.2 = lineH).card = 60 :=
  (Reference.counts_outside restTurn).2.1

/-- `M_s = 59` for every step `s ≠ h`. -/
theorem card_outside_along (s : Fin 5) (hs : s ≠ lineH) :
    (outside.filter fun τ => τ.1.2 = s).card = 59 :=
  (Reference.counts_outside restTurn).2.2 s hs

/-- `|C| = 3`: the steps other than `h` and `k`. -/
theorem card_lineC_hk : (EndpointWeights.lineC lineH lineK).card = 3 :=
  EndpointWeights.card_lineC lineH lineK (by decide)

/-! ## The stationary distribution on the arcs and the stationary flow on the transitions -/

/-- A stationary distribution of the walk on the eighty arcs: `ψ ≥ 0`, `Σ ψ = 1`, and `ψ = u B ψ` for a
weight `u > 0` of a step. -/
def IsStationaryArcs (ψ : Flag → ℝ) : Prop :=
  (∀ x, 0 ≤ ψ x) ∧ ∑ x, ψ x = 1 ∧ ∃ u : ℝ, 0 < u ∧ ∀ x, ψ x = u * ∑ y, (B x y : ℝ) * ψ y

theorem isStationaryArcs_uniform : IsStationaryArcs fun _ => 1 / 80 := by
  refine ⟨fun _ => by norm_num, ?_, 1 / 4, by norm_num, fun x => ?_⟩
  · show ∑ _x : Flag, (1 / 80 : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, card_flag, nsmul_eq_mul]
    norm_num
  · show (1 / 80 : ℝ) = 1 / 4 * ∑ y, (B x y : ℝ) * (1 / 80)
    have hrow : ∑ y, (B x y : ℝ) = 4 := by exact_mod_cast row_sums x
    rw [← Finset.sum_mul, hrow]
    norm_num

/-- Every stationary distribution is uniform (`Problem.Fixed.P7d_fixed_vectors`). -/
theorem IsStationaryArcs.eq_uniform {ψ : Flag → ℝ} (h : IsStationaryArcs ψ) :
    ψ = fun _ => 1 / 80 := by
  obtain ⟨hnn, hsum, u, hu, hfix⟩ := h
  have hne : ψ ≠ 0 := by
    intro h0
    rw [h0] at hsum
    simp at hsum
  obtain ⟨-, c, hc⟩ := Problem.Fixed.P7d_fixed_vectors ψ hnn hne u hu hfix
  have h80 : (80 : ℝ) * c = 1 := by
    rw [← hsum, Finset.sum_congr rfl (fun x _ => hc x), Finset.sum_const, Finset.card_univ, card_flag,
      nsmul_eq_mul]
    norm_num
  funext x
  rw [hc x]
  linarith

theorem existsUnique_stationaryArcs : ∃! ψ : Flag → ℝ, IsStationaryArcs ψ :=
  ⟨_, isStationaryArcs_uniform, fun _ h => h.eq_uniform⟩

/-- The stationary distribution `ψ` of the walk on the eighty arcs. -/
def stationaryArcs : Flag → ℝ := Classical.choose existsUnique_stationaryArcs.exists

theorem stationaryArcs_eq (x : Flag) : stationaryArcs x = 1 / 80 :=
  congrFun (Classical.choose_spec existsUnique_stationaryArcs.exists).eq_uniform x

/-- A stationary flow: a distribution on the `320` transitions that the walk on the transitions carries into
itself. -/
def IsStationaryFlow (w : RestEnergy.Turn → ℚ) : Prop :=
  RestEnergy.turnWalk.mulVec w = w ∧ ∑ τ, w τ = 1

set_option maxRecDepth 20000 in
theorem isStationaryFlow_uniform : IsStationaryFlow fun _ => 1 / 320 := by
  refine ⟨funext fun τ' => ?_, ?_⟩
  · show ∑ τ, RestEnergy.turnWalk τ' τ * (1 / 320 : ℚ) = 1 / 320
    rw [← Finset.sum_mul, RestEnergy.turnWalk_row_sum, one_mul]
  · show ∑ _τ : RestEnergy.Turn, (1 / 320 : ℚ) = 1
    rw [Finset.sum_const, Finset.card_univ, RestEnergy.card_turn, nsmul_eq_mul]
    norm_num

set_option maxRecDepth 20000 in
/-- Every stationary flow is `1/320` on each transition (`Recurrence.stationary_turns`). -/
theorem existsUnique_stationaryFlow : ∃! w : RestEnergy.Turn → ℚ, IsStationaryFlow w :=
  ⟨_, isStationaryFlow_uniform, fun w h => funext fun τ => Recurrence.stationary_turns w h.1 h.2 τ⟩

/-- The stationary flow `ℙ` on the transitions. -/
def stationaryFlow : RestEnergy.Turn → ℚ := Classical.choose existsUnique_stationaryFlow.exists

set_option maxRecDepth 20000 in
theorem stationaryFlow_eq (τ : RestEnergy.Turn) : stationaryFlow τ = 1 / 320 :=
  Recurrence.stationary_turns _ (Classical.choose_spec existsUnique_stationaryFlow.exists).1
    (Classical.choose_spec existsUnique_stationaryFlow.exists).2 τ

/-- `ℙ(g) = Σ_β ℙ(β) g(β)`: the mean of a function of the transitions in the stationary flow. -/
def flowMean (g : RestEnergy.Turn → ℝ) : ℝ := ∑ β, (stationaryFlow β : ℝ) * g β

/-- `ℙ'(g)`: the mean in the flow on the transitions that do not start in `O`, normalized to one. -/
def flowMeanOut (g : RestEnergy.Turn → ℝ) : ℝ :=
  (∑ β ∈ outside, (stationaryFlow β : ℝ) * g β) / ∑ β ∈ outside, (stationaryFlow β : ℝ)

/-- `ϑ_s`: the indicator of the transitions along the step `s`. -/
def along (s : Fin 5) (β : RestEnergy.Turn) : ℝ := if β.1.2 = s then 1 else 0

/-- `ϑ'_s`: the indicator of the transitions along `s` that do not start in `O`. -/
def alongOut (s : Fin 5) (β : RestEnergy.Turn) : ℝ :=
  if β.1.1 ∉ Reference.reference restTurn ∧ β.1.2 = s then 1 else 0

/-- `ϑ_Q`: the indicator of the transitions between two joint outcomes whose charges `Q` add up to zero
(`Problem.Charges.sixQ` is six times the charge). -/
def chargeNeutral (β : RestEnergy.Turn) : ℝ :=
  if Problem.Charges.sixQ lineH lineK β.1.1.1.1 + Problem.Charges.sixQ lineH lineK β.target.1.1 = 0
  then 1 else 0

set_option maxRecDepth 20000 in
theorem flowMean_indicator (p : RestEnergy.Turn → Prop) [DecidablePred p] :
    flowMean (fun β => if p β then 1 else 0) = ((Finset.univ.filter p).card : ℝ) / 320 := by
  unfold flowMean
  simp only [stationaryFlow_eq]
  rw [← Finset.mul_sum, Finset.sum_boole]
  push_cast
  ring

set_option maxRecDepth 20000 in
theorem flowMeanOut_indicator (p : RestEnergy.Turn → Prop) [DecidablePred p] :
    flowMeanOut (fun β => if p β then 1 else 0) = ((outside.filter p).card : ℝ) / 296 := by
  unfold flowMeanOut
  simp only [stationaryFlow_eq]
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, card_outside, nsmul_eq_mul]
  push_cast
  ring

/-- `ℙ(ϑ_s) = 64/320`. -/
theorem flowMean_along (s : Fin 5) : flowMean (along s) = 1 / 5 := by
  show flowMean (fun β => if β.1.2 = s then 1 else 0) = 1 / 5
  rw [flowMean_indicator, Recurrence.card_turns_along s]
  norm_num

/-- `ℙ'(ϑ_s) = 59/296` for `s ≠ h`. -/
theorem flowMeanOut_along (s : Fin 5) (hs : s ≠ lineH) : flowMeanOut (along s) = 59 / 296 := by
  show flowMeanOut (fun β => if β.1.2 = s then 1 else 0) = 59 / 296
  rw [flowMeanOut_indicator, card_outside_along s hs]
  norm_num

set_option maxRecDepth 20000 in
theorem filter_alongOut :
    (outside.filter fun β => β.1.1 ∉ Reference.reference restTurn ∧ β.1.2 = lineH) =
      outside.filter fun β => β.1.2 = lineH :=
  Finset.filter_congr fun _ hβ => ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.1 hβ).2, h⟩⟩

/-- `ℙ'(ϑ'_h) = 60/296`. -/
theorem flowMeanOut_alongOut : flowMeanOut (alongOut lineH) = 60 / 296 := by
  show flowMeanOut
      (fun β => if β.1.1 ∉ Reference.reference restTurn ∧ β.1.2 = lineH then 1 else 0) = 60 / 296
  rw [flowMeanOut_indicator, filter_alongOut, card_outside_along_h]
  norm_num

theorem card_alongOut :
    (Finset.univ.filter fun β : RestEnergy.Turn =>
      β.1.1 ∉ Reference.reference restTurn ∧ β.1.2 = lineH).card = 60 := by
  rw [← Finset.filter_filter]
  exact card_outside_along_h

set_option maxRecDepth 20000 in
/-- `ℙ(c + ϑ'_h d) = c + (60/320) d`. -/
theorem flowMean_vbar (c d : ℝ) :
    flowMean (fun β => c + alongOut lineH β * d) = c + 60 / 320 * d := by
  unfold flowMean alongOut
  simp only [stationaryFlow_eq, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, RestEnergy.card_turn, nsmul_eq_mul]
  have h2 : ∑ β : RestEnergy.Turn, ((1 / 320 : ℚ) : ℝ) *
      ((if β.1.1 ∉ Reference.reference restTurn ∧ β.1.2 = lineH then 1 else 0) * d) =
      ((1 / 320 : ℚ) : ℝ) * d * ((Finset.univ.filter fun β : RestEnergy.Turn =>
        β.1.1 ∉ Reference.reference restTurn ∧ β.1.2 = lineH).card : ℝ) := by
    rw [← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  rw [h2, card_alongOut]
  push_cast
  ring

/-- A step along `t` joins two sets of steps whose charges add up to zero exactly when `t = h`. -/
theorem sixQ_add_eq_zero_iff : ∀ (S : Finset (Fin 5)) (t : Fin 5),
    Problem.Charges.sixQ lineH lineK S + Problem.Charges.sixQ lineH lineK (symmDiff S (g t)) = 0 ↔
      t = lineH := by
  decide +kernel

theorem chargeNeutral_iff (β : RestEnergy.Turn) :
    Problem.Charges.sixQ lineH lineK β.1.1.1.1 + Problem.Charges.sixQ lineH lineK β.target.1.1 = 0 ↔
      β.1.2 = lineH :=
  sixQ_add_eq_zero_iff β.1.1.1.1 β.1.2

/-- `ℙ'(ϑ_Q) = 60/296`: the charge-neutral transitions are those along `h`. -/
theorem flowMeanOut_chargeNeutral : flowMeanOut chargeNeutral = 60 / 296 := by
  show flowMeanOut (fun β => if Problem.Charges.sixQ lineH lineK β.1.1.1.1 +
    Problem.Charges.sixQ lineH lineK β.target.1.1 = 0 then 1 else 0) = 60 / 296
  rw [flowMeanOut_indicator, Finset.filter_congr fun β _ => chargeNeutral_iff β, card_outside_along_h]
  norm_num

/-! ## The other coefficients -/

/-- `Σ_t ψ(o, t) = 1/16`. -/
theorem sum_stationaryArcs_origin : ∑ t : Fin 5, stationaryArcs (vEmpty, t) = 1 / 16 := by
  simp only [stationaryArcs_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The ten joint outcomes two steps from the origin. -/
def twoStepOutcomes : Finset Vtx := Finset.univ.filter fun y : Vtx => y.1.card = 2

theorem card_twoStepOutcomes : twoStepOutcomes.card = 10 := EndStates.card_two_lines

/-- `Σ_y p_y² = 9/250` (`EndStates.sum_sq_destWeight_two`). -/
theorem sum_sq_destinations :
    ∑ y ∈ twoStepOutcomes, ((EndStates.destWeight y : ℚ) : ℝ) ^ 2 = 9 / 250 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) EndStates.sum_sq_destWeight_two
  push_cast at h
  exact h

theorem markN_three : ((Recurrence.markN 3 : ℕ) : ℝ) = 3 := by
  simp [Recurrence.markN]

theorem stepWeight_real : ((RepeatedReturns.stepWeight : ℚ) : ℝ) = 9 / 4000 := by
  rw [RepeatedReturns.stepWeight]
  norm_num

/-- The amplitude that a step passes to each other step at a joint outcome of five equivalent steps, at
the phase `π`: an entry off the diagonal of the junction `Problem.Unit.freeXi 5 0 π`. -/
def transferAmp : ℝ := ‖Problem.Unit.freeXi 5 0 Real.pi 1 0‖

theorem transferAmp_eq : transferAmp = 2 / 5 := by
  have h : Problem.Unit.freeXi 5 0 Real.pi 1 0 = ((-(2 / 5) : ℝ) : ℂ) := by
    simp only [Problem.Unit.freeXi, Matrix.smul_apply, Matrix.add_apply, Problem.Tables.ones,
      smul_eq_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.exp_pi_mul_I]
    rw [Matrix.one_apply_ne (show (1 : Fin 5) ≠ 0 by decide)]
    push_cast
    ring
  rw [transferAmp, h, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (show (0 : ℝ) < 2 / 5 by norm_num)]

/-- `s = -Φ(i)`: the probability that a first return never passes between two of the ten outcomes. -/
def sReturn : ℂ := -Problem.System.PhiC Complex.I

theorem sReturn_eq : sReturn = 1 / 13 := by
  have h := Problem.System.neg_PhiC_cube (-Complex.I) (by rw [neg_sq, Complex.I_sq])
  have h3 : (-Complex.I) ^ 3 = Complex.I := by
    have e : (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
    rw [e, Complex.I_sq]
    ring
  rw [h3] at h
  exact h

/-! ## The candidates `a(n')²/n`, the end states, the traces -/

/-- The candidate numbers of equivalent states. -/
def candN : Fin 5 → ℕ := ![1, 3, 6, 8, 10]

/-- `a(n')²/n` for the pair `(n', n) = (i + 1, candN j)`: `a(n')` is the amplitude kept at a joint outcome
of `n'` equivalent steps (`EndpointWeights.retModulus n' π`; `a(1) = 1`). -/
def candidate (i j : Fin 5) : ℝ := EndpointWeights.retModulus (i.val + 1) Real.pi ^ 2 / (candN j : ℝ)

/-- `A_d = Σ_{(n', n)} w_d(n', n) a(n')²/n`. -/
def amplitudeSum (w : Fin 5 → Fin 5 → ℝ) : ℝ := ∑ i, ∑ j, w i j * candidate i j

/-- `𝒯 = (a(n')/n) I_n`: each system kept with the amplitude `a(n')` in one of `n` equivalent states (the
uniform end of `EndpointWeights`). -/
def keptState (n n' : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  EndpointWeights.uniformEnd n (EndpointWeights.retModulus n' Real.pi)

theorem retModulus_sq (m : ℕ) (hm : 1 ≤ m) :
    EndpointWeights.retModulus m Real.pi ^ 2 = (1 - 2 / (m : ℝ)) ^ 2 := by
  by_cases h1 : m = 1
  · subst h1
    rw [EndpointWeights.retModulus_values.1]
    norm_num
  · rw [EndpointWeights.retModulus, ite_eq_right h1, EndpointWeights.retAmp_pi m hm]
    have e : (1 - 2 / (m : ℂ)) = (((1 - 2 / (m : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem candN_cast (j : Fin 5) : (candN j : ℝ) = Problem.System.nn j := by
  fin_cases j <;> simp [candN, Problem.System.nn]

/-- The candidate is the library's `Problem.System.aw`. -/
theorem candidate_eq_aw (i j : Fin 5) : candidate i j = Problem.System.aw (i, j) := by
  simp only [candidate, Problem.System.aw]
  rw [retModulus_sq (i.val + 1) (by omega), candN_cast, Nat.cast_add, Nat.cast_one]

/-- **`a(n')²/n = 9/250` for `(n', n) = (5, 10)` only.** -/
theorem candidate_eq_iff_two (i j : Fin 5) : candidate i j = 9 / 250 ↔ i = 4 ∧ j = 4 := by
  rw [candidate_eq_aw, Problem.System.aw_eq_f_iff, Prod.mk.injEq]

/-- **`a(n')²/n = 1/72` for `(n', n) = (3, 8)` only.** -/
theorem candidate_eq_iff_three (i j : Fin 5) : candidate i j = 1 / 72 ↔ i = 2 ∧ j = 3 := by
  rw [candidate_eq_aw, Problem.System.aw_eq_o_iff, Prod.mk.injEq]

theorem candidate_sel_two : candidate 4 4 = 9 / 250 := (candidate_eq_iff_two 4 4).2 ⟨rfl, rfl⟩

theorem candidate_sel_three : candidate 2 3 = 1 / 72 := (candidate_eq_iff_three 2 3).2 ⟨rfl, rfl⟩

theorem sum_indicator (i0 j0 : Fin 5) (c : Fin 5 → Fin 5 → ℝ) :
    ∑ i, ∑ j, (if i = i0 ∧ j = j0 then (1 : ℝ) else 0) * c i j = c i0 j0 := by
  have hrow : ∀ i, i ≠ i0 → ∑ j, (if i = i0 ∧ j = j0 then (1 : ℝ) else 0) * c i j = 0 :=
    fun i hi => Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (fun h => hi h.1), zero_mul]
  have hcol : ∑ j, (if i0 = i0 ∧ j = j0 then (1 : ℝ) else 0) * c i0 j = c i0 j0 := by
    rw [Finset.sum_eq_single j0 (fun j _ hj => by rw [ite_eq_right (fun h => hj h.2), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left ⟨rfl, rfl⟩, one_mul]
  rw [Finset.sum_eq_single i0 (fun i _ hi => hrow i hi) (fun h => absurd (Finset.mem_univ _) h), hcol]

theorem sum_indicator_one (i0 j0 : Fin 5) :
    ∑ i, ∑ j, (if i = i0 ∧ j = j0 then (1 : ℝ) else 0) = 1 := by
  have h := sum_indicator i0 j0 (fun _ _ => 1)
  simp only [mul_one] at h
  exact h

theorem amplitudeSum_indicator (i0 j0 : Fin 5) :
    amplitudeSum (fun i j => if i = i0 ∧ j = j0 then 1 else 0) = candidate i0 j0 :=
  sum_indicator i0 j0 candidate

theorem weight_product_two (i j : Fin 5) :
    (candidate i j - 9 / 250) * (if i = 4 ∧ j = 4 then (1 : ℝ) else 0) = 0 := by
  by_cases h : i = 4 ∧ j = 4
  · rw [ite_eq_left h, (candidate_eq_iff_two i j).2 h]
    ring
  · rw [ite_eq_right h, mul_zero]

theorem weight_product_three (i j : Fin 5) :
    (candidate i j - 1 / 72) * (if i = 2 ∧ j = 3 then (1 : ℝ) else 0) = 0 := by
  by_cases h : i = 2 ∧ j = 3
  · rw [ite_eq_left h, (candidate_eq_iff_three i j).2 h]
    ring
  · rw [ite_eq_right h, mul_zero]

/-- The weights from their equations: when exactly one candidate equals `T`, the weights that add up to one
and vanish wherever the candidate differs from `T` are the indicator of that pair. -/
theorem weights_eq (w : Fin 5 → Fin 5 → ℝ) (T : ℝ) (i0 j0 : Fin 5)
    (hsel : ∀ i j, candidate i j = T ↔ i = i0 ∧ j = j0) (hsum : ∑ i, ∑ j, w i j = 1)
    (hw : ∀ i j, (candidate i j - T) * w i j = 0) :
    w = fun i j => if i = i0 ∧ j = j0 then 1 else 0 := by
  have hz : ∀ i j, ¬ (i = i0 ∧ j = j0) → w i j = 0 := fun i j h =>
    (mul_eq_zero.1 (hw i j)).resolve_left (sub_ne_zero.2 (fun h' => h ((hsel i j).1 h')))
  have hrow : ∀ i, i ≠ i0 → ∑ j, w i j = 0 := fun i hi =>
    Finset.sum_eq_zero fun j _ => hz i j (fun h => hi h.1)
  have hcol : ∑ j, w i0 j = w i0 j0 :=
    Finset.sum_eq_single j0 (fun j _ hj => hz i0 j (fun h => hj h.2))
      (fun h => absurd (Finset.mem_univ _) h)
  have htot : ∑ i, ∑ j, w i j = ∑ j, w i0 j :=
    Finset.sum_eq_single i0 (fun i _ hi => hrow i hi) (fun h => absurd (Finset.mem_univ _) h)
  have h1 : w i0 j0 = 1 := by rw [← hcol, ← htot, hsum]
  funext i j
  by_cases h : i = i0 ∧ j = j0
  · rw [ite_eq_left h, h.1, h.2, h1]
  · rw [ite_eq_right h, hz i j h]

/-- `Tr[Π₋ (𝒯 ⊗ 𝒯)] = 9/10` at `n' = 1` (the marked step) and `n = 10` (the ten outcomes). -/
theorem trace_minus_value :
    Matrix.trace ((1 - EndpointWeights.plusEffect twoStepOutcomes.card ℝ) *
      (keptState twoStepOutcomes.card (EndpointWeights.marking lineH lineK 1).card ⊗ₖ
        keptState twoStepOutcomes.card (EndpointWeights.marking lineH lineK 1).card)) = 9 / 10 := by
  have h10 : twoStepOutcomes.card = 10 := card_twoStepOutcomes
  have hn : twoStepOutcomes.card ≠ 0 := by rw [h10]; norm_num
  have h1 : (EndpointWeights.marking lineH lineK 1).card = 1 := by decide
  rw [keptState, EndpointWeights.trace_minus_uniform hn, h10, h1, EndpointWeights.retModulus_values.1]
  norm_num

/-- `Tr[Π₊ (t ⊗ t)] = 1/72`, `t = a(|C|)/8` on each of the eight elements of `R₃`. -/
theorem trace_plus_value :
    Matrix.trace (EndpointWeights.plusEffect (Module.finrank ℝ Markings.R3) ℝ *
      (keptState (Module.finrank ℝ Markings.R3) (EndpointWeights.lineC lineH lineK).card ⊗ₖ
        keptState (Module.finrank ℝ Markings.R3) (EndpointWeights.lineC lineH lineK).card)) = 1 / 72 := by
  have h8 : Module.finrank ℝ Markings.R3 = 8 := Markings.finrank_R.2.2
  have hn : Module.finrank ℝ Markings.R3 ≠ 0 := by rw [h8]; norm_num
  rw [keptState, EndpointWeights.trace_plus_uniform hn, h8, card_lineC_hk,
    EndpointWeights.retModulus_values.2.2]
  norm_num

/-! ## The overlap of the two orientations and the repeated returns -/

/-- `Σ_τ e^{-ν τ / 4}` over the ten separations `τ` of the positions `0, 1, 2, 3, x`. -/
def sumMinus (ν x : ℝ) : ℝ := ((Problem.System.dists x).map fun τ => Real.exp (-(ν * τ / 4))).sum

/-- `Σ_τ e^{ν τ / 4}` over the ten separations. -/
def sumPlus (ν x : ℝ) : ℝ := ((Problem.System.dists x).map fun τ => Real.exp (ν * τ / 4)).sum

/-- `p₊(τ) ∝ e^{-ν τ / 4}`, normalized over the ten separations. -/
def probPlus (ν x τ : ℝ) : ℝ := Real.exp (-(ν * τ / 4)) / sumMinus ν x

/-- `p₋(τ) ∝ e^{ν τ / 4}`, normalized over the ten separations. -/
def probMinus (ν x τ : ℝ) : ℝ := Real.exp (ν * τ / 4) / sumPlus ν x

theorem sqrt_prob (ν x τ : ℝ) :
    Real.sqrt (probPlus ν x τ * probMinus ν x τ) = 1 / Real.sqrt (sumMinus ν x * sumPlus ν x) := by
  have h : probPlus ν x τ * probMinus ν x τ = 1 / (sumMinus ν x * sumPlus ν x) := by
    rw [probPlus, probMinus, div_mul_div_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h, Real.sqrt_div zero_le_one, Real.sqrt_one]

theorem sum_sqrt_prob (ν x : ℝ) :
    ((Problem.System.dists x).map fun τ => Real.sqrt (probPlus ν x τ * probMinus ν x τ)).sum =
      10 / Real.sqrt (sumMinus ν x * sumPlus ν x) := by
  simp only [sqrt_prob, Problem.System.dists, Multiset.map_coe, Multiset.sum_coe, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The ten separations of `0, 1, 2, 3, 19`. -/
theorem dists_nineteen (φ : ℝ → ℝ) :
    ((Problem.System.dists 19).map φ).sum =
      φ 1 + φ 2 + φ 3 + φ 1 + φ 2 + φ 1 + φ 19 + φ 18 + φ 17 + φ 16 := by
  have a1 : |(0 : ℝ) - 1| = 1 := by norm_num [abs_of_nonpos]
  have a2 : |(0 : ℝ) - 2| = 2 := by norm_num [abs_of_nonpos]
  have a3 : |(0 : ℝ) - 3| = 3 := by norm_num [abs_of_nonpos]
  have a4 : |(1 : ℝ) - 2| = 1 := by norm_num [abs_of_nonpos]
  have a5 : |(1 : ℝ) - 3| = 2 := by norm_num [abs_of_nonpos]
  have a6 : |(2 : ℝ) - 3| = 1 := by norm_num [abs_of_nonpos]
  have a7 : |(0 : ℝ) - 19| = 19 := by norm_num [abs_of_nonpos]
  have a8 : |(1 : ℝ) - 19| = 18 := by norm_num [abs_of_nonpos]
  have a9 : |(2 : ℝ) - 19| = 17 := by norm_num [abs_of_nonpos]
  have a10 : |(3 : ℝ) - 19| = 16 := by norm_num [abs_of_nonpos]
  simp only [Problem.System.dists, Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  ring

theorem spans_sum (φ : ℕ → ℝ) :
    (RepeatedReturns.spans.map φ).sum =
      φ 1 + φ 1 + φ 1 + φ 2 + φ 2 + φ 3 + φ 16 + φ 17 + φ 18 + φ 19 := by
  simp only [RepeatedReturns.spans, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem sumMinus_nineteen : sumMinus (9 / 4000) 19 =
    (RepeatedReturns.spans.map fun t : ℕ =>
      Real.exp (-((RepeatedReturns.stepWeight : ℝ) * t / 4))).sum := by
  rw [sumMinus, dists_nineteen, spans_sum, stepWeight_real]
  push_cast
  ring

theorem sumPlus_nineteen : sumPlus (9 / 4000) 19 =
    (RepeatedReturns.spans.map fun t : ℕ => Real.exp ((RepeatedReturns.stepWeight : ℝ) * t / 4)).sum := by
  rw [sumPlus, dists_nineteen, spans_sum, stepWeight_real]
  push_cast
  ring

/-- **The overlap at `ν = 9/4000` and `x = 16 + 3` is the library's `RepeatedReturns.overlap`.** -/
theorem overlapForm_value :
    ((Problem.System.dists (16 + 3)).map fun τ =>
        Real.sqrt (probPlus (9 / 4000) (16 + 3) τ * probMinus (9 / 4000) (16 + 3) τ)).sum ^
      (EndpointWeights.lineC lineH lineK).card = RepeatedReturns.overlap := by
  rw [RepeatedReturns.overlap, show (16 : ℝ) + 3 = 19 by norm_num, sum_sqrt_prob, card_lineC_hk,
    sumMinus_nineteen, sumPlus_nineteen]

/-- `z_j = 4 (i √H / 4)^j`. -/
def zeta (H : ℝ) (j : ℕ) : ℂ := 4 * (Complex.I * ((Real.sqrt H / 4 : ℝ) : ℂ)) ^ j

/-- The `j`-th term of the repeated returns: `-Φ(z₁)` for `j = 1`, `F_≠(z_j)` for even `j`, `-Φ_≠(z_j)`
for odd `j ≥ 3` (the library's `RepeatedReturns.gTrav`). -/
def returnTerm (H : ℝ) (j : ℕ) : ℂ :=
  if j = 1 then -Problem.System.PhiC (zeta H 1)
  else if Even j then RepeatedReturns.FneC (zeta H j) else -RepeatedReturns.PhineC (zeta H j)

theorem returnTerm_eq_gTrav (H : ℝ) (j : ℕ) :
    returnTerm H (j + 1) = RepeatedReturns.gTrav (Real.sqrt H / 4) (j + 1) := by
  rcases j with _ | m
  · show (if 0 + 1 = 1 then -Problem.System.PhiC (zeta H 1) else _) =
      -Problem.System.PhiC (4 * (Complex.I * ((Real.sqrt H / 4 : ℝ) : ℂ)))
    rw [ite_eq_left rfl, zeta, pow_one]
  · have h1 : m + 1 + 1 ≠ 1 := by omega
    have hev : Even (m + 1 + 1) ↔ Even m := by
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      · rintro ⟨r, hr⟩
        exact ⟨r + 1, by omega⟩
    show (if m + 1 + 1 = 1 then _ else if Even (m + 1 + 1) then RepeatedReturns.FneC (zeta H (m + 1 + 1))
        else -RepeatedReturns.PhineC (zeta H (m + 1 + 1))) =
      (if Even m then RepeatedReturns.FneC (4 * (Complex.I * ((Real.sqrt H / 4 : ℝ) : ℂ)) ^ (m + 2))
        else -RepeatedReturns.PhineC (4 * (Complex.I * ((Real.sqrt H / 4 : ℝ) : ℂ)) ^ (m + 2)))
    rw [ite_eq_right h1]
    by_cases hm : Even m
    · rw [ite_eq_left (hev.2 hm), ite_eq_left hm]
      rfl
    · rw [ite_eq_right (fun h => hm (hev.1 h)), ite_eq_right hm]
      rfl

theorem sqrt_overlap_quarter :
    0 ≤ Real.sqrt RepeatedReturns.overlap / 4 ∧ Real.sqrt RepeatedReturns.overlap / 4 ≤ 1 / 4 := by
  have h : Real.sqrt RepeatedReturns.overlap ≤ 1 := Real.sqrt_le_one.2 RepeatedReturns.overlap_le_one
  constructor
  · positivity
  · linarith

/-- **The repeated returns at the overlap are the library's `RepeatedReturns.repeatedReturns`.** -/
theorem returnSum_value :
    ∑' j : ℕ, returnTerm RepeatedReturns.overlap (j + 1) =
      ((RepeatedReturns.repeatedReturns 0 : ℝ) : ℂ) := by
  obtain ⟨hq0, hq1⟩ := sqrt_overlap_quarter
  have hs := RepeatedReturns.hasSum_gTrav 0 hq0 hq1
  have h0 : RepeatedReturns.gTrav (Real.sqrt RepeatedReturns.overlap / 4) 0 = 0 := rfl
  have hs1 : HasSum (fun j : ℕ => RepeatedReturns.gTrav (Real.sqrt RepeatedReturns.overlap / 4) (j + 1))
      (RepeatedReturns.weight 0 (Real.sqrt RepeatedReturns.overlap / 4)) := by
    have h := (hasSum_nat_add_iff' 1).2 hs
    simpa [h0] using h
  have hfun : (fun j : ℕ => returnTerm RepeatedReturns.overlap (j + 1)) =
      fun j => RepeatedReturns.gTrav (Real.sqrt RepeatedReturns.overlap / 4) (j + 1) :=
    funext fun j => returnTerm_eq_gTrav _ j
  rw [hfun, hs1.tsum_eq]
  apply Complex.ext
  · simp [RepeatedReturns.repeatedReturns]
  · simp [RepeatedReturns.weight_im 0 hq0 hq1]

/-- The weight of the repeated returns is the same for the two quotients of the words. -/
theorem repeatedReturns_eq (e : ZMod 2) :
    RepeatedReturns.repeatedReturns e = RepeatedReturns.repeatedReturns 0 := by
  obtain ⟨hq0, hq1⟩ := sqrt_overlap_quarter
  fin_cases e
  · rfl
  · exact congrArg Complex.re (RepeatedReturns.weight_quotient hq0 hq1).symm

theorem recurrenceWeight_eq_zero (e : ZMod 2) :
    Recurrence.recurrenceWeight e = Recurrence.recurrenceWeight 0 := by
  unfold Recurrence.recurrenceWeight Recurrence.historyLength
  rw [repeatedReturns_eq e]

theorem history_pos :
    0 < 1 + 296 + RepeatedReturns.repeatedReturns 0 - 9 / 4000 * RepeatedReturns.overlap := by
  have h1 : 0 < RepeatedReturns.repeatedReturns 0 :=
    lt_trans (by norm_num) (RepeatedReturns.repeatedReturns_enclosure 0).1
  have h2 := RepeatedReturns.overlap_le_one
  linarith

/-- `(1 - δ)⁻¹ (Z - ν H) = Z` at the library's recurrence factor. -/
theorem recurrence_value :
    1 / (1 - Recurrence.recurrenceWeight 0) *
        (1 + 296 + RepeatedReturns.repeatedReturns 0 - 9 / 4000 * RepeatedReturns.overlap) =
      1 + 296 + RepeatedReturns.repeatedReturns 0 := by
  rw [Recurrence.recurrenceFactor_eq 0, stepWeight_real, div_mul_cancel₀ _ history_pos.ne']

/-! ## The unknowns and the equations -/

/-- The sixty-eight unknowns. -/
@[ext]
structure Unknowns where
  /-- `M`: the transitions that do not start in the reference `O`. -/
  M : ℝ
  /-- `N`: the mean number of steps between two visits to the origin. -/
  N : ℝ
  /-- `f`: two walks from the ten joint outcomes two steps from the origin on the same one after one step. -/
  f : ℝ
  /-- `ν`: the same for one step of a return. -/
  nu : ℝ
  /-- `x - N`: the position of the step `h`, from `N`. -/
  xN : ℝ
  /-- `H`: the overlap of the two orientations of the frame. -/
  H : ℝ
  /-- `𝒩`: the repeated returns. -/
  Nrep : ℝ
  /-- `Z`: the norm between two successive occurrences of a transition. -/
  Z : ℝ
  /-- `(1 - δ)⁻¹`: the recurrence of the detection where the last two steps are marked. -/
  rec2 : ℝ
  /-- `W`: the recurrence of the detection where the last step is marked. -/
  W : ℝ
  /-- `Υ = 5 M_k / M`. -/
  Upsilon : ℝ
  /-- `v̄`: the mean over the transitions of the logarithm of the transferred amplitude. -/
  vbar : ℝ
  /-- `ℓ`: the exponent where no step is marked. -/
  ell : ℝ
  /-- `y`: the repeated signed returns for each arc of `O`. -/
  y : ℝ
  /-- `ln g₀`: the strength where no step is marked. -/
  lng0 : ℝ
  /-- `ln g₁`: the strength where the last step is marked. -/
  lng1 : ℝ
  /-- `ln g₂`: the strength where the last two steps are marked. -/
  lng2 : ℝ
  /-- `ln g₃`: the strength where the three other steps are marked. -/
  lng3 : ℝ
  /-- `w₂(n', n)` on the twenty-five pairs, `n' = i + 1`, `n = candN j`: the last two steps marked. -/
  w2 : Fin 5 → Fin 5 → ℝ
  /-- `w₃(n', n)`: the three other steps marked. -/
  w3 : Fin 5 → Fin 5 → ℝ

/-- **The seventy-five equations**, one conjunct each, in their order. -/
def Equations (X : Unknowns) : Prop :=
  -- (1) `M` = the number of the transitions that do not start in `O`
  X.M = (outside.card : ℝ) ∧
  -- (2) `N Σ_t ψ(o, t) = 1`
  X.N * ∑ t : Fin 5, stationaryArcs (vEmpty, t) = 1 ∧
  -- (3) `f = Σ_y p_y²`
  X.f = ∑ y ∈ twoStepOutcomes, ((EndStates.destWeight y : ℚ) : ℝ) ^ 2 ∧
  -- (4) `ν N = f`
  X.nu * X.N = X.f ∧
  -- (5) `x - N` = the position of the last of the four other steps
  X.xN = (Recurrence.markN 3 : ℝ) ∧
  -- (6) `H = [Σ_τ (p₊ p₋)^(1/2)]^|C|` over the ten separations of `0, 1, 2, 3, x`, `x = N + (x - N)`
  X.H = ((Problem.System.dists (X.N + X.xN)).map fun τ =>
      Real.sqrt (probPlus X.nu (X.N + X.xN) τ * probMinus X.nu (X.N + X.xN) τ)).sum ^
    (EndpointWeights.lineC lineH lineK).card ∧
  -- (7) `𝒩 = Σ_{j ≥ 1} 𝒩_j`
  (X.Nrep : ℂ) = ∑' j : ℕ, returnTerm X.H (j + 1) ∧
  -- (8) `Z = 1 + M + 𝒩`
  X.Z = 1 + X.M + X.Nrep ∧
  -- (9) `(1 - δ)⁻¹ (Z - ν H) = Z`
  X.rec2 * (X.Z - X.nu * X.H) = X.Z ∧
  -- (10) `N W = √H F'(√H)`
  X.N * X.W = Real.sqrt X.H * deriv Problem.System.Fz (Real.sqrt X.H) ∧
  -- (11) to (14) `Υ ℙ(ϑ_s) = ℙ'(ϑ_s)` for the four steps `s ≠ h`
  X.Upsilon * flowMean (along 1) = flowMeanOut (along 1) ∧
  X.Upsilon * flowMean (along 2) = flowMeanOut (along 2) ∧
  X.Upsilon * flowMean (along 3) = flowMeanOut (along 3) ∧
  X.Upsilon * flowMean (along 4) = flowMeanOut (along 4) ∧
  -- (15) `v̄ = ℙ(ln(2/5) + ϑ'_h ln Υ)`
  X.vbar = flowMean (fun β => Real.log transferAmp + alongOut lineH β * Real.log X.Upsilon) ∧
  -- (16) `ℓ = |C| N v̄`
  X.ell = ((EndpointWeights.lineC lineH lineK).card : ℝ) * X.N * X.vbar ∧
  -- (17) `|O| y (1 - s) = s`, `s = -Φ(i)`
  ((Reference.reference restTurn).card : ℂ) * (X.y : ℂ) * (1 - sReturn) = sReturn ∧
  -- (18) `ln g₀ = 2 ℓ`
  X.lng0 = 2 * X.ell ∧
  -- (19) `ln g₁ = 2 ln(1/M) + ln Tr(Π₋ 𝒯 ⊗ 𝒯) + ln W`, `n' = 1` (the marked step), `n = 10`
  X.lng1 = 2 * Real.log (1 / X.M) +
      Real.log (Matrix.trace ((1 - EndpointWeights.plusEffect twoStepOutcomes.card ℝ) *
        (keptState twoStepOutcomes.card (EndpointWeights.marking lineH lineK 1).card ⊗ₖ
          keptState twoStepOutcomes.card (EndpointWeights.marking lineH lineK 1).card))) +
      Real.log X.W ∧
  -- (20) `ln g₂ = ln ℙ'(ϑ'_h) + ln A₂ + ln (1 - δ)⁻¹`
  X.lng2 = Real.log (flowMeanOut (alongOut lineH)) + Real.log (amplitudeSum X.w2) + Real.log X.rec2 ∧
  -- (21) `2 ln g₃ = ln A₃`
  2 * X.lng3 = Real.log (amplitudeSum X.w3) ∧
  -- (22) `Σ w₂ = 1`
  ∑ i, ∑ j, X.w2 i j = 1 ∧
  -- (23) `(a(1)²/1 - f) w₂(1, 1) = 0`
  (candidate 0 0 - X.f) * X.w2 0 0 = 0 ∧
  -- (24) `(a(1)²/3 - f) w₂(1, 3) = 0`
  (candidate 0 1 - X.f) * X.w2 0 1 = 0 ∧
  -- (25) `(a(1)²/6 - f) w₂(1, 6) = 0`
  (candidate 0 2 - X.f) * X.w2 0 2 = 0 ∧
  -- (26) `(a(1)²/8 - f) w₂(1, 8) = 0`
  (candidate 0 3 - X.f) * X.w2 0 3 = 0 ∧
  -- (27) `(a(1)²/10 - f) w₂(1, 10) = 0`
  (candidate 0 4 - X.f) * X.w2 0 4 = 0 ∧
  -- (28) `(a(2)²/1 - f) w₂(2, 1) = 0`
  (candidate 1 0 - X.f) * X.w2 1 0 = 0 ∧
  -- (29) `(a(2)²/3 - f) w₂(2, 3) = 0`
  (candidate 1 1 - X.f) * X.w2 1 1 = 0 ∧
  -- (30) `(a(2)²/6 - f) w₂(2, 6) = 0`
  (candidate 1 2 - X.f) * X.w2 1 2 = 0 ∧
  -- (31) `(a(2)²/8 - f) w₂(2, 8) = 0`
  (candidate 1 3 - X.f) * X.w2 1 3 = 0 ∧
  -- (32) `(a(2)²/10 - f) w₂(2, 10) = 0`
  (candidate 1 4 - X.f) * X.w2 1 4 = 0 ∧
  -- (33) `(a(3)²/1 - f) w₂(3, 1) = 0`
  (candidate 2 0 - X.f) * X.w2 2 0 = 0 ∧
  -- (34) `(a(3)²/3 - f) w₂(3, 3) = 0`
  (candidate 2 1 - X.f) * X.w2 2 1 = 0 ∧
  -- (35) `(a(3)²/6 - f) w₂(3, 6) = 0`
  (candidate 2 2 - X.f) * X.w2 2 2 = 0 ∧
  -- (36) `(a(3)²/8 - f) w₂(3, 8) = 0`
  (candidate 2 3 - X.f) * X.w2 2 3 = 0 ∧
  -- (37) `(a(3)²/10 - f) w₂(3, 10) = 0`
  (candidate 2 4 - X.f) * X.w2 2 4 = 0 ∧
  -- (38) `(a(4)²/1 - f) w₂(4, 1) = 0`
  (candidate 3 0 - X.f) * X.w2 3 0 = 0 ∧
  -- (39) `(a(4)²/3 - f) w₂(4, 3) = 0`
  (candidate 3 1 - X.f) * X.w2 3 1 = 0 ∧
  -- (40) `(a(4)²/6 - f) w₂(4, 6) = 0`
  (candidate 3 2 - X.f) * X.w2 3 2 = 0 ∧
  -- (41) `(a(4)²/8 - f) w₂(4, 8) = 0`
  (candidate 3 3 - X.f) * X.w2 3 3 = 0 ∧
  -- (42) `(a(4)²/10 - f) w₂(4, 10) = 0`
  (candidate 3 4 - X.f) * X.w2 3 4 = 0 ∧
  -- (43) `(a(5)²/1 - f) w₂(5, 1) = 0`
  (candidate 4 0 - X.f) * X.w2 4 0 = 0 ∧
  -- (44) `(a(5)²/3 - f) w₂(5, 3) = 0`
  (candidate 4 1 - X.f) * X.w2 4 1 = 0 ∧
  -- (45) `(a(5)²/6 - f) w₂(5, 6) = 0`
  (candidate 4 2 - X.f) * X.w2 4 2 = 0 ∧
  -- (46) `(a(5)²/8 - f) w₂(5, 8) = 0`
  (candidate 4 3 - X.f) * X.w2 4 3 = 0 ∧
  -- (47) `(a(5)²/10 - f) w₂(5, 10) = 0`
  (candidate 4 4 - X.f) * X.w2 4 4 = 0 ∧
  -- (48) `Σ w₃ = 1`
  ∑ i, ∑ j, X.w3 i j = 1 ∧
  -- (49) `(a(1)²/1 - y) w₃(1, 1) = 0`
  (candidate 0 0 - X.y) * X.w3 0 0 = 0 ∧
  -- (50) `(a(1)²/3 - y) w₃(1, 3) = 0`
  (candidate 0 1 - X.y) * X.w3 0 1 = 0 ∧
  -- (51) `(a(1)²/6 - y) w₃(1, 6) = 0`
  (candidate 0 2 - X.y) * X.w3 0 2 = 0 ∧
  -- (52) `(a(1)²/8 - y) w₃(1, 8) = 0`
  (candidate 0 3 - X.y) * X.w3 0 3 = 0 ∧
  -- (53) `(a(1)²/10 - y) w₃(1, 10) = 0`
  (candidate 0 4 - X.y) * X.w3 0 4 = 0 ∧
  -- (54) `(a(2)²/1 - y) w₃(2, 1) = 0`
  (candidate 1 0 - X.y) * X.w3 1 0 = 0 ∧
  -- (55) `(a(2)²/3 - y) w₃(2, 3) = 0`
  (candidate 1 1 - X.y) * X.w3 1 1 = 0 ∧
  -- (56) `(a(2)²/6 - y) w₃(2, 6) = 0`
  (candidate 1 2 - X.y) * X.w3 1 2 = 0 ∧
  -- (57) `(a(2)²/8 - y) w₃(2, 8) = 0`
  (candidate 1 3 - X.y) * X.w3 1 3 = 0 ∧
  -- (58) `(a(2)²/10 - y) w₃(2, 10) = 0`
  (candidate 1 4 - X.y) * X.w3 1 4 = 0 ∧
  -- (59) `(a(3)²/1 - y) w₃(3, 1) = 0`
  (candidate 2 0 - X.y) * X.w3 2 0 = 0 ∧
  -- (60) `(a(3)²/3 - y) w₃(3, 3) = 0`
  (candidate 2 1 - X.y) * X.w3 2 1 = 0 ∧
  -- (61) `(a(3)²/6 - y) w₃(3, 6) = 0`
  (candidate 2 2 - X.y) * X.w3 2 2 = 0 ∧
  -- (62) `(a(3)²/8 - y) w₃(3, 8) = 0`
  (candidate 2 3 - X.y) * X.w3 2 3 = 0 ∧
  -- (63) `(a(3)²/10 - y) w₃(3, 10) = 0`
  (candidate 2 4 - X.y) * X.w3 2 4 = 0 ∧
  -- (64) `(a(4)²/1 - y) w₃(4, 1) = 0`
  (candidate 3 0 - X.y) * X.w3 3 0 = 0 ∧
  -- (65) `(a(4)²/3 - y) w₃(4, 3) = 0`
  (candidate 3 1 - X.y) * X.w3 3 1 = 0 ∧
  -- (66) `(a(4)²/6 - y) w₃(4, 6) = 0`
  (candidate 3 2 - X.y) * X.w3 3 2 = 0 ∧
  -- (67) `(a(4)²/8 - y) w₃(4, 8) = 0`
  (candidate 3 3 - X.y) * X.w3 3 3 = 0 ∧
  -- (68) `(a(4)²/10 - y) w₃(4, 10) = 0`
  (candidate 3 4 - X.y) * X.w3 3 4 = 0 ∧
  -- (69) `(a(5)²/1 - y) w₃(5, 1) = 0`
  (candidate 4 0 - X.y) * X.w3 4 0 = 0 ∧
  -- (70) `(a(5)²/3 - y) w₃(5, 3) = 0`
  (candidate 4 1 - X.y) * X.w3 4 1 = 0 ∧
  -- (71) `(a(5)²/6 - y) w₃(5, 6) = 0`
  (candidate 4 2 - X.y) * X.w3 4 2 = 0 ∧
  -- (72) `(a(5)²/8 - y) w₃(5, 8) = 0`
  (candidate 4 3 - X.y) * X.w3 4 3 = 0 ∧
  -- (73) `(a(5)²/10 - y) w₃(5, 10) = 0`
  (candidate 4 4 - X.y) * X.w3 4 4 = 0 ∧
  -- (74) `ℙ'(ϑ'_h) = ℙ'(ϑ_Q)`
  flowMeanOut (alongOut lineH) = flowMeanOut chargeNeutral ∧
  -- (75) `A₃ = Tr(Π₊ t ⊗ t)`, `t = a(|C|)/8` on each of the eight elements of `R₃`
  amplitudeSum X.w3 =
    Matrix.trace (EndpointWeights.plusEffect (Module.finrank ℝ Markings.R3) ℝ *
      (keptState (Module.finrank ℝ Markings.R3) (EndpointWeights.lineC lineH lineK).card ⊗ₖ
        keptState (Module.finrank ℝ Markings.R3) (EndpointWeights.lineC lineH lineK).card))

/-- The sixty-eight equations that remain when the seven that follow from them are left out: (12), (13),
(14), (47), (62), (74), (75). -/
def Kept (X : Unknowns) : Prop :=
  X.M = (outside.card : ℝ) ∧
  X.N * ∑ t : Fin 5, stationaryArcs (vEmpty, t) = 1 ∧
  X.f = ∑ y ∈ twoStepOutcomes, ((EndStates.destWeight y : ℚ) : ℝ) ^ 2 ∧
  X.nu * X.N = X.f ∧
  X.xN = (Recurrence.markN 3 : ℝ) ∧
  X.H = ((Problem.System.dists (X.N + X.xN)).map fun τ =>
      Real.sqrt (probPlus X.nu (X.N + X.xN) τ * probMinus X.nu (X.N + X.xN) τ)).sum ^
    (EndpointWeights.lineC lineH lineK).card ∧
  (X.Nrep : ℂ) = ∑' j : ℕ, returnTerm X.H (j + 1) ∧
  X.Z = 1 + X.M + X.Nrep ∧
  X.rec2 * (X.Z - X.nu * X.H) = X.Z ∧
  X.N * X.W = Real.sqrt X.H * deriv Problem.System.Fz (Real.sqrt X.H) ∧
  X.Upsilon * flowMean (along 1) = flowMeanOut (along 1) ∧
  X.vbar = flowMean (fun β => Real.log transferAmp + alongOut lineH β * Real.log X.Upsilon) ∧
  X.ell = ((EndpointWeights.lineC lineH lineK).card : ℝ) * X.N * X.vbar ∧
  ((Reference.reference restTurn).card : ℂ) * (X.y : ℂ) * (1 - sReturn) = sReturn ∧
  X.lng0 = 2 * X.ell ∧
  X.lng1 = 2 * Real.log (1 / X.M) +
      Real.log (Matrix.trace ((1 - EndpointWeights.plusEffect twoStepOutcomes.card ℝ) *
        (keptState twoStepOutcomes.card (EndpointWeights.marking lineH lineK 1).card ⊗ₖ
          keptState twoStepOutcomes.card (EndpointWeights.marking lineH lineK 1).card))) +
      Real.log X.W ∧
  X.lng2 = Real.log (flowMeanOut (alongOut lineH)) + Real.log (amplitudeSum X.w2) + Real.log X.rec2 ∧
  2 * X.lng3 = Real.log (amplitudeSum X.w3) ∧
  ∑ i, ∑ j, X.w2 i j = 1 ∧
  -- (23) `(a(1)²/1 - f) w₂(1, 1) = 0`
  (candidate 0 0 - X.f) * X.w2 0 0 = 0 ∧
  -- (24) `(a(1)²/3 - f) w₂(1, 3) = 0`
  (candidate 0 1 - X.f) * X.w2 0 1 = 0 ∧
  -- (25) `(a(1)²/6 - f) w₂(1, 6) = 0`
  (candidate 0 2 - X.f) * X.w2 0 2 = 0 ∧
  -- (26) `(a(1)²/8 - f) w₂(1, 8) = 0`
  (candidate 0 3 - X.f) * X.w2 0 3 = 0 ∧
  -- (27) `(a(1)²/10 - f) w₂(1, 10) = 0`
  (candidate 0 4 - X.f) * X.w2 0 4 = 0 ∧
  -- (28) `(a(2)²/1 - f) w₂(2, 1) = 0`
  (candidate 1 0 - X.f) * X.w2 1 0 = 0 ∧
  -- (29) `(a(2)²/3 - f) w₂(2, 3) = 0`
  (candidate 1 1 - X.f) * X.w2 1 1 = 0 ∧
  -- (30) `(a(2)²/6 - f) w₂(2, 6) = 0`
  (candidate 1 2 - X.f) * X.w2 1 2 = 0 ∧
  -- (31) `(a(2)²/8 - f) w₂(2, 8) = 0`
  (candidate 1 3 - X.f) * X.w2 1 3 = 0 ∧
  -- (32) `(a(2)²/10 - f) w₂(2, 10) = 0`
  (candidate 1 4 - X.f) * X.w2 1 4 = 0 ∧
  -- (33) `(a(3)²/1 - f) w₂(3, 1) = 0`
  (candidate 2 0 - X.f) * X.w2 2 0 = 0 ∧
  -- (34) `(a(3)²/3 - f) w₂(3, 3) = 0`
  (candidate 2 1 - X.f) * X.w2 2 1 = 0 ∧
  -- (35) `(a(3)²/6 - f) w₂(3, 6) = 0`
  (candidate 2 2 - X.f) * X.w2 2 2 = 0 ∧
  -- (36) `(a(3)²/8 - f) w₂(3, 8) = 0`
  (candidate 2 3 - X.f) * X.w2 2 3 = 0 ∧
  -- (37) `(a(3)²/10 - f) w₂(3, 10) = 0`
  (candidate 2 4 - X.f) * X.w2 2 4 = 0 ∧
  -- (38) `(a(4)²/1 - f) w₂(4, 1) = 0`
  (candidate 3 0 - X.f) * X.w2 3 0 = 0 ∧
  -- (39) `(a(4)²/3 - f) w₂(4, 3) = 0`
  (candidate 3 1 - X.f) * X.w2 3 1 = 0 ∧
  -- (40) `(a(4)²/6 - f) w₂(4, 6) = 0`
  (candidate 3 2 - X.f) * X.w2 3 2 = 0 ∧
  -- (41) `(a(4)²/8 - f) w₂(4, 8) = 0`
  (candidate 3 3 - X.f) * X.w2 3 3 = 0 ∧
  -- (42) `(a(4)²/10 - f) w₂(4, 10) = 0`
  (candidate 3 4 - X.f) * X.w2 3 4 = 0 ∧
  -- (43) `(a(5)²/1 - f) w₂(5, 1) = 0`
  (candidate 4 0 - X.f) * X.w2 4 0 = 0 ∧
  -- (44) `(a(5)²/3 - f) w₂(5, 3) = 0`
  (candidate 4 1 - X.f) * X.w2 4 1 = 0 ∧
  -- (45) `(a(5)²/6 - f) w₂(5, 6) = 0`
  (candidate 4 2 - X.f) * X.w2 4 2 = 0 ∧
  -- (46) `(a(5)²/8 - f) w₂(5, 8) = 0`
  (candidate 4 3 - X.f) * X.w2 4 3 = 0 ∧
  ∑ i, ∑ j, X.w3 i j = 1 ∧
  -- (49) `(a(1)²/1 - y) w₃(1, 1) = 0`
  (candidate 0 0 - X.y) * X.w3 0 0 = 0 ∧
  -- (50) `(a(1)²/3 - y) w₃(1, 3) = 0`
  (candidate 0 1 - X.y) * X.w3 0 1 = 0 ∧
  -- (51) `(a(1)²/6 - y) w₃(1, 6) = 0`
  (candidate 0 2 - X.y) * X.w3 0 2 = 0 ∧
  -- (52) `(a(1)²/8 - y) w₃(1, 8) = 0`
  (candidate 0 3 - X.y) * X.w3 0 3 = 0 ∧
  -- (53) `(a(1)²/10 - y) w₃(1, 10) = 0`
  (candidate 0 4 - X.y) * X.w3 0 4 = 0 ∧
  -- (54) `(a(2)²/1 - y) w₃(2, 1) = 0`
  (candidate 1 0 - X.y) * X.w3 1 0 = 0 ∧
  -- (55) `(a(2)²/3 - y) w₃(2, 3) = 0`
  (candidate 1 1 - X.y) * X.w3 1 1 = 0 ∧
  -- (56) `(a(2)²/6 - y) w₃(2, 6) = 0`
  (candidate 1 2 - X.y) * X.w3 1 2 = 0 ∧
  -- (57) `(a(2)²/8 - y) w₃(2, 8) = 0`
  (candidate 1 3 - X.y) * X.w3 1 3 = 0 ∧
  -- (58) `(a(2)²/10 - y) w₃(2, 10) = 0`
  (candidate 1 4 - X.y) * X.w3 1 4 = 0 ∧
  -- (59) `(a(3)²/1 - y) w₃(3, 1) = 0`
  (candidate 2 0 - X.y) * X.w3 2 0 = 0 ∧
  -- (60) `(a(3)²/3 - y) w₃(3, 3) = 0`
  (candidate 2 1 - X.y) * X.w3 2 1 = 0 ∧
  -- (61) `(a(3)²/6 - y) w₃(3, 6) = 0`
  (candidate 2 2 - X.y) * X.w3 2 2 = 0 ∧
  -- (63) `(a(3)²/10 - y) w₃(3, 10) = 0`
  (candidate 2 4 - X.y) * X.w3 2 4 = 0 ∧
  -- (64) `(a(4)²/1 - y) w₃(4, 1) = 0`
  (candidate 3 0 - X.y) * X.w3 3 0 = 0 ∧
  -- (65) `(a(4)²/3 - y) w₃(4, 3) = 0`
  (candidate 3 1 - X.y) * X.w3 3 1 = 0 ∧
  -- (66) `(a(4)²/6 - y) w₃(4, 6) = 0`
  (candidate 3 2 - X.y) * X.w3 3 2 = 0 ∧
  -- (67) `(a(4)²/8 - y) w₃(4, 8) = 0`
  (candidate 3 3 - X.y) * X.w3 3 3 = 0 ∧
  -- (68) `(a(4)²/10 - y) w₃(4, 10) = 0`
  (candidate 3 4 - X.y) * X.w3 3 4 = 0 ∧
  -- (69) `(a(5)²/1 - y) w₃(5, 1) = 0`
  (candidate 4 0 - X.y) * X.w3 4 0 = 0 ∧
  -- (70) `(a(5)²/3 - y) w₃(5, 3) = 0`
  (candidate 4 1 - X.y) * X.w3 4 1 = 0 ∧
  -- (71) `(a(5)²/6 - y) w₃(5, 6) = 0`
  (candidate 4 2 - X.y) * X.w3 4 2 = 0 ∧
  -- (72) `(a(5)²/8 - y) w₃(5, 8) = 0`
  (candidate 4 3 - X.y) * X.w3 4 3 = 0 ∧
  -- (73) `(a(5)²/10 - y) w₃(5, 10) = 0`
  (candidate 4 4 - X.y) * X.w3 4 4 = 0

/-! ## The solution -/

/-- The values. -/
def theSolution : Unknowns where
  M := 296
  N := 16
  f := 9 / 250
  nu := 9 / 4000
  xN := 3
  H := RepeatedReturns.overlap
  Nrep := RepeatedReturns.repeatedReturns 0
  Z := 1 + 296 + RepeatedReturns.repeatedReturns 0
  rec2 := 1 / (1 - Recurrence.recurrenceWeight 0)
  W := Strengths.stepNorm
  Upsilon := 295 / 296
  vbar := Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296)
  ell := 3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296))
  y := 1 / 72
  lng0 := 2 * (3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296)))
  lng1 := 2 * Real.log (1 / 296) + Real.log (9 / 10) + Real.log Strengths.stepNorm
  lng2 := Real.log (60 / 296) + Real.log (9 / 250) + Real.log (1 / (1 - Recurrence.recurrenceWeight 0))
  lng3 := Real.log (1 / 72) / 2
  w2 := fun i j => if i = 4 ∧ j = 4 then 1 else 0
  w3 := fun i j => if i = 2 ∧ j = 3 then 1 else 0

/-- The values solve the seventy-five equations. -/
theorem equations_theSolution : Equations theSolution := by
  have s1 : (296 : ℝ) = (outside.card : ℝ) := by rw [card_outside]; norm_num
  have s2 : (16 : ℝ) * ∑ t : Fin 5, stationaryArcs (vEmpty, t) = 1 := by
    rw [sum_stationaryArcs_origin]; norm_num
  have s4 : (9 / 4000 : ℝ) * 16 = 9 / 250 := by norm_num
  have s10 : (16 : ℝ) * Strengths.stepNorm =
      Real.sqrt RepeatedReturns.overlap * deriv Problem.System.Fz (Real.sqrt RepeatedReturns.overlap) := by
    unfold Strengths.stepNorm; ring
  have sU : ∀ s : Fin 5, s ≠ lineH → (295 / 296 : ℝ) * flowMean (along s) = flowMeanOut (along s) := by
    intro s hs
    rw [flowMean_along, flowMeanOut_along s hs]
    norm_num
  have s15 : Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296) =
      flowMean (fun β => Real.log transferAmp + alongOut lineH β * Real.log (295 / 296)) := by
    rw [flowMean_vbar, transferAmp_eq]
  have s16 : (3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296)) : ℝ) =
      ((EndpointWeights.lineC lineH lineK).card : ℝ) * 16 *
        (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296)) := by
    rw [card_lineC_hk]; norm_num
  have s17 : ((Reference.reference restTurn).card : ℂ) * ((1 / 72 : ℝ) : ℂ) * (1 - sReturn) = sReturn := by
    rw [card_reference_restTurn, sReturn_eq]; push_cast; norm_num
  have s19 : 2 * Real.log (1 / 296) + Real.log (9 / 10) + Real.log Strengths.stepNorm =
      2 * Real.log (1 / 296) +
        Real.log (Matrix.trace ((1 - EndpointWeights.plusEffect twoStepOutcomes.card ℝ) *
          (keptState twoStepOutcomes.card (EndpointWeights.marking lineH lineK 1).card ⊗ₖ
            keptState twoStepOutcomes.card (EndpointWeights.marking lineH lineK 1).card))) +
        Real.log Strengths.stepNorm := by
    rw [trace_minus_value]
  have s20 : Real.log (60 / 296) + Real.log (9 / 250) + Real.log (1 / (1 - Recurrence.recurrenceWeight 0)) =
      Real.log (flowMeanOut (alongOut lineH)) +
        Real.log (amplitudeSum (fun i j => if i = 4 ∧ j = 4 then 1 else 0)) +
        Real.log (1 / (1 - Recurrence.recurrenceWeight 0)) := by
    rw [flowMeanOut_alongOut, amplitudeSum_indicator, candidate_sel_two]
  have s21 : 2 * (Real.log (1 / 72) / 2) =
      Real.log (amplitudeSum (fun i j => if i = 2 ∧ j = 3 then 1 else 0)) := by
    rw [amplitudeSum_indicator, candidate_sel_three]; ring
  have s74 : flowMeanOut (alongOut lineH) = flowMeanOut chargeNeutral := by
    rw [flowMeanOut_alongOut, flowMeanOut_chargeNeutral]
  have s75 : amplitudeSum (fun i j => if i = 2 ∧ j = 3 then 1 else 0) =
      Matrix.trace (EndpointWeights.plusEffect (Module.finrank ℝ Markings.R3) ℝ *
        (keptState (Module.finrank ℝ Markings.R3) (EndpointWeights.lineC lineH lineK).card ⊗ₖ
          keptState (Module.finrank ℝ Markings.R3) (EndpointWeights.lineC lineH lineK).card)) := by
    rw [amplitudeSum_indicator, candidate_sel_three, trace_plus_value]
  unfold Equations
  exact ⟨s1, s2, sum_sq_destinations.symm, s4, markN_three.symm, overlapForm_value.symm,
    returnSum_value.symm, rfl, recurrence_value, s10, sU 1 (by decide), sU 2 (by decide),
    sU 3 (by decide), sU 4 (by decide), s15, s16, s17, rfl, s19, s20, s21, sum_indicator_one 4 4,
    weight_product_two 0 0, weight_product_two 0 1, weight_product_two 0 2, weight_product_two 0 3, weight_product_two 0 4,
    weight_product_two 1 0, weight_product_two 1 1, weight_product_two 1 2, weight_product_two 1 3, weight_product_two 1 4,
    weight_product_two 2 0, weight_product_two 2 1, weight_product_two 2 2, weight_product_two 2 3, weight_product_two 2 4,
    weight_product_two 3 0, weight_product_two 3 1, weight_product_two 3 2, weight_product_two 3 3, weight_product_two 3 4,
    weight_product_two 4 0, weight_product_two 4 1, weight_product_two 4 2, weight_product_two 4 3, weight_product_two 4 4,
    sum_indicator_one 2 3,
    weight_product_three 0 0, weight_product_three 0 1, weight_product_three 0 2, weight_product_three 0 3, weight_product_three 0 4,
    weight_product_three 1 0, weight_product_three 1 1, weight_product_three 1 2, weight_product_three 1 3, weight_product_three 1 4,
    weight_product_three 2 0, weight_product_three 2 1, weight_product_three 2 2, weight_product_three 2 3, weight_product_three 2 4,
    weight_product_three 3 0, weight_product_three 3 1, weight_product_three 3 2, weight_product_three 3 3, weight_product_three 3 4,
    weight_product_three 4 0, weight_product_three 4 1, weight_product_three 4 2, weight_product_three 4 3, weight_product_three 4 4,
    s74, s75⟩

/-- `y` from its equation. -/
theorem y_of_eq (y : ℝ) (h : ((Reference.reference restTurn).card : ℂ) * (y : ℂ) * (1 - sReturn) = sReturn) :
    y = 1 / 72 := by
  rw [card_reference_restTurn, sReturn_eq] at h
  push_cast at h
  have h' : ((y : ℝ) : ℂ) = ((1 / 72 : ℝ) : ℂ) := by
    push_cast
    linear_combination (13 / 72 : ℂ) * h
  exact_mod_cast h'

/-- **The sixty-eight kept equations determine every unknown.** -/
theorem eq_theSolution_of_kept (X : Unknowns) (h : Kept X) : X = theSolution := by
  unfold Kept at h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73⟩ := h
  have hM : X.M = 296 := by rw [k1, card_outside]; norm_num
  have hN : X.N = 16 := by
    rw [sum_stationaryArcs_origin] at k2
    linarith
  have hf : X.f = 9 / 250 := by rw [k3, sum_sq_destinations]
  have hnu : X.nu = 9 / 4000 := by
    rw [hN, hf] at k4
    linarith
  have hxN : X.xN = 3 := by rw [k5, markN_three]
  have hH : X.H = RepeatedReturns.overlap := by
    rw [k6, hN, hxN, hnu]
    exact overlapForm_value
  have hNrep : X.Nrep = RepeatedReturns.repeatedReturns 0 := by
    rw [hH, returnSum_value] at k7
    exact_mod_cast k7
  have hZ : X.Z = 1 + 296 + RepeatedReturns.repeatedReturns 0 := by rw [k8, hM, hNrep]
  have hrec : X.rec2 = 1 / (1 - Recurrence.recurrenceWeight 0) := by
    rw [hZ, hnu, hH] at k9
    rw [Recurrence.recurrenceFactor_eq 0, stepWeight_real, eq_div_iff history_pos.ne']
    exact k9
  have hW : X.W = Strengths.stepNorm := by
    rw [hN, hH] at k10
    unfold Strengths.stepNorm
    linarith
  have hU : X.Upsilon = 295 / 296 := by
    rw [flowMean_along, flowMeanOut_along 1 (by decide)] at k11
    linarith
  have hvbar : X.vbar = Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296) := by
    rw [k15, flowMean_vbar, transferAmp_eq, hU]
  have hell : X.ell = 3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296)) := by
    rw [k16, card_lineC_hk, hN, hvbar]
    norm_num
  have hy : X.y = 1 / 72 := y_of_eq X.y k17
  have hsel2 : (candidate 4 4 - X.f) * X.w2 4 4 = 0 := by rw [hf, candidate_sel_two]; ring
  have hsel3 : (candidate 2 3 - X.y) * X.w3 2 3 = 0 := by rw [hy, candidate_sel_three]; ring
  have hw2 : X.w2 = fun i j => if i = 4 ∧ j = 4 then 1 else 0 := by
    refine weights_eq X.w2 X.f 4 4 (fun i j => by rw [hf]; exact candidate_eq_iff_two i j) k22 ?_
    intro i j
    fin_cases i <;> fin_cases j
    exacts [k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, hsel2]
  have hw3 : X.w3 = fun i j => if i = 2 ∧ j = 3 then 1 else 0 := by
    refine weights_eq X.w3 X.y 2 3 (fun i j => by rw [hy]; exact candidate_eq_iff_three i j) k48 ?_
    intro i j
    fin_cases i <;> fin_cases j
    exacts [k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, hsel3, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73]
  have hlng0 : X.lng0 = 2 * (3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296))) := by
    rw [k18, hell]
  have hlng1 : X.lng1 = 2 * Real.log (1 / 296) + Real.log (9 / 10) + Real.log Strengths.stepNorm := by
    rw [k19, hM, trace_minus_value, hW]
  have hlng2 : X.lng2 = Real.log (60 / 296) + Real.log (9 / 250) +
      Real.log (1 / (1 - Recurrence.recurrenceWeight 0)) := by
    rw [k20, flowMeanOut_alongOut, hw2, amplitudeSum_indicator, candidate_sel_two, hrec]
  have hlng3 : X.lng3 = Real.log (1 / 72) / 2 := by
    rw [hw3, amplitudeSum_indicator, candidate_sel_three] at k21
    linarith
  exact Unknowns.ext hM hN hf hnu hxN hH hNrep hZ hrec hW hU hvbar hell hy hlng0 hlng1 hlng2 hlng3 hw2 hw3

theorem kept_of_equations (X : Unknowns) (h : Equations X) : Kept X := by
  unfold Equations at h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, -, -, -, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, -, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, -, e63, e64, e65, e66, e67, e68, e69, e70, e71, e72, e73, -, -⟩ := h
  unfold Kept
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e63, e64, e65, e66, e67, e68, e69, e70, e71, e72, e73⟩

/-! ## Exactly one solution -/

/-- **The joint system has exactly one solution.** -/
theorem exists_unique : ∃! X : Unknowns, Equations X :=
  ⟨theSolution, equations_theSolution, fun X h => eq_theSolution_of_kept X (kept_of_equations X h)⟩

/-! ## The values of the solution, the four strengths -/

theorem exp_ell : Real.exp theSolution.ell = Strengths.framePassage := by
  show Real.exp (3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296))) = _
  have e : (3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296)) : ℝ) =
      Real.log ((2 / 5) ^ 48) + Real.log ((295 / 296) ^ 9) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [e, Real.exp_add, Real.exp_log (show (0 : ℝ) < (2 / 5) ^ 48 by positivity),
    Real.exp_log (show (0 : ℝ) < (295 / 296) ^ 9 by positivity), Strengths.framePassage]

theorem exp_lng0 : Real.exp theSolution.lng0 = Strengths.strengthZero := by
  show Real.exp (2 * (3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296)))) = _
  have e : (2 * (3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296))) : ℝ) =
      Real.log ((2 / 5) ^ 96) + Real.log ((295 / 296) ^ 18) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [e, Real.exp_add, Real.exp_log (show (0 : ℝ) < (2 / 5) ^ 96 by positivity),
    Real.exp_log (show (0 : ℝ) < (295 / 296) ^ 18 by positivity), Strengths.strengthZero_eq]

theorem exp_lng1 : Real.exp theSolution.lng1 = Strengths.strengthOne := by
  have hW : 0 < Strengths.stepNorm := lt_trans (by norm_num) Strengths.stepNorm_enclosure.1
  show Real.exp (2 * Real.log (1 / 296) + Real.log (9 / 10) + Real.log Strengths.stepNorm) = _
  have e : (2 * Real.log (1 / 296) : ℝ) = Real.log ((1 / 296) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [e, Real.exp_add, Real.exp_add, Real.exp_log (show (0 : ℝ) < (1 / 296) ^ 2 by positivity),
    Real.exp_log (show (0 : ℝ) < 9 / 10 by norm_num), Real.exp_log hW, Strengths.strengthOne_eq]
  ring

theorem exp_lng2 (e : ZMod 2) : Real.exp theSolution.lng2 = Strengths.strengthTwo e := by
  have hc : 0 < 1 / (1 - Recurrence.recurrenceWeight 0) :=
    lt_trans (by norm_num) (Recurrence.recurrenceFactor_enclosure 0).1
  show Real.exp (Real.log (60 / 296) + Real.log (9 / 250) +
    Real.log (1 / (1 - Recurrence.recurrenceWeight 0))) = _
  rw [Real.exp_add, Real.exp_add, Real.exp_log (show (0 : ℝ) < 60 / 296 by norm_num),
    Real.exp_log (show (0 : ℝ) < 9 / 250 by norm_num), Real.exp_log hc, Strengths.strengthTwo,
    Strengths.sectorStrength_true_one, repeatedReturns_eq e, ← Recurrence.recurrenceFactor_eq 0]
  ring

theorem exp_lng3 : Real.exp theSolution.lng3 = Strengths.strengthThree := by
  show Real.exp (Real.log (1 / 72) / 2) = _
  rw [Strengths.strengthThree_eq, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (show (0 : ℝ) < 1 / 72 by norm_num)]
  congr 1
  ring

/-- **The values of the solution**: every unknown, the four strengths as the library's, inside its
enclosures. -/
theorem solution (X : Unknowns) (h : Equations X) :
    X.M = 296 ∧ X.N = 16 ∧ X.f = 9 / 250 ∧ X.nu = 9 / 4000 ∧ X.xN = 3 ∧
    X.H = RepeatedReturns.overlap ∧
    (∀ e : ZMod 2, X.Nrep = RepeatedReturns.repeatedReturns e) ∧
    (∀ e : ZMod 2, X.Z = Recurrence.historyLength e) ∧
    (∀ e : ZMod 2, X.rec2 = 1 / (1 - Recurrence.recurrenceWeight e)) ∧
    X.W = Strengths.stepNorm ∧ X.Upsilon = 295 / 296 ∧
    X.vbar = Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296) ∧
    X.ell = 48 * Real.log (2 / 5) + 9 * Real.log (295 / 296) ∧
    Real.exp X.ell = Strengths.framePassage ∧
    X.y = 1 / 72 ∧
    X.w2 = (fun i j => if i = 4 ∧ j = 4 then 1 else 0) ∧
    X.w3 = (fun i j => if i = 2 ∧ j = 3 then 1 else 0) ∧
    Real.exp X.lng0 = Strengths.strengthZero ∧
    Real.exp X.lng1 = Strengths.strengthOne ∧
    (∀ e : ZMod 2, Real.exp X.lng2 = Strengths.strengthTwo e) ∧
    Real.exp X.lng3 = Strengths.strengthThree ∧
    ((5.906152493e-39 : ℝ) < Real.exp X.lng0 ∧ Real.exp X.lng0 < 5.906152494e-39) ∧
    ((1.0268268587e-5 : ℝ) < Real.exp X.lng1 ∧ Real.exp X.lng1 < 1.0268268588e-5) ∧
    ((137.035999177079 : ℝ) < Real.exp (-X.lng2) ∧ Real.exp (-X.lng2) < 137.035999177080) ∧
    ((0.117851130197 : ℝ) < Real.exp X.lng3 ∧ Real.exp X.lng3 < 0.117851130198) := by
  have hX := eq_theSolution_of_kept X (kept_of_equations X h)
  subst hX
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun e => (repeatedReturns_eq e).symm, fun e => ?_, fun e => ?_,
    rfl, rfl, rfl, ?_, exp_ell, rfl, rfl, rfl, exp_lng0, exp_lng1, exp_lng2, exp_lng3, ?_, ?_, ?_, ?_⟩
  · show 1 + 296 + RepeatedReturns.repeatedReturns 0 = Recurrence.historyLength e
    rw [Recurrence.historyLength, repeatedReturns_eq e]
  · show 1 / (1 - Recurrence.recurrenceWeight 0) = 1 / (1 - Recurrence.recurrenceWeight e)
    rw [recurrenceWeight_eq_zero e]
  · show 3 * 16 * (Real.log (2 / 5) + 60 / 320 * Real.log (295 / 296)) =
      48 * Real.log (2 / 5) + 9 * Real.log (295 / 296)
    ring
  · rw [exp_lng0]
    exact Strengths.strengthZero_enclosure
  · rw [exp_lng1]
    exact Strengths.strengthOne_enclosure
  · rw [Real.exp_neg, exp_lng2 0]
    exact Strengths.strengthTwo_enclosure 0
  · rw [exp_lng3]
    exact Strengths.strengthThree_enclosure

/-- The four strengths of the solution are the one form at the pieces derived on the walk
(`Recurrence.strengths_one_form`), for the occupation `m` before return. -/
theorem strengths_derived (X : Unknowns) (h : Equations X) (e : ZMod 2) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    Real.exp X.lng0 = (Recurrence.derivedPieces e lineH m 0).strength ∧
      Real.exp X.lng1 = (Recurrence.derivedPieces e lineH m 1).strength ∧
      Real.exp X.lng2 = (Recurrence.derivedPieces e lineH m 2).strength ∧
      Real.exp X.lng3 = (Recurrence.derivedPieces e lineH m 3).strength := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, h1, h2, h3, -⟩ := solution X h
  obtain ⟨d0, d1, d2, d3⟩ := Recurrence.strengths_one_form e lineH m hY hE
  exact ⟨h0.trans d0, h1.trans d1, (h2 e).trans d2, h3.trans d3⟩

/-! ## Seven equations follow from the other sixty-eight -/

theorem equations_of_kept (X : Unknowns) (h : Kept X) : Equations X := by
  rw [eq_theSolution_of_kept X h]
  exact equations_theSolution

/-- **Seventy-five equations, sixty-eight unknowns: the seven others add nothing.** -/
theorem equations_iff_kept (X : Unknowns) : Equations X ↔ Kept X :=
  ⟨kept_of_equations X, equations_of_kept X⟩

/-- The sixty-eight kept equations have exactly one solution. -/
theorem existsUnique_kept : ∃! X : Unknowns, Kept X :=
  ⟨theSolution, kept_of_equations _ equations_theSolution, fun X h => eq_theSolution_of_kept X h⟩

theorem upsilon_of_kept (X : Unknowns) (h : Kept X) : X.Upsilon = 295 / 296 := by
  unfold Kept at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, k11, -⟩ := h
  rw [flowMean_along, flowMeanOut_along 1 (by decide)] at k11
  linarith

/-- (12) follows from (11): the shares of the four steps other than `h` are alike. -/
theorem upsilon_two_of_kept (X : Unknowns) (h : Kept X) :
    X.Upsilon * flowMean (along 2) = flowMeanOut (along 2) := by
  rw [upsilon_of_kept X h, flowMean_along, flowMeanOut_along 2 (by decide)]
  norm_num

/-- (13) follows from (11). -/
theorem upsilon_three_of_kept (X : Unknowns) (h : Kept X) :
    X.Upsilon * flowMean (along 3) = flowMeanOut (along 3) := by
  rw [upsilon_of_kept X h, flowMean_along, flowMeanOut_along 3 (by decide)]
  norm_num

/-- (14) follows from (11). -/
theorem upsilon_four_of_kept (X : Unknowns) (h : Kept X) :
    X.Upsilon * flowMean (along 4) = flowMeanOut (along 4) := by
  rw [upsilon_of_kept X h, flowMean_along, flowMeanOut_along 4 (by decide)]
  norm_num

/-- (47) follows from (3): `a(5)²/10 = 9/250 = f`, the factor vanishes. -/
theorem selection_two_of_kept (X : Unknowns) (h : Kept X) : (candidate 4 4 - X.f) * X.w2 4 4 = 0 := by
  unfold Kept at h
  obtain ⟨-, -, k3, -⟩ := h
  rw [k3, sum_sq_destinations, candidate_sel_two]
  ring

/-- (62) follows from (17): `a(3)²/8 = 1/72 = y`, the factor vanishes. -/
theorem selection_three_of_kept (X : Unknowns) (h : Kept X) : (candidate 2 3 - X.y) * X.w3 2 3 = 0 := by
  unfold Kept at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, k17, -⟩ := h
  rw [y_of_eq X.y k17, candidate_sel_three]
  ring

/-- (74) holds by the coefficients alone: outside `O` the charge-neutral transitions are those along `h`. -/
theorem shares_twice : flowMeanOut (alongOut lineH) = flowMeanOut chargeNeutral := by
  rw [flowMeanOut_alongOut, flowMeanOut_chargeNeutral]

/-- (75) follows from the kept equations of the weights `w₃` and from (17). -/
theorem octet_twice_of_kept (X : Unknowns) (h : Kept X) :
    amplitudeSum X.w3 =
      Matrix.trace (EndpointWeights.plusEffect (Module.finrank ℝ Markings.R3) ℝ *
        (keptState (Module.finrank ℝ Markings.R3) (EndpointWeights.lineC lineH lineK).card ⊗ₖ
          keptState (Module.finrank ℝ Markings.R3) (EndpointWeights.lineC lineH lineK).card)) := by
  rw [eq_theSolution_of_kept X h]
  show amplitudeSum (fun i j => if i = 2 ∧ j = 3 then 1 else 0) = _
  rw [amplitudeSum_indicator, candidate_sel_three, trace_plus_value]

/-! ## The unique pairs -/

/-- **At every solution exactly one of the twenty-five candidates equals `T₂ = f`, and exactly one equals
`T₃ = y`.** -/
theorem unique_pairs (X : Unknowns) (h : Equations X) :
    (∃! p : Fin 5 × Fin 5, candidate p.1 p.2 = X.f) ∧ (∃! p : Fin 5 × Fin 5, candidate p.1 p.2 = X.y) := by
  have hX := eq_theSolution_of_kept X (kept_of_equations X h)
  subst hX
  refine ⟨⟨(4, 4), candidate_sel_two, fun p hp => ?_⟩, ⟨(2, 3), candidate_sel_three, fun p hp => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (candidate_eq_iff_two p.1 p.2).1 hp
    exact Prod.ext h1 h2
  · obtain ⟨h1, h2⟩ := (candidate_eq_iff_three p.1 p.2).1 hp
    exact Prod.ext h1 h2

/-- **A weight of the second marking on any pair other than `(5, 10)` is zero at every solution.** -/
theorem weight_two_off (X : Unknowns) (h : Equations X) (i j : Fin 5) (hij : ¬ (i = 4 ∧ j = 4)) :
    X.w2 i j = 0 := by
  have hX := eq_theSolution_of_kept X (kept_of_equations X h)
  subst hX
  show (if i = 4 ∧ j = 4 then (1 : ℝ) else 0) = 0
  rw [ite_eq_right hij]

/-- **A weight of the third marking on any pair other than `(3, 8)` is zero at every solution.** -/
theorem weight_three_off (X : Unknowns) (h : Equations X) (i j : Fin 5) (hij : ¬ (i = 2 ∧ j = 3)) :
    X.w3 i j = 0 := by
  have hX := eq_theSolution_of_kept X (kept_of_equations X h)
  subst hX
  show (if i = 2 ∧ j = 3 then (1 : ℝ) else 0) = 0
  rw [ite_eq_right hij]

/-- With a weight on any other pair the system has no solution. -/
theorem no_solution_weight_two (i j : Fin 5) (hij : ¬ (i = 4 ∧ j = 4)) :
    ¬ ∃ X : Unknowns, Equations X ∧ X.w2 i j ≠ 0 :=
  fun ⟨X, hX, hw⟩ => hw (weight_two_off X hX i j hij)

theorem no_solution_weight_three (i j : Fin 5) (hij : ¬ (i = 2 ∧ j = 3)) :
    ¬ ∃ X : Unknowns, Equations X ∧ X.w3 i j ≠ 0 :=
  fun ⟨X, hX, hw⟩ => hw (weight_three_off X hX i j hij)

end

end ClosedDescription.JointSystem
