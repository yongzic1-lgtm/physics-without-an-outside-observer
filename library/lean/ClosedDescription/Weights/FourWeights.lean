import Mathlib
import Problem.Graph
import Problem.Tables
import Problem.System
import ClosedDescription.Turns.TurnWalk
import ClosedDescription.Turns.TurnWalkBridge
import ClosedDescription.Source.TurnMarks
import ClosedDescription.Weights.LabelSet
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Strengths
import ClosedDescription.History.Recurrence
import ClosedDescription.Ends.Reference
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.History.MarkNumbers
import ClosedDescription.History.SourceCycle
import ClosedDescription.Turns.WalkNumbers
import ClosedDescription.Weights.Shares

/-!
# The four weights from the one weight equation

The four weights of the markings of a turn are defined here from the one figure: the sixteen joint outcomes,
their eighty arrivals and 320 turns, and one turn, arriving along `k` and leaving along `h`, that keeps its own
record. Every quantity enters once, as the solution of its equation on the figure; no definition holds a number
of the result, and the numbers are the values of theorems. Each weight is the strength that the library states
with written numbers (`weight_eq_strength`), with its value and its enclosure (`weight_values`,
`weight_enclosures`).

* The kept turns. Unknown: the turns that the record of the turn leaves free. Equation: the turn starts outside
  the reference of the turn (`kept`). Solution: the retained turns, `M = 296`, `60` along the line out, `59`
  along each other line (`kept_eq`, `M_eq`, `along_line_out`, `along_other`), each met once between two
  occurrences of a turn (`M_eq_meanInterval`).
* What stays and what passes. Unknown: the moduli of the junction. Equation: the reflection `(2/m) 𝐉 - 1` on `m`
  lines (`junctionOn`, `junctionOn_five`). Solution: `3/5`, `1/3`, `1` stay on five, three, one line; `2/5`
  passes (`stays_five`, `stays_three`, `stays_one`, `passes_eq`).
* The labels. Unknown: the labels alike and the pairs that two ends accept. Equation: the solved labels of an end;
  the traceless matrices on the three other lines; `Tr Π/n²`. Solution: `10`, `8`; `10/100`, `90/100`, `8/64`.
* The same label. Unknown: the probability that two arrivals give the same label. Equation: the reading on the
  walk of the solved labels. Solution: `9/250`, the library's `sameOutcome` (`sameLabel_eq`).
* The mean length. Unknown: the mean length of a first return. Equation: the arrivals over the arrivals at the
  outcome of equal answers. Solution: `16 = Σ n f_n` (`meanLength_eq`, `hasSum_meanLength`).
* The rate. Unknown: the rate of a detection. Equation: a mark carried once by every return moves the root by one
  over the mean length (`rate_eq_pole_shift`). Solution: `9/4000` (`rate_eq`).
* The placements. Unknown: the records of one period of the phase `±i` of a mark, and the first return after the
  last. Equation: `orderOf i`; the distances add up to five times the mean length. Solution: `4`;
  `0, 1, 2, 3, 19`, the one natural solution (`period_eq`, `placements_eq`, `lastPlacement_iff`).
* The separations and the overlap. Unknown: the distances of the pairs and the overlap of the held readings.
  Equation: the pairs `a < b` of the placements; `(n/√(Σ e^(-νt/c) Σ e^(νt/c)))^3`. Solution: the ten spans;
  `RepeatedReturns.overlap` (`separations_perm`, `overlap_eq`).
* The step and the repeated returns. Unknown: the norm of one step and the repeated first returns. Equation:
  `√H F'(√H)/N`; the traversals at `√H/c`. Solution: `Strengths.stepNorm`, `RepeatedReturns.repeatedReturns`
  (`stepNorm_eq`, `repeated_eq`).
* The recurrence. Unknown: the factor of the recurrences of a detection. Equation: `x = 1 + δ x`,
  `δ = ν H/(1 + M + 𝒩)`, the history `1 + M + 𝒩` being what the turn registers on one cycle of itself
  (`history_eq_registered`). Solution: `x = (1 - δ)⁻¹` (`closed_equation`, `history_eq`, `delta_eq`).
* The whole frame. Unknown: what passes of the three other lines over a return. Equation:
  `ℓ = 3 N ln a + 3 (N M_h/320) ln Υ`, `Υ` the ratio of the shares of a line. Solution: `Υ = 295/296`,
  `e^ℓ = (2/5)^48 (295/296)^9` (`upsilon_eq`, `transfer_eq`).
* The shares. Unknown: the share of a mark. Equation: the leading pole of the closed walks of the first returns on
  the kept turns with one visit of each marked type. Solution: `1`, `1/M²`, `M_h/M`, `1` (`share_values`,
  `Shares.share_is_pole`).
* The one weight equation. Unknown: the weight of each marking `d`. Equation: `π_d = s_d c_d a_d² Tr Π_d/n_d²`
  (`weight`). Solution: `π₀ = g₀`, `π₁ = g₁`, `π₂ = g₂`, `π₃ = g₃²` (`weight_eq_strength`).

Thing: a turn among the 320, at the outcome of equal answers, arriving along `k` and leaving along `h ≠ k`; its kept turns, the junction on `m` lines, the labels of its two ends, its first returns and its own history.
Unknown: the four weights of the markings of the turn, every factor a quantity of the figure.
Uses: `Problem.Graph` (`Flag`, `vEmpty`, `B`); `Problem.Tables.ones`; `Problem.System` (`Fz`, `dists`); `TurnWalk` (`Turn`, `card_turn`, `otherLines`, `card_otherLines`, `junctionFive`, `junctionFive_apply`, `turnWalk`); `TurnWalkBridge.turnWalk_eq`; `TurnMarks` (`others`, `card_others`); `LabelSet` (`twoLine`, `card_twoLine`, `walkReading`, `walkReading_twoLine`); `Reference` (`reference`, `originTurn`, `retained_iff`); `Recurrence` (`retainedTurns`, `retainedTurns_counts`, `card_retainedTurns`, `card_turns_along`, `mean_retained_return`, `sameOutcome_eq`, `firstReturn`, `hasSum_steps_one`, `pole_shift`, `markN`, `pairsLT`, `separation`, `separations_eq_spans`, `equalLabels`, `unequalLabels`, `trace_equalLabels`, `trace_unequalLabels`, `historyLength`, `recurrenceWeight`, `recurrenceWeight_eq`, `recurrenceWeight_bounds`, `recurrenceFactor_eq`, `recurrenceFactor_enclosure`, `occupation_exists`, `occupation_sums`, `turnOccupation`, `markedTurns`, `meanLogTransmission`, `meanLogTransmission_eq`, `exp_meanLogTransmission`); `RepeatedReturns` (`stepWeight`, `spans`, `overlap`, `weight`, `repeatedReturns`, `repeatedReturns_enclosure`); `Strengths` (`sectorStrength_false_one`, `sectorStrength_true_one`, `framePassage`, `stepNorm`, `strengthZero` to `strengthThree`, `strengthZero_eq`, `strengthThree_eq`, `strengthThree_sq`, `overlap_bounds`, `stepNorm_bounds`, `strengthZero_enclosure` to `strengthThree_enclosure`); `MarkNumbers.fifthMark_iff`; `SourceCycle` (`IsSourceTurn`, `isSourceTurn_not_retained`, `registered`, `sum_registered`); `WalkNumbers.upsilon_cast`; `EndpointWeights.share`, `EndpointWeights.share_three`; `Shares` (`shareReal`, `shareReal_values`, `share_is_pole`); Mathlib.
Gives: `kept`, `kept_eq`, `M_eq`, `along_line_out`, `along_other`, `junctionOn_five`, `stays_five`, `stays_three`, `stays_one`, `passes_eq`, `labelsTwo_eq`, `labelsThree_eq`, `sameLabel_eq`, `meanLength_eq`, `rate_eq`, `period_eq`, `placements_eq`, `lastPlacement_iff`, `separations_perm`, `overlap_eq`, `stepNorm_eq`, `repeated_eq`, `history_eq`, `history_eq_registered`, `delta_eq`, `closed_equation`, `upsilon_eq`, `transfer_eq`, `share_values`, `weight`, `weight_eq_strength`, `weight_values`, `weight_enclosures`.
-/

namespace ClosedDescription.FourWeights

open Problem.Graph

noncomputable section

/-! ## The figure: the kept turns -/

/-- **The kept turns**: the turns that start outside the reference of the turn at the outcome of equal answers
that arrives along `k` and leaves along `h`. -/
def kept (h k : Fin 5) (hhk : h ≠ k) : Finset TurnWalk.Turn :=
  Finset.univ.filter fun τ : TurnWalk.Turn => τ.1.1 ∉ Reference.reference (Reference.originTurn k h hhk)

/-- The number of the kept turns. -/
def M (h k : Fin 5) (hhk : h ≠ k) : ℕ := (kept h k hhk).card

/-- The number of the kept turns that leave along the line `s`. -/
def along (h k : Fin 5) (hhk : h ≠ k) (s : Fin 5) : ℕ := ((kept h k hhk).filter fun τ => τ.1.2 = s).card

/-- **The kept turns are the retained turns** (`Reference.retained_iff`). -/
theorem kept_eq {h k : Fin 5} (hhk : h ≠ k) : kept h k hhk = Recurrence.retainedTurns h := by
  ext τ
  simp only [kept, Recurrence.retainedTurns, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Reference.retained_iff k h hhk τ).symm

/-- **`296` kept turns.** -/
theorem M_eq {h k : Fin 5} (hhk : h ≠ k) : M h k hhk = 296 := by
  rw [M, kept_eq hhk]
  exact Recurrence.card_retainedTurns h

/-- **Sixty kept turns leave along the line out.** -/
theorem along_line_out {h k : Fin 5} (hhk : h ≠ k) : along h k hhk h = 60 := by
  rw [along, kept_eq hhk]
  exact (Recurrence.retainedTurns_counts h).2.1

/-- **`59` kept turns leave along each other line.** -/
theorem along_other {h k : Fin 5} (hhk : h ≠ k) {s : Fin 5} (hs : s ≠ h) : along h k hhk s = 59 := by
  rw [along, kept_eq hhk]
  exact (Recurrence.retainedTurns_counts h).2.2 s hs

/-- **Each kept turn once**: with the mean numbers `v` of the occurrences of the turns between two occurrences of
a turn `α` (the solution of the equations of first passage), the kept turns, `α` counted once, add up to `M`
(`Recurrence.mean_retained_return`). -/
theorem M_eq_meanInterval {h k : Fin 5} (hhk : h ≠ k) (α : TurnWalk.Turn) (v : TurnWalk.Turn → ℚ)
    (hv : ∀ τ, τ ≠ α → v τ = TurnWalk.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, TurnWalk.turnWalk τ σ * v σ) :
    (M h k hhk : ℚ) = ∑ τ ∈ kept h k hhk, (if τ = α then 1 else v τ) := by
  have hv' : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ := by
    intro τ hτ
    rw [← TurnWalkBridge.turnWalk_eq]
    exact hv τ hτ
  rw [kept_eq hhk, M_eq hhk, Recurrence.mean_retained_return h α v hv']
  norm_num

/-! ## What stays and what passes at a junction -/

/-- The junction on `m` lines: two over the number of the lines to each line, less one on the line itself (the
reflection that `Step.junction_eq` gives on `m` lines). -/
def junctionOn (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  (2 / (m : ℂ)) • Problem.Tables.ones m ℂ - 1

theorem junctionOn_apply (m : ℕ) (i j : Fin m) :
    junctionOn m i j = 2 / (m : ℂ) - if i = j then 1 else 0 := by
  simp only [junctionOn, Matrix.sub_apply, Matrix.smul_apply, Problem.Tables.ones, Matrix.one_apply,
    smul_eq_mul, mul_one]

/-- **The junction on five lines is the junction of the matrix of the turns.** -/
theorem junctionOn_five : junctionOn 5 = TurnWalk.junctionFive := by
  simp only [junctionOn, TurnWalk.junctionFive, Finset.card_univ, Fintype.card_fin]

/-- Every line has the same diagonal entry, `2/m - 1`. -/
theorem junctionOn_self {m : ℕ} (i : Fin m) : junctionOn m i i = ((2 / (m : ℝ) - 1 : ℝ) : ℂ) := by
  rw [junctionOn_apply, ite_eq_left rfl]
  push_cast
  ring

/-- **What stays at a junction of `m` lines**: the modulus of its trace over the number of the lines; it is the
modulus of the diagonal entry on every line (`norm_junctionOn_self`), and it names no line. -/
def stays (m : ℕ) : ℝ := ‖(junctionOn m).trace‖ / m

/-- The trace of the junction: the diagonal entry on each of the `m` lines. -/
theorem trace_junctionOn (m : ℕ) : (junctionOn m).trace = (((m : ℝ) * (2 / (m : ℝ) - 1) : ℝ) : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, junctionOn_self]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast]

/-- **What stays does not depend on the line**: on every line the diagonal entry has the modulus `stays m`. -/
theorem norm_junctionOn_self {m : ℕ} (i : Fin m) : ‖junctionOn m i i‖ = stays m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
  have hm' : (m : ℝ) ≠ 0 := hm.ne'
  rw [stays, trace_junctionOn, junctionOn_self, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_pos hm]
  exact (mul_div_cancel_left₀ _ hm').symm

/-- What stays, as an absolute value: `|2/m - 1|`. -/
theorem stays_eq {m : ℕ} (hm : 0 < m) : stays m = |2 / (m : ℝ) - 1| := by
  rw [← norm_junctionOn_self (⟨0, hm⟩ : Fin m), junctionOn_self, Complex.norm_real, Real.norm_eq_abs]

/-- **`3/5` stays on five lines.** -/
theorem stays_five : stays 5 = 3 / 5 := by
  rw [stays_eq (by norm_num), abs_of_neg (by norm_num)]
  norm_num

/-- **`1/3` stays on three lines.** -/
theorem stays_three : stays 3 = 1 / 3 := by
  rw [stays_eq (by norm_num), abs_of_neg (by norm_num)]
  norm_num

/-- **Everything stays on one line.** -/
theorem stays_one : stays 1 = 1 := by
  rw [stays_eq (by norm_num), abs_of_pos (by norm_num)]
  norm_num

/-- What stays on all the lines: `3/5`. -/
theorem stays_all : stays (Finset.univ : Finset (Fin 5)).card = 3 / 5 := by
  rw [Finset.card_univ, Fintype.card_fin, stays_five]

/-- What stays on the three other lines of a turn: `1/3`. -/
theorem stays_others {h k : Fin 5} (hhk : h ≠ k) : stays (TurnMarks.others h k).card = 1 / 3 := by
  rw [TurnMarks.card_others hhk, stays_three]

/-- **What passes**: the modulus of the entry of the junction of the five lines from the line in to the line
out. -/
def passes (h k : Fin 5) : ℝ := ‖TurnWalk.junctionFive h k‖

/-- Every entry off the diagonal has the modulus `2/5`. -/
theorem norm_junctionFive_ne {j t : Fin 5} (hjt : j ≠ t) : ‖TurnWalk.junctionFive j t‖ = 2 / 5 := by
  rw [TurnWalk.junctionFive_apply, ite_eq_right hjt]
  have e : (2 / 5 : ℂ) = ((2 / 5 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- **`2/5` passes.** -/
theorem passes_eq {h k : Fin 5} (hhk : h ≠ k) : passes h k = 2 / 5 := norm_junctionFive_ne hhk

/-- **What passes does not depend on the lines**: every entry off the diagonal has the modulus `passes h k`. -/
theorem norm_junctionFive_eq_passes {h k : Fin 5} (hhk : h ≠ k) {j t : Fin 5} (hjt : j ≠ t) :
    ‖TurnWalk.junctionFive j t‖ = passes h k := by
  rw [norm_junctionFive_ne hjt, passes_eq hhk]

/-! ## The labels -/

/-- The labels of an end on two marked lines: the solved set of the labels (`LabelSet.labels_unique`). -/
def labelsTwo : ℕ := LabelSet.twoLine.card

/-- The labels of an end on the three other lines: the traceless matrices on those lines. -/
def labelsThree (h k : Fin 5) : ℕ := (TurnMarks.others h k).card ^ 2 - 1

/-- The share of the pairs of labels that the effect of equal labels accepts among `n` labels at each end. -/
def equalPairs (n : ℕ) : ℝ := (Recurrence.equalLabels n).trace / (n : ℝ) ^ 2

/-- The share of the pairs of labels that the effect of unequal labels accepts among `n` labels at each end. -/
def unequalPairs (n : ℕ) : ℝ := (Recurrence.unequalLabels n).trace / (n : ℝ) ^ 2

/-- **Ten labels.** -/
theorem labelsTwo_eq : labelsTwo = 10 := LabelSet.card_twoLine

/-- **Eight labels on the three other lines.** -/
theorem labelsThree_eq {h k : Fin 5} (hhk : h ≠ k) : labelsThree h k = 8 := by
  rw [labelsThree, TurnMarks.card_others hhk]
  rfl

/-- Equal labels among ten: `10/100`. -/
theorem equalPairs_two : equalPairs labelsTwo = 10 / 100 := by
  rw [equalPairs, labelsTwo_eq, Recurrence.trace_equalLabels]
  norm_num

/-- Unequal labels among ten: `90/100`. -/
theorem unequalPairs_two : unequalPairs labelsTwo = 90 / 100 := by
  rw [unequalPairs, labelsTwo_eq, Recurrence.trace_unequalLabels]
  norm_num

/-- Equal labels among eight: `8/64`. -/
theorem equalPairs_three {h k : Fin 5} (hhk : h ≠ k) : equalPairs (labelsThree h k) = 8 / 64 := by
  rw [equalPairs, labelsThree_eq hhk, Recurrence.trace_equalLabels]
  norm_num

/-! ## The recurrence of a detection -/

/-- **The same label**: the probability that two arrivals give the same label, the reading on the walk of the
solved labels. -/
def sameLabel : ℚ := LabelSet.walkReading LabelSet.twoLine

/-- **The same label is the library's `sameOutcome`, `9/250`.** -/
theorem sameLabel_eq : sameLabel = Recurrence.sameOutcome ∧ sameLabel = 9 / 250 :=
  ⟨LabelSet.walkReading_twoLine.trans Recurrence.sameOutcome_eq.symm, LabelSet.walkReading_twoLine⟩

/-- **The mean length**: the number of the arrivals over the number of the arrivals at the outcome of equal
answers. -/
def meanLength : ℕ := Fintype.card Flag / (Finset.univ.filter fun x : Flag => x.1 = vEmpty).card

/-- **Sixteen.** -/
theorem meanLength_eq : meanLength = 16 := by
  decide +kernel

/-- **The mean length is the mean length of a first return**: `Σ n f_n` (`Recurrence.hasSum_steps_one`). -/
theorem hasSum_meanLength :
    HasSum (fun n : ℕ => (n : ℝ) * Recurrence.firstReturn n) (meanLength : ℝ) := by
  rw [meanLength_eq]
  exact_mod_cast Recurrence.hasSum_steps_one

/-- **The rate of a detection**: the probability of the same label over the mean length. -/
def rate : ℝ := (sameLabel : ℝ) / (meanLength : ℝ)

/-- **The rate is the library's `stepWeight`, `9/4000`.** -/
theorem rate_eq : rate = (RepeatedReturns.stepWeight : ℝ) := by
  rw [rate, sameLabel_eq.2, meanLength_eq, RepeatedReturns.stepWeight]
  norm_num

/-- **The rate solves the equation of the marked return**: if a mark carried once by every return moves the root
of `(1 + j) F(z) = 1` with the derivative `z'` at `j = 0`, then `-z'` is one over the mean length
(`Recurrence.pole_shift`) and the rate is the probability of the same label times `-z'`. -/
theorem rate_eq_pole_shift (zf : ℝ → ℝ) (z' : ℝ) (hz : HasDerivAt zf z' 0) (h0 : zf 0 = 1)
    (hroot : ∀ᶠ j in nhds (0 : ℝ), (1 + j) * Problem.System.Fz (zf j) = 1) :
    -z' = 1 / (meanLength : ℝ) ∧ rate = (sameLabel : ℝ) * -z' := by
  have hz' : z' = -(1 / 16) := Recurrence.pole_shift zf z' hz h0 hroot
  have hN : (meanLength : ℝ) = 16 := by
    norm_num [meanLength_eq]
  refine ⟨by rw [hz', hN]; ring, ?_⟩
  rw [rate, hN, hz']
  ring

/-- A complex number whose square is `-1` has the order four. -/
theorem orderOf_of_sq_eq_neg_one {c : ℂ} (hc : c ^ 2 = -1) : orderOf c = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hc]; norm_num, ?_⟩
  intro m hm4 hm0
  interval_cases m
  · rw [pow_one]
    intro h1
    rw [h1] at hc
    norm_num at hc
  · rw [hc]
    norm_num
  · intro h3
    have e3 : c ^ 3 = -c := by
      rw [pow_succ, hc]
      ring
    have hc1 : c = -1 := by
      rw [e3] at h3
      linear_combination -h3
    rw [hc1] at hc
    norm_num at hc

/-- **The period of the phase of a mark**: the number of the records of one period of the phase `i`. -/
def period : ℕ := orderOf Complex.I

/-- **Four records.** -/
theorem period_eq : period = 4 := orderOf_of_sq_eq_neg_one Complex.I_sq

/-- The phase of a mark, `i` or `-i` (`Frames.frame_solution`), has the period of the records. -/
theorem orderOf_phase {c : ℂ} (hc : c = Complex.I ∨ c = -Complex.I) : orderOf c = period := by
  rw [period_eq]
  apply orderOf_of_sq_eq_neg_one
  rcases hc with h | h <;> rw [h] <;> simp [Complex.I_sq]

/-- **The placements**: the records of one period, and the first return after the last of them. -/
def placements : List ℕ := List.range period ++ [period - 1 + meanLength]

/-- **`0, 1, 2, 3, 19`.** -/
theorem placements_eq : placements = [0, 1, 2, 3, 19] := by
  rw [placements, period_eq, meanLength_eq]
  decide

/-- The placements are the entries of `Recurrence.markN`. -/
theorem placements_eq_markN :
    placements = [Recurrence.markN 0, Recurrence.markN 1, Recurrence.markN 2, Recurrence.markN 3,
      Recurrence.markN 4] := by
  rw [placements_eq]
  rfl

/-- **The last placement is the natural solution of the equation of the placements**: the ten distances among
`0, 1, 2, 3` and a natural number `n` (`Problem.System.dists`) add up to the number of the lines times the mean
length exactly when `n` is the last record of the period plus the mean length (`MarkNumbers.fifthMark_iff`). -/
theorem lastPlacement_iff (n : ℕ) :
    (Problem.System.dists (n : ℝ)).sum = ((Finset.univ : Finset (Fin 5)).card : ℝ) * meanLength ↔
      n = period - 1 + meanLength := by
  have e1 : ((Finset.univ : Finset (Fin 5)).card : ℝ) * (meanLength : ℝ) = 5 * 16 := by
    norm_num [Finset.card_univ, Fintype.card_fin, meanLength_eq]
  have e2 : period - 1 + meanLength = 19 := by
    norm_num [period_eq, meanLength_eq]
  rw [e1, e2]
  exact MarkNumbers.fifthMark_iff n

/-- The solution exists and is unique among the natural numbers (`MarkNumbers.existsUnique_fifthMark`). -/
theorem existsUnique_lastPlacement :
    ∃! n : ℕ, (Problem.System.dists (n : ℝ)).sum = ((Finset.univ : Finset (Fin 5)).card : ℝ) * meanLength :=
  ⟨period - 1 + meanLength, (lastPlacement_iff _).2 rfl, fun n hn => (lastPlacement_iff n).1 hn⟩

/-- The separations of a list of placements: the differences `b - a` of its pairs `a < b`, the absolute
differences of the pairs. -/
def pairSeparations (l : List ℕ) : List ℕ :=
  l.flatMap fun a => (l.filter fun b => a < b).map fun b => b - a

/-- **The separations of the placements.** -/
def separations : List ℕ := pairSeparations placements

theorem separations_eq : separations = [1, 2, 3, 19, 1, 2, 18, 1, 17, 16] := by
  rw [separations, placements_eq]
  decide

/-- **The separations are a permutation of the spans of the library.** -/
theorem separations_perm : List.Perm separations RepeatedReturns.spans := by
  rw [separations_eq, RepeatedReturns.spans]
  decide

/-- **Their number is the number of the labels.** -/
theorem length_separations : separations.length = labelsTwo := by
  rw [separations_eq, labelsTwo_eq]
  rfl

/-- The separations add up to the number of the lines times the mean length. -/
theorem sum_separations : separations.sum = (Finset.univ : Finset (Fin 5)).card * meanLength := by
  rw [separations_eq, Finset.card_univ, Fintype.card_fin, meanLength_eq]
  rfl

/-- The separations are the library's separations of the marks `Recurrence.markN` on the ten pairs. -/
theorem separations_eq_present :
    (separations : Multiset ℕ) = Recurrence.pairsLT.val.map Recurrence.separation := by
  rw [Recurrence.separations_eq_spans]
  exact Multiset.coe_eq_coe.2 separations_perm

/-- A sum over the separations is the sum over the spans. -/
theorem sum_map_separations (f : ℕ → ℝ) :
    (separations.map f).sum = (RepeatedReturns.spans.map f).sum := by
  have h1 : ((separations.map f : List ℝ) : Multiset ℝ) =
      ((RepeatedReturns.spans.map f : List ℝ) : Multiset ℝ) :=
    Multiset.coe_eq_coe.2 (separations_perm.map f)
  rw [← Multiset.sum_coe, h1, Multiset.sum_coe]

/-- **The overlap** of the held readings on the pairs of the placements: the number of the pairs over the root
of the two sums of the held weights, at the rate per one of the other lines, to the power of the number of the
three other lines. -/
def overlap (h k : Fin 5) : ℝ :=
  ((separations.length : ℝ) /
      Real.sqrt ((separations.map fun t : ℕ =>
          Real.exp (-(rate * t / ((TurnWalk.otherLines h).card : ℝ)))).sum *
        (separations.map fun t : ℕ => Real.exp (rate * t / ((TurnWalk.otherLines h).card : ℝ))).sum)) ^
    (TurnMarks.others h k).card

/-- **The overlap is the library's `overlap`.** -/
theorem overlap_eq {h k : Fin 5} (hhk : h ≠ k) : overlap h k = RepeatedReturns.overlap := by
  have hc : ((TurnWalk.otherLines h).card : ℝ) = 4 := by
    norm_num [TurnWalk.card_otherLines]
  have hl : (separations.length : ℝ) = 10 := by
    norm_num [length_separations, labelsTwo_eq]
  rw [overlap, hc, hl, sum_map_separations, sum_map_separations, rate_eq, TurnMarks.card_others hhk,
    RepeatedReturns.overlap]

/-- The enclosure of the overlap (`Strengths.overlap_bounds`). -/
theorem overlap_enclosure {h k : Fin 5} (hhk : h ≠ k) :
    (0.999971049329686 : ℝ) < overlap h k ∧ overlap h k < 0.999971049329687 := by
  rw [overlap_eq hhk]
  exact Strengths.overlap_bounds

/-- **The norm of one step**: `√H F'(√H)` over the mean length. -/
def stepNorm (h k : Fin 5) : ℝ :=
  Real.sqrt (overlap h k) * deriv Problem.System.Fz (Real.sqrt (overlap h k)) / meanLength

/-- **The norm of one step is the library's `stepNorm`.** -/
theorem stepNorm_eq {h k : Fin 5} (hhk : h ≠ k) : stepNorm h k = Strengths.stepNorm := by
  simp only [stepNorm, overlap_eq hhk, meanLength_eq, Strengths.stepNorm, Nat.cast_ofNat]

/-- The enclosure of the norm of one step (`Strengths.stepNorm_bounds`). -/
theorem stepNorm_enclosure {h k : Fin 5} (hhk : h ≠ k) :
    (0.9996273561503 : ℝ) < stepNorm h k ∧ stepNorm h k < 0.9996273561505 := by
  rw [stepNorm_eq hhk]
  exact Strengths.stepNorm_bounds

/-- **The repeated returns**: the traversals of the first returns at the root of the overlap per one of the
other lines. -/
def repeated (h k : Fin 5) (e : ZMod 2) : ℝ :=
  (RepeatedReturns.weight e (Real.sqrt (overlap h k) / ((TurnWalk.otherLines h).card : ℝ))).re

/-- **The repeated returns are the library's `repeatedReturns`.** -/
theorem repeated_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    repeated h k e = RepeatedReturns.repeatedReturns e := by
  simp only [repeated, overlap_eq hhk, TurnWalk.card_otherLines, RepeatedReturns.repeatedReturns,
    Nat.cast_ofNat]

/-- The enclosure of the repeated returns (`RepeatedReturns.repeatedReturns_enclosure`). -/
theorem repeated_enclosure {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    (0.07708116811 : ℝ) < repeated h k e ∧ repeated h k e < 0.07708116812 := by
  rw [repeated_eq hhk]
  exact RepeatedReturns.repeatedReturns_enclosure e

/-- **The history of the source**: the one detection, each kept turn once, the repeated returns. -/
def history (h k : Fin 5) (hhk : h ≠ k) (e : ZMod 2) : ℝ := 1 + M h k hhk + repeated h k e

/-- **The weight of one recurrence**: the rate times the overlap over the history. -/
def delta (h k : Fin 5) (hhk : h ≠ k) (e : ZMod 2) : ℝ := rate * overlap h k / history h k hhk e

/-- **The recurrence factor**: the solution of the closed equation `x = 1 + δ x` (`closed_equation`). -/
def recurrence (h k : Fin 5) (hhk : h ≠ k) (e : ZMod 2) : ℝ := (1 - delta h k hhk e)⁻¹

/-- **The history is the library's `historyLength`.** -/
theorem history_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    history h k hhk e = Recurrence.historyLength e := by
  simp only [history, M_eq hhk, repeated_eq hhk, Recurrence.historyLength, Nat.cast_ofNat]

/-- **The history, each kept turn once**: with the mean numbers `v` of the occurrences of the turns between two
occurrences of a turn `α` (the solution of the equations of first passage), the history is the one detection,
the kept turns with `α` counted once, and the repeated returns. -/
theorem history_eq_meanInterval {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) (α : TurnWalk.Turn)
    (v : TurnWalk.Turn → ℚ)
    (hv : ∀ τ, τ ≠ α → v τ = TurnWalk.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, TurnWalk.turnWalk τ σ * v σ) :
    history h k hhk e = 1 + ((∑ τ ∈ kept h k hhk, (if τ = α then 1 else v τ) : ℚ) : ℝ) + repeated h k e := by
  rw [history, ← M_eq_meanInterval hhk α v hv, Rat.cast_natCast]

/-- The turn itself is not a kept turn: it starts at the outcome of equal answers (`SourceCycle.IsSourceTurn`,
`SourceCycle.isSourceTurn_not_retained`). -/
theorem originTurn_not_kept {h k : Fin 5} (hhk : h ≠ k) : Reference.originTurn k h hhk ∉ kept h k hhk := by
  have hs : SourceCycle.IsSourceTurn h (Reference.originTurn k h hhk) := by
    unfold SourceCycle.IsSourceTurn
    exact ⟨rfl, rfl⟩
  rw [kept_eq hhk]
  exact SourceCycle.isSourceTurn_not_retained hs

/-- **What the turn registers on one cycle of itself is the history**: one on every kept turn, and on the turn
itself the one detection and the repeated returns (`SourceCycle.sum_registered`). -/
theorem history_eq_registered {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    history h k hhk e = ∑ τ, SourceCycle.registered h (Reference.originTurn k h hhk) e τ := by
  rw [SourceCycle.sum_registered, history_eq hhk]

/-- **The weight of one recurrence is the library's `recurrenceWeight`.** -/
theorem delta_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    delta h k hhk e = Recurrence.recurrenceWeight e := by
  rw [delta, rate_eq, overlap_eq hhk, history_eq hhk, Recurrence.recurrenceWeight_eq]

/-- `0 < δ < 1`. -/
theorem delta_bounds {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : 0 < delta h k hhk e ∧ delta h k hhk e < 1 := by
  rw [delta_eq hhk]
  obtain ⟨h0, h1, h2⟩ := Recurrence.recurrenceWeight_bounds e
  exact ⟨h0, by linarith⟩

/-- `δ ≠ 1`. -/
theorem delta_ne_one {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : delta h k hhk e ≠ 1 :=
  (delta_bounds hhk e).2.ne

/-- **The closed equation**: for every real `x`, `x = 1 + δ x` exactly when `x` is the recurrence factor. -/
theorem closed_equation {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) (x : ℝ) :
    x = 1 + delta h k hhk e * x ↔ x = recurrence h k hhk e := by
  have hne : 1 - delta h k hhk e ≠ 0 := sub_ne_zero.2 (delta_ne_one hhk e).symm
  rw [recurrence]
  constructor
  · intro hx
    have hmul : x * (1 - delta h k hhk e) = 1 := by linear_combination hx
    calc x = x * ((1 - delta h k hhk e) * (1 - delta h k hhk e)⁻¹) := by rw [mul_inv_cancel₀ hne, mul_one]
      _ = x * (1 - delta h k hhk e) * (1 - delta h k hhk e)⁻¹ := by ring
      _ = (1 - delta h k hhk e)⁻¹ := by rw [hmul, one_mul]
  · rintro rfl
    have h1 : (1 - delta h k hhk e)⁻¹ * (1 - delta h k hhk e) = 1 := inv_mul_cancel₀ hne
    linear_combination h1

/-- **The recurrence factor is the argument of the library's `strengthTwo`** (`Recurrence.recurrenceFactor_eq`). -/
theorem recurrence_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    recurrence h k hhk e = (1 + 296 + RepeatedReturns.repeatedReturns e) /
      (1 + 296 + RepeatedReturns.repeatedReturns e - (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap) := by
  rw [recurrence, delta_eq hhk, ← one_div]
  exact Recurrence.recurrenceFactor_eq e

/-- The enclosure of the recurrence factor (`Recurrence.recurrenceFactor_enclosure`). -/
theorem recurrence_enclosure {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    (1.00000757363002 : ℝ) < recurrence h k hhk e ∧ recurrence h k hhk e < 1.00000757363003 := by
  rw [recurrence, delta_eq hhk, ← one_div]
  exact Recurrence.recurrenceFactor_enclosure e

/-! ## What passes of the whole frame -/

/-- The number of all the turns along the line `s`. -/
def turnsAlong (s : Fin 5) : ℕ := (Finset.univ.filter fun τ : TurnWalk.Turn => τ.1.2 = s).card

theorem turnsAlong_eq (s : Fin 5) : turnsAlong s = 64 := Recurrence.card_turns_along s

/-- **The ratio of the shares of the line in** among the kept turns and among all the turns. -/
def upsilon (h k : Fin 5) (hhk : h ≠ k) : ℝ :=
  ((along h k hhk k : ℝ) / M h k hhk) / ((turnsAlong k : ℝ) / Fintype.card TurnWalk.Turn)

/-- **`295/296`** (`Recurrence.upsilon`). -/
theorem upsilon_eq {h k : Fin 5} (hhk : h ≠ k) : upsilon h k hhk = 295 / 296 := by
  rw [upsilon, along_other hhk hhk.symm, M_eq hhk, turnsAlong_eq, TurnWalk.card_turn]
  norm_num

/-- The ratio is the library's ratio of the fractions of a line on the two chains (`WalkNumbers.upsilon_cast`). -/
theorem upsilon_eq_present {h k : Fin 5} (hhk : h ≠ k) :
    upsilon h k hhk = (((((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = k).card : ℚ) /
        (Recurrence.retainedTurns h).card /
      (((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.2 = k).card : ℚ) /
        Fintype.card RestEnergy.Turn) : ℚ) : ℝ) := by
  rw [upsilon_eq hhk, WalkNumbers.upsilon_cast h k hhk.symm]

/-- **The loop rate**: on each of the three other lines, the mean length times the logarithm of what passes,
and the share of the turns along the line out over a return times the logarithm of the ratio of the shares. -/
def loopRate (h k : Fin 5) (hhk : h ≠ k) : ℝ :=
  ((TurnMarks.others h k).card : ℝ) * meanLength * Real.log (passes h k) +
    ((TurnMarks.others h k).card : ℝ) * ((meanLength : ℝ) * along h k hhk h / Fintype.card TurnWalk.Turn) *
      Real.log (upsilon h k hhk)

/-- **What passes of the whole frame** over a return. -/
def transfer (h k : Fin 5) (hhk : h ≠ k) : ℝ := Real.exp (loopRate h k hhk)

/-- The loop rate: `48 ln(2/5) + 9 ln(295/296)`. -/
theorem loopRate_eq {h k : Fin 5} (hhk : h ≠ k) :
    loopRate h k hhk = 48 * Real.log (2 / 5) + 9 * Real.log (295 / 296) := by
  rw [loopRate, TurnMarks.card_others hhk, meanLength_eq, passes_eq hhk, along_line_out hhk, upsilon_eq hhk,
    TurnWalk.card_turn]
  push_cast
  ring

/-- **The loop rate is the mean logarithm of the transmission** of the library, for every occupation before
return (`Recurrence.meanLogTransmission_eq`). -/
theorem loopRate_eq_meanLogTransmission {h k : Fin 5} (hhk : h ≠ k) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    loopRate h k hhk = Recurrence.meanLogTransmission h m := by
  rw [loopRate_eq hhk, Recurrence.meanLogTransmission_eq h m hY hE]

/-- **The factors of the loop rate are the occupations before return** of all the turns and of the turns along
the line out (`Recurrence.occupation_sums`). -/
theorem occupations_eq {h k : Fin 5} (hhk : h ≠ k) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    (meanLength : ℝ) = ∑ τ, Recurrence.turnOccupation m τ ∧
      (meanLength : ℝ) * along h k hhk h / Fintype.card TurnWalk.Turn =
        ∑ τ ∈ Recurrence.markedTurns h, Recurrence.turnOccupation m τ := by
  obtain ⟨h16, h3⟩ := Recurrence.occupation_sums h m hY hE
  rw [h16, h3, meanLength_eq, along_line_out hhk, TurnWalk.card_turn]
  norm_num

/-- **What passes of the whole frame is the library's `framePassage`** (`Recurrence.exp_meanLogTransmission`). -/
theorem transfer_eq {h k : Fin 5} (hhk : h ≠ k) : transfer h k hhk = Strengths.framePassage := by
  obtain ⟨hY, hE⟩ := Recurrence.occupation_exists
  rw [transfer, loopRate_eq_meanLogTransmission hhk _ hY hE]
  exact Recurrence.exp_meanLogTransmission h _ hY hE

/-! ## The one weight equation -/

/-- **The shares**: the share of the mark `d` is the product, over the types that its record registers, of
the number of the turns of the type over the number of the kept turns; it is the leading pole of the closed
walks of the first returns on the kept turns with one visit of each marked type (`Shares.share_is_pole`). -/
def share (h k : Fin 5) (_hhk : h ≠ k) : Fin 4 → ℝ := fun d => Shares.shareReal h d

/-- The values of the shares: `1`, `(1/296)²`, `60/296`, `1`. -/
theorem share_values {h k : Fin 5} (hhk : h ≠ k) :
    share h k hhk 0 = 1 ∧ share h k hhk 1 = (1 / 296) ^ 2 ∧ share h k hhk 2 = 60 / 296 ∧
      share h k hhk 3 = 1 :=
  Shares.shareReal_values h

/-- **The shares are the library's `EndpointWeights.share`.** -/
theorem share_eq_present {h k : Fin 5} (hhk : h ≠ k) : share h k hhk = EndpointWeights.share := by
  obtain ⟨s0, s1, s2, s3⟩ := share_values hhk
  have e0 : EndpointWeights.share 0 = 1 := rfl
  have e1 : EndpointWeights.share 1 = (1 / 296) ^ 2 := rfl
  have e2 : EndpointWeights.share 2 = 60 / 296 := rfl
  have e3 : EndpointWeights.share 3 = 1 := EndpointWeights.share_three
  funext d
  fin_cases d
  · exact s0.trans e0.symm
  · exact s1.trans e1.symm
  · exact s2.trans e2.symm
  · exact s3.trans e3.symm

/-- The recurrence factor of each marking: none, the norm of one step, the recurrence of a detection, none. -/
def recurrenceFactor (h k : Fin 5) (hhk : h ≠ k) (e : ZMod 2) : Fin 4 → ℝ :=
  ![1, stepNorm h k, recurrence h k hhk e, 1]

/-- What stays or passes in each marking: what passes of the whole frame; what stays on one line, on all the
lines, on the three other lines. -/
def modulus (h k : Fin 5) (hhk : h ≠ k) : Fin 4 → ℝ :=
  ![transfer h k hhk, stays 1, stays (Finset.univ : Finset (Fin 5)).card, stays (TurnMarks.others h k).card]

/-- The accepted pairs of each marking: the one label; unequal labels among the labels on two lines; equal labels
among them; equal labels among the labels on the three other lines. -/
def accepted (h k : Fin 5) : Fin 4 → ℝ :=
  ![1, unequalPairs labelsTwo, equalPairs labelsTwo, equalPairs (labelsThree h k)]

/-- **The one weight equation**: the weight of the marking `d` is its share times its recurrence factor times
the square of what stays or passes times the accepted pairs. -/
def weight (h k : Fin 5) (hhk : h ≠ k) (e : ZMod 2) (d : Fin 4) : ℝ :=
  share h k hhk d * recurrenceFactor h k hhk e d * modulus h k hhk d ^ 2 * accepted h k d

/-- The four entries of the one weight equation. -/
theorem weight_entries (h k : Fin 5) (hhk : h ≠ k) (e : ZMod 2) :
    weight h k hhk e 0 = share h k hhk 0 * 1 * transfer h k hhk ^ 2 * 1 ∧
      weight h k hhk e 1 = share h k hhk 1 * stepNorm h k * stays 1 ^ 2 * unequalPairs labelsTwo ∧
      weight h k hhk e 2 = share h k hhk 2 * recurrence h k hhk e *
        stays (Finset.univ : Finset (Fin 5)).card ^ 2 * equalPairs labelsTwo ∧
      weight h k hhk e 3 = share h k hhk 3 * 1 * stays (TurnMarks.others h k).card ^ 2 *
        equalPairs (labelsThree h k) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The four weights are the four strengths**: `π₀ = g₀`, `π₁ = g₁`, `π₂ = g₂`, `π₃ = g₃²`. -/
theorem weight_eq_strength {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    weight h k hhk e 0 = Strengths.strengthZero ∧ weight h k hhk e 1 = Strengths.strengthOne ∧
      weight h k hhk e 2 = Strengths.strengthTwo e ∧ weight h k hhk e 3 = Strengths.strengthThree ^ 2 := by
  obtain ⟨s0, s1, s2, s3⟩ := share_values hhk
  obtain ⟨w0, w1, w2, w3⟩ := weight_entries h k hhk e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [w0, s0, transfer_eq hhk, Strengths.strengthZero, Strengths.sectorStrength_false_one]
    ring
  · rw [w1, s1, stepNorm_eq hhk, stays_one, unequalPairs_two, Strengths.strengthOne,
      Strengths.sectorStrength_false_one]
    ring
  · rw [w2, s2, recurrence_eq hhk, stays_all, equalPairs_two, Strengths.strengthTwo,
      Strengths.sectorStrength_true_one]
    ring
  · rw [w3, s3, stays_others hhk, equalPairs_three hhk, Strengths.strengthThree_sq]
    norm_num

/-- **The values of the four weights.** -/
theorem weight_values {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    weight h k hhk e 0 = (2 / 5) ^ 96 * (295 / 296) ^ 18 ∧
      weight h k hhk e 1 = (9 / 10) * stepNorm h k / 296 ^ 2 ∧
      weight h k hhk e 2 = (60 / 296) * (9 / 250) * recurrence h k hhk e ∧
      weight h k hhk e 3 = 1 / 72 := by
  obtain ⟨g0, -, -, g3⟩ := weight_eq_strength hhk e
  obtain ⟨-, s1, s2, -⟩ := share_values hhk
  obtain ⟨-, w1, w2, -⟩ := weight_entries h k hhk e
  refine ⟨by rw [g0, Strengths.strengthZero_eq], ?_, ?_, by rw [g3, Strengths.strengthThree_sq]⟩
  · rw [w1, s1, stays_one, unequalPairs_two]
    ring
  · rw [w2, s2, stays_all, equalPairs_two]
    ring

/-- **The enclosures of the four weights**, carried over from the enclosures of the strengths:
`5.906152493e-39 < π₀ < 5.906152494e-39`, `1.0268268587e-5 < π₁ < 1.0268268588e-5`,
`137.035999177079 < 1/π₂ < 137.035999177080`, `0.117851130197 < √π₃ < 0.117851130198`. -/
theorem weight_enclosures {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    ((5.906152493e-39 : ℝ) < weight h k hhk e 0 ∧ weight h k hhk e 0 < 5.906152494e-39) ∧
      ((1.0268268587e-5 : ℝ) < weight h k hhk e 1 ∧ weight h k hhk e 1 < 1.0268268588e-5) ∧
      ((137.035999177079 : ℝ) < (weight h k hhk e 2)⁻¹ ∧ (weight h k hhk e 2)⁻¹ < 137.035999177080) ∧
      ((0.117851130197 : ℝ) < Real.sqrt (weight h k hhk e 3) ∧
        Real.sqrt (weight h k hhk e 3) < 0.117851130198) := by
  obtain ⟨g0, g1, g2, g3⟩ := weight_eq_strength hhk e
  have hpos : 0 ≤ Strengths.strengthThree := by
    rw [Strengths.strengthThree_eq]
    exact Real.sqrt_nonneg _
  have hg3 : Real.sqrt (weight h k hhk e 3) = Strengths.strengthThree := by
    rw [g3, Real.sqrt_sq hpos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g0]
    exact Strengths.strengthZero_enclosure
  · rw [g1]
    exact Strengths.strengthOne_enclosure
  · rw [g2]
    exact Strengths.strengthTwo_enclosure e
  · rw [hg3]
    exact Strengths.strengthThree_enclosure

end

end ClosedDescription.FourWeights
