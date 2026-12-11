import Mathlib
import ClosedDescription.Unit.SharedRecords
import ClosedDescription.Turns.Step
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Return.CompleteReturn
import ClosedDescription.History.Recurrence
import ClosedDescription.History.Strengths
import ClosedDescription.Return.Reading

/-!
# The numbers of the walk, tied to what derives them

Several definitions of the library write a number of the walk on the sixteen joint outcomes into their
bodies: the probability `1/4` of each other line after a change of line (written `1/4`, `4⁻¹`, or `4` as a
divisor), the amplitudes of the junction of the lines, two means, a ratio of counts and two occupations.
The library derives these numbers from the description of the pair and from the walk. This file proves,
for each such definition, that the definition equals its own body with the constructed quantity written in
the place of the number. A different number in the body would make the equation false.

* **The probability of a step.** The nonzero entry of the walk on the transitions,
  `RestEnergy.turnWalk τ' τ` for a transition `τ'` that starts where `τ` leads, is the probability, in the
  shared description of the pair and given that the line changes, that the next transition is `τ'`
  (`turnWalk_eq_prob`, from `next_arrival`). Its value `1/4`, its inverse `4` and its value `4⁻¹` in
  `[0, ∞]` stand in the place of the written numbers of the first returns, of their sums and of the
  occupations (`returnPMF_eq_turnWalk` to `turnOccupation_eq_turnWalk`). Where a definition calls another
  one of them (`Reading.incOp` calls `Reading.wt`, `Reading.retFrom` calls `Reading.pathGen`), its own
  number is replaced and the call is kept: the number inside the call is replaced by the equation of the
  called definition.
* **The amplitudes of the junction.** On a set of `m` lines that no renaming tells apart the junction is
  `(2/m) 𝐉 - 1` (`Step.junction_eq`; entry by entry `junction_entry`): of each line `|2/m - 1|` stays and
  `2/m` passes to each other line. The moduli on the five lines, `3/5` (what stays) and `2/5` (what
  passes), and on three lines, `1/3` (what stays), stand in the place of the written numbers of the
  transmission of a passage, of the transmission of a transition, of what passes of the whole frame and of
  the strengths of the third and the fourth sector (`transmission_eq_junction` to
  `strengthThree_eq_junction`). The transmission of a passage is a matrix of rationals; its equation is
  read entry by entry over the reals.
* **Two means, a ratio of counts and the occupations.** The `296` of the source's own history is the mean
  interval to the next detecting transition (`Recurrence.mean_retained_return`); the `16` of the norm of
  one step is the mean number of steps of a first return (`Recurrence.hasSum_steps_one`); the `295/296` of
  the transmission of a transition and of what passes of the whole frame is the ratio of the fractions of
  a line on the two chains (`Recurrence.upsilon`); the exponents `48` and `9` of what passes of the whole
  frame are three times the occupations before return of all the transitions and of the marked ones,
  `16` and `3` (`Recurrence.occupation_sums`), the three being the lines of the volume of the frame
  (`Recurrence.turnVolume_eq`). The occupations are real numbers: the exponents become real powers
  (`historyLength_eq_meanInterval` to `framePassage_eq_counts`).

Thing: the definitions of the library that write a number of the walk.
Unknown: for each, the constructed quantity whose value the number is.
Uses: `RestEnergy.turnWalk`, `RestEnergy.Turn.target`; `next_arrival`, `PairState.sharedDescription`, `walkRecord`, `walkEnd`, `linesOf`, `Unchanged`; the definitions `CompleteReturn.returnProb`, `CompleteReturn.signedReturn`, `CompleteReturn.departure`, `Reading.wt`, `Reading.contSum`, `Reading.contSumN`, `Reading.wordSum`, `Reading.incOp`, `Reading.endVec`, `Reading.pathGen`, `Reading.retFrom`, `Reading.retTerm`, `Reading.returnPMF` (with `Reading.returnPMF_apply`), `Reading.excRho`, `RestEnergy.arrivalValue`, `Recurrence.turnOccupation`; `Step.junction`, `Step.junction_eq`, `Step.UnchangedOn`, `Problem.Tables.ones`; the definitions `RestEnergy.transmission`, `RestEnergy.channelProjector`, `Recurrence.turnTransmission`, `Recurrence.markedTurns`, `Strengths.framePassage`, `Strengths.strengthTwo`, `Strengths.strengthThree`, `Strengths.sectorStrength`; `Recurrence.mean_retained_return`, `Recurrence.hasSum_steps_one`, `Recurrence.upsilon`, `Recurrence.occupation_sums`; the definitions `Recurrence.historyLength`, `Recurrence.retainedTurns`, `Recurrence.firstReturn`, `Strengths.stepNorm`; Mathlib (`ENNReal.ofReal_inv_of_pos`, `Complex.norm_real`, `Real.rpow_natCast`).
Gives: `turnWalk_eq_prob`; `turnWalk_of_target`; `returnPMF_eq_turnWalk`, `wordSum_eq_turnWalk`, `returnProb_eq_turnWalk`, `signedReturn_eq_turnWalk`, `departure_eq_turnWalk`, `wt_eq_turnWalk`, `contSum_eq_turnWalk`, `contSumN_eq_turnWalk`, `incOp_eq_turnWalk`, `endVec_eq_turnWalk`, `pathGen_eq_turnWalk`, `retFrom_eq_turnWalk`, `retTerm_eq_turnWalk`, `excRho_eq_turnWalk`, `arrivalValue_eq_turnWalk`, `turnOccupation_eq_turnWalk`; `junction_entry`, `norm_junction_five_ne`, `norm_junction_five_self`, `norm_junction_three_self`; `transmission_eq_junction`, `turnTransmission_eq_junction`, `framePassage_eq_junction`, `strengthTwo_eq_junction`, `strengthThree_eq_junction`; `historyLength_eq_meanInterval`, `stepNorm_eq_meanSteps`, `upsilon_cast`, `turnTransmission_eq_counts`, `framePassage_eq_counts`.
-/

namespace ClosedDescription.WalkNumbers

open Problem.Graph (Vtx step vEmpty Flag B)
open scoped ENNReal

noncomputable section

/-! ## The probability of a step -/

/-- The nonzero entry of the walk on the transitions: `1/4`. -/
theorem turnWalk_of_target {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) :
    RestEnergy.turnWalk τ' τ = 1 / 4 := by
  simp only [RestEnergy.turnWalk, Matrix.of_apply]
  exact ite_eq_left hτ

theorem cast_turnWalk_of_target {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) :
    ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) = 1 / 4 := by
  rw [turnWalk_of_target hτ]
  norm_num

/-- The written divisor `4` is the inverse of the probability of a step. -/
theorem inv_cast_turnWalk_of_target {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) :
    ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹ = 4 := by
  rw [cast_turnWalk_of_target hτ]
  norm_num

/-- The probability of a step in `[0, ∞]`: `4⁻¹`. -/
theorem ofReal_turnWalk_of_target {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) :
    ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) = 4⁻¹ := by
  rw [cast_turnWalk_of_target hτ, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num

/-- **The entry of the walk on the transitions is a probability of the description.** For a record `l`
of steps of the pair that ends on the line `t`, a direction `x` that the even renamings fixing `t` leave
unchanged and a transition `τ` that leads to the arrival `(walkEnd l, t)`: the entry `turnWalk τ' τ` is the
probability, in the shared description of the pair and given that the next step changes the line, that the
next transition is `τ'`. -/
theorem turnWalk_eq_prob {Ω : PairState 4} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (l : List (Participant × Direction × Fin 5)) (hl : l ≠ [])
    (t : Fin 5) (hlast : (linesOf l).getLast? = some t)
    (h0 : (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l) ≠ 0) (x : Direction)
    (hx : Unchanged (Finset.univ.erase t) {t} x.1) (hxt : x.1 t ^ 2 ≠ 1) (p : Participant)
    (τ τ' : RestEnergy.Turn) (hτ : τ.target = (walkEnd l, t)) :
    ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) =
      if τ'.1.1 = τ.target then
        (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (l ++ [(p, x, τ'.1.2)])) /
          (∑ s ∈ Finset.univ.erase t,
            (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (l ++ [(p, x, s)])))
      else 0 := by
  by_cases hc : τ'.1.1 = τ.target
  · rw [ite_eq_left hc, cast_turnWalk_of_target hc]
    have h1 : τ'.1.1 = (walkEnd l, t) := hc.trans hτ
    -- a transition departs along a line other than its line of arrival
    have hne : τ'.1.2 ≠ t := fun e => τ'.2 (by rw [h1]; exact e)
    -- the next arrival: along `τ'.1.2` from `walkEnd l`
    have key := next_arrival hγ l hl t hlast h0 x hx hxt p (step (walkEnd l) τ'.1.2, τ'.1.2)
    have hcond : (step (walkEnd l) τ'.1.2, τ'.1.2).1 =
          step (walkEnd l) (step (walkEnd l) τ'.1.2, τ'.1.2).2 ∧
        (step (walkEnd l) τ'.1.2, τ'.1.2).2 ≠ t := ⟨rfl, hne⟩
    rw [ite_eq_left hcond] at key
    have hB : B (step (walkEnd l) τ'.1.2, τ'.1.2) (walkEnd l, t) = 1 := by
      simp only [B, Matrix.of_apply]
      exact ite_eq_left ⟨hne, rfl⟩
    rw [hB, Nat.cast_one] at key
    exact key.symm
  · rw [ite_eq_right hc]
    have h0' : RestEnergy.turnWalk τ' τ = 0 := by
      simp only [RestEnergy.turnWalk, Matrix.of_apply]
      exact ite_eq_right hc
    rw [h0', Rat.cast_zero]

/-! ## The probability of a step in the definitions of the first returns and their sums

In each equation below `τ'` starts where `τ` leads (`τ'.1.1 = τ.target`), so that
`RestEnergy.turnWalk τ' τ` is the probability of a step of `turnWalk_eq_prob`. -/

/-- The probability of a first return to the reference turn: the probability of a step for each of its
turns. -/
theorem returnPMF_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (h k : Fin 5)
    (hk : h ≠ k) :
    (Reading.returnPMF h k hk : Reading.Word h k → ℝ≥0∞) =
      fun ω => ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) ^ Reading.turns ω.1 := by
  funext ω
  rw [Reading.returnPMF_apply, ofReal_turnWalk_of_target hτ]

open Classical in
/-- The sum over the first returns to the reference turn, each with the probability of a step for each of
its turns. -/
theorem wordSum_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (h k : Fin 5)
    (F : List Reading.Exc → ℝ≥0∞) :
    Reading.wordSum h k F =
      ∑' l : List Reading.Exc, if Reading.IsReturnWord h k l then
        ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) ^ Reading.turns l * F l else 0 := by
  rw [Reading.wordSum, ofReal_turnWalk_of_target hτ]

/-- The first return to the origin by its first and last line: the written divisor `4` is the inverse of
the probability of a step. -/
theorem returnProb_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (p q : Fin 5) :
    CompleteReturn.returnProb p q =
      ∑' n : ℕ, (RepeatedReturns.retLines p q n : ℝ) /
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹ ^ (n + 1) := by
  rw [CompleteReturn.returnProb, inv_cast_turnWalk_of_target hτ]

/-- The same with the sign of each word. -/
theorem signedReturn_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (e : ZMod 2)
    (p q : Fin 5) :
    CompleteReturn.signedReturn e p q =
      ∑' n : ℕ, (RepeatedReturns.sretLines e p q n : ℝ) /
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹ ^ (n + 1) := by
  rw [CompleteReturn.signedReturn, inv_cast_turnWalk_of_target hτ]

/-- The departure after an arrival: each of the four other lines with the probability of a step. -/
theorem departure_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) :
    CompleteReturn.departure =
      Matrix.of fun c d : Fin 5 => if c = d then 0 else RestEnergy.turnWalk τ' τ := by
  rw [CompleteReturn.departure, turnWalk_of_target hτ]

/-- The lines of an excursion after its first: the probability of a step for each. -/
theorem wt_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (x : Reading.Exc) :
    Reading.wt x = ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) ^ (x.n + 1) := by
  rw [Reading.wt, ofReal_turnWalk_of_target hτ]

open Classical in
/-- The continuations after an arrival: the probability of a step for each of their turns and for the
closing departure. -/
theorem contSum_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (h k q : Fin 5)
    (F : List Reading.Exc → ℝ≥0∞) :
    Reading.contSum h k q F =
      ∑' l : List Reading.Exc, if Reading.Cont h k q l then
        ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) ^ (Reading.turns l + 1) * F l else 0 := by
  rw [Reading.contSum, ofReal_turnWalk_of_target hτ]

open Classical in
/-- The continuations of `N` excursions. -/
theorem contSumN_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (h k q : Fin 5) (N : ℕ)
    (F : List Reading.Exc → ℝ≥0∞) :
    Reading.contSumN h k q N F =
      ∑' l : List Reading.Exc, if Reading.Cont h k q l ∧ l.length = N then
        ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) ^ (Reading.turns l + 1) * F l else 0 := by
  rw [Reading.contSumN, ofReal_turnWalk_of_target hτ]

/-- One excursion after an arrival: the departure with the probability of a step; the lines of the
excursion are weighted by `Reading.wt` (`wt_eq_turnWalk`). -/
theorem incOp_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (h k : Fin 5)
    (inc : Fin 5 → Reading.Exc → ℝ≥0∞) (v : Fin 5 → ℝ≥0∞) (q : Fin 5) :
    Reading.incOp h k inc v q =
      ∑' x : Reading.Exc, if Reading.Leaves h k q x.first then
        ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) * Reading.wt x * (inc q x * v x.last)
      else 0 := by
  rw [Reading.incOp, ofReal_turnWalk_of_target hτ]

/-- The closing departure, with the probability of a step. -/
theorem endVec_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (k : Fin 5)
    (incEnd : Fin 5 → ℝ≥0∞) (q : Fin 5) :
    Reading.endVec k incEnd q =
      if q = k then ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) * incEnd q else 0 := by
  rw [Reading.endVec, ofReal_turnWalk_of_target hτ]

/-- The paths that avoid the origin: the probability of a step for each line. -/
theorem pathGen_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (x0 x : Flag) :
    Reading.pathGen x0 x =
      ∑' n, (Reading.pathCount n x0 x : ℝ≥0∞) * ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) ^ n := by
  rw [Reading.pathGen, ofReal_turnWalk_of_target hτ]

/-- The arrival at the origin from an arrival `z`: the last step with the probability of a step; the paths
before it are weighted by `Reading.pathGen` (`pathGen_eq_turnWalk`). -/
theorem retFrom_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (z : Flag) :
    Reading.retFrom z =
      ∑ q : Fin 5, ∑ x : Flag, if Reading.Pre q x then
        ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) * Reading.pathGen z x else 0 := by
  rw [Reading.retFrom, ofReal_turnWalk_of_target hτ]

/-- The terms of the series of the arrival at the origin. -/
theorem retTerm_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (n : ℕ) (z : Flag) :
    Reading.retTerm n z =
      ENNReal.ofReal ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) ^ (n + 1) *
        ∑ x : Flag, (Reading.ell x : ℝ≥0∞) * (Reading.pathCount n z x : ℝ≥0∞) := by
  rw [Reading.retTerm, ofReal_turnWalk_of_target hτ]

/-- The excursions with the weight `ρ` on each turn after the first: the written divisor `4` is the
inverse of the probability of a step. -/
theorem excRho_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (p q : Fin 5) :
    Reading.excRho p q =
      ∑' n : ℕ, (RepeatedReturns.retLines p q n : ℝ) /
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹ ^ (n + 1) * Reading.rho ^ (n + 1) := by
  rw [Reading.excRho, inv_cast_turnWalk_of_target hτ]

/-- The value at an arrival of a vector on the transitions: the probability of a step times its sum over
the transitions that lead there. -/
theorem arrivalValue_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target)
    (w : RestEnergy.Turn → ℚ) (x : Flag) :
    RestEnergy.arrivalValue w x =
      RestEnergy.turnWalk τ' τ * ∑ σ : RestEnergy.Turn, (if x = σ.target then w σ else 0) := by
  rw [RestEnergy.arrivalValue, turnWalk_of_target hτ]

/-- The occupation of a transition before return: the probability of a step times the occupation of the
arrival at which it starts. -/
theorem turnOccupation_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (m : Flag → ℝ)
    (σ : RestEnergy.Turn) :
    Recurrence.turnOccupation m σ = ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) * m σ.1.1 := by
  rw [Recurrence.turnOccupation, cast_turnWalk_of_target hτ]

/-! ## The amplitudes of the junction -/

/-- **The junction, entry by entry**: `2/m - δ_ij` on a set of `m` lines. -/
theorem junction_entry {Ω : PairState 4} (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)}
    (hM : M.card = 3 ∨ M.card = 5) {u : Fin 5 → ℝ} (hu0 : ∀ t, t ∉ M → u t = 0)
    (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ M u) (i j : Fin M.card) :
    Step.junction Ω hγ M u hu1 i j = 2 / (M.card : ℂ) - if i = j then 1 else 0 := by
  rw [Step.junction_eq Ω hrec hmin hγ hM hu0 hu1 hU]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Problem.Tables.ones, Matrix.one_apply, smul_eq_mul,
    mul_one]

/-- The five lines. -/
theorem card_univ_five : (Finset.univ : Finset (Fin 5)).card = 5 := by simp

/-- On the five lines another line receives `2/5`. -/
theorem junction_five_ne {Ω : PairState 4} (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ}
    (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ Finset.univ u)
    {i j : Fin (Finset.univ : Finset (Fin 5)).card} (hij : i ≠ j) :
    Step.junction Ω hγ Finset.univ u hu1 i j = ((2 / 5 : ℝ) : ℂ) := by
  rw [junction_entry hrec hmin hγ (Or.inr card_univ_five) (fun t ht => absurd (Finset.mem_univ t) ht)
    hu1 hU i j, ite_eq_right hij, card_univ_five]
  norm_num

/-- On the five lines a line keeps `2/5 - 1 = -3/5`. -/
theorem junction_five_self {Ω : PairState 4} (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ}
    (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ Finset.univ u)
    (i : Fin (Finset.univ : Finset (Fin 5)).card) :
    Step.junction Ω hγ Finset.univ u hu1 i i = ((-(3 / 5) : ℝ) : ℂ) := by
  rw [junction_entry hrec hmin hγ (Or.inr card_univ_five) (fun t ht => absurd (Finset.mem_univ t) ht)
    hu1 hU i i, ite_eq_left rfl, card_univ_five]
  norm_num

/-- On three lines a line keeps `2/3 - 1 = -1/3`. -/
theorem junction_three_self {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3) {u : Fin 5 → ℝ}
    (hu0 : ∀ t, t ∉ M → u t = 0) (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ M u)
    (i : Fin M.card) :
    Step.junction Ω hγ M u hu1 i i = ((-(1 / 3) : ℝ) : ℂ) := by
  rw [junction_entry hrec hmin hγ (Or.inl hM) hu0 hu1 hU i i, ite_eq_left rfl]
  have hc : ((M.card : ℕ) : ℂ) = 3 := by exact_mod_cast hM
  rw [hc]
  norm_num

/-- **What passes at the junction of five lines**: the modulus `2/5`. -/
theorem norm_junction_five_ne {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) {i j : Fin (Finset.univ : Finset (Fin 5)).card}
    (hij : i ≠ j) :
    ‖Step.junction Ω hγ Finset.univ u hu1 i j‖ = 2 / 5 := by
  rw [junction_five_ne hrec hmin hγ hu1 hU hij, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]

/-- **What stays at the junction of five lines**: the modulus `3/5`. -/
theorem norm_junction_five_self {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) (i : Fin (Finset.univ : Finset (Fin 5)).card) :
    ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ = 3 / 5 := by
  rw [junction_five_self hrec hmin hγ hu1 hU i, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]

/-- **What stays at a junction of three lines**: the modulus `1/3`. -/
theorem norm_junction_three_self {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3) {u : Fin 5 → ℝ}
    (hu0 : ∀ t, t ∉ M → u t = 0) (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ M u)
    (i : Fin M.card) :
    ‖Step.junction Ω hγ M u hu1 i i‖ = 1 / 3 := by
  rw [junction_three_self hrec hmin hγ hM hu0 hu1 hU i, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]

/-- The transmission of one passage, read over the reals: what stays at the junction of five lines in the
place of the written `3/5`. -/
theorem transmission_eq_junction {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) (i : Fin (Finset.univ : Finset (Fin 5)).card) :
    RestEnergy.transmission.map (fun c : ℚ => (c : ℝ)) =
      1 - ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ •
        RestEnergy.channelProjector.map (fun c : ℚ => (c : ℝ)) := by
  rw [norm_junction_five_self hrec hmin hγ hu1 hU i]
  ext S U
  simp only [RestEnergy.transmission, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  split_ifs <;> push_cast <;> ring

/-- The transmission of a transition: what passes at the junction of five lines in the place of the
written `2/5`. -/
theorem turnTransmission_eq_junction {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) {i j : Fin (Finset.univ : Finset (Fin 5)).card}
    (hij : i ≠ j) (h : Fin 5) (τ : RestEnergy.Turn) :
    Recurrence.turnTransmission h τ =
      ‖Step.junction Ω hγ Finset.univ u hu1 i j‖ *
        (if τ ∈ Recurrence.markedTurns h then 295 / 296 else 1) := by
  rw [Recurrence.turnTransmission, norm_junction_five_ne hrec hmin hγ hu1 hU hij]

/-- What passes of the whole frame: what passes at the junction of five lines in the place of the
written `2/5`. -/
theorem framePassage_eq_junction {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) {i j : Fin (Finset.univ : Finset (Fin 5)).card}
    (hij : i ≠ j) :
    Strengths.framePassage = ‖Step.junction Ω hγ Finset.univ u hu1 i j‖ ^ 48 * (295 / 296) ^ 9 := by
  rw [Strengths.framePassage, norm_junction_five_ne hrec hmin hγ hu1 hU hij]

/-- The strength of the third sector: what stays at the junction of five lines in the place of the
written `3/5`. -/
theorem strengthTwo_eq_junction {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) (i : Fin (Finset.univ : Finset (Fin 5)).card)
    (e : ZMod 2) :
    Strengths.strengthTwo e =
      Strengths.sectorStrength (60 / 296) ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ (1 / 10)
        ((1 + 296 + RepeatedReturns.repeatedReturns e) /
          (1 + 296 + RepeatedReturns.repeatedReturns e -
            (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap)) true 1 := by
  rw [Strengths.strengthTwo, norm_junction_five_self hrec hmin hγ hu1 hU i]

/-- The strength of the fourth sector: what stays at a junction of three lines in the place of the
written `1/3`. -/
theorem strengthThree_eq_junction {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3) {u : Fin 5 → ℝ}
    (hu0 : ∀ t, t ∉ M → u t = 0) (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ M u)
    (i : Fin M.card) :
    Strengths.strengthThree =
      Strengths.sectorStrength 1 ‖Step.junction Ω hγ M u hu1 i i‖ (1 / 8) 1 true 2 := by
  rw [Strengths.strengthThree, norm_junction_three_self hrec hmin hγ hM hu0 hu1 hU i]

/-! ## Two means, a ratio of counts and the occupations -/

/-- The source's own history: the mean interval to the next detecting transition in the place of the
written `296`. -/
theorem historyLength_eq_meanInterval (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ) (e : ZMod 2) :
    Recurrence.historyLength e =
      1 + ((∑ τ ∈ Recurrence.retainedTurns h, (if τ = α then 1 else v τ) : ℚ) : ℝ) +
        RepeatedReturns.repeatedReturns e := by
  rw [Recurrence.historyLength, Recurrence.mean_retained_return h α v hv]
  norm_num

/-- The norm of one step: the mean number of steps of a first return in the place of the written
`16`. -/
theorem stepNorm_eq_meanSteps :
    Strengths.stepNorm =
      Real.sqrt RepeatedReturns.overlap * deriv Problem.System.Fz (Real.sqrt RepeatedReturns.overlap) /
        ∑' n : ℕ, (n : ℝ) * Recurrence.firstReturn n := by
  rw [Strengths.stepNorm, Recurrence.hasSum_steps_one.tsum_eq]

/-- The ratio of the fractions of a line on the two chains, as a real number: `295/296`. -/
theorem upsilon_cast (h s : Fin 5) (hs : s ≠ h) :
    (((((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = s).card : ℚ) /
        (Recurrence.retainedTurns h).card /
      (((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.2 = s).card : ℚ) /
        Fintype.card RestEnergy.Turn) : ℚ) : ℝ) = 295 / 296 := by
  rw [Recurrence.upsilon h s hs]
  norm_num

/-- The transmission of a transition: what passes at the junction of five lines in the place of the
written `2/5`, the ratio of counts of the two chains in the place of the written `295/296`. -/
theorem turnTransmission_eq_counts {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) {i j : Fin (Finset.univ : Finset (Fin 5)).card}
    (hij : i ≠ j) (h s : Fin 5) (hs : s ≠ h) (τ : RestEnergy.Turn) :
    Recurrence.turnTransmission h τ =
      ‖Step.junction Ω hγ Finset.univ u hu1 i j‖ *
        (if τ ∈ Recurrence.markedTurns h then
          (((((Recurrence.retainedTurns h).filter fun σ => σ.1.2 = s).card : ℚ) /
              (Recurrence.retainedTurns h).card /
            (((Finset.univ.filter fun σ : RestEnergy.Turn => σ.1.2 = s).card : ℚ) /
              Fintype.card RestEnergy.Turn) : ℚ) : ℝ)
        else 1) := by
  rw [turnTransmission_eq_junction hrec hmin hγ hu1 hU hij h τ, upsilon_cast h s hs]

/-- What passes of the whole frame: what passes at the junction of five lines in the place of the written
`2/5`, the ratio of counts of the two chains in the place of the written `295/296`, and three times the
occupations before return (all the transitions, the marked ones) in the place of the exponents `48` and
`9`. -/
theorem framePassage_eq_counts {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) {i j : Fin (Finset.univ : Finset (Fin 5)).card}
    (hij : i ≠ j) (h s : Fin 5) (hs : s ≠ h) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    Strengths.framePassage =
      ‖Step.junction Ω hγ Finset.univ u hu1 i j‖ ^ (3 * ∑ τ, Recurrence.turnOccupation m τ) *
        ((((((Recurrence.retainedTurns h).filter fun σ => σ.1.2 = s).card : ℚ) /
              (Recurrence.retainedTurns h).card /
            (((Finset.univ.filter fun σ : RestEnergy.Turn => σ.1.2 = s).card : ℚ) /
              Fintype.card RestEnergy.Turn) : ℚ) : ℝ)) ^
          (3 * ∑ τ ∈ Recurrence.markedTurns h, Recurrence.turnOccupation m τ) := by
  obtain ⟨h16, h3⟩ := Recurrence.occupation_sums h m hY hE
  rw [h16, h3, upsilon_cast h s hs, framePassage_eq_junction hrec hmin hγ hu1 hU hij,
    norm_junction_five_ne hrec hmin hγ hu1 hU hij,
    show (3 * 16 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, show (3 * 3 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]

end

end ClosedDescription.WalkNumbers
