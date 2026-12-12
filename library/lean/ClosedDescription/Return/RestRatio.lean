import Mathlib
import Problem.Graph
import Problem.System
import ClosedDescription.Turns.TurnWalk
import ClosedDescription.Turns.TurnWalkBridge
import ClosedDescription.Source.TurnMarks
import ClosedDescription.Weights.LabelSet
import ClosedDescription.Weights.FourWeights
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Return.CompleteReturn
import ClosedDescription.Return.Reading
import ClosedDescription.Return.ReadingNumbers
import ClosedDescription.Unit.EarlierRecord
import ClosedDescription.Unit.Comparison
import ClosedDescription.Ends.Reference
import ClosedDescription.Return.RestRatioLemmas

/-!
# The ratio of the rest energies from the one figure

The ratio of the rest energy of a complete return to the energy of its turn is defined here from the one figure:
the sixteen joint outcomes with their five lines, their eighty arrivals and 320 turns, and the turn of the source,
which arrives at the outcome of equal answers along `k` and leaves along `h ≠ k`. Every quantity enters once, as
the solution of its equation on the figure; no definition holds a number of the result, and the numbers are the
values of theorems. The ratio is the library's `RestEnergy.restEnergyRatio` (`restRatio_eq`),
`1836 + (1/6) ln (5/2) + s*` (`restRatio_values`), enclosed to twelve decimals (`restRatio_enclosure`), and the mean
reading of a first return (`restRatio_mean`).

* The count of a turn. Unknown: what a turn counts. Equation: on a kept turn the identity, the five lines and the
  line out against `h`; nothing on the other turns (`count`). Solution: `6`, and `7` along `h`, the library's
  detections (`count_eq_detections`, `count_values`); the mean on the pair of `1 + Σ γ_t ⊗ γ_t + γ_h ⊗ γ_s`
  (`count_eq_pair`).
* The mean count. Unknown: the count over a return. Equation: the sum over the kept turns, each met once between
  two occurrences of the turn of the source (`meanCount`, `meanCount_eq_meanInterval`). Solution:
  `(1 + 5) M + M_h = 1836` (`meanCount_eq_counts`, `meanCount_eq`), the mean over the first returns
  (`meanCount_eq_mean_return`).
* The closed loops. Unknown: the loops of the three other lines. Equation: the signed first returns between them
  over their sum on the line of return, `B`, and `-ln det (1 - B) = Σ tr Bᵐ/m` (`loopMatrix`, `loops`,
  `hasSum_loops`). Solution: every entry `1/5`, `det (1 - B) = 2/5`, `ln (5/2)` (`loopMatrix_apply`,
  `det_one_sub_loopMatrix`, `loops_eq`).
* The share of one label. Unknown: the share of the reference that ends in it. Equation: the turns that start
  and end in the reference over those that start in it (`labelShare`). Solution: `4/24 = 1/6`, one over the six
  labels that avoid `h` (`labelShare_eq`, `labelShare_eq_labels`).
* The weight of a label. Unknown: a signed first return in units of what passes. Equation: `-Σ_q Φ_pq / |J_hk|`,
  the same for every line of departure `p` (`labelWeight`, `labelWeight_departure`). Solution: `5/38`
  (`labelWeight_eq`, `labelWeight_eq_returnWeight`).
* The two ways back. Unknown: the distinct labels that close the turn. Equation: their passage from the origin
  returns to it, or reaches the far end `{h, k}` (`returns_iff`, `reaches_farEnd_iff`). Solution: all five lines,
  the three other lines: `direct = (-a)⁵`, `toFarEnd = (-a)³` (`direct_eq`, `toFarEnd_eq`).
* The response. Unknown: the field of the turn at its own ends. Equation: `b · (L - s)⁻¹ b`, `L` the Laplacian
  and `b = δ_F - δ_o` the source of the turn (`response`). Solution: `(3/2)/(4 - s) + (1/2)/(8 - s)` for `s < 0`
  (`response_eq`).
* The level. Unknown: the level of the turn coupled to its own field. Equation: `s - direct + toFarEnd² · response
  s = 0`, the condition of an eigenvalue of the coupled pair (`levelEq`, `levelEq_coupled`). Solution: one
  negative root, the library's level (`levelEq_unique`, `level_eq`, `level_enclosure`).

Thing: the sixteen joint outcomes with their five lines, arrivals and turns; the turn of the source at the outcome of equal answers, arriving along `k` and leaving along `h ≠ k`; its kept turns, its reference, the three other lines, its first returns and its own field.
Unknown: the ratio of the rest energy of a complete return to the energy of its turn, every term a quantity of the figure.
Uses: `TurnWalk` (`Turn`, `Turn.target`, `turnWalk`, `mean_visits_eq_one`); `TurnMarks` (`others`, `card_others`); `LabelSet.twoLine`; `FourWeights` (`kept`, `M`, `along`, `M_eq`, `along_line_out`, `passes`, `passes_eq`, `stays`, `stays_all`, `originTurn_not_kept`); `Reference` (`reference`, `originTurn`, `card_reference`, `detections_eq_reference`); `RestEnergy` (`detections`, `laplacian`, `source`, `response`, `response_eq`, `levelEquation`, `level_unique`, `level`, `level_neg`, `level_root`, `level_enclosure`, `transmissionLog`, `returnWeight`, `restEnergyRatio`, `restEnergyRatio_enclosure`); `CompleteReturn` (`signedReturn_eq`, `complementKernel`, `det_one_sub_complementKernel`, `hasSum_closed_returns`, `reached`, `reached_eq_empty_iff`, `reached_eq_pair_iff`, `levelEquation_eq`, `coupled_eigen_iff`); `Reading` (`detectionsOf`, `count`, `returnPMF`, `mean_detections_return`, `readY`, `mean_readY`); `ReadingNumbers` (`share_eq`, `share_sets_eq`, `transmissionLog_eq_closedReturns`, `returnWeight_value`, `card_direct_labels`, `card_passage_labels`); `EarlierRecord` (`detections_eq_turnCount`, `endpoint_share`); `Comparison` (`L`, `pairVec`, `count_of_turn`); `RestRatioLemmas`.
Gives: `count`, `count_eq_detections`, `count_values`, `count_eq_pair`, `meanCount`, `meanCount_eq`, `meanCount_eq_mean_return`, `loopMatrix`, `loops`, `loops_eq`, `hasSum_loops`, `labelShare`, `labelShare_eq`, `labelWeight`, `labelWeight_eq`, `direct`, `toFarEnd`, `response`, `response_eq`, `levelEq`, `levelEq_coupled`, `levelEq_unique`, `level`, `level_eq`, `restRatio`, `restRatio_eq`, `restRatio_values`, `restRatio_enclosure`, `restRatio_mean`.
-/

namespace ClosedDescription.RestRatio

open Problem.Graph
open scoped Matrix Kronecker

noncomputable section

/-! ## 1. The count of a turn -/

/-- **The count of a turn**: on a kept turn one for the identity and one for each of the lines, and one more when
its line out is the line out `h` of the turn of the source; nothing on a turn that is not kept. -/
def count (h k : Fin 5) (hhk : h ≠ k) (τ : TurnWalk.Turn) : ℕ :=
  if τ ∈ FourWeights.kept h k hhk then
    1 + (Finset.univ : Finset (Fin 5)).card + (if τ.1.2 = h then 1 else 0)
  else 0

/-- A kept turn starts outside the reference of the turn of the source. -/
theorem mem_kept {h k : Fin 5} (hhk : h ≠ k) (τ : TurnWalk.Turn) :
    τ ∈ FourWeights.kept h k hhk ↔ τ.1.1 ∉ Reference.reference (Reference.originTurn k h hhk) := by
  simp only [FourWeights.kept, Finset.mem_filter, Finset.mem_univ, true_and]

set_option maxRecDepth 20000 in
theorem count_kept {h k : Fin 5} (hhk : h ≠ k) {τ : TurnWalk.Turn} (hτ : τ ∈ FourWeights.kept h k hhk) :
    count h k hhk τ = 1 + (Finset.univ : Finset (Fin 5)).card + (if τ.1.2 = h then 1 else 0) := by
  unfold count
  exact ite_eq_left hτ

theorem count_not_kept {h k : Fin 5} (hhk : h ≠ k) {τ : TurnWalk.Turn} (hτ : τ ∉ FourWeights.kept h k hhk) :
    count h k hhk τ = 0 := by
  unfold count
  exact ite_eq_right hτ

/-- One for the identity and one for each line: the number of the arrivals of the reference. -/
theorem one_add_card_lines {h k : Fin 5} (hhk : h ≠ k) :
    1 + (Finset.univ : Finset (Fin 5)).card = (Reference.reference (Reference.originTurn k h hhk)).card := by
  norm_num [Reference.card_reference]

set_option maxRecDepth 20000 in
/-- **The count is the library's table of detections** (`RestEnergy.detections`). -/
theorem count_eq_detections {h k : Fin 5} (hhk : h ≠ k) (τ : TurnWalk.Turn) :
    count h k hhk τ = RestEnergy.detections h τ := by
  rw [Reference.detections_eq_reference k h hhk τ]
  by_cases hτ : τ.1.1 ∈ Reference.reference (Reference.originTurn k h hhk)
  · rw [ite_eq_left hτ]
    exact count_not_kept hhk (τ := τ) fun h' => (mem_kept hhk τ).1 h' hτ
  · rw [ite_eq_right hτ, count_kept hhk (τ := τ) ((mem_kept hhk τ).2 hτ), one_add_card_lines hhk]

set_option maxRecDepth 20000 in
/-- **Six and seven**: a kept turn counts `6`, and `7` when it leaves along the line out; a turn that is not kept
counts nothing. -/
theorem count_values {h k : Fin 5} (hhk : h ≠ k) (τ : TurnWalk.Turn) :
    (τ ∈ FourWeights.kept h k hhk → τ.1.2 ≠ h → count h k hhk τ = 6) ∧
      (τ ∈ FourWeights.kept h k hhk → τ.1.2 = h → count h k hhk τ = 7) ∧
      (τ ∉ FourWeights.kept h k hhk → count h k hhk τ = 0) := by
  refine ⟨fun hτ hs => ?_, fun hτ hs => ?_, fun hτ => count_not_kept hhk hτ⟩
  · rw [count_kept hhk (τ := τ) hτ, ite_eq_right hs]
    norm_num
  · rw [count_kept hhk (τ := τ) hτ, ite_eq_left hs]
    norm_num

/-- The sum `L` of the identity and the five joint tests. -/
theorem L_eq_tests (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : Comparison.L γ = 1 + ∑ t, γ t ⊗ₖ γ t := rfl

set_option maxRecDepth 20000 in
/-- **The count of a kept turn is a mean on the pair**: for a pair `Ω` with a frame `γ`, the mean of the identity,
the five joint tests `γ_t ⊗ γ_t` and the test `γ_h ⊗ γ_s` of the line out `s` against the line `h`
(`EarlierRecord.detections_eq_turnCount`, `Comparison.count_of_turn`). -/
theorem count_eq_pair {Ω : PairState 4} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {h k : Fin 5} (hhk : h ≠ k) {τ : TurnWalk.Turn}
    (hτ : τ ∈ FourWeights.kept h k hhk) :
    (count h k hhk τ : ℝ) = (star (Comparison.pairVec Ω) ⬝ᵥ
      ((1 + (∑ t, γ t ⊗ₖ γ t) + γ h ⊗ₖ γ τ.1.2) *ᵥ Comparison.pairVec Ω)).re := by
  rw [mem_kept hhk τ] at hτ
  rw [← L_eq_tests, count_eq_detections hhk τ, EarlierRecord.detections_eq_turnCount Ω hγ k h hhk τ,
    ite_eq_right hτ, (Comparison.count_of_turn hγ h τ.1.2).1]

set_option maxRecDepth 20000 in
/-- **The count on every turn**, in the form of the rest energy of the library: the mean on the pair on a kept
turn, nothing on the other turns. -/
theorem count_eq_pair_all {Ω : PairState 4} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {h k : Fin 5} (hhk : h ≠ k) (τ : TurnWalk.Turn) :
    (count h k hhk τ : ℝ) = if τ ∈ FourWeights.kept h k hhk then (star (Comparison.pairVec Ω) ⬝ᵥ
      ((1 + (∑ t, γ t ⊗ₖ γ t) + γ h ⊗ₖ γ τ.1.2) *ᵥ Comparison.pairVec Ω)).re else 0 := by
  by_cases hτ : τ ∈ FourWeights.kept h k hhk
  · rw [ite_eq_left hτ, count_eq_pair hγ hhk (τ := τ) hτ]
  · rw [ite_eq_right hτ, count_not_kept hhk (τ := τ) hτ, Nat.cast_zero]

/-! ## 2. The mean count of a return -/

/-- **The mean count of a return**: the count summed over the kept turns, each met once between two occurrences
of the turn of the source. -/
def meanCount (h k : Fin 5) (hhk : h ≠ k) : ℕ := ∑ τ ∈ FourWeights.kept h k hhk, count h k hhk τ

set_option maxRecDepth 20000 in
/-- **The mean count from the counts of the figure**: `(1 + 5) M + M_h`. -/
theorem meanCount_eq_counts {h k : Fin 5} (hhk : h ≠ k) :
    meanCount h k hhk = (1 + (Finset.univ : Finset (Fin 5)).card) * FourWeights.M h k hhk +
      FourWeights.along h k hhk h := by
  have e : ∀ τ ∈ FourWeights.kept h k hhk, count h k hhk τ =
      (1 + (Finset.univ : Finset (Fin 5)).card) + (if τ.1.2 = h then 1 else 0) :=
    fun τ hτ => count_kept hhk (τ := τ) hτ
  unfold meanCount FourWeights.M FourWeights.along
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.card_filter]
  ring

/-- **`1836`.** -/
theorem meanCount_eq {h k : Fin 5} (hhk : h ≠ k) : meanCount h k hhk = 1836 := by
  rw [meanCount_eq_counts hhk, FourWeights.M_eq hhk, FourWeights.along_line_out hhk]
  norm_num

/-- The count vanishes off the kept turns: the mean count is the sum over all the turns. -/
theorem meanCount_eq_sum {h k : Fin 5} (hhk : h ≠ k) : meanCount h k hhk = ∑ τ, count h k hhk τ :=
  Finset.sum_subset (Finset.subset_univ _) fun _ _ hτ => count_not_kept hhk hτ

/-- **The mean count is the mean between two occurrences of the turn of the source**: with the mean numbers `v`
of the occurrences of the turns between two occurrences of it (the solution of the equations of first passage,
`TurnWalk.mean_visits_eq_one`), the counts weighted by `v`, the turn of the source counted once. -/
theorem meanCount_eq_meanInterval {h k : Fin 5} (hhk : h ≠ k) (v : TurnWalk.Turn → ℚ)
    (hv : ∀ τ, τ ≠ Reference.originTurn k h hhk → v τ = TurnWalk.turnWalk τ (Reference.originTurn k h hhk) +
      ∑ σ ∈ Finset.univ.erase (Reference.originTurn k h hhk), TurnWalk.turnWalk τ σ * v σ) :
    ∑ τ ∈ Finset.univ.erase (Reference.originTurn k h hhk), (count h k hhk τ : ℚ) * v τ +
        (count h k hhk (Reference.originTurn k h hhk) : ℚ) = meanCount h k hhk := by
  calc ∑ τ ∈ Finset.univ.erase (Reference.originTurn k h hhk), (count h k hhk τ : ℚ) * v τ +
        (count h k hhk (Reference.originTurn k h hhk) : ℚ) = ∑ τ, (count h k hhk τ : ℚ) :=
        sum_erase_mul_of_eq_one (fun τ => (count h k hhk τ : ℚ)) v (Reference.originTurn k h hhk)
          (TurnWalk.mean_visits_eq_one _ v hv)
    _ = meanCount h k hhk := by rw [meanCount_eq_sum hhk, Nat.cast_sum]

/-- The turn of the source counts nothing: it is not kept (`FourWeights.originTurn_not_kept`). -/
theorem count_originTurn {h k : Fin 5} (hhk : h ≠ k) : count h k hhk (Reference.originTurn k h hhk) = 0 :=
  count_not_kept hhk (FourWeights.originTurn_not_kept hhk)

/-- The detections of a first return are its turns, each with its count. -/
theorem detectionsOf_eq {h k : Fin 5} (hhk : h ≠ k) (l : List Reading.Exc) :
    Reading.detectionsOf h l = ∑ τ : RestEnergy.Turn, count h k hhk τ * Reading.count h τ l := by
  unfold Reading.detectionsOf
  exact Finset.sum_congr rfl fun τ _ => by rw [count_eq_detections hhk τ]

/-- **The mean count is the mean of the count over the first returns** to the turn of the source
(`Reading.mean_detections_return`). -/
theorem meanCount_eq_mean_return {h k : Fin 5} (hhk : h ≠ k) :
    ∫ ω, (Reading.detectionsOf h ω.1 : ℝ) ∂(Reading.returnPMF h k hhk).toMeasure = meanCount h k hhk := by
  rw [Reading.mean_detections_return h k hhk, meanCount_eq hhk]
  norm_num

/-- The same, with the count of every turn of a first return. -/
theorem meanCount_eq_mean_count {h k : Fin 5} (hhk : h ≠ k) :
    ∫ ω, ((∑ τ : RestEnergy.Turn, count h k hhk τ * Reading.count h τ ω.1 : ℕ) : ℝ)
      ∂(Reading.returnPMF h k hhk).toMeasure = meanCount h k hhk := by
  simp_rw [← detectionsOf_eq hhk]
  exact meanCount_eq_mean_return hhk

/-! ## 3. The closed loops of the three other lines -/

/-- **The loops of the three other lines**: the signed first returns by line of departure and of return, each over
their sum on the line of return, on the three lines that the turn does not use. -/
def loopMatrix (h k : Fin 5) (e : ZMod 2) : Matrix (TurnMarks.others h k) (TurnMarks.others h k) ℝ :=
  Matrix.of fun p q => CompleteReturn.signedReturn e p q / ∑ q' : Fin 5, CompleteReturn.signedReturn e p q'

/-- **The closed loops**: `-ln det (1 - B)`, the loops of every length, a loop of `m` returns with the divisor
`m` (`hasSum_loops`). -/
def loops (h k : Fin 5) (e : ZMod 2) : ℝ := -Real.log (1 - loopMatrix h k e).det

/-- The signed first returns from a line, over all the lines of return: `-1/19`. -/
theorem sum_signedReturn (e : ZMod 2) (p : Fin 5) : ∑ q : Fin 5, CompleteReturn.signedReturn e p q = -1 / 19 := by
  simp only [CompleteReturn.signedReturn_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- **Every entry is `1/5`.** -/
theorem loopMatrix_apply (h k : Fin 5) (e : ZMod 2) (p q : TurnMarks.others h k) :
    loopMatrix h k e p q = 1 / 5 := by
  rw [loopMatrix, Matrix.of_apply, sum_signedReturn, CompleteReturn.signedReturn_eq]
  norm_num

theorem loopMatrix_eq (h k : Fin 5) (e : ZMod 2) :
    loopMatrix h k e = Matrix.of fun (_ : TurnMarks.others h k) (_ : TurnMarks.others h k) => (1 / 5 : ℝ) := by
  ext p q
  rw [loopMatrix_apply, Matrix.of_apply]

/-- **`det (1 - B) = 2/5`.** -/
theorem det_one_sub_loopMatrix {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    (1 - loopMatrix h k e).det = 2 / 5 := by
  rw [loopMatrix_eq, det_one_sub_const (card_others_type hhk)]
  norm_num

/-- **The closed loops are `ln (5/2)`.** -/
theorem loops_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : loops h k e = Real.log (5 / 2) := by
  rw [loops, det_one_sub_loopMatrix hhk, show (2 / 5 : ℝ) = (5 / 2)⁻¹ by norm_num, Real.log_inv, neg_neg]

/-- The determinant is that of the library's normalized signed kernel (`CompleteReturn.complementKernel`). -/
theorem det_one_sub_loopMatrix_eq_present {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    (1 - loopMatrix h k e).det = (((1 - CompleteReturn.complementKernel).det : ℚ) : ℝ) := by
  rw [det_one_sub_loopMatrix hhk, CompleteReturn.det_one_sub_complementKernel]
  norm_num

/-- The form of `ReadingNumbers.transmissionLog_eq_det`: the logarithm of the inverse determinant. -/
theorem loops_eq_det {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    loops h k e = Real.log ((((1 - CompleteReturn.complementKernel).det : ℚ) : ℝ)⁻¹) := by
  rw [loops, det_one_sub_loopMatrix_eq_present hhk, Real.log_inv]

/-- The loops of `m + 1` returns: `tr Bᵐ⁺¹ = (3/5)^(m+1)`. -/
theorem trace_loopMatrix_pow {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) (m : ℕ) :
    ((loopMatrix h k e) ^ (m + 1)).trace = (3 / 5 : ℝ) ^ (m + 1) := by
  rw [loopMatrix_eq, trace_pow_const_succ, card_others_type hhk]
  norm_num

/-- **The loops of every length**: `Σ tr Bᵐ/m = -ln det (1 - B)`, a loop of `m` returns with the divisor `m`
(`CompleteReturn.hasSum_closed_returns`). -/
theorem hasSum_loops {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    HasSum (fun m : ℕ => ((loopMatrix h k e) ^ (m + 1)).trace / ((m : ℝ) + 1)) (loops h k e) := by
  have e1 : (fun m : ℕ => ((loopMatrix h k e) ^ (m + 1)).trace / ((m : ℝ) + 1)) =
      fun m : ℕ => (3 / 5 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) := by
    funext m
    rw [trace_loopMatrix_pow hhk]
  rw [e1, loops_eq hhk]
  exact CompleteReturn.hasSum_closed_returns

/-- The form of `CompleteReturn.transmissionLog_eq_closed_returns`: the closed returns `Σ tᵐ/m` with what stays at
the junction of the five lines. -/
theorem loops_eq_closed_returns {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    loops h k e =
      ∑' m : ℕ, FourWeights.stays (Finset.univ : Finset (Fin 5)).card ^ (m + 1) / ((m : ℝ) + 1) := by
  rw [FourWeights.stays_all, CompleteReturn.hasSum_closed_returns.tsum_eq, loops_eq hhk]

/-- The form of `ReadingNumbers.transmissionLog_eq_closedReturns`: what stays at the junction of the pair. -/
theorem loops_eq_closedReturns {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) {Ω : PairState 4}
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) (i : Fin (Finset.univ : Finset (Fin 5)).card) :
    loops h k e = ∑' m : ℕ, ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ (m + 1) / ((m : ℝ) + 1) := by
  have h1 := ReadingNumbers.transmissionLog_eq_closedReturns (Reference.originTurn k h hhk) hrec hmin hγ hu1 hU i
  rw [ReadingNumbers.share_eq, RestEnergy.transmissionLog, ← loops_eq hhk e] at h1
  linarith

/-! ## 4. The share of one label -/

/-- **The share of one label**: the number of the turns that start and end in the reference of the turn of the
source over the number of the turns that start in it. -/
def labelShare (h k : Fin 5) (hhk : h ≠ k) : ℚ :=
  ((Finset.univ.filter fun τ : TurnWalk.Turn =>
      τ.1.1 ∈ Reference.reference (Reference.originTurn k h hhk) ∧
        τ.target ∈ Reference.reference (Reference.originTurn k h hhk)).card : ℚ) /
    ((Finset.univ.filter fun τ : TurnWalk.Turn =>
      τ.1.1 ∈ Reference.reference (Reference.originTurn k h hhk)).card : ℚ)

/-- Twenty-four turns start in the reference (`EarlierRecord.endpoint_share`). -/
theorem card_from_reference {h k : Fin 5} (hhk : h ≠ k) :
    (Finset.univ.filter fun τ : TurnWalk.Turn =>
      τ.1.1 ∈ Reference.reference (Reference.originTurn k h hhk)).card = 24 :=
  (EarlierRecord.endpoint_share (Reference.originTurn k h hhk)).1

/-- Four of them end in it (`EarlierRecord.endpoint_share`). -/
theorem card_within_reference {h k : Fin 5} (hhk : h ≠ k) :
    (Finset.univ.filter fun τ : TurnWalk.Turn =>
      τ.1.1 ∈ Reference.reference (Reference.originTurn k h hhk) ∧
        τ.target ∈ Reference.reference (Reference.originTurn k h hhk)).card = 4 :=
  (EarlierRecord.endpoint_share (Reference.originTurn k h hhk)).2.1

/-- **`4/24 = 1/6`.** -/
theorem labelShare_eq {h k : Fin 5} (hhk : h ≠ k) : labelShare h k hhk = 1 / 6 := by
  rw [labelShare, card_within_reference hhk, card_from_reference hhk]
  norm_num

/-- The two sets are those of the source arrivals (`ReadingNumbers.share_sets_eq`). -/
theorem labelShare_sets {h k : Fin 5} (hhk : h ≠ k) :
    (Finset.univ.filter fun τ : TurnWalk.Turn =>
        τ.1.1 ∈ Reference.reference (Reference.originTurn k h hhk)) =
      (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ RestEnergy.sourceArrivals h) ∧
    (Finset.univ.filter fun τ : TurnWalk.Turn =>
        τ.1.1 ∈ Reference.reference (Reference.originTurn k h hhk) ∧
          τ.target ∈ Reference.reference (Reference.originTurn k h hhk)) =
      (Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ RestEnergy.sourceArrivals h ∧ τ.target ∈ RestEnergy.sourceArrivals h) :=
  ReadingNumbers.share_sets_eq k h hhk

/-- **One over the labels that avoid the line out**: of the outcomes with two lines (`LabelSet.twoLine`), six do
not hold `h`. -/
theorem labelShare_eq_labels {h k : Fin 5} (hhk : h ≠ k) :
    labelShare h k hhk = 1 / ((LabelSet.twoLine.filter fun y : Vtx => h ∉ y.1).card : ℚ) := by
  norm_num [labelShare_eq hhk, card_labels_avoiding h]

/-- **The share of one label times the closed loops is the library's logarithm of the transmission**
(`RestEnergy.transmissionLog`). -/
theorem labelShare_mul_loops {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    (labelShare h k hhk : ℝ) * loops h k e = RestEnergy.transmissionLog := by
  rw [labelShare_eq hhk, loops_eq hhk, RestEnergy.transmissionLog]
  norm_num

/-! ## 5. The weight of a label -/

/-- **The weight of a label**: minus the signed first returns from the line of departure `h` of the turn, summed
over the line of return, over what passes at the junction from the line in to the line out. -/
def labelWeight (h k : Fin 5) (e : ZMod 2) : ℝ :=
  -(∑ q : Fin 5, CompleteReturn.signedReturn e h q) / FourWeights.passes h k

/-- **The weight does not depend on the line of departure.** -/
theorem labelWeight_departure (h k : Fin 5) (e : ZMod 2) (p : Fin 5) :
    -(∑ q : Fin 5, CompleteReturn.signedReturn e p q) / FourWeights.passes h k = labelWeight h k e := by
  rw [labelWeight, sum_signedReturn, sum_signedReturn]

/-- **`5/38`.** -/
theorem labelWeight_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : labelWeight h k e = 5 / 38 := by
  rw [labelWeight, sum_signedReturn, FourWeights.passes_eq hhk]
  norm_num

/-- **The weight of a label is the library's `returnWeight`.** -/
theorem labelWeight_eq_returnWeight {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    labelWeight h k e = (RestEnergy.returnWeight : ℝ) := by
  rw [labelWeight_eq hhk, RestEnergy.returnWeight]
  norm_num

/-- The form of `ReadingNumbers.returnWeight_value`: `-(5/2) Φ(1)`. -/
theorem labelWeight_eq_Phi {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    labelWeight h k e = -(5 / 2) * Problem.System.Phiz 1 := by
  rw [labelWeight_eq hhk, ReadingNumbers.returnWeight_value]

/-- The form of `CompleteReturn.label_weight`: in units of what passes per line, a signed first return weighs
`-a`. -/
theorem signedReturn_div_passes {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) (p q : Fin 5) :
    CompleteReturn.signedReturn e p q / (FourWeights.passes h k / (Finset.univ : Finset (Fin 5)).card) =
      -labelWeight h k e := by
  rw [CompleteReturn.signedReturn_eq, FourWeights.passes_eq hhk, labelWeight_eq hhk, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-! ## 6. The two ways back -/

/-- **The far end of the turn**: the outcome reached from the outcome of equal answers along the line in and then
along the line out. -/
def farEnd (h k : Fin 5) : Vtx := step (step vEmpty k) h

theorem farEnd_val {h k : Fin 5} (hhk : h ≠ k) : (farEnd h k).1 = {h, k} :=
  step_step_vEmpty h k hhk

theorem card_farEnd {h k : Fin 5} (hhk : h ≠ k) : (farEnd h k).1.card = 2 := by
  rw [farEnd_val hhk]
  exact Finset.card_pair_eq_two_iff.2 hhk

/-- The far end is where the line out and the line in, each taken once, lead (`CompleteReturn.reached`). -/
theorem farEnd_eq_reached {h k : Fin 5} (hhk : h ≠ k) : (farEnd h k).1 = CompleteReturn.reached {h, k} := by
  rw [farEnd_val hhk]
  exact ((CompleteReturn.reached_eq_pair_iff h k hhk {h, k}).2 (Or.inl rfl)).symm

/-- **The passages that return**: distinct lines lead from the outcome of equal answers back to it exactly when
they are none or all the lines (`CompleteReturn.reached_eq_empty_iff`). -/
theorem returns_iff (U : Finset (Fin 5)) :
    CompleteReturn.reached U = vEmpty.1 ↔ U = ∅ ∨ U = Finset.univ :=
  CompleteReturn.reached_eq_empty_iff U

/-- **The passages that reach the far end**: `{h, k}` and the three other lines. -/
theorem reaches_farEnd_iff {h k : Fin 5} (hhk : h ≠ k) (U : Finset (Fin 5)) :
    CompleteReturn.reached U = (farEnd h k).1 ↔ U = {h, k} ∨ U = TurnMarks.others h k := by
  rw [farEnd_val hhk, others_eq_sdiff]
  exact CompleteReturn.reached_eq_pair_iff h k hhk U

/-- A passage that returns, with at least one line, holds all the lines (`ReadingNumbers.card_direct_labels`). -/
theorem card_returning (U : Finset (Fin 5)) (hU : U.Nonempty) (h0 : CompleteReturn.reached U = vEmpty.1) :
    U.card = (Finset.univ : Finset (Fin 5)).card := by
  rw [ReadingNumbers.card_direct_labels U hU h0, Finset.card_univ, Fintype.card_fin]

/-- A passage to the far end other than `{h, k}` holds the three other lines
(`ReadingNumbers.card_passage_labels`). -/
theorem card_reaching {h k : Fin 5} (hhk : h ≠ k) (V : Finset (Fin 5)) (hV : V ≠ {h, k})
    (hF : CompleteReturn.reached V = (farEnd h k).1) : V.card = (TurnMarks.others h k).card := by
  rw [farEnd_val hhk] at hF
  rw [ReadingNumbers.card_passage_labels h k hhk V hV hF, TurnMarks.card_others hhk]

/-- **The direct return**: the weight of a label, with its sign, to the power of the number of the lines. -/
def direct (h k : Fin 5) (e : ZMod 2) : ℝ := (-labelWeight h k e) ^ (Finset.univ : Finset (Fin 5)).card

/-- **The passage to the far end**: the weight of a label, with its sign, to the power of the number of the three
other lines. -/
def toFarEnd (h k : Fin 5) (e : ZMod 2) : ℝ := (-labelWeight h k e) ^ (TurnMarks.others h k).card

theorem direct_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : direct h k e = (-(5 / 38 : ℝ)) ^ 5 := by
  rw [direct, labelWeight_eq hhk, Finset.card_univ, Fintype.card_fin]

theorem toFarEnd_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : toFarEnd h k e = (-(5 / 38 : ℝ)) ^ 3 := by
  rw [toFarEnd, labelWeight_eq hhk, TurnMarks.card_others hhk]

/-- The exponent of the direct return is the number of the lines of every passage that returns. -/
theorem direct_eq_returning (h k : Fin 5) (e : ZMod 2) (U : Finset (Fin 5)) (hU : U.Nonempty)
    (h0 : CompleteReturn.reached U = vEmpty.1) : direct h k e = (-labelWeight h k e) ^ U.card := by
  rw [direct, card_returning U hU h0]

/-- The exponent of the passage to the far end is the number of the lines of every such passage other than
`{h, k}`. -/
theorem toFarEnd_eq_reaching {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) (V : Finset (Fin 5)) (hV : V ≠ {h, k})
    (hF : CompleteReturn.reached V = (farEnd h k).1) : toFarEnd h k e = (-labelWeight h k e) ^ V.card := by
  rw [toFarEnd, card_reaching hhk V hV hF]

/-! ## 7. The response of the turn to itself -/

/-- The Laplacian of the sixteen outcomes, read in the real numbers (`RestEnergy.laplacian`). -/
def fieldOp : Matrix Vtx Vtx ℝ := RestEnergy.laplacian.map (fun q : ℚ => (q : ℝ))

/-- **The source of the turn**: the unit source at its far end against the unit sink at the origin
(`RestEnergy.source`), read in the real numbers. -/
def turnSource (h k : Fin 5) : Vtx → ℝ := fun S => ((RestEnergy.source (farEnd h k) S : ℚ) : ℝ)

/-- **The response of the turn to itself**: the source of the turn against the field of the turn,
`b · (L - s)⁻¹ b`. -/
def response (h k : Fin 5) (s : ℝ) : ℝ :=
  turnSource h k ⬝ᵥ ((fieldOp - s • (1 : Matrix Vtx Vtx ℝ))⁻¹ *ᵥ turnSource h k)

/-- The Laplacian is the number of the lines at an outcome less the adjacency. -/
theorem fieldOp_eq : fieldOp = Matrix.diagonal (fun S => (G.degree S : ℝ)) - G.adjMatrix ℝ :=
  laplacian_real_degree

/-- `L - s` is invertible below zero. -/
theorem isUnit_det_fieldOp_sub {s : ℝ} (hs : s < 0) : IsUnit (fieldOp - s • (1 : Matrix Vtx Vtx ℝ)).det :=
  isUnit_det_laplacian_sub s hs.ne (show s < 4 by linarith).ne (show s < 8 by linarith).ne

/-- The response outside `0, 4, 8` (`RestEnergy.resolvent_source`, `RestEnergy.response_source`, in closed form). -/
theorem response_eq_of_ne {h k : Fin 5} (hhk : h ≠ k) {s : ℝ} (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    response h k s = RestEnergy.response s := by
  unfold response fieldOp turnSource
  rw [RestEnergy.response_eq s h4 h8, inv_laplacian_sub s h0 h4 h8]
  exact source_resolvent_source (farEnd h k) (card_farEnd hhk) s

/-- **The response below zero is the library's `response`**, `(3/2)/(4 - s) + (1/2)/(8 - s)`. -/
theorem response_eq {h k : Fin 5} (hhk : h ≠ k) {s : ℝ} (hs : s < 0) :
    response h k s = RestEnergy.response s ∧ response h k s = (3 / 2) / (4 - s) + (1 / 2) / (8 - s) :=
  ⟨response_eq_of_ne hhk hs.ne (show s < 4 by linarith).ne (show s < 8 by linarith).ne,
    response_eq_of_ne hhk hs.ne (show s < 4 by linarith).ne (show s < 8 by linarith).ne⟩

/-! ## 8. The level -/

/-- **The equation of the level**: the turn coupled to its own field, the direct return and the passage to the
far end and back. -/
def levelEq (h k : Fin 5) (e : ZMod 2) (s : ℝ) : ℝ :=
  s - direct h k e + toFarEnd h k e ^ 2 * response h k s

/-- **Below zero it is the library's level equation** (`CompleteReturn.levelEquation_eq`). -/
theorem levelEq_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) {s : ℝ} (hs : s < 0) :
    levelEq h k e s = RestEnergy.levelEquation s := by
  rw [levelEq, direct_eq hhk, toFarEnd_eq hhk, (response_eq hhk hs).1, CompleteReturn.levelEquation_eq]

/-- **The level is an eigenvalue of the turn coupled to its own field** (`CompleteReturn.coupled_eigen_iff`): below
zero, the turn with the amplitude `η` and its field `ζ` solve the coupled equations exactly at a root of the level
equation. -/
theorem levelEq_coupled (h k : Fin 5) (e : ZMod 2) {s : ℝ} (hs : s < 0) :
    (∃ η : ℝ, ∃ ζ : Vtx → ℝ, (η ≠ 0 ∨ ζ ≠ 0) ∧
        direct h k e * η + toFarEnd h k e * (turnSource h k ⬝ᵥ ζ) = s * η ∧
        (toFarEnd h k e * η) • turnSource h k + fieldOp *ᵥ ζ = s • ζ) ↔
      levelEq h k e s = 0 :=
  CompleteReturn.coupled_eigen_iff fieldOp (turnSource h k) (direct h k e) (toFarEnd h k e) s
    (isUnit_det_fieldOp_sub hs)

/-- **Exactly one negative root.** -/
theorem levelEq_unique {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : ∃! s : ℝ, s < 0 ∧ levelEq h k e s = 0 := by
  obtain ⟨c, ⟨hc, hc0⟩, huniq⟩ := RestEnergy.level_unique
  refine ⟨c, ⟨hc, by rw [levelEq_eq hhk e hc]; exact hc0⟩, fun y hy => huniq y ⟨hy.1, ?_⟩⟩
  rw [← levelEq_eq hhk e hy.1]
  exact hy.2

/-- **The level**: the negative root of the equation of the level. -/
def level (h k : Fin 5) (hhk : h ≠ k) (e : ZMod 2) : ℝ := Classical.choose (levelEq_unique hhk e).exists

theorem level_neg {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : level h k hhk e < 0 :=
  (Classical.choose_spec (levelEq_unique hhk e).exists).1

theorem level_root {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : levelEq h k e (level h k hhk e) = 0 :=
  (Classical.choose_spec (levelEq_unique hhk e).exists).2

/-- **The level is the library's level.** -/
theorem level_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) : level h k hhk e = RestEnergy.level := by
  have hr : RestEnergy.levelEquation (level h k hhk e) = 0 := by
    rw [← levelEq_eq hhk e (level_neg hhk e)]
    exact level_root hhk e
  exact RestEnergy.level_unique.unique ⟨level_neg hhk e, hr⟩ ⟨RestEnergy.level_neg, RestEnergy.level_root⟩

/-- `-4.17099052567125e-5 < s* < -4.17099052567124e-5` (`RestEnergy.level_enclosure`). -/
theorem level_enclosure {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    (-4.17099052567125e-5 : ℝ) < level h k hhk e ∧ level h k hhk e < -4.17099052567124e-5 := by
  rw [level_eq hhk e]
  exact RestEnergy.level_enclosure

/-! ## 9. The ratio of the rest energies -/

/-- **The ratio of the rest energies**: the mean count of a return, the share of one label times the closed loops,
and the level. -/
def restRatio (h k : Fin 5) (hhk : h ≠ k) (e : ZMod 2) : ℝ :=
  (meanCount h k hhk : ℝ) + (labelShare h k hhk : ℝ) * loops h k e + level h k hhk e

/-- **The ratio is the library's `restEnergyRatio`.** -/
theorem restRatio_eq {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    restRatio h k hhk e = RestEnergy.restEnergyRatio := by
  rw [restRatio, labelShare_mul_loops hhk e, level_eq hhk e, meanCount_eq hhk, RestEnergy.restEnergyRatio]
  norm_num

/-- **Its values**: `1836 + (1/6) ln (5/2) + s*`. -/
theorem restRatio_values {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    restRatio h k hhk e = 1836 + (1 / 6) * Real.log (5 / 2) + level h k hhk e := by
  rw [restRatio, meanCount_eq hhk, labelShare_eq hhk, loops_eq hhk]
  norm_num

/-- **`1836.152673412073 < R < 1836.152673412075`** (`RestEnergy.restEnergyRatio_enclosure`). -/
theorem restRatio_enclosure {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    (1836.152673412073 : ℝ) < restRatio h k hhk e ∧ restRatio h k hhk e < 1836.152673412075 := by
  rw [restRatio_eq hhk e]
  exact RestEnergy.restEnergyRatio_enclosure

/-- **The ratio is the mean reading of a first return** to the turn of the source (`Reading.mean_readY`). -/
theorem restRatio_mean {h k : Fin 5} (hhk : h ≠ k) (e : ZMod 2) :
    ∫ ω, Reading.readY e h k ω.1 ∂(Reading.returnPMF h k hhk).toMeasure = restRatio h k hhk e := by
  rw [restRatio_eq hhk e]
  exact (Reading.mean_readY e h k hhk).2

end

end ClosedDescription.RestRatio
