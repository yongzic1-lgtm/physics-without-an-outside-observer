import Mathlib
import Problem.System
import Problem.Charges
import Problem.Returns
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Return.CompleteReturn
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.Ends.Reference
import ClosedDescription.Unit.EarlierRecord
import ClosedDescription.Return.Reading
import ClosedDescription.Turns.WalkNumbers
import ClosedDescription.History.Recurrence
import ClosedDescription.Laws.Motion
import ClosedDescription.Ends.Markings
import ClosedDescription.Ends.EndpointWeights

/-!
# The numbers of the reading and the charges, tied to what derives them

Several definitions of the library write into their bodies a number that the library derives elsewhere
from a construction. For each such definition this file proves that it equals its own body with the
constructed quantity in the place of the number; a different number would make the equation false.

* **The share of the endpoint**, `4/24 = 1/6`: of the transitions that start in the reference of a turn,
  those that end in it (`EarlierRecord.endpoint_share`). It replaces the `1/6` of the logarithm of the
  transmission and, as `24/4`, the divisor `6` of the closed returns in the reading of a first return and
  in the phase emitted at the origin. At the reference turn of the reading the two sets are those of
  `CompleteReturn.card_turns_from_source` and `card_turns_within_source` (`share_sets_eq`).
* **`ln (5/2)`** is the mean of the closed returns at the recorded endpoint (`mean_readX`); `5/2` is
  `det (1 - B_C)⁻¹`; and `ln (5/2) = ∑ t^m/m` with `t` what stays at the junction of five lines.
* **The level equation**: `5/38` is the weight of a label, `-(5/2) Φ(1)`; its exponents are the numbers of
  distinct labels that close the direct return (five) and, twice, the passage to the other endpoint of the
  turn (three), by `CompleteReturn.reached`.
* **The signed readings `Z₅`, `Z₃₃`**: `6 = 24/4` is the number of the orders of five distinct labels with
  the closing departure (`Reading.sum_S5`), `36` the number of the words whose two triples permute the
  complementary lines (`Reading.card_S33`), `2/25` what passes at the junction over the number of lines.
* **The weights `c_m` of the closed returns**: what stays at the junction, to the power `m`, over the
  probability that the first `m` arrivals at the origin lie on the complementary lines.
* **The normalized signed kernel `B_C`**: `1/5` is the signed first return between two lines, `-1/95`, in
  units of the signed first return `Φ(1) = -1/19`.
* **The kernel of the signed returns by first and last line** (`EndpointWeights.lineKernel`): its two rational
  functions are, for `|z| ≤ 1/4`, the sums of the library's series `Φeq + Φne` and `Φeq - Φne/4` of the
  signed first returns whose last line is (`Φeq`) or is not (`Φne`) their first.
* **The charges `0, 1, -1/3`** of `h`, `k` and the three other lines (in `Markings.chargeOp`,
  `Motion.charge`, `Recurrence.lineCharge`, six times in `EndpointWeights.sixLineCharge`, and in
  `Problem.Charges.sixQ`) are the entries of `Markings.Qline` (up to `i` the generator of `R₂`,
  `Markings.ZQ_eq`), read through a renaming of the lines that carries `h, k` to its lines `0, 1`.

Thing: the definitions of the library that write these numbers.
Unknown: for each, the constructed quantity whose value the number is.
Uses: `EarlierRecord.endpoint_share`; `Reference.reference`, `Reference.originTurn`, `Reference.reference_originTurn`; `RestEnergy.transmissionLog`, `RestEnergy.sourceArrivals`, `RestEnergy.Turn`, `RestEnergy.levelEquation`, `RestEnergy.response`, `RestEnergy.returnWeight_eq`; `CompleteReturn.det_one_sub_complementKernel`, `CompleteReturn.transmissionLog_eq_closed_returns`, `CompleteReturn.complementKernel`, `CompleteReturn.reached`, `CompleteReturn.reached_eq_empty_iff`, `CompleteReturn.reached_eq_pair_iff`, `CompleteReturn.card_compl_pair`; `Problem.System.Phiz`, `Problem.System.Phi_one`; `CompleteReturn.signedReturn`, `CompleteReturn.signedReturn_eq`; the definitions `Reading.readY`, `Reading.emittedRead`, `Reading.readX`, `Reading.readZ5`, `Reading.readZ33`, `Reading.cW`, `Reading.returnPMF`, and `Reading.wordSum_readX`, `Reading.readX_nonneg`, `Reading.integral_return_of_nonneg`, `Reading.sum_S5`, `Reading.card_S33`, `Reading.wordSum_hInd`, `Reading.cW_mul_prob`; `Step.junction`, `WalkNumbers.norm_junction_five_ne`, `WalkNumbers.norm_junction_five_self`, `WalkNumbers.card_univ_five`; `EndpointWeights.lineKernel`, `EndpointWeights.Pline`, `EndpointWeights.Qline`; `RepeatedReturns.Phieq`, `RepeatedReturns.Phine`, `RepeatedReturns.Phieq_add_Phine`, `RepeatedReturns.Phi_value`, `RepeatedReturns.Phine_value`, `RepeatedReturns.PhineC`, `RepeatedReturns.coeff_Phine_abs`, `RepeatedReturns.hasSum_coeff_of_abs_le`; `Problem.Returns.Phi`, `Problem.System.PhiC`; `Markings.Qline`, `Markings.chargeOp`, `Markings.numberOp`, `Markings.complLines_eq`, `Markings.ketS`, `Markings.charge_eigen`; `Motion.charge`; `Recurrence.lineCharge`; `EndpointWeights.sixLineCharge`; `Problem.Charges.sixQ`; `Reference.exists_perm_pair`; Mathlib.
Gives: `share_eq`, `inv_share_eq`, `share_sets_eq`; `transmissionLog_eq_share`, `readY_eq_share`, `emittedRead_eq_share`; `mean_readX`, `transmissionLog_eq_mean`, `transmissionLog_eq_det`, `transmissionLog_eq_closedReturns`; `returnWeight_value`, `card_direct_labels`, `card_passage_labels`, `levelEquation_eq_labels`; `orders_five`, `readZ5_eq_counts`, `readZ33_eq_counts`; `closedReturn_prob`, `cW_eq_junction`, `cW_eq_factors`; `complementKernel_eq_signed`; `den_ne_zero`, `lineKernel_eq_returns`; `exists_renaming`, `qline_diag`, `qline_renamed`, `chargeOp_eq_qline`, `charge_eq_qline`, `lineCharge_eq_qline`, `sixLineCharge_eq_qline`, `sixQ_eq_sum`, `sixQ_eq_qline`, `charge_eigen_qline`.
-/

namespace ClosedDescription.ReadingNumbers

open Problem.Graph (Vtx vEmpty)

noncomputable section

/-! ## The share of the endpoint -/

/-- **The share of the endpoint**: of the transitions that start in the reference of a turn, the share
that ends in it, `4/24 = 1/6`. -/
theorem share_eq (r : RestEnergy.Turn) :
    ((Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ) /
      ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) =
      1 / 6 := by
  obtain ⟨h24, h4, -⟩ := EarlierRecord.endpoint_share r
  rw [h24, h4]
  norm_num

/-- Its inverse, `24/4 = 6`. -/
theorem inv_share_eq (r : RestEnergy.Turn) :
    ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) /
      ((Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ) = 6 := by
  obtain ⟨h24, h4, -⟩ := EarlierRecord.endpoint_share r
  rw [h24, h4]
  norm_num

/-- At the reference turn of the reading (at the origin, arriving along `k` and leaving along `h`) the
two sets of transitions are the sets counted by `CompleteReturn.card_turns_from_source` and
`CompleteReturn.card_turns_within_source`: the reference is the set of the source arrivals. -/
theorem share_sets_eq (k h : Fin 5) (hkh : h ≠ k) :
    (Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ Reference.reference (Reference.originTurn k h hkh)) =
      (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ RestEnergy.sourceArrivals h) ∧
    (Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ Reference.reference (Reference.originTurn k h hkh) ∧
          τ.target ∈ Reference.reference (Reference.originTurn k h hkh)) =
      (Finset.univ.filter fun τ : RestEnergy.Turn =>
        τ.1.1 ∈ RestEnergy.sourceArrivals h ∧ τ.target ∈ RestEnergy.sourceArrivals h) := by
  rw [Reference.reference_originTurn]
  exact ⟨rfl, rfl⟩

/-- **The logarithm of the transmission at the recorded endpoint**: the share of the endpoint in the place
of the written `1/6`. -/
theorem transmissionLog_eq_share (r : RestEnergy.Turn) :
    RestEnergy.transmissionLog =
      ((Finset.univ.filter fun τ : RestEnergy.Turn =>
          τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ) /
        ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) *
        Real.log (5 / 2) := by
  rw [share_eq r, RestEnergy.transmissionLog]

/-- **The reading of a first return**: the inverse share of the endpoint in the place of the written
divisor `6` of the closed returns. -/
theorem readY_eq_share (r : RestEnergy.Turn) (e : ZMod 2) (h k : Fin 5) (l : List Reading.Exc) :
    Reading.readY e h k l =
      (Reading.detectionsOf h l : ℝ) +
        Reading.readX h k l /
          (((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) /
            ((Finset.univ.filter fun τ : RestEnergy.Turn =>
              τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ)) +
        Reading.readZ5 e l - RestEnergy.response RestEnergy.level * Reading.readZ33 e h k l := by
  rw [inv_share_eq r, Reading.readY]

/-- **The phase emitted at a joint outcome on a first return**: the same inverse share in the place of
the written divisor `6`. -/
theorem emittedRead_eq_share (r : RestEnergy.Turn) (e : ZMod 2) (h k : Fin 5) (x : Vtx)
    (l : List Reading.Exc) :
    Reading.emittedRead e h k x l =
      (Reading.emittedTurns h x l : ℝ) +
        (if x = vEmpty then
          Reading.readX h k l /
              (((Finset.univ.filter fun τ : RestEnergy.Turn =>
                  τ.1.1 ∈ Reference.reference r).card : ℝ) /
                ((Finset.univ.filter fun τ : RestEnergy.Turn =>
                  τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ)) +
            Reading.readZ5 e l - RestEnergy.response RestEnergy.level * Reading.readZ33 e h k l
        else 0) := by
  rw [inv_share_eq r, Reading.emittedRead]

/-! ## The logarithm of the transmission -/

/-- **The mean of the closed returns at the recorded endpoint** over the first returns: `E X = ln (5/2)`. -/
theorem mean_readX (h k : Fin 5) (hk : h ≠ k) :
    ∫ ω, Reading.readX h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure = Real.log (5 / 2) :=
  (Reading.integral_return_of_nonneg h k hk (Reading.readX h k) (Reading.readX_nonneg h k)
    (Real.log (5 / 2)) (Real.log_nonneg (by norm_num)) (Reading.wordSum_readX h k hk)).2

/-- **The logarithm of the transmission, both numbers tied**: the share of the endpoint in the place of
`1/6`, the mean of the closed returns in the place of `ln (5/2)`. -/
theorem transmissionLog_eq_mean (r : RestEnergy.Turn) (h k : Fin 5) (hk : h ≠ k) :
    RestEnergy.transmissionLog =
      ((Finset.univ.filter fun τ : RestEnergy.Turn =>
          τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ) /
        ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) *
        ∫ ω, Reading.readX h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure := by
  rw [share_eq r, mean_readX h k hk, RestEnergy.transmissionLog]

/-- `5/2` is the inverse of the determinant `det (1 - B_C) = 2/5` of the normalized signed kernel on the
three complementary lines. -/
theorem transmissionLog_eq_det (r : RestEnergy.Turn) :
    RestEnergy.transmissionLog =
      ((Finset.univ.filter fun τ : RestEnergy.Turn =>
          τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ) /
        ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) *
        Real.log ((((1 - CompleteReturn.complementKernel).det : ℚ) : ℝ)⁻¹) := by
  rw [share_eq r, CompleteReturn.det_one_sub_complementKernel, RestEnergy.transmissionLog]
  norm_num

/-- `ln (5/2)` as the closed returns `∑ t^m / m`, with `t` what stays at the junction of five lines (`3/5`),
and the share of the endpoint in the place of `4/24`. -/
theorem transmissionLog_eq_closedReturns (r : RestEnergy.Turn) {Ω : PairState 4}
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) (i : Fin (Finset.univ : Finset (Fin 5)).card) :
    RestEnergy.transmissionLog =
      ((Finset.univ.filter fun τ : RestEnergy.Turn =>
          τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ) /
        ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) *
        ∑' m : ℕ, ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ (m + 1) / ((m : ℝ) + 1) := by
  rw [share_eq r, WalkNumbers.norm_junction_five_self hrec hmin hγ hu1 hU i,
    CompleteReturn.transmissionLog_eq_closed_returns]
  norm_num


/-! ## The level equation -/

/-- The weight of a label, `RestEnergy.returnWeight`, as `RestEnergy.returnWeight_eq` gives it:
`-(5/2) Φ(1) = 5/38`. -/
theorem returnWeight_value : -(5 / 2 : ℝ) * Problem.System.Phiz 1 = 5 / 38 := by
  rw [← RestEnergy.returnWeight_eq, RestEnergy.returnWeight]
  norm_num

/-- Distinct labels that lead from the origin back to it, at least one: all five. -/
theorem card_direct_labels (U : Finset (Fin 5)) (hU : U.Nonempty)
    (h0 : CompleteReturn.reached U = ∅) : U.card = 5 := by
  rcases (CompleteReturn.reached_eq_empty_iff U).1 h0 with e | e
  · exact absurd e hU.ne_empty
  · rw [e, Finset.card_univ, Fintype.card_fin]

/-- Distinct labels other than `h, k` that lead to the other endpoint `{h, k}` of the turn: the three
complementary ones. -/
theorem card_passage_labels (h k : Fin 5) (hk : h ≠ k) (V : Finset (Fin 5)) (hV : V ≠ {h, k})
    (hF : CompleteReturn.reached V = {h, k}) : V.card = 3 := by
  rcases (CompleteReturn.reached_eq_pair_iff h k hk V).1 hF with e | e
  · exact absurd e hV
  · rw [e]
    exact CompleteReturn.card_compl_pair h k hk

/-- **The level equation**: the weight of a label in the place of the written `5/38`, the number of the
labels of the direct return (all five) and twice the number of the labels of the passage to the other
endpoint (the three complementary ones) in the place of the exponents `5` and `6`. -/
theorem levelEquation_eq_labels (h k : Fin 5) (hk : h ≠ k) (U V : Finset (Fin 5)) (hU : U.Nonempty)
    (hU0 : CompleteReturn.reached U = ∅) (hV : V ≠ {h, k}) (hVF : CompleteReturn.reached V = {h, k})
    (s : ℝ) :
    RestEnergy.levelEquation s =
      s + (-(5 / 2) * Problem.System.Phiz 1) ^ U.card +
        (-(5 / 2) * Problem.System.Phiz 1) ^ (2 * V.card) * RestEnergy.response s := by
  have h6 : 2 * V.card = 6 := by
    have h3 := card_passage_labels h k hk V hV hVF
    omega
  rw [returnWeight_value, card_direct_labels U hU hU0, h6, RestEnergy.levelEquation]

/-! ## The signed readings of the turn and of its field -/

/-- The words of five distinct arrival labels with their weights: `24/4 = 6`, the orders of the four
labels before `k`, each with the closing departure along `h`. -/
theorem orders_five (h k : Fin 5) (hk : h ≠ k) :
    (∑ qs ∈ Reading.S5, (Reading.wv true h k qs : ℝ)) / 4 ^ 5 = 6 := by
  rw [Reading.sum_S5 h k hk]
  norm_num

/-- **The signed reading of the turn**: the orders of the five labels in the place of the written `6`,
what passes at the junction of five lines over the number of the lines in the place of `2/25`. -/
theorem readZ5_eq_counts {Ω : PairState 4} (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ}
    (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ Finset.univ u)
    {i j : Fin (Finset.univ : Finset (Fin 5)).card} (hij : i ≠ j) (h k : Fin 5) (hk : h ≠ k)
    (e : ZMod 2) (l : List Reading.Exc) :
    Reading.readZ5 e l =
      (Reading.sig5 e l : ℝ) /
        ((∑ qs ∈ Reading.S5, (Reading.wv true h k qs : ℝ)) / 4 ^ 5 *
          (‖Step.junction Ω hγ Finset.univ u hu1 i j‖ /
            ((Finset.univ : Finset (Fin 5)).card : ℝ)) ^ 5) := by
  rw [orders_five h k hk, WalkNumbers.norm_junction_five_ne hrec hmin hγ hu1 hU hij,
    WalkNumbers.card_univ_five, Reading.readZ5]
  norm_num

/-- **The signed reading of the field**: the number of the words whose two triples permute the three
complementary lines in the place of the written `36`, what passes at the junction of five lines over the
number of the lines in the place of `2/25`. -/
theorem readZ33_eq_counts {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) {i j : Fin (Finset.univ : Finset (Fin 5)).card}
    (hij : i ≠ j) (h k : Fin 5) (hk : h ≠ k) (e : ZMod 2) (l : List Reading.Exc) :
    Reading.readZ33 e h k l =
      (Reading.sig33 e h k l : ℝ) /
        (((Reading.S33 h k).card : ℝ) *
          (‖Step.junction Ω hγ Finset.univ u hu1 i j‖ /
            ((Finset.univ : Finset (Fin 5)).card : ℝ)) ^ 6) := by
  rw [Reading.card_S33 h k hk, WalkNumbers.norm_junction_five_ne hrec hmin hγ hu1 hU hij,
    WalkNumbers.card_univ_five, Reading.readZ33]
  norm_num

/-! ## The weights of the closed returns -/

/-- The probability of a closed return of `m + 1` arrivals on the three lines other than `h` and `k`, as a
real number: `(75/121) (73/121)^m`. -/
theorem closedReturn_prob (h k : Fin 5) (hk : h ≠ k) (m : ℕ) :
    (Reading.wordSum h k (Reading.hInd h k (m + 1))).toReal = 75 / 121 * (73 / 121) ^ m := by
  rw [Reading.wordSum_hInd h k hk m, ENNReal.toReal_ofReal (by positivity)]

/-- **The weight of the closed returns of `m + 1` arrivals**: what stays at the junction of five lines to
the power `m + 1`, over the probability of such a closed return. -/
theorem cW_eq_junction {Ω : PairState 4} (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ}
    (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ Finset.univ u)
    (i : Fin (Finset.univ : Finset (Fin 5)).card) (h k : Fin 5) (hk : h ≠ k) (m : ℕ) :
    Reading.cW (m + 1) =
      ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ (m + 1) /
        (Reading.wordSum h k (Reading.hInd h k (m + 1))).toReal := by
  rw [closedReturn_prob h k hk m, WalkNumbers.norm_junction_five_self hrec hmin hγ hu1 hU i,
    eq_div_iff (by positivity)]
  exact Reading.cW_mul_prob m

/-- The weights of the closed returns, number by number: `121/125` is what stays at the junction over the
probability of one arrival on the complementary lines, `363/365` what stays over the probability of one
more. -/
theorem cW_eq_factors {Ω : PairState 4} (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ}
    (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ Finset.univ u)
    (i : Fin (Finset.univ : Finset (Fin 5)).card) (h k : Fin 5) (hk : h ≠ k) (m : ℕ) :
    Reading.cW m =
      ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ /
          (Reading.wordSum h k (Reading.hInd h k 1)).toReal *
        (‖Step.junction Ω hγ Finset.univ u hu1 i i‖ /
          ((Reading.wordSum h k (Reading.hInd h k 2)).toReal /
            (Reading.wordSum h k (Reading.hInd h k 1)).toReal)) ^ (m - 1) := by
  have h1 : (Reading.wordSum h k (Reading.hInd h k 1)).toReal = 75 / 121 := by
    have e := closedReturn_prob h k hk 0
    norm_num at e
    exact e
  have h2 : (Reading.wordSum h k (Reading.hInd h k 2)).toReal = 75 / 121 * (73 / 121) := by
    have e := closedReturn_prob h k hk 1
    norm_num at e
    rw [e]
    norm_num
  rw [h1, h2, WalkNumbers.norm_junction_five_self hrec hmin hγ hu1 hU i, Reading.cW]
  norm_num


/-! ## The normalized signed kernel on the three complementary lines -/

/-- **The normalized signed kernel**: in each entry the signed first return between two of the lines,
in units of the signed first return `Φ(1)`, in the place of the written `1/5`; read over the reals. -/
theorem complementKernel_eq_signed (e : ZMod 2) (c : Fin 3 → Fin 5) :
    CompleteReturn.complementKernel.map (fun x : ℚ => (x : ℝ)) =
      Matrix.of fun i j => CompleteReturn.signedReturn e (c i) (c j) / Problem.System.Phiz 1 := by
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, CompleteReturn.signedReturn_eq, Problem.System.Phi_one]
  simp only [CompleteReturn.complementKernel, Matrix.of_apply]
  norm_num

/-! ## The kernel of the signed returns by first and last line -/

/-- `16 + 3z²` and `64 + 8z² + 3z⁴` do not vanish for `|z| ≤ 1/4`. -/
theorem den_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    (16 + 3 * z ^ 2 : ℂ) ≠ 0 ∧ (64 + 8 * z ^ 2 + 3 * z ^ 4 : ℂ) ≠ 0 := by
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have h2 : ‖z ^ 2‖ ≤ 1 / 16 := by
    rw [norm_pow]
    nlinarith
  have h4 : ‖z ^ 4‖ ≤ 1 / 256 := by
    rw [norm_pow, show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring]
    have hy : ‖z‖ ^ 2 ≤ 1 / 16 := by nlinarith
    have hy0 : 0 ≤ ‖z‖ ^ 2 := by positivity
    nlinarith
  constructor
  · intro h0
    have e : (16 : ℂ) = -(3 * z ^ 2) := by linear_combination h0
    have hn16 := congrArg norm e
    rw [norm_neg, norm_mul] at hn16
    have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h16, h3] at hn16
    linarith
  · intro h0
    have e : (64 : ℂ) = -(8 * z ^ 2 + 3 * z ^ 4) := by linear_combination h0
    have hle : ‖(64 : ℂ)‖ ≤ 8 * ‖z ^ 2‖ + 3 * ‖z ^ 4‖ := by
      rw [e, norm_neg]
      calc ‖8 * z ^ 2 + 3 * z ^ 4‖ ≤ ‖8 * z ^ 2‖ + ‖3 * z ^ 4‖ := norm_add_le _ _
        _ = 8 * ‖z ^ 2‖ + 3 * ‖z ^ 4‖ := by
          rw [norm_mul, norm_mul]
          norm_num
    have h64 : ‖(64 : ℂ)‖ = 64 := by norm_num
    rw [h64] at hle
    linarith

/-- **The kernel of the signed returns by first and last line**: for `|z| ≤ 1/4`, the series of the signed
first returns, `Φeq + Φne` (all last lines), in the place of `-z⁴/(16 + 3z²)`, and the series `Φeq - Φne/4`
(the last line the first, less one of the four other last lines) in the place of
`z⁴(1 - z²)/(64 + 8z² + 3z⁴)`. -/
theorem lineKernel_eq_returns (e : ZMod 2) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    EndpointWeights.lineKernel z =
      (∑' n, ((PowerSeries.coeff n (RepeatedReturns.Phieq e) +
          PowerSeries.coeff n (RepeatedReturns.Phine e) : ℚ) : ℂ) * z ^ n) •
          EndpointWeights.Pline.map (fun q : ℚ => (q : ℂ)) +
        (∑' n, ((PowerSeries.coeff n (RepeatedReturns.Phieq e) -
          PowerSeries.coeff n (RepeatedReturns.Phine e) / 4 : ℚ) : ℂ) * z ^ n) •
          EndpointWeights.Qline.map (fun q : ℚ => (q : ℂ)) := by
  obtain ⟨h16, h64⟩ := den_ne_zero hz
  have hz1 : ‖z‖ ≤ 1 := le_trans hz (by norm_num)
  have hA : HasSum (fun n => ((PowerSeries.coeff n (RepeatedReturns.Phieq e) +
      PowerSeries.coeff n (RepeatedReturns.Phine e) : ℚ) : ℂ) * z ^ n) (Problem.System.PhiC z) := by
    have hf : (fun n => ((PowerSeries.coeff n (RepeatedReturns.Phieq e) +
        PowerSeries.coeff n (RepeatedReturns.Phine e) : ℚ) : ℂ) * z ^ n) =
        fun n => ((PowerSeries.coeff n (Problem.Returns.Phi e) : ℚ) : ℂ) * z ^ n := by
      funext n
      rw [← RepeatedReturns.Phieq_add_Phine e, map_add]
    rw [hf]
    exact RepeatedReturns.Phi_value e hz1
  have hN : HasSum (fun n => ((PowerSeries.coeff n (RepeatedReturns.Phine e) : ℚ) : ℂ) * z ^ n)
      (RepeatedReturns.PhineC z) := by
    have h := RepeatedReturns.hasSum_coeff_of_abs_le
      (fun l => PowerSeries.coeff l (RepeatedReturns.Phine e)) (RepeatedReturns.coeff_Phine_abs e) hz
    have hv := RepeatedReturns.Phine_value e h (mul_ne_zero h16 h64)
    rw [hv] at h
    exact h
  have hB : HasSum (fun n => ((PowerSeries.coeff n (RepeatedReturns.Phieq e) -
      PowerSeries.coeff n (RepeatedReturns.Phine e) / 4 : ℚ) : ℂ) * z ^ n)
      (Problem.System.PhiC z - 5 / 4 * RepeatedReturns.PhineC z) := by
    have hf : (fun n => ((PowerSeries.coeff n (RepeatedReturns.Phieq e) -
        PowerSeries.coeff n (RepeatedReturns.Phine e) / 4 : ℚ) : ℂ) * z ^ n) =
        fun n => ((PowerSeries.coeff n (RepeatedReturns.Phieq e) +
          PowerSeries.coeff n (RepeatedReturns.Phine e) : ℚ) : ℂ) * z ^ n -
          5 / 4 * (((PowerSeries.coeff n (RepeatedReturns.Phine e) : ℚ) : ℂ) * z ^ n) := by
      funext n
      push_cast
      ring
    rw [hf]
    exact hA.sub (hN.mul_left (5 / 4))
  have ha : -z ^ 4 / (16 + 3 * z ^ 2) = Problem.System.PhiC z := rfl
  have hb : z ^ 4 * (1 - z ^ 2) / (64 + 8 * z ^ 2 + 3 * z ^ 4) =
      Problem.System.PhiC z - 5 / 4 * RepeatedReturns.PhineC z := by
    rw [Problem.System.PhiC, RepeatedReturns.PhineC,
      ← mul_div_mul_left (z ^ 4 * (1 - z ^ 2)) (64 + 8 * z ^ 2 + 3 * z ^ 4) h16,
      ← mul_div_mul_right (-z ^ 4) (16 + 3 * z ^ 2) h64]
    ring
  rw [hA.tsum_eq, hB.tsum_eq, EndpointWeights.lineKernel, ha, hb]

/-! ## The charges of the lines -/

/-- A renaming of the lines that carries `h` to the line `0` and `k` to the line `1` of
`Markings.Qline`. -/
theorem exists_renaming (h k : Fin 5) (hk : h ≠ k) :
    ∃ σ : Equiv.Perm (Fin 5), σ h = 0 ∧ σ k = 1 :=
  Reference.exists_perm_pair h k 0 1 (Ne.symm hk) (by decide)

/-- The diagonal of `Markings.Qline`. -/
theorem qline_diag (t : Fin 5) :
    Markings.Qline t t = if t = 0 then 0 else if t = 1 then 1 else -1 / 3 := by
  fin_cases t <;> simp [Markings.Qline]

/-- **`Markings.Qline` at the lines of a turn**: `0` on `h`, `1` on `k`, `-1/3` on the three others. -/
theorem qline_renamed (h k : Fin 5) (σ : Equiv.Perm (Fin 5)) (hσh : σ h = 0) (hσk : σ k = 1)
    (s : Fin 5) :
    Markings.Qline (σ s) (σ s) = if s = h then 0 else if s = k then 1 else -1 / 3 := by
  have e0 : σ s = 0 ↔ s = h := ⟨fun e => σ.injective (e.trans hσh.symm), fun e => e ▸ hσh⟩
  have e1 : σ s = 1 ↔ s = k := ⟨fun e => σ.injective (e.trans hσk.symm), fun e => e ▸ hσk⟩
  rw [qline_diag]
  simp only [e0, e1]

/-- **The charge on the joint vectors is `Markings.Qline`**: `Q = n̂_k - ⅓ Σ_{s ∈ C} n̂_s` is
`Σ_s Q_ss n̂_s` with the entries of `Qline` at the lines of the turn. -/
theorem chargeOp_eq_qline (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5)
    (σ : Equiv.Perm (Fin 5)) (hσh : σ h = 0) (hσk : σ k = 1) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Markings.chargeOp γ h k C = ∑ s, Markings.Qline (σ s) (σ s) • Markings.numberOp γ s C := by
  have hkh : k ≠ h := fun e => by
    have h1 := hσk
    rw [e, hσh] at h1
    exact absurd h1 (by decide)
  have hk : k ∈ Finset.univ.erase h := Finset.mem_erase.2 ⟨hkh, Finset.mem_univ k⟩
  have hC : ∀ s ∈ (Finset.univ.erase h).erase k,
      Markings.Qline (σ s) (σ s) • Markings.numberOp γ s C =
        (-1 / 3 : ℂ) • Markings.numberOp γ s C := by
    intro s hs
    have hsk : s ≠ k := Finset.ne_of_mem_erase hs
    have hsh : s ≠ h := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
    rw [qline_renamed h k σ hσh hσk s]
    simp [hsk, hsh]
  have eh : Markings.Qline (σ h) (σ h) = 0 := by
    rw [qline_renamed h k σ hσh hσk h]
    simp
  have ek : Markings.Qline (σ k) (σ k) = 1 := by
    rw [qline_renamed h k σ hσh hσk k]
    simp [hkh]
  rw [Markings.chargeOp, Markings.complLines_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ h),
    ← Finset.add_sum_erase _ _ hk, Finset.sum_congr rfl hC, ← Finset.smul_sum, eh, ek]
  module

/-- **The charges of the lines of `Motion` are `Markings.Qline`.** -/
theorem charge_eq_qline (h k : Fin 5) (σ : Equiv.Perm (Fin 5)) (hσh : σ h = 0) (hσk : σ k = 1) :
    (fun s => ((Motion.charge h k s : ℚ) : ℂ)) = fun s => Markings.Qline (σ s) (σ s) := by
  funext s
  rw [qline_renamed h k σ hσh hσk s, Motion.charge]
  split_ifs <;> norm_num

/-- **The charges of the lines of `Recurrence` are `Markings.Qline`.** -/
theorem lineCharge_eq_qline (h k : Fin 5) (σ : Equiv.Perm (Fin 5)) (hσh : σ h = 0) (hσk : σ k = 1) :
    (fun s => ((Recurrence.lineCharge h k s : ℝ) : ℂ)) = fun s => Markings.Qline (σ s) (σ s) := by
  funext s
  rw [qline_renamed h k σ hσh hσk s, Recurrence.lineCharge]
  split_ifs <;> norm_num

/-- **Six times the charges of the lines of `EndpointWeights` are six times `Markings.Qline`.** -/
theorem sixLineCharge_eq_qline (h k : Fin 5) (σ : Equiv.Perm (Fin 5)) (hσh : σ h = 0)
    (hσk : σ k = 1) :
    (fun t => ((EndpointWeights.sixLineCharge h k t : ℤ) : ℂ)) =
      fun t => 6 * Markings.Qline (σ t) (σ t) := by
  funext t
  rw [qline_renamed h k σ hσh hσk t, EndpointWeights.sixLineCharge]
  split_ifs <;> norm_num

/-- Six times the charge of a joint outcome by its labels, in whole numbers: `6Q = 2 Σ_{s ∈ S} 3 q_s`. -/
theorem sixQ_eq_sum : ∀ h k : Fin 5, h ≠ k → ∀ S : Finset (Fin 5),
    Problem.Charges.sixQ h k S = 2 * ∑ s ∈ S, (if s = h then 0 else if s = k then 3 else -1 : ℤ) := by
  decide +kernel

/-- **Six times the charge of a joint outcome is six times the sum of `Markings.Qline` over its
labels.** -/
theorem sixQ_eq_qline (h k : Fin 5) (σ : Equiv.Perm (Fin 5)) (hσh : σ h = 0) (hσk : σ k = 1)
    (S : Finset (Fin 5)) :
    ((Problem.Charges.sixQ h k S : ℤ) : ℂ) = 6 * ∑ s ∈ S, Markings.Qline (σ s) (σ s) := by
  have hhk : h ≠ k := fun e => by
    have h1 := hσk
    rw [← e, hσh] at h1
    exact absurd h1 (by decide)
  rw [sixQ_eq_sum h k hhk S]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [qline_renamed h k σ hσh hσk s]
  split_ifs <;> norm_num

/-- The charge on `|S⟩`, read with `Markings.Qline`: the sum of `Qline` over the labels of `S`. -/
theorem charge_eigen_qline {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame J γ) (h k : Fin 5) (σ : Equiv.Perm (Fin 5)) (hσh : σ h = 0) (hσk : σ k = 1)
    (S : Finset (Fin 5)) (hS : Even S.card) :
    Markings.chargeOp γ h k (Markings.ketS J γ S) =
      (∑ s ∈ S, Markings.Qline (σ s) (σ s)) • Markings.ketS J γ S := by
  rw [(Markings.charge_eigen hγ h k S hS).1, sixQ_eq_qline h k σ hσh hσk S]
  congr 1
  ring

end

end ClosedDescription.ReadingNumbers
