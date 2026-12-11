import Mathlib
import Problem.System
import ClosedDescription.Return.RestEnergy
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Strengths
import ClosedDescription.History.Recurrence
import ClosedDescription.Ends.Markings
import ClosedDescription.Ends.Frames
import ClosedDescription.Turns.WalkNumbers

/-!
# The marks and the rate, tied to what derives them

Several definitions of the library write into their bodies numbers that the library derives elsewhere:
the five marks `0, 1, 2, 3, 19` and the spans of their ten pairs, the divisor `4` of the rate per quarter
turn, the counts `10` and `3` of the overlap, the divisor `4` of the weight of a step in the repeated
returns, and the mean interval `296` of the source's own history. This file proves, for each such
definition, that the definition equals its own body with the constructed quantity written in the place of
the number. A different number in the body would make the equation false.

* **The marks.** The ten distances among `0, 1, 2, 3, x` add up to `5 · 16` exactly for `x = 19` and
  `x = -16` (`Recurrence.separations_sum`); among the natural numbers only `19` solves the equation, `-16`
  being the reversed orientation (`fifthMark_iff`, `existsUnique_fifthMark`). The marks `Recurrence.markN`
  are `0, 1, 2, 3` and the solution, in the form of the sum, of the mean (`Problem.System.P13_marks`), and
  with the mean length of a first return in the place of `16` in the equation itself
  (`markN_eq_solution`, `markN_eq_solution_mean`, `markN_eq_solution_meanSteps`). Over the reals the fifth
  mark is the fourth plus the mean length `Σ n f_n` of a first return (`Recurrence.hasSum_steps_one`;
  `markN_eq_meanSteps`). The first four marks have the values of the exponents `d` of the phase `c^d` that
  a step carries in the frames of the four markings at a turn (`Frames.turnMarking_rank`,
  `Frames.frame_weight`; `markN_eq_frameRanks`, `markN_eq_frameRanks_meanSteps`).
* **The spans.** The spans of the ten pairs and the polynomial of the ten pair weights are the separations
  of the solved marks (`spans_eq_solution`, `spans_eq_separations`, `spanSum_eq_solution`,
  `spanSum_eq_pairs`; through `Recurrence.separations_eq_spans` and `Recurrence.sum_pairs_eq_spans`).
* **The rate per quarter turn.** The insertion of one marked step into the walk is the probability of a
  step, the nonzero entry of the walk on the transitions (`Recurrence.step_insertion`;
  `stepInsertion_eq_turnWalk`). The weight `ν/4` of a held outcome for each quarter turn divides
  the rate by the inverse of that probability: in the held amplitudes, in the two sums `Z₊`, `Z₋` and in
  the normalized weights (`heldRight_eq_turnWalk` to `pMinus_eq_turnWalk`).
* **The overlap.** Its `10` is the number of the two-line outcomes (`Recurrence.card_pairsLT`), its `3`
  the number of the lines of the retained volume at a turn (`Recurrence.card_Lines3`), its `4` the
  inverse of the probability of a step (`overlap_eq_counts`).
* **The weight of a step in the repeated returns.** In the frame of one marked line (`d = 1`, the phase
  `c` with `c² = -1`) the stationary law gives the weight `u = c⁻¹/4` of a step
  (`Markings.sector_weight`), of modulus `1/4` (`norm_frameWeight`). Its inverse stands in the place of
  the divisor `4` of the repeated returns and of the moduli `ζ_j` (`repeatedReturns_eq_frameWeight`,
  `wordZeta_eq_frameWeight`), and so does the inverse of the probability of a step
  (`repeatedReturns_eq_turnWalk`, `wordZeta_eq_turnWalk`).
* **The source's own history.** The strength of the third sector is the one form at the history
  `Recurrence.historyLength` (`strengthTwo_eq_historyLength`), whose `296` is the mean interval to the next
  detecting transition (`Recurrence.mean_retained_return`; `strengthTwo_eq_meanInterval`).

Thing: the definitions of the library that write these numbers.
Unknown: for each, the constructed quantity whose value the number is.
Uses: `Recurrence.markN`, `Recurrence.separations_sum`, `Problem.System.dists`, `Problem.System.P13_marks`, `Recurrence.hasSum_steps_one`, `Recurrence.firstReturn`; `Markings.rankMod`, `Markings.liftLines`, `Markings.turnMarking`, `Frames.turnMarking_rank`; `RepeatedReturns.spans`, `RepeatedReturns.spanSum`, `Recurrence.separation`, `Recurrence.pairsLT`, `Recurrence.separations_eq_spans`, `Recurrence.sum_pairs_eq_spans`; `Recurrence.heldRight`, `Recurrence.heldLeft`, `Recurrence.Zplus`, `Recurrence.Zminus`, `Recurrence.pPlus`, `Recurrence.pMinus`, `Recurrence.step_insertion`, `RestEnergy.turnWalk`, `WalkNumbers.cast_turnWalk_of_target`, `WalkNumbers.inv_cast_turnWalk_of_target`; `RepeatedReturns.overlap`, `RepeatedReturns.stepWeight`, `Recurrence.card_pairsLT`, `Recurrence.Lines3`, `Recurrence.card_Lines3`; `RepeatedReturns.repeatedReturns`, `RepeatedReturns.weight`, `Recurrence.wordZeta`, `Markings.sector_weight`, `Frames.ne_zero_of_sq_eq_neg_one`; `Strengths.strengthTwo`, `Strengths.sectorStrength`, `Recurrence.historyLength`, `Recurrence.retainedTurns`, `WalkNumbers.historyLength_eq_meanInterval`; Mathlib (`HasSum.tsum_eq`, `norm_div`, `norm_inv`, `norm_pow`, `Complex.norm_real`).
Gives: `fifthMark_iff`, `existsUnique_fifthMark`; `markN_eq_solution`, `markN_eq_solution_mean`, `markN_eq_solution_meanSteps`, `markN_eq_meanSteps`, `frameRank_zero` to `frameRank_three`, `markN_eq_frameRanks`, `markN_eq_frameRanks_meanSteps`; `spans_eq_solution`, `spans_eq_separations`, `spanSum_eq_spans`, `spanSum_eq_solution`, `spanSum_eq_pairs`; `stepInsertion_eq_turnWalk`, `heldRight_eq_turnWalk`, `heldLeft_eq_turnWalk`, `Zplus_eq_turnWalk`, `Zminus_eq_turnWalk`, `pPlus_eq_turnWalk`, `pMinus_eq_turnWalk`; `overlap_eq_counts`; `norm_frameWeight`, `inv_norm_frameWeight`, `repeatedReturns_eq_frameWeight`, `repeatedReturns_eq_turnWalk`, `wordZeta_eq_frameWeight`, `wordZeta_eq_turnWalk`; `strengthTwo_eq_historyLength`, `strengthTwo_eq_meanInterval`.
-/

namespace ClosedDescription.MarkNumbers

noncomputable section

/-! ## The marks -/

/-- **The fifth mark solves the equation of the marks.** A natural number `n` makes the ten distances
among `0, 1, 2, 3, n` add up to `5 · 16` exactly when `n = 19`: of the two real solutions `19` and `-16`
the second is the reversed orientation. -/
theorem fifthMark_iff (n : ℕ) : (Problem.System.dists (n : ℝ)).sum = 5 * 16 ↔ n = 19 := by
  rw [Recurrence.separations_sum]
  constructor
  · rintro (h | h)
    · exact_mod_cast h
    · exfalso
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · rintro rfl
    left
    norm_num

/-- The solution exists and is unique among the natural numbers. -/
theorem existsUnique_fifthMark : ∃! n : ℕ, (Problem.System.dists (n : ℝ)).sum = 5 * 16 :=
  ⟨19, (fifthMark_iff 19).2 rfl, fun n hn => (fifthMark_iff n).1 hn⟩

/-- **The marks with the solved fifth mark**: the solution of the equation of the marks in the place of
the written `19`. -/
theorem markN_eq_solution (n : ℕ) (hn : (Problem.System.dists (n : ℝ)).sum = 5 * 16) :
    Recurrence.markN = ![0, 1, 2, 3, n] := by
  obtain rfl := (fifthMark_iff n).1 hn
  rfl

/-- The same, with the equation of the marks in the form of the mean of the ten distances. -/
theorem markN_eq_solution_mean (n : ℕ) (hn : (Problem.System.dists (n : ℝ)).sum / 10 = 16 / 2) :
    Recurrence.markN = ![0, 1, 2, 3, n] := by
  have h : (Problem.System.dists (n : ℝ)).sum = 5 * 16 := by linarith
  exact markN_eq_solution n h

/-- The same, with the mean length of a first return in the place of `16` in the equation of the
marks. -/
theorem markN_eq_solution_meanSteps (n : ℕ)
    (hn : (Problem.System.dists (n : ℝ)).sum = 5 * ∑' m : ℕ, (m : ℝ) * Recurrence.firstReturn m) :
    Recurrence.markN = ![0, 1, 2, 3, n] := by
  rw [Recurrence.hasSum_steps_one.tsum_eq] at hn
  exact markN_eq_solution n hn

/-- **The fifth mark is the fourth plus the mean length of a first return**, read over the reals. -/
theorem markN_eq_meanSteps :
    (fun i => (Recurrence.markN i : ℝ)) =
      ![0, 1, 2, 3, 3 + ∑' m : ℕ, (m : ℝ) * Recurrence.firstReturn m] := by
  rw [Recurrence.hasSum_steps_one.tsum_eq]
  funext i
  fin_cases i <;> norm_num [Recurrence.markN]

/-- The exponent of the phase in the frame of the marking `d = 0` at a turn. -/
theorem frameRank_zero (h k : Fin 5) (hhk : h ≠ k) :
    Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 0)).card = 0 :=
  Frames.turnMarking_rank h k hhk 0

/-- The exponent of the phase in the frame of the marking `d = 1` at a turn. -/
theorem frameRank_one (h k : Fin 5) (hhk : h ≠ k) :
    Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 1)).card = 1 :=
  Frames.turnMarking_rank h k hhk 1

/-- The exponent of the phase in the frame of the marking `d = 2` at a turn. -/
theorem frameRank_two (h k : Fin 5) (hhk : h ≠ k) :
    Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 2)).card = 2 :=
  Frames.turnMarking_rank h k hhk 2

/-- The exponent of the phase in the frame of the marking `d = 3` at a turn. -/
theorem frameRank_three (h k : Fin 5) (hhk : h ≠ k) :
    Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 3)).card = 3 :=
  Frames.turnMarking_rank h k hhk 3

/-- **The five marks as constructed quantities**: the exponents of the phase in the frames of the four
markings at a turn in the place of `0, 1, 2, 3`, the solution of the equation of the marks in the place of
`19`. -/
theorem markN_eq_frameRanks (h k : Fin 5) (hhk : h ≠ k) (n : ℕ)
    (hn : (Problem.System.dists (n : ℝ)).sum = 5 * 16) :
    Recurrence.markN =
      ![Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 0)).card,
        Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 1)).card,
        Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 2)).card,
        Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 3)).card, n] := by
  rw [frameRank_zero h k hhk, frameRank_one h k hhk, frameRank_two h k hhk, frameRank_three h k hhk]
  exact markN_eq_solution n hn

/-- The same over the reals, with the fourth exponent plus the mean length of a first return in the place
of the fifth mark. -/
theorem markN_eq_frameRanks_meanSteps (h k : Fin 5) (hhk : h ≠ k) :
    (fun i => (Recurrence.markN i : ℝ)) =
      ![(Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 0)).card : ℝ),
        (Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 1)).card : ℝ),
        (Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 2)).card : ℝ),
        (Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 3)).card : ℝ),
        (Markings.rankMod (Markings.liftLines (Markings.turnMarking h k 3)).card : ℝ) +
          ∑' m : ℕ, (m : ℝ) * Recurrence.firstReturn m] := by
  rw [frameRank_zero h k hhk, frameRank_one h k hhk, frameRank_two h k hhk, frameRank_three h k hhk,
    markN_eq_meanSteps]
  norm_num

/-! ## The spans of the ten pairs -/

/-- **The spans with the solved fifth mark**: `n - 3, n - 2, n - 1, n` in the place of the written
`16, 17, 18, 19`. -/
theorem spans_eq_solution (n : ℕ) (hn : (Problem.System.dists (n : ℝ)).sum = 5 * 16) :
    RepeatedReturns.spans = [1, 1, 1, 2, 2, 3, n - 3, n - 2, n - 1, n] := by
  obtain rfl := (fifthMark_iff n).1 hn
  rfl

/-- **The spans are the separations of the solved marks** (`Recurrence.separations_eq_spans` with the
solved marks). -/
theorem spans_eq_separations (n : ℕ) (hn : (Problem.System.dists (n : ℝ)).sum = 5 * 16) :
    (RepeatedReturns.spans : Multiset ℕ) =
      Recurrence.pairsLT.val.map fun p =>
        Int.natAbs (((![0, 1, 2, 3, n] : Fin 5 → ℕ) p.1 : ℤ) - (![0, 1, 2, 3, n] : Fin 5 → ℕ) p.2) := by
  rw [← markN_eq_solution n hn]
  exact Recurrence.separations_eq_spans.symm

/-- The ten pair weights at the factor `v` per quarter turn, as the sum over the spans. -/
theorem spanSum_eq_spans (v : ℝ) :
    RepeatedReturns.spanSum v = (RepeatedReturns.spans.map fun t : ℕ => v ^ t).sum := by
  simp only [RepeatedReturns.spans, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    RepeatedReturns.spanSum]
  ring

/-- **The ten pair weights with the solved fifth mark**: the exponents `n - 3, n - 2, n - 1, n` in the
place of the written `16, 17, 18, 19`. -/
theorem spanSum_eq_solution (n : ℕ) (hn : (Problem.System.dists (n : ℝ)).sum = 5 * 16) (v : ℝ) :
    RepeatedReturns.spanSum v =
      3 * v + 2 * v ^ 2 + v ^ 3 + v ^ (n - 3) + v ^ (n - 2) + v ^ (n - 1) + v ^ n := by
  obtain rfl := (fifthMark_iff n).1 hn
  rfl

/-- **The ten pair weights are the sum over the pairs of the solved marks**: each pair `a < b` weighs
`v` to the power of its separation (`Recurrence.sum_pairs_eq_spans` with the solved marks). -/
theorem spanSum_eq_pairs (n : ℕ) (hn : (Problem.System.dists (n : ℝ)).sum = 5 * 16) (v : ℝ) :
    RepeatedReturns.spanSum v =
      ∑ p ∈ Recurrence.pairsLT,
        v ^ Int.natAbs (((![0, 1, 2, 3, n] : Fin 5 → ℕ) p.1 : ℤ) - (![0, 1, 2, 3, n] : Fin 5 → ℕ) p.2) := by
  rw [← markN_eq_solution n hn, spanSum_eq_spans]
  exact (Recurrence.sum_pairs_eq_spans fun t : ℕ => v ^ t).symm

/-! ## The rate per quarter turn

In each equation below `τ'` starts where `τ` leads (`τ'.1.1 = τ.target`), so that
`RestEnergy.turnWalk τ' τ` is the probability of a step (`WalkNumbers.turnWalk_eq_prob`). -/

/-- **The insertion of one marked step is the probability of a step**: `-∂_j [1 - (B + (e^j - 1) B_T)/4]`
at `j = 0` for one marked step (`B_T = 1`). -/
theorem stepInsertion_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (b : ℝ) :
    HasDerivAt (fun j : ℝ => -(1 - (b + (Real.exp j - 1) * 1) / 4))
      ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) 0 := by
  rw [WalkNumbers.cast_turnWalk_of_target hτ]
  exact Recurrence.step_insertion b 1

/-- The amplitude held over `t` quarter turns, one orientation: the inverse of the probability of a step
in the place of the written `4`. -/
theorem heldRight_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (t : ℕ) :
    Recurrence.heldRight t =
      Real.exp (-∑ _j ∈ Finset.range t,
        (RepeatedReturns.stepWeight : ℝ) / ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹) := by
  rw [Recurrence.heldRight, WalkNumbers.inv_cast_turnWalk_of_target hτ]

/-- The amplitude held over `t` quarter turns, the other orientation. -/
theorem heldLeft_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (t : ℕ) :
    Recurrence.heldLeft t =
      Real.exp (∑ _j ∈ Finset.range t,
        (RepeatedReturns.stepWeight : ℝ) / ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹) := by
  rw [Recurrence.heldLeft, WalkNumbers.inv_cast_turnWalk_of_target hτ]

/-- `Z₊ = Σ_y e^{-ν τ_y/4}`. -/
theorem Zplus_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) :
    Recurrence.Zplus =
      ∑ p ∈ Recurrence.pairsLT, Real.exp (-((RepeatedReturns.stepWeight : ℝ) * Recurrence.separation p /
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹)) := by
  rw [Recurrence.Zplus, WalkNumbers.inv_cast_turnWalk_of_target hτ]

/-- `Z₋ = Σ_y e^{ν τ_y/4}`. -/
theorem Zminus_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) :
    Recurrence.Zminus =
      ∑ p ∈ Recurrence.pairsLT, Real.exp ((RepeatedReturns.stepWeight : ℝ) * Recurrence.separation p /
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹) := by
  rw [Recurrence.Zminus, WalkNumbers.inv_cast_turnWalk_of_target hτ]

/-- `p₊(y) = e^{-ν τ_y/4}/Z₊`; the sum `Z₊` is tied by `Zplus_eq_turnWalk`. -/
theorem pPlus_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (p : Fin 5 × Fin 5) :
    Recurrence.pPlus p =
      Real.exp (-((RepeatedReturns.stepWeight : ℝ) * Recurrence.separation p /
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹)) / Recurrence.Zplus := by
  rw [Recurrence.pPlus, WalkNumbers.inv_cast_turnWalk_of_target hτ]

/-- `p₋(y) = e^{ν τ_y/4}/Z₋`; the sum `Z₋` is tied by `Zminus_eq_turnWalk`. -/
theorem pMinus_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (p : Fin 5 × Fin 5) :
    Recurrence.pMinus p =
      Real.exp ((RepeatedReturns.stepWeight : ℝ) * Recurrence.separation p /
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹) / Recurrence.Zminus := by
  rw [Recurrence.pMinus, WalkNumbers.inv_cast_turnWalk_of_target hτ]

/-! ## The overlap -/

/-- **The overlap with its counts**: the number of the two-line outcomes in the place of the written
`10`, the number of the lines of the retained volume at a turn in the place of the exponent `3`, and the
inverse of the probability of a step in the place of the written `4`. -/
theorem overlap_eq_counts {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (h k : Fin 5)
    (hk : h ≠ k) :
    RepeatedReturns.overlap =
      ((Recurrence.pairsLT.card : ℝ) /
        Real.sqrt ((RepeatedReturns.spans.map fun t : ℕ =>
            Real.exp (-((RepeatedReturns.stepWeight : ℝ) * t /
              ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹))).sum *
          (RepeatedReturns.spans.map fun t : ℕ =>
            Real.exp ((RepeatedReturns.stepWeight : ℝ) * t /
              ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹)).sum)) ^
        Fintype.card (Recurrence.Lines3 h k) := by
  have h10 : (Recurrence.pairsLT.card : ℝ) = 10 := by exact_mod_cast Recurrence.card_pairsLT
  rw [RepeatedReturns.overlap, h10, Recurrence.card_Lines3 h k hk,
    WalkNumbers.inv_cast_turnWalk_of_target hτ]

/-! ## The weight of a step in the frame of one marked line -/

/-- **The modulus of the weight of a step in the frame of one marked line.** If a pattern `ψ ≥ 0`,
`ψ ≠ 0`, is itself again after every step with the weight `u` and the phase `c` of the frame `d = 1`,
`c² = -1`, then `u = c⁻¹/4` (`Markings.sector_weight`) and `‖u‖ = 1/4`. -/
theorem norm_frameWeight (ψ : Problem.Graph.Flag → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (hne : ψ ≠ 0) {u c : ℂ}
    (hc : c ^ 2 = -1)
    (hlaw : ∀ x, (ψ x : ℂ) = u * c ^ 1 * ∑ y, (Problem.Graph.B x y : ℂ) * ψ y) :
    ‖u‖ = 1 / 4 := by
  have hc0 : c ≠ 0 := Frames.ne_zero_of_sq_eq_neg_one hc
  have hc1 : ‖c‖ = 1 := by
    have h2 : ‖c‖ ^ 2 = 1 := by rw [← norm_pow, hc, norm_neg, norm_one]
    have h0 : 0 ≤ ‖c‖ := norm_nonneg c
    nlinarith
  have h4 : ‖(4 : ℂ)‖ = 4 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [Markings.sector_weight ψ hψ hne u c hc0 1 hlaw, norm_div, norm_inv, pow_one, hc1, h4, inv_one]

/-- The written `4` is the inverse of that modulus. -/
theorem inv_norm_frameWeight (ψ : Problem.Graph.Flag → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (hne : ψ ≠ 0)
    {u c : ℂ} (hc : c ^ 2 = -1)
    (hlaw : ∀ x, (ψ x : ℂ) = u * c ^ 1 * ∑ y, (Problem.Graph.B x y : ℂ) * ψ y) :
    ‖u‖⁻¹ = 4 := by
  rw [norm_frameWeight ψ hψ hne hc hlaw]
  norm_num

/-- **The repeated returns at the weight of a step in the frame of one marked line**: the inverse of its
modulus in the place of the written `4` of `q = √H/4`. -/
theorem repeatedReturns_eq_frameWeight (ψ : Problem.Graph.Flag → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    (hne : ψ ≠ 0) {u c : ℂ} (hc : c ^ 2 = -1)
    (hlaw : ∀ x, (ψ x : ℂ) = u * c ^ 1 * ∑ y, (Problem.Graph.B x y : ℂ) * ψ y) (e : ZMod 2) :
    RepeatedReturns.repeatedReturns e =
      (RepeatedReturns.weight e (Real.sqrt RepeatedReturns.overlap / ‖u‖⁻¹)).re := by
  rw [RepeatedReturns.repeatedReturns, inv_norm_frameWeight ψ hψ hne hc hlaw]

/-- The same with the inverse of the probability of a step. -/
theorem repeatedReturns_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (e : ZMod 2) :
    RepeatedReturns.repeatedReturns e =
      (RepeatedReturns.weight e
        (Real.sqrt RepeatedReturns.overlap / ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹)).re := by
  rw [RepeatedReturns.repeatedReturns, WalkNumbers.inv_cast_turnWalk_of_target hτ]

/-- **The moduli `ζ_j = 4 (√H/4)^j`** with the inverse of the modulus of the weight of a step in the frame
of one marked line in the place of both written `4`. -/
theorem wordZeta_eq_frameWeight (ψ : Problem.Graph.Flag → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (hne : ψ ≠ 0)
    {u c : ℂ} (hc : c ^ 2 = -1)
    (hlaw : ∀ x, (ψ x : ℂ) = u * c ^ 1 * ∑ y, (Problem.Graph.B x y : ℂ) * ψ y) (j : ℕ) :
    Recurrence.wordZeta j = ‖u‖⁻¹ * (Real.sqrt RepeatedReturns.overlap / ‖u‖⁻¹) ^ j := by
  rw [Recurrence.wordZeta, inv_norm_frameWeight ψ hψ hne hc hlaw]

/-- The same with the inverse of the probability of a step. -/
theorem wordZeta_eq_turnWalk {τ τ' : RestEnergy.Turn} (hτ : τ'.1.1 = τ.target) (j : ℕ) :
    Recurrence.wordZeta j =
      ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹ *
        (Real.sqrt RepeatedReturns.overlap / ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ)⁻¹) ^ j := by
  rw [Recurrence.wordZeta, WalkNumbers.inv_cast_turnWalk_of_target hτ]

/-! ## The source's own history -/

/-- **The strength of the third sector at the source's own history**: `Recurrence.historyLength` in the
place of the written `1 + 296 + 𝒩`. -/
theorem strengthTwo_eq_historyLength (e : ZMod 2) :
    Strengths.strengthTwo e =
      Strengths.sectorStrength (60 / 296) (3 / 5) (1 / 10)
        (Recurrence.historyLength e /
          (Recurrence.historyLength e - (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap))
        true 1 := by
  rw [Strengths.strengthTwo, Recurrence.historyLength]

/-- **The two `296` of the history are the mean interval** to the next detecting transition
(`Recurrence.mean_retained_return`, under its hypotheses). -/
theorem strengthTwo_eq_meanInterval (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ) (e : ZMod 2) :
    Strengths.strengthTwo e =
      Strengths.sectorStrength (60 / 296) (3 / 5) (1 / 10)
        ((1 + ((∑ τ ∈ Recurrence.retainedTurns h, (if τ = α then 1 else v τ) : ℚ) : ℝ) +
            RepeatedReturns.repeatedReturns e) /
          (1 + ((∑ τ ∈ Recurrence.retainedTurns h, (if τ = α then 1 else v τ) : ℚ) : ℝ) +
            RepeatedReturns.repeatedReturns e -
            (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap)) true 1 := by
  rw [strengthTwo_eq_historyLength, WalkNumbers.historyLength_eq_meanInterval h α v hv e]

end

end ClosedDescription.MarkNumbers
