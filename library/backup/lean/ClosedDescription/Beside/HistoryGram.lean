import Mathlib
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Recurrence
import ClosedDescription.Return.RestEnergy
import ClosedDescription.History.TraversedWord
import ClosedDescription.History.OneShift
import ClosedDescription.History.ClosedLoops

/-!
# The matrix of the detecting end and its history as a Gram matrix

The weight of one recurrence of a detection is `δ = ν H/(1 + M + N)`, and the library writes the matrix of the
detecting end and its history, `[[1, b], [b, 1 + M + N]]` with `b² = ν H`, as a definition
(`Recurrence.historyMatrix` at `Recurrence.roundTrip` and `Recurrence.historyLength`). Here it is the Gram matrix of
two vectors, the detector and the history, and each entry is computed.

* **One word.** For a complex `A` with `‖A‖ ≤ 1` and `0 ≤ q < 1`, `1 + Re[A/(1 - qA)]` is a sum of terms that are not
  negative (`one_add_re_div`); the bound is attained, and for `‖A‖ > 1` it can be negative (`one_add_re_div_sharp`).
* **The weight of a word.** A first return `w` of `n` lines has the probability `p(w) = (4/5) 4⁻ⁿ`. One traversal
  carries `A_w = -σ(w) (i√H)ⁿ` (`wordFactor`, `‖A_w‖ ≤ 1`); the word can follow itself with the probability
  `q_w = 4⁻ⁿ` when its last line differs from its first, and not otherwise (`joinWeight`). Its repetitions sum to
  `p(w) A_w/(1 - q_w A_w)` (`hasSum_repetitions`; the terms are the records of the word made again,
  `repetition_term_eq_record`), an interference term that can be negative (`exists_negative_repetition`). With the
  entrance weight `p(w)` of the word itself the word carries `p(w)(1 + Re[A_w/(1 - q_w A_w)]) ≥ 0` (`wordWeight`,
  `wordWeight_nonneg`), and these weights add up to `1 + N` (`hasSum_wordWeight`): the entrance weights to one, the
  repetitions to the repeated returns `N`.
* **The history.** Between two occurrences of the detecting transition `α` every other of the `M = 296` retained
  transitions occurs once on average, and the last visit is to `α` itself. On orthogonal flags, one for each
  retained transition, one for the second part of the occupation of `α`, one for each first return (`Flag`), the
  history vector carries the square roots of the weights (`flagWeight`, `historyVector`): the occupation of `α`
  split into `ν H` and `1 - ν H`. Its squared length is `1 + M + N` (`history_squared_length`).
* **The detector** is the unit vector along the part `ν H` (`detector`); its overlap with the history is
  `b = √(ν H)` (`sum_detector_mul`). Along the whole occupation of `α` the overlap would be one; `b < 1/10`
  (`roundTrip_lt`).
* **The Gram matrix** of the detector and the history is `[[1, b], [b, 1 + M + N]]` (`gram_eq`), and the entry at the
  detector of its inverse is `1/(1 - cos²)`, `cos² = b²/(1 + M + N) = δ` the squared cosine between the two
  (`elimination`). Together: `history_gram`.

The squared length of the history is also `296` plus the sum over the windings of the loops of `ClosedLoops`
(`join_history`). The weight of one recurrence is stated on the matrix of the turns in `SourceCycle`; this
chapter is another form of it.

Thing: the detecting end of a recurrence and the history between two occurrences of the detecting transition.
Unknown: the weight of each word; the squared length of the history; the overlap of the detector with it.
Uses: `RepeatedReturns` (`IsFirstReturn`, `Repeatable`, `amplitude`, `norm_amplitude`, `spell`, `travTerm`, `travTerm_zero`, `hasSum_travTerm`, `summable_firstReturns`, `hasSum_lists`, `words`, `FRset`, `norm_ratCast_eq`, `weight`, `stepWeight`, `overlap`, `overlap_le_one`, `repeatedReturns`); `Recurrence` (`wordProb`, `wordProb_firstReturn`, `coeff_F_eq_sum`, `firstReturn`, `hasSum_firstReturn_one`, `overlap_pos`, `retainedTurns`, `mean_retained_return`, `historyMatrix`, `historyLength`, `roundTrip`, `roundTrip_sq`, `recurrenceWeight`, `recurrenceWeight_eq`); `RestEnergy` (`Turn`, `turnWalk`, `mean_visits_eq_one`); `TraversedWord` (`recordTerm`, `traversalTerm_eq_record`); `OneShift` (`recurrence_sum_eq_inverse`); `ClosedLoops` (`windingTerm`, `hasSum_windingTerm`); `Problem.Returns.sgnW`; Mathlib (sums over products, sums and subtypes, the geometric series).
Gives: `HistoryGram.one_add_re_div`, `HistoryGram.one_add_re_div_sharp` (1); `HistoryGram.wordWeight_nonneg` (2); `HistoryGram.hasSum_repetitions` (3); `HistoryGram.hasSum_wordWeight` (4); `HistoryGram.history_squared_length` (5); `HistoryGram.sum_detector_sq`, `HistoryGram.sum_detector_mul` (6); `HistoryGram.gram_eq` (7); `HistoryGram.elimination` (8); `HistoryGram.roundTrip_lt`, `HistoryGram.exists_negative_repetition` (9); `HistoryGram.history_gram` (10); `HistoryGram.join_history` (11).
-/

/-! With a hypothesis `α ∈ Recurrence.retainedTurns h` (a set of the `320` transitions, given by their enumeration)
the elaboration reaches the default recursion limit, and the comparison of the names of variables with the names of
constructors fails on it: the limit is raised, and that comparison is not made. -/
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

namespace ClosedDescription.HistoryGram

/-! ## One word -/

/-- The real identity behind `one_add_re_div`: `D` stands for `‖1 - q A‖²`, `x` and `y` for the parts of `A`. -/
theorem key_identity (q x y D : ℝ) (hq : 0 ≤ q) (hDe : D = (1 - q * x) ^ 2 + (q * y) ^ 2) (hD : D ≠ 0) :
    1 + (x * (1 - q * x) + y * (-(q * y))) / D = q / (1 + q) +
      ((1 - q) * ((1 + x) ^ 2 + y ^ 2) + (1 + q) * (1 - (x ^ 2 + y ^ 2))) / (2 * (1 + q) * D) := by
  have hq1 : (1 : ℝ) + q ≠ 0 := by positivity
  field_simp
  rw [hDe]
  ring

/-- **One word.** For `‖A‖ ≤ 1` and `0 ≤ q < 1`: `1 - qA ≠ 0`; `1 + Re[A/(1 - qA)]` is
`q/(1 + q) + [(1 - q)‖1 + A‖² + (1 + q)(1 - ‖A‖²)]/(2(1 + q)‖1 - qA‖²)`; and so it is not negative. -/
theorem one_add_re_div (A : ℂ) (q : ℝ) (hA : ‖A‖ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 - (q : ℂ) * A ≠ 0 ∧
      1 + (A / (1 - (q : ℂ) * A)).re = q / (1 + q) +
        ((1 - q) * ‖1 + A‖ ^ 2 + (1 + q) * (1 - ‖A‖ ^ 2)) / (2 * (1 + q) * ‖1 - (q : ℂ) * A‖ ^ 2) ∧
      0 ≤ 1 + (A / (1 - (q : ℂ) * A)).re := by
  have hne : 1 - (q : ℂ) * A ≠ 0 := by
    intro h
    have h1 : (q : ℂ) * A = 1 := by linear_combination -h
    have h2 : ‖(q : ℂ) * A‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, Complex.norm_of_nonneg hq0] at h2
    have h3 : q * ‖A‖ ≤ q * 1 := mul_le_mul_of_nonneg_left hA hq0
    linarith
  have hD : Complex.normSq (1 - (q : ℂ) * A) ≠ 0 := (Complex.normSq_pos.2 hne).ne'
  have hwre : (1 - (q : ℂ) * A).re = 1 - q * A.re := by simp
  have hwim : (1 - (q : ℂ) * A).im = -(q * A.im) := by simp
  have e1 : ‖1 + A‖ ^ 2 = (1 + A.re) ^ 2 + A.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have e2 : ‖A‖ ^ 2 = A.re ^ 2 + A.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have e3 : ‖1 - (q : ℂ) * A‖ ^ 2 = Complex.normSq (1 - (q : ℂ) * A) := Complex.sq_norm _
  have e4 : Complex.normSq (1 - (q : ℂ) * A) = (1 - q * A.re) ^ 2 + (q * A.im) ^ 2 := by
    rw [Complex.normSq_apply, hwre, hwim]
    ring
  have e5 : (A / (1 - (q : ℂ) * A)).re =
      (A.re * (1 - q * A.re) + A.im * (-(q * A.im))) / Complex.normSq (1 - (q : ℂ) * A) := by
    rw [Complex.div_re, hwre, hwim]
    ring
  have hform : 1 + (A / (1 - (q : ℂ) * A)).re = q / (1 + q) +
      ((1 - q) * ‖1 + A‖ ^ 2 + (1 + q) * (1 - ‖A‖ ^ 2)) / (2 * (1 + q) * ‖1 - (q : ℂ) * A‖ ^ 2) := by
    rw [e5, e1, e2, e3]
    exact key_identity q A.re A.im _ hq0 e4 hD
  refine ⟨hne, hform, ?_⟩
  rw [hform]
  have hA2 : ‖A‖ ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ‖A‖ := norm_nonneg A
    nlinarith
  have h1 : 0 ≤ q / (1 + q) := div_nonneg hq0 (by linarith)
  have h2 : 0 ≤ (1 - q) * ‖1 + A‖ ^ 2 + (1 + q) * (1 - ‖A‖ ^ 2) :=
    add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by linarith) (by linarith))
  have h3 : 0 < 2 * (1 + q) * ‖1 - (q : ℂ) * A‖ ^ 2 := by
    have h4 : 0 < ‖1 - (q : ℂ) * A‖ := norm_pos_iff.2 hne
    have h5 : (0 : ℝ) < 1 + q := by linarith
    positivity
  exact add_nonneg h1 (div_nonneg h2 h3.le)

/-- The bound is attained and `‖A‖ ≤ 1` is needed: at `A = -1`, `q = 0` the value is `0`; at `A = -1.3`, `q = 0.2`
it is `-2/63`. -/
theorem one_add_re_div_sharp :
    1 + (((-1 : ℝ) : ℂ) / (1 - ((0 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ))).re = 0 ∧
      1 + (((-1.3 : ℝ) : ℂ) / (1 - ((0.2 : ℝ) : ℂ) * ((-1.3 : ℝ) : ℂ))).re = -2 / 63 := by
  constructor
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      Complex.ofReal_re]
    norm_num
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      Complex.ofReal_re]
    norm_num

/-! ## The weight of a word -/

/-- The first returns of the walk from the origin. -/
abbrev FirstReturn : Type := {w : List (Fin 5) // RepeatedReturns.IsFirstReturn w}

/-- The factor `A_w` of one traversal of the word `w`: minus the sign of its word times `(i √H)^{|w|}`. -/
noncomputable def wordFactor (e : ZMod 2) (w : List (Fin 5)) : ℂ :=
  -RepeatedReturns.amplitude e (Real.sqrt RepeatedReturns.overlap) w

open Classical in
/-- The probability `q_w` with which a word follows itself: `4^{-|w|}` when its last line differs from its first,
zero otherwise. -/
noncomputable def joinWeight (w : List (Fin 5)) : ℝ :=
  if RepeatedReturns.Repeatable w then (1 / 4 : ℝ) ^ w.length else 0

/-- The weight of a word: its probability `p(w)` times `1 + Re[A_w/(1 - q_w A_w)]`, the word itself and its
repetitions. -/
noncomputable def wordWeight (e : ZMod 2) (w : List (Fin 5)) : ℝ :=
  (Recurrence.wordProb w : ℝ) * (1 + (wordFactor e w / (1 - (joinWeight w : ℂ) * wordFactor e w)).re)

/-- The sum of the repetitions of a word, `p(w) A_w/(1 - q_w A_w)`. -/
noncomputable def repetitionSum (e : ZMod 2) (w : List (Fin 5)) : ℂ :=
  (Recurrence.wordProb w : ℂ) * (wordFactor e w / (1 - (joinWeight w : ℂ) * wordFactor e w))

/-- `‖A_w‖ = (√H)^{|w|} ≤ 1`, for every word. -/
theorem norm_wordFactor_le (e : ZMod 2) (w : List (Fin 5)) : ‖wordFactor e w‖ ≤ 1 := by
  rw [wordFactor, norm_neg, RepeatedReturns.norm_amplitude e (Real.sqrt_nonneg _)]
  exact pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 RepeatedReturns.overlap_le_one)

/-- `q_w ≥ 0`, for every word. -/
theorem joinWeight_nonneg (w : List (Fin 5)) : 0 ≤ joinWeight w := by
  rw [joinWeight]
  split_ifs
  · positivity
  · exact le_rfl

/-- `q_w < 1`, for every word: a word that can follow itself is not empty. -/
theorem joinWeight_lt_one (w : List (Fin 5)) : joinWeight w < 1 := by
  rw [joinWeight]
  split_ifs with hr
  · have hne : w ≠ [] := by
      rintro rfl
      exact hr rfl
    exact pow_lt_one₀ (by norm_num) (by norm_num) fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
  · norm_num

/-- The probability of a first return is not negative. -/
theorem wordProb_nonneg {w : List (Fin 5)} (hw : RepeatedReturns.IsFirstReturn w) :
    (0 : ℝ) ≤ (Recurrence.wordProb w : ℝ) := by
  rw [Recurrence.wordProb_firstReturn hw]
  push_cast
  positivity

/-- **The weight of a word is not negative.** -/
theorem wordWeight_nonneg (e : ZMod 2) {w : List (Fin 5)} (hw : RepeatedReturns.IsFirstReturn w) :
    0 ≤ wordWeight e w :=
  mul_nonneg (wordProb_nonneg hw)
    (one_add_re_div (wordFactor e w) (joinWeight w) (norm_wordFactor_le e w) (joinWeight_nonneg w)
      (joinWeight_lt_one w)).2.2

/-- The weight of a word is its probability plus the real part of the sum of its repetitions. -/
theorem wordWeight_eq (e : ZMod 2) (w : List (Fin 5)) :
    wordWeight e w = (Recurrence.wordProb w : ℝ) + (repetitionSum e w).re := by
  rw [wordWeight, repetitionSum, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero]
  ring

/-! ## The repetitions of one word -/

open Classical in
/-- **The repetitions of one word.** The word made `j + 1` times, at the weight `√H/4` of a step, carries
`(4/5)(-amplitude)^{j+1} = p(w) A_w (4^{-|w|} A_w)^j`; for a word that can follow itself every `j` counts, for the
others only `j = 0`. The sum is `p(w) A_w/(1 - q_w A_w)`. -/
theorem hasSum_repetitions (e : ZMod 2) {w : List (Fin 5)} (hw : RepeatedReturns.IsFirstReturn w) :
    HasSum (fun j : ℕ => if j = 0 ∨ RepeatedReturns.Repeatable w then
        (4 / 5 : ℂ) * (-(RepeatedReturns.amplitude e (Real.sqrt RepeatedReturns.overlap / 4) w)) ^ (j + 1)
      else 0)
      ((Recurrence.wordProb w : ℂ) * (wordFactor e w / (1 - (joinWeight w : ℂ) * wordFactor e w))) := by
  have hn : 0 < w.length := Nat.pos_of_ne_zero fun h => hw.1 (List.eq_nil_of_length_eq_zero h)
  have hamp : -(RepeatedReturns.amplitude e (Real.sqrt RepeatedReturns.overlap / 4) w) =
      (1 / 4 : ℂ) ^ w.length * wordFactor e w := by
    rw [wordFactor, RepeatedReturns.amplitude, RepeatedReturns.amplitude]
    have h4 : Complex.I * ((Real.sqrt RepeatedReturns.overlap / 4 : ℝ) : ℂ) =
        (1 / 4 : ℂ) * (Complex.I * (Real.sqrt RepeatedReturns.overlap : ℂ)) := by
      push_cast
      ring
    rw [h4, mul_pow]
    ring
  have hp : (Recurrence.wordProb w : ℂ) = (4 / 5 : ℂ) * (1 / 4 : ℂ) ^ w.length := by
    rw [Recurrence.wordProb_firstReturn hw]
    push_cast
    ring
  have hterm : ∀ j : ℕ, (4 / 5 : ℂ) * ((1 / 4 : ℂ) ^ w.length * wordFactor e w) ^ (j + 1) =
      (Recurrence.wordProb w : ℂ) * wordFactor e w * ((1 / 4 : ℂ) ^ w.length * wordFactor e w) ^ j := by
    intro j
    rw [hp, pow_succ]
    ring
  by_cases hr : RepeatedReturns.Repeatable w
  · have hj : (joinWeight w : ℂ) = (1 / 4 : ℂ) ^ w.length := by
      rw [joinWeight, ite_eq_left hr]
      push_cast
      ring
    have hlt : ‖(1 / 4 : ℂ) ^ w.length * wordFactor e w‖ < 1 := by
      rw [norm_mul, norm_pow]
      have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [h14]
      have h1 : (1 / 4 : ℝ) ^ w.length < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
      have h2 := norm_wordFactor_le e w
      have h3 : (0 : ℝ) ≤ (1 / 4) ^ w.length := by positivity
      nlinarith
    have hg := (hasSum_geometric_of_norm_lt_one hlt).mul_left
      ((Recurrence.wordProb w : ℂ) * wordFactor e w)
    have hval : (Recurrence.wordProb w : ℂ) * (wordFactor e w / (1 - (joinWeight w : ℂ) * wordFactor e w)) =
        (Recurrence.wordProb w : ℂ) * wordFactor e w *
          (1 - (1 / 4 : ℂ) ^ w.length * wordFactor e w)⁻¹ := by
      rw [hj]
      ring
    rw [hval]
    convert hg using 1
    funext j
    rw [ite_eq_left (Or.inr hr), hamp, hterm]
  · have hj : (joinWeight w : ℂ) = 0 := by
      rw [joinWeight, ite_eq_right hr, Complex.ofReal_zero]
    have hval : (Recurrence.wordProb w : ℂ) * (wordFactor e w / (1 - (joinWeight w : ℂ) * wordFactor e w)) =
        (Recurrence.wordProb w : ℂ) * wordFactor e w := by
      rw [hj]
      ring
    rw [hval]
    convert hasSum_ite_eq 0 ((Recurrence.wordProb w : ℂ) * wordFactor e w) using 1
    funext j
    by_cases h0 : j = 0
    · subst h0
      rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, hamp, hterm, pow_zero, mul_one]
    · rw [ite_eq_right (fun h => h.elim h0 hr), ite_eq_right h0]

/-- The terms of the repetitions are the records of the word made again: the `j`-th term is the library's
`traversalTerm` of the word made `j + 1` times, its probability on the walk, its sign and its phase. -/
theorem repetition_term_eq_record (e : ZMod 2) {w : List (Fin 5)} (hw : RepeatedReturns.IsFirstReturn w)
    (j : ℕ) (hj : j = 0 ∨ RepeatedReturns.Repeatable w) :
    (4 / 5 : ℂ) * (-(RepeatedReturns.amplitude e (Real.sqrt RepeatedReturns.overlap / 4) w)) ^ (j + 1) =
      TraversedWord.recordTerm e (Real.sqrt RepeatedReturns.overlap) (w, j + 1) := by
  have hc : j + 1 = 1 ∨ RepeatedReturns.Repeatable w := by
    rcases hj with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  exact TraversedWord.traversalTerm_eq_record e (Real.sqrt RepeatedReturns.overlap)
    ⟨(w, j + 1), hw, Nat.le_add_left 1 j, hc⟩

/-! ## The weights of all words -/

open Classical in
/-- The entrance weights of the first returns add up to one: `Σ_w p(w) = Σ_n f_n = 1`. -/
theorem hasSum_entrance :
    HasSum (fun w : List (Fin 5) =>
      if RepeatedReturns.IsFirstReturn w then ((Recurrence.wordProb w : ℚ) : ℂ) else 0) 1 := by
  have hsum : Summable (fun w : List (Fin 5) =>
      if RepeatedReturns.IsFirstReturn w then ((Recurrence.wordProb w : ℚ) : ℂ) else 0) := by
    refine Summable.of_norm_bounded (RepeatedReturns.summable_firstReturns.mul_left (4 / 5)) fun w => ?_
    show ‖(if RepeatedReturns.IsFirstReturn w then ((Recurrence.wordProb w : ℚ) : ℂ) else 0)‖ ≤
      4 / 5 * (if RepeatedReturns.IsFirstReturn w then (1 / 4 : ℝ) ^ w.length else 0)
    by_cases hw : RepeatedReturns.IsFirstReturn w
    · rw [ite_eq_left hw, ite_eq_left hw, Recurrence.wordProb_firstReturn hw, RepeatedReturns.norm_ratCast_eq]
      apply le_of_eq
      push_cast
      exact abs_of_nonneg (by positivity)
    · rw [ite_eq_right hw, ite_eq_right hw, norm_zero, mul_zero]
  have hfib : ∀ l : ℕ, ∑ w ∈ RepeatedReturns.words l,
      (if RepeatedReturns.IsFirstReturn w then ((Recurrence.wordProb w : ℚ) : ℂ) else 0) =
      ((Recurrence.firstReturn l : ℝ) : ℂ) := by
    intro l
    rw [Recurrence.firstReturn, Complex.ofReal_ratCast, Recurrence.coeff_F_eq_sum, Rat.cast_sum,
      RepeatedReturns.FRset, Finset.sum_filter]
  apply RepeatedReturns.hasSum_lists hsum
  have h := Complex.hasSum_ofReal.2 Recurrence.hasSum_firstReturn_one
  rw [Complex.ofReal_one] at h
  convert h using 1
  exact funext hfib

open Classical in
/-- The fibre of one word in the sum of the repeated returns: the sum of its repetitions, for a first return, and
zero for any other word. -/
theorem hasSum_fibre (e : ZMod 2) (w : List (Fin 5)) :
    HasSum (fun j : ℕ => RepeatedReturns.travTerm e (Real.sqrt RepeatedReturns.overlap / 4) (j, w))
      (if RepeatedReturns.IsFirstReturn w then repetitionSum e w else 0) := by
  by_cases hw : RepeatedReturns.IsFirstReturn w
  · rw [ite_eq_left hw, ← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, RepeatedReturns.travTerm_zero, sub_zero]
    have hcond : ∀ n : ℕ, (RepeatedReturns.IsFirstReturn w ∧ 1 ≤ n + 1 ∧
        (n + 1 = 1 ∨ RepeatedReturns.Repeatable w)) ↔ (n = 0 ∨ RepeatedReturns.Repeatable w) := by
      intro n
      constructor
      · rintro ⟨-, -, h | h⟩
        · exact Or.inl (by omega)
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨hw, by omega, Or.inl (by omega)⟩
        · exact ⟨hw, by omega, Or.inr h⟩
    have h3 : HasSum (fun j : ℕ => if j = 0 ∨ RepeatedReturns.Repeatable w then
        (4 / 5 : ℂ) * (-(RepeatedReturns.amplitude e (Real.sqrt RepeatedReturns.overlap / 4) w)) ^ (j + 1)
      else 0) (repetitionSum e w) := hasSum_repetitions e hw
    convert h3 using 1
    funext n
    by_cases hc : n = 0 ∨ RepeatedReturns.Repeatable w
    · rw [ite_eq_left hc]
      show (if RepeatedReturns.IsFirstReturn w ∧ 1 ≤ n + 1 ∧ (n + 1 = 1 ∨ RepeatedReturns.Repeatable w) then
          (4 / 5 : ℂ) * (-(RepeatedReturns.amplitude e (Real.sqrt RepeatedReturns.overlap / 4) w)) ^ (n + 1)
        else 0) = _
      rw [ite_eq_left ((hcond n).2 hc)]
    · rw [ite_eq_right hc]
      show (if RepeatedReturns.IsFirstReturn w ∧ 1 ≤ n + 1 ∧ (n + 1 = 1 ∨ RepeatedReturns.Repeatable w) then
          (4 / 5 : ℂ) * (-(RepeatedReturns.amplitude e (Real.sqrt RepeatedReturns.overlap / 4) w)) ^ (n + 1)
        else 0) = 0
      rw [ite_eq_right fun h => hc ((hcond n).1 h)]
  · rw [ite_eq_right hw]
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0) using 1
    funext n
    show (if RepeatedReturns.IsFirstReturn w ∧ 1 ≤ n ∧ (n = 1 ∨ RepeatedReturns.Repeatable w) then
        (4 / 5 : ℂ) * (-(RepeatedReturns.amplitude e (Real.sqrt RepeatedReturns.overlap / 4) w)) ^ n
      else 0) = 0
    rw [ite_eq_right fun h => hw h.1]

open Classical in
/-- The sums of the repetitions of the first returns add up to the weight of the repeated returns at the weight
`√H/4` of a step: the sum over the traversals, taken word by word. -/
theorem hasSum_repetitionSum (e : ZMod 2) :
    HasSum (fun w : List (Fin 5) => if RepeatedReturns.IsFirstReturn w then repetitionSum e w else 0)
      (RepeatedReturns.weight e (Real.sqrt RepeatedReturns.overlap / 4)) := by
  have hq0 : 0 ≤ Real.sqrt RepeatedReturns.overlap / 4 := by positivity
  have hq1 : Real.sqrt RepeatedReturns.overlap / 4 ≤ 1 / 4 := by
    have : Real.sqrt RepeatedReturns.overlap ≤ 1 := Real.sqrt_le_one.2 RepeatedReturns.overlap_le_one
    linarith
  have h1 := RepeatedReturns.hasSum_travTerm e hq0 hq1
  have h2 : HasSum (fun p : List (Fin 5) × ℕ =>
      RepeatedReturns.travTerm e (Real.sqrt RepeatedReturns.overlap / 4) (p.2, p.1))
      (RepeatedReturns.weight e (Real.sqrt RepeatedReturns.overlap / 4)) :=
    (Equiv.prodComm (List (Fin 5)) ℕ).hasSum_iff.2 h1
  exact h2.prod_fiberwise fun w => hasSum_fibre e w

open Classical in
/-- **The weights of the words add up to `1 + N`.** The entrance weights add up to one and the real parts of the
repetitions to the repeated returns `N`. -/
theorem hasSum_wordWeight (e : ZMod 2) :
    HasSum (fun w : FirstReturn => wordWeight e w.1) (1 + RepeatedReturns.repeatedReturns e) := by
  have hC := Complex.hasSum_re (hasSum_entrance.add (hasSum_repetitionSum e))
  have hval : ((1 : ℂ) + RepeatedReturns.weight e (Real.sqrt RepeatedReturns.overlap / 4)).re =
      1 + RepeatedReturns.repeatedReturns e := by
    rw [RepeatedReturns.repeatedReturns, Complex.add_re, Complex.one_re]
  have hC' : HasSum (fun w : List (Fin 5) => if RepeatedReturns.IsFirstReturn w then wordWeight e w else 0)
      (1 + RepeatedReturns.repeatedReturns e) := by
    rw [← hval]
    convert hC using 1
    funext w
    by_cases hw : RepeatedReturns.IsFirstReturn w
    · rw [ite_eq_left hw, ite_eq_left hw, ite_eq_left hw, wordWeight_eq, Complex.add_re, Complex.ratCast_re]
    · rw [ite_eq_right hw, ite_eq_right hw, ite_eq_right hw, add_zero, Complex.zero_re]
  have hzero : ∀ x ∉ Set.range (Subtype.val : FirstReturn → List (Fin 5)),
      (fun w : List (Fin 5) => if RepeatedReturns.IsFirstReturn w then wordWeight e w else 0) x = 0 := by
    intro x hx
    have hnx : ¬ RepeatedReturns.IsFirstReturn x := fun h => hx ⟨⟨x, h⟩, rfl⟩
    show (if RepeatedReturns.IsFirstReturn x then wordWeight e x else 0) = 0
    rw [ite_eq_right hnx]
  have hcomp : (fun w : FirstReturn => wordWeight e w.1) =
      (fun w : List (Fin 5) => if RepeatedReturns.IsFirstReturn w then wordWeight e w else 0) ∘
        (Subtype.val : FirstReturn → List (Fin 5)) := by
    funext w
    show wordWeight e w.1 = if RepeatedReturns.IsFirstReturn w.1 then wordWeight e w.1 else 0
    rw [ite_eq_left w.2]
  rw [hcomp, Subtype.val_injective.hasSum_iff hzero]
  exact hC'

/-! ## The history -/

/-- The flags of the history: one for each retained transition, one more for the second part of the occupation of
the detecting transition, and one for each first return. -/
abbrev Flag (h : Fin 5) : Type :=
  ({τ : RestEnergy.Turn // τ ∈ Recurrence.retainedTurns h} ⊕ Unit) ⊕ FirstReturn

/-- The weights on the flags: `ν H` on the detecting transition `α`, the mean visits `v` on every other retained
transition, `1 - ν H` on the second part of the occupation of `α`, and the weight of each word. -/
noncomputable def flagWeight (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2) :
    Flag h → ℝ
  | Sum.inl (Sum.inl τ) =>
      if τ.1 = α then (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap else ((v τ.1 : ℚ) : ℝ)
  | Sum.inl (Sum.inr _) => 1 - (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap
  | Sum.inr w => wordWeight e w.1

/-- The history vector: the square roots of the weights on the flags. -/
noncomputable def historyVector (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2) :
    Flag h → ℝ :=
  fun f => Real.sqrt (flagWeight h α v e f)

open Classical in
/-- The detector: the unit vector along the part `ν H` of the occupation of the detecting transition (the indicator
of its flag, decided classically). -/
noncomputable def detector (h : Fin 5) (α : RestEnergy.Turn) (hα : α ∈ Recurrence.retainedTurns h) :
    Flag h → ℝ :=
  fun f => if f = Sum.inl (Sum.inl ⟨α, hα⟩) then 1 else 0

/-- The weight of a detection on a step times the overlap: `0 ≤ ν H ≤ 9/4000`. -/
theorem detection_weight_bounds :
    0 ≤ (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap ∧
      (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap ≤ 9 / 4000 := by
  have hν : (RepeatedReturns.stepWeight : ℝ) = 9 / 4000 := by
    rw [RepeatedReturns.stepWeight]
    norm_num
  have hH0 := Recurrence.overlap_pos
  have hH1 := RepeatedReturns.overlap_le_one
  rw [hν]
  constructor <;> nlinarith

/-- Every weight on the flags is not negative. -/
theorem flagWeight_nonneg (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ) (f : Flag h) :
    0 ≤ flagWeight h α v e f := by
  obtain ⟨h0, h1⟩ := detection_weight_bounds
  rcases f with (τ | _) | w
  · show 0 ≤ (if τ.1 = α then (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap
      else ((v τ.1 : ℚ) : ℝ))
    split_ifs with hτ
    · exact h0
    · rw [RestEnergy.mean_visits_eq_one α v hv τ.1 hτ]
      norm_num
  · show 0 ≤ 1 - (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap
    linarith
  · exact wordWeight_nonneg e w.2

/-- The weights on the flags add up to `1 + 296 + N`: the retained transitions, the part `ν H` and the rest of the
occupation of `α` give `296`, the words `1 + N`. -/
theorem hasSum_flagWeight (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ)
    (hα : α ∈ Recurrence.retainedTurns h) :
    HasSum (flagWeight h α v e) (1 + 296 + RepeatedReturns.repeatedReturns e) := by
  have hM : ∑ τ ∈ Recurrence.retainedTurns h, (if τ = α then (1 : ℝ) else ((v τ : ℚ) : ℝ)) = 296 := by
    have hq := Recurrence.mean_retained_return h α v hv
    have e1 : ∑ τ ∈ Recurrence.retainedTurns h, (if τ = α then (1 : ℝ) else ((v τ : ℚ) : ℝ)) =
        ((∑ τ ∈ Recurrence.retainedTurns h, (if τ = α then (1 : ℚ) else v τ) : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> simp
    rw [e1, hq]
    norm_num
  have hT : ∑ τ ∈ Recurrence.retainedTurns h,
      (if τ = α then (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap else ((v τ : ℚ) : ℝ)) =
      296 + ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap - 1) := by
    have hs : ∀ τ : RestEnergy.Turn,
        (if τ = α then (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap else ((v τ : ℚ) : ℝ)) =
        (if τ = α then (1 : ℝ) else ((v τ : ℚ) : ℝ)) +
          (if τ = α then (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap - 1 else 0) := by
      intro τ
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun τ _ => hs τ, Finset.sum_add_distrib, hM, Finset.sum_ite_eq', ite_eq_left hα]
  have hfin : ∑ x, (flagWeight h α v e ∘ Sum.inl) x = 296 := by
    rw [Fintype.sum_sum_type]
    have hsub : ∑ τ : {τ : RestEnergy.Turn // τ ∈ Recurrence.retainedTurns h},
        (flagWeight h α v e ∘ Sum.inl) (Sum.inl τ) =
        ∑ τ ∈ Recurrence.retainedTurns h,
          (if τ = α then (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap else ((v τ : ℚ) : ℝ)) :=
      (Finset.sum_subtype (Recurrence.retainedTurns h) (fun _ => Iff.rfl)
        (fun τ => if τ = α then (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap
          else ((v τ : ℚ) : ℝ))).symm
    rw [hsub, hT, Fintype.sum_unique]
    show 296 + ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap - 1) +
      (1 - (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap) = 296
    ring
  have h1 := hasSum_fintype (flagWeight h α v e ∘ Sum.inl)
  rw [hfin] at h1
  have h2 : HasSum (flagWeight h α v e ∘ Sum.inr) (1 + RepeatedReturns.repeatedReturns e) :=
    hasSum_wordWeight e
  have h3 := h1.sum h2
  convert h3 using 1
  ring

/-- The squares of the history vector add up to `1 + 296 + N`. -/
theorem hasSum_historyVector_sq (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ)
    (hα : α ∈ Recurrence.retainedTurns h) :
    HasSum (fun f : Flag h => historyVector h α v e f ^ 2) (1 + 296 + RepeatedReturns.repeatedReturns e) := by
  have hfun : (fun f : Flag h => historyVector h α v e f ^ 2) = flagWeight h α v e :=
    funext fun f => Real.sq_sqrt (flagWeight_nonneg h α v e hv f)
  rw [hfun]
  exact hasSum_flagWeight h α v e hv hα

/-- **The squared length of the history.** Every weight on the flags is not negative, and the squares of the
history vector add up to `1 + 296 + N`, the norm `D` of the recurrence. -/
theorem history_squared_length (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ)
    (hα : α ∈ Recurrence.retainedTurns h) :
    (∀ f, 0 ≤ flagWeight h α v e f) ∧
      HasSum (fun f : Flag h => historyVector h α v e f ^ 2) (1 + 296 + RepeatedReturns.repeatedReturns e) ∧
      1 + 296 + RepeatedReturns.repeatedReturns e = Recurrence.historyLength e :=
  ⟨flagWeight_nonneg h α v e hv, hasSum_historyVector_sq h α v e hv hα, rfl⟩

/-! ## The detector -/

/-- The detector has length one. -/
theorem sum_detector_sq (h : Fin 5) (α : RestEnergy.Turn) (hα : α ∈ Recurrence.retainedTurns h) :
    ∑' f, detector h α hα f ^ 2 = 1 := by
  rw [tsum_eq_single (Sum.inl (Sum.inl ⟨α, hα⟩) : Flag h)]
  · simp [detector]
  · intro f hf
    simp [detector, hf]

/-- **The overlap of the detector with the history** is `b = √(ν H)`. -/
theorem sum_detector_mul (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hα : α ∈ Recurrence.retainedTurns h) :
    ∑' f, detector h α hα f * historyVector h α v e f = Recurrence.roundTrip := by
  rw [tsum_eq_single (Sum.inl (Sum.inl ⟨α, hα⟩) : Flag h)]
  · have hd : detector h α hα (Sum.inl (Sum.inl ⟨α, hα⟩)) = 1 := by simp [detector]
    rw [hd, one_mul]
    show Real.sqrt (if α = α then (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap
      else ((v α : ℚ) : ℝ)) = Real.sqrt ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap)
    rw [ite_eq_left rfl]
  · intro f hf
    have hd : detector h α hα f = 0 := by simp [detector, hf]
    rw [hd, zero_mul]

/-- **The detecting end and its history.** The Gram matrix of the detector and the history vector is the matrix
`[[1, b], [b, 1 + M + N]]` of the library. -/
theorem gram_eq (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ)
    (hα : α ∈ Recurrence.retainedTurns h) :
    !![∑' f, detector h α hα f ^ 2, ∑' f, detector h α hα f * historyVector h α v e f;
        ∑' f, historyVector h α v e f * detector h α hα f, ∑' f, historyVector h α v e f ^ 2] =
      Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e) := by
  have h10 : ∑' f, historyVector h α v e f * detector h α hα f = Recurrence.roundTrip := by
    rw [← sum_detector_mul h α v e hα]
    exact tsum_congr fun f => mul_comm _ _
  rw [sum_detector_sq h α hα, sum_detector_mul h α v e hα, h10,
    (hasSum_historyVector_sq h α v e hv hα).tsum_eq, Recurrence.historyMatrix, Recurrence.historyLength]

/-- **The elimination of the history.** The squared cosine between the detector and the history is the weight of
one recurrence, and the entry at the detector of the inverse of the Gram matrix is `1/(1 - cos²)`. -/
theorem elimination (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ)
    (hα : α ∈ Recurrence.retainedTurns h) :
    let c2 := (∑' f, detector h α hα f * historyVector h α v e f) ^ 2 /
      ((∑' f, detector h α hα f ^ 2) * ∑' f, historyVector h α v e f ^ 2)
    c2 = Recurrence.recurrenceWeight e ∧
      (!![∑' f, detector h α hα f ^ 2, ∑' f, detector h α hα f * historyVector h α v e f;
          ∑' f, historyVector h α v e f * detector h α hα f, ∑' f, historyVector h α v e f ^ 2])⁻¹ 0 0 =
        1 / (1 - c2) := by
  have hc2 : (∑' f, detector h α hα f * historyVector h α v e f) ^ 2 /
      ((∑' f, detector h α hα f ^ 2) * ∑' f, historyVector h α v e f ^ 2) = Recurrence.recurrenceWeight e := by
    rw [sum_detector_mul h α v e hα, sum_detector_sq h α hα, (hasSum_historyVector_sq h α v e hv hα).tsum_eq,
      one_mul, Recurrence.roundTrip_sq, Recurrence.recurrenceWeight_eq, Recurrence.historyLength]
  intro c2
  refine ⟨hc2, ?_⟩
  rw [gram_eq h α v e hv hα, show c2 = Recurrence.recurrenceWeight e from hc2]
  exact (OneShift.recurrence_sum_eq_inverse e).2

/-! ## Two controls -/

/-- **The detector along the whole occupation would have the overlap one; the detector along the part `ν H` has
the overlap `b`, and `b < 1/10`.** -/
theorem roundTrip_lt : Recurrence.roundTrip ≠ 1 ∧ Recurrence.roundTrip < 1 / 10 := by
  obtain ⟨h0, h1⟩ := detection_weight_bounds
  have hlt : Recurrence.roundTrip < 1 / 10 := by
    rw [Recurrence.roundTrip, Real.sqrt_lt' (by norm_num)]
    have h2 : (1 / 10 : ℝ) ^ 2 = 1 / 100 := by norm_num
    rw [h2]
    linarith
  exact ⟨(hlt.trans (by norm_num)).ne, hlt⟩

/-- The word `0 1 2 1 2 0` is a first return. -/
theorem isFirstReturn_w0 : RepeatedReturns.IsFirstReturn ([0, 1, 2, 1, 2, 0] : List (Fin 5)) := by
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · show (0 : Fin 5) ≠ 1 ∧ (1 : Fin 5) ≠ 2 ∧ (2 : Fin 5) ≠ 1 ∧ (1 : Fin 5) ≠ 2 ∧ (2 : Fin 5) ≠ 0 ∧ True
    decide
  · decide +kernel
  · intro k hk1 hk2
    have hk : k < 6 := hk2
    interval_cases k <;> decide +kernel

/-- Its signed word is the sign `z`: the sign `-1` for both orientations. -/
theorem sgnW_w0 (e : ZMod 2) :
    Problem.Returns.sgnW e (RepeatedReturns.spell ([0, 1, 2, 1, 2, 0] : List (Fin 5))) = -1 := by
  revert e
  decide +kernel

theorem wordFactor_w0 (e : ZMod 2) :
    wordFactor e [0, 1, 2, 1, 2, 0] = -((RepeatedReturns.overlap : ℂ) ^ 3) := by
  have hs : ((Real.sqrt RepeatedReturns.overlap : ℝ) : ℂ) ^ 2 = (RepeatedReturns.overlap : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Recurrence.overlap_pos.le]
  have h6 : (Complex.I * ((Real.sqrt RepeatedReturns.overlap : ℝ) : ℂ)) ^ 6 =
      -((RepeatedReturns.overlap : ℂ) ^ 3) := by
    have h : (Complex.I * ((Real.sqrt RepeatedReturns.overlap : ℝ) : ℂ)) ^ 6 =
        (Complex.I ^ 2 * ((Real.sqrt RepeatedReturns.overlap : ℝ) : ℂ) ^ 2) ^ 3 := by ring
    rw [h, Complex.I_sq, hs]
    ring
  rw [wordFactor, RepeatedReturns.amplitude, sgnW_w0]
  show -(((-1 : ℤ) : ℂ) * (Complex.I * ((Real.sqrt RepeatedReturns.overlap : ℝ) : ℂ)) ^ 6) = _
  rw [h6]
  push_cast
  ring

/-- The word `0 1 2 1 2 0` cannot follow itself, and the sum of its repetitions is its term alone, `-H³/5120`. -/
theorem repetitionSum_w0 (e : ZMod 2) :
    repetitionSum e [0, 1, 2, 1, 2, 0] = ((-(RepeatedReturns.overlap ^ 3 / 5120) : ℝ) : ℂ) := by
  have hr : ¬ RepeatedReturns.Repeatable ([0, 1, 2, 1, 2, 0] : List (Fin 5)) := fun h => h rfl
  have hj : joinWeight [0, 1, 2, 1, 2, 0] = 0 := by
    rw [joinWeight, ite_eq_right hr]
  have hp : Recurrence.wordProb [0, 1, 2, 1, 2, 0] = 1 / 5120 := by
    rw [Recurrence.wordProb_firstReturn isFirstReturn_w0]
    norm_num
  rw [repetitionSum, hj, hp, wordFactor_w0]
  push_cast
  ring

/-- **Without the entrance weight a word can weigh less than zero:** the sum of the repetitions of the first return
`0 1 2 1 2 0` has the real part `-H³/5120 < 0`, for both orientations. -/
theorem exists_negative_repetition (e : ZMod 2) :
    ∃ w : FirstReturn, ((Recurrence.wordProb w.1 : ℂ) *
      (wordFactor e w.1 / (1 - (joinWeight w.1 : ℂ) * wordFactor e w.1))).re < 0 := by
  refine ⟨⟨[0, 1, 2, 1, 2, 0], isFirstReturn_w0⟩, ?_⟩
  show (repetitionSum e [0, 1, 2, 1, 2, 0]).re < 0
  rw [repetitionSum_w0, Complex.ofReal_re]
  have h0 := Recurrence.overlap_pos
  have h3 : 0 < RepeatedReturns.overlap ^ 3 := by positivity
  linarith

/-! ## One statement -/

/-- **The matrix of the detecting end and its history is a Gram matrix.** The weights of the words add up to
`1 + N`; the weights on the flags are not negative and the history vector has the squared length `1 + 296 + N`; the
Gram matrix of the detector and the history is `[[1, b], [b, 1 + 296 + N]]`; and the squared cosine between them is
the weight of one recurrence, with `1/(1 - cos²)` the entry at the detector of the inverse. -/
theorem history_gram (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ)
    (hα : α ∈ Recurrence.retainedTurns h) :
    HasSum (fun w : FirstReturn => wordWeight e w.1) (1 + RepeatedReturns.repeatedReturns e) ∧
      ((∀ f, 0 ≤ flagWeight h α v e f) ∧
        HasSum (fun f : Flag h => historyVector h α v e f ^ 2)
          (1 + 296 + RepeatedReturns.repeatedReturns e)) ∧
      !![∑' f, detector h α hα f ^ 2, ∑' f, detector h α hα f * historyVector h α v e f;
          ∑' f, historyVector h α v e f * detector h α hα f, ∑' f, historyVector h α v e f ^ 2] =
        Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e) ∧
      (let c2 := (∑' f, detector h α hα f * historyVector h α v e f) ^ 2 /
        ((∑' f, detector h α hα f ^ 2) * ∑' f, historyVector h α v e f ^ 2);
      c2 = Recurrence.recurrenceWeight e ∧
        (!![∑' f, detector h α hα f ^ 2, ∑' f, detector h α hα f * historyVector h α v e f;
            ∑' f, historyVector h α v e f * detector h α hα f, ∑' f, historyVector h α v e f ^ 2])⁻¹ 0 0 =
          1 / (1 - c2)) :=
  ⟨hasSum_wordWeight e, ⟨flagWeight_nonneg h α v e hv, hasSum_historyVector_sq h α v e hv hα⟩,
    gram_eq h α v e hv hα, elimination h α v e hv hα⟩

set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
/-- **The squared length of the history** (`HistoryGram.history_squared_length`) is `296` plus the sum over
the windings of the loops. -/
theorem join_history (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ) (e : ZMod 2)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ)
    (hα : α ∈ Recurrence.retainedTurns h) :
    HasSum (fun f : HistoryGram.Flag h => HistoryGram.historyVector h α v e f ^ 2)
      (296 + (∑' j, ClosedLoops.windingTerm j).re) := by
  have h1 := (HistoryGram.history_squared_length h α v e hv hα).2.1
  rw [(ClosedLoops.hasSum_windingTerm e).tsum_eq, Complex.ofReal_re]
  convert h1 using 1
  ring

end ClosedDescription.HistoryGram
