import Mathlib
import Problem.Graph
import Problem.Returns
import ClosedDescription.Unit.Paths
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Recurrence
import ClosedDescription.History.PathReturns

/-!
# A return made again is the same return made twice

A first return `w` of the walk from the origin (a word of `l` lines, no line twice in succession, back at the
origin after its last line and not before) can be made again at once. The sum of the repeated returns
(`RepeatedReturns.weight`) gives `j` traversals of `w` the term `(4/5) (-Y_w)^j`, the `j`-th power of the
amplitude `Y_w = s_w (i q)^l`, and runs over the traversals that are paths of the walk. Nothing is chosen
there: the word `w` traversed `j` times is a word of the walk like any other.

* **The signed word.** The signed word of `a ++ b` is that of `b` times that of `a` (`spell_append`); the
  word made `j` times spells the `j`-th power (`spell_traversed`) and has `j l` lines (`length_traversed`).
* **The sign.** On the four signed words of the origin the product stays among them and the sign is
  multiplicative (`omegaW_mul`); for a word that ends at the origin the sign of the `j`-th power is the
  `j`-th power of the sign (`sgnW_spell_pow`), and the amplitude of the word made `j` times is the `j`-th
  power of the amplitude (`amplitude_traversed`). Ending at the origin is needed: `[0, 1]` made twice has the
  sign `-1`, while the square of its sign is `1` (`sgnW_pow_needs_closed`).
* **The probability.** A word with a line twice in succession has the probability zero on the walk
  (`wordProb_eq_zero`); a first return made `j ≥ 1` times has the probability `(4/5)(1/4)^{j l}` when
  `j = 1` or its last line differs from its first, and `0` otherwise (`wordProb_traversed`).
* **The term is the record of the word.** The term of a traversal at the weight `r/4` of a step is
  `(-1)^j p(w^j) s(w^j) (i r)^{j l}`: the probability, the sign and the phase of the word `w^j` itself
  (`traversalTerm_eq_record`). The sum over the traversals is therefore the sum over all first returns and
  all numbers of times, the walk itself giving the others the probability zero (`hasSum_recordTerm`); at the
  overlap its real part is the weight of the repeated returns (`repeatedReturns_eq_re`).
* **In the names of matrices.** In a frame that names the quotient, the matrix of the return made `j` times is
  the `j`-th power of the matrix of the return (`prod_traversed`).

`return_made_again` collects the amplitude, the probability and the sum.

Thing: a first return of the walk, made again in succession.
Unknown: the signed word, the sign and the probability of the word made again; its term in the sum of the repeated returns.
Uses: `RepeatedReturns` (`spell`, `traversed`, `traversed_succ`, `endpoint`, `IsFirstReturn`, `NoRepeat`, `Repeatable`, `noRepeat_traversed_iff`, `D_omega_SU`, `SU_spell`, `amplitude`, `Traversal`, `traversalTerm`, `summable_traversalTerm`, `weight`, `overlap`, `overlap_le_one`, `repeatedReturns`); `Recurrence` (`pathProb`, `wordProb`, `B_step`, `wordProb_eq`); `PathReturns` (`spell_eq_word`, `pathResult_firstReturn`, `prod_firstReturn`); `Paths` (`word_append`, `P_append`); `IsFrame.words`; `Problem.Returns` (`OmegaW`, `sgnW`, `D_sg`); Mathlib (`Function.Injective.hasSum_iff`, `HasSum.tsum_eq`).
Gives: `TraversedWord.spell_append`, `TraversedWord.spell_traversed`, `TraversedWord.length_traversed` (1); `TraversedWord.omegaW_mul`, `TraversedWord.sgnW_spell_pow`, `TraversedWord.sgnW_pow_needs_closed` (2); `TraversedWord.amplitude_traversed` (3); `TraversedWord.wordProb_traversed` (4); `TraversedWord.traversalTerm_eq_record` (5); `TraversedWord.hasSum_recordTerm`, `TraversedWord.repeatedReturns_eq_re` (6); `TraversedWord.prod_traversed` (7); `TraversedWord.return_made_again` (8).
-/

namespace ClosedDescription.TraversedWord

open Problem.Graph (vEmpty)
open Problem.Words (U zU gU nU)
open Problem.Returns (OmegaW sgnW)

/-! ## The signed word of a word made again -/

/-- The signed word of two words in succession: the later word stands to the left. -/
theorem spell_append (a b : List (Fin 5)) :
    RepeatedReturns.spell (a ++ b) = RepeatedReturns.spell b * RepeatedReturns.spell a := by
  simp only [PathReturns.spell_eq_word]
  exact word_append a b

/-- The word made `j` times spells the `j`-th power of its signed word. -/
theorem spell_traversed (w : List (Fin 5)) (j : ℕ) :
    RepeatedReturns.spell (RepeatedReturns.traversed w j) = RepeatedReturns.spell w ^ j := by
  induction j with
  | zero =>
    show RepeatedReturns.spell [] = RepeatedReturns.spell w ^ 0
    rw [pow_zero]
    rfl
  | succ j ih =>
    rw [RepeatedReturns.traversed_succ, spell_append, ih, pow_succ]

/-- The word made `j` times has `j` times as many lines. -/
theorem length_traversed (w : List (Fin 5)) (j : ℕ) :
    (RepeatedReturns.traversed w j).length = j * w.length := by
  induction j with
  | zero =>
    show ([] : List (Fin 5)).length = 0 * w.length
    rw [List.length_nil, zero_mul]
  | succ j ih =>
    rw [RepeatedReturns.traversed_succ, List.length_append, ih]
    ring

/-! ## The sign of a word made again -/

/-- On the four signed words of the origin the product stays among them and the sign is multiplicative. -/
theorem omegaW_mul (e : ZMod 2) {x y : U 5} (hx : OmegaW e x) (hy : OmegaW e y) :
    OmegaW e (x * y) ∧ sgnW e (x * y) = sgnW e x * sgnW e y := by
  unfold OmegaW at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    revert e <;> decide +kernel

/-- A word that ends at the origin spells one of the four signed words of the origin. -/
theorem omegaW_spell_of_closed (e : ZMod 2) {w : List (Fin 5)}
    (hw : RepeatedReturns.endpoint vEmpty w = vEmpty) : OmegaW e (RepeatedReturns.spell w) := by
  rw [RepeatedReturns.D_omega_SU, RepeatedReturns.SU_spell, hw]
  try rfl

/-- The powers of a signed word of the origin are signed words of the origin, and the sign of a power is the
power of the sign. -/
theorem omegaW_pow (e : ZMod 2) {x : U 5} (hx : OmegaW e x) (j : ℕ) :
    OmegaW e (x ^ j) ∧ sgnW e (x ^ j) = sgnW e x ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact ⟨by unfold OmegaW; exact Or.inl rfl, (Problem.Returns.D_sg e).1⟩
  | succ j ih =>
    simp only [pow_succ]
    obtain ⟨h1, h2⟩ := omegaW_mul e ih.1 hx
    exact ⟨h1, by rw [h2, ih.2]⟩

/-- **The sign of a word made again.** For a word that ends at the origin, the sign of the `j`-th power of
its signed word is the `j`-th power of its sign. -/
theorem sgnW_spell_pow (e : ZMod 2) {w : List (Fin 5)}
    (hw : RepeatedReturns.endpoint vEmpty w = vEmpty) (j : ℕ) :
    sgnW e (RepeatedReturns.spell w ^ j) = sgnW e (RepeatedReturns.spell w) ^ j :=
  (omegaW_pow e (omegaW_spell_of_closed e hw) j).2

/-- Ending at the origin is needed: the word `[0, 1]` does not end at the origin, its signed word made twice
is the sign `z` (sign `-1`), and the square of its sign is `1`. -/
theorem sgnW_pow_needs_closed (e : ZMod 2) :
    RepeatedReturns.endpoint vEmpty [0, 1] ≠ vEmpty ∧
      sgnW e (RepeatedReturns.spell [0, 1] ^ 2) = -1 ∧
      sgnW e (RepeatedReturns.spell [0, 1]) ^ 2 = 1 := by
  simp only [pow_two]
  revert e
  decide +kernel

/-- **The amplitude of a word made again.** For a word that ends at the origin (a first return in
particular), the amplitude of the word made `j` times is the `j`-th power of its amplitude. -/
theorem amplitude_traversed (e : ZMod 2) (q : ℝ) {w : List (Fin 5)}
    (hw : RepeatedReturns.endpoint vEmpty w = vEmpty) (j : ℕ) :
    RepeatedReturns.amplitude e q (RepeatedReturns.traversed w j) =
      RepeatedReturns.amplitude e q w ^ j := by
  simp only [RepeatedReturns.amplitude]
  rw [spell_traversed, sgnW_spell_pow e hw j, length_traversed, Int.cast_pow, mul_pow _ _ j,
    ← pow_mul, mul_comm w.length j]

/-! ## The probability of a word made again -/

/-- A word that takes a line twice in succession has the probability zero from every arrival: at the
repetition the walk would have to go on along the line of its arrival. -/
theorem pathProb_eq_zero : ∀ (w : List (Fin 5)) (x : Problem.Graph.Flag),
    ¬ RepeatedReturns.NoRepeat w → Recurrence.pathProb x w = 0
  | [], _, h => absurd (show RepeatedReturns.NoRepeat [] from trivial) h
  | [a], _, h => absurd (show RepeatedReturns.NoRepeat [a] from trivial) h
  | s :: t :: v, x, h => by
      have hval : Recurrence.pathProb x (s :: t :: v) =
          (Problem.Graph.B (Problem.Graph.step x.1 s, s) x : ℚ) / 4 *
            Recurrence.pathProb (Problem.Graph.step x.1 s, s) (t :: v) := rfl
      rw [hval]
      by_cases hst : s = t
      · rw [← hst]
        have h0 : Recurrence.pathProb (Problem.Graph.step x.1 s, s) (s :: v) = 0 := by
          have hval2 : Recurrence.pathProb (Problem.Graph.step x.1 s, s) (s :: v) =
              (Problem.Graph.B (Problem.Graph.step (Problem.Graph.step x.1 s, s).1 s, s)
                (Problem.Graph.step x.1 s, s) : ℚ) / 4 *
                Recurrence.pathProb (Problem.Graph.step (Problem.Graph.step x.1 s, s).1 s, s) v := rfl
          rw [hval2, Recurrence.B_step]
          simp
        rw [h0, mul_zero]
      · have h1 : ¬ RepeatedReturns.NoRepeat (t :: v) := fun h1 =>
          h (show s ≠ t ∧ RepeatedReturns.NoRepeat (t :: v) from ⟨hst, h1⟩)
        rw [pathProb_eq_zero (t :: v) _ h1, mul_zero]

/-- A word that takes a line twice in succession has the probability zero on the walk. -/
theorem wordProb_eq_zero {w : List (Fin 5)} (hw : ¬ RepeatedReturns.NoRepeat w) :
    Recurrence.wordProb w = 0 := by
  unfold Recurrence.wordProb
  exact Finset.sum_eq_zero fun t _ => by rw [pathProb_eq_zero w _ hw, mul_zero]

/-- A nonempty word made at least once is not empty. -/
theorem traversed_ne_nil {w : List (Fin 5)} (hw : w ≠ []) {j : ℕ} (hj : 1 ≤ j) :
    RepeatedReturns.traversed w j ≠ [] := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  intro h
  have h2 := congrArg List.length h
  rw [RepeatedReturns.traversed_succ, List.length_append, List.length_nil] at h2
  exact hw (List.eq_nil_of_length_eq_zero (by omega))

/-- A first return made once, or made again when its last line differs from its first, takes no line twice
in succession. -/
theorem noRepeat_traversed {w : List (Fin 5)} (hw : RepeatedReturns.IsFirstReturn w) {j : ℕ}
    (hj : 1 ≤ j) (hc : j = 1 ∨ RepeatedReturns.Repeatable w) :
    RepeatedReturns.NoRepeat (RepeatedReturns.traversed w j) := by
  rcases Nat.lt_or_ge j 2 with h | h
  · obtain rfl : j = 1 := by omega
    show RepeatedReturns.NoRepeat (w ++ [])
    rw [List.append_nil]
    exact hw.2.1
  · rcases hc with h1 | h1
    · omega
    · exact (RepeatedReturns.noRepeat_traversed_iff hw.1 hw.2.1 j h).2 h1

open Classical in
/-- **The probability of a first return made again.** On the walk, a first return made `j ≥ 1` times has
the probability `(4/5)(1/4)^{j l}` when `j = 1` or its last line differs from its first, and `0` otherwise. -/
theorem wordProb_traversed {w : List (Fin 5)} (hw : RepeatedReturns.IsFirstReturn w) (j : ℕ)
    (hj : 1 ≤ j) :
    Recurrence.wordProb (RepeatedReturns.traversed w j) =
      if j = 1 ∨ RepeatedReturns.Repeatable w then (4 / 5) * (1 / 4) ^ (j * w.length) else 0 := by
  by_cases hc : j = 1 ∨ RepeatedReturns.Repeatable w
  · rw [ite_eq_left hc, Recurrence.wordProb_eq _ (traversed_ne_nil hw.1 hj) (noRepeat_traversed hw hj hc),
      length_traversed]
  · rw [ite_eq_right hc]
    have h2 : 2 ≤ j := by
      by_contra h
      exact hc (Or.inl (by omega))
    exact wordProb_eq_zero fun h =>
      hc (Or.inr ((RepeatedReturns.noRepeat_traversed_iff hw.1 hw.2.1 j h2).1 h))

/-! ## The term of a traversal is the record of that word -/

/-- The algebra of the term: `(4/5)(-(A (Q/4)^l))^j = (-1)^j ((4/5)(1/4)^{j l}) A^j Q^{j l}`. -/
theorem term_algebra (A Q : ℂ) (j l : ℕ) :
    (4 / 5 : ℂ) * (-(A * (Q / 4) ^ l)) ^ j =
      (-1 : ℂ) ^ j * ((4 / 5 : ℂ) * (1 / 4 : ℂ) ^ (j * l)) * A ^ j * Q ^ (j * l) := by
  rw [div_eq_mul_one_div Q 4, mul_pow Q, neg_pow, mul_pow A, mul_pow (Q ^ l), ← pow_mul, ← pow_mul,
    mul_comm l j]
  ring

/-- **The term of a traversal is the record of that word.** At the weight `r/4` of a step, the term of `j`
traversals of a first return `w` is `(-1)^j` times the probability of the word `w^j` on the walk, its sign
and its phase `(i r)^{j l}`. -/
theorem traversalTerm_eq_record (e : ZMod 2) (r : ℝ) (x : RepeatedReturns.Traversal) :
    RepeatedReturns.traversalTerm e (r / 4) x =
      (-1 : ℂ) ^ x.1.2 * (Recurrence.wordProb (RepeatedReturns.traversed x.1.1 x.1.2) : ℂ) *
        (sgnW e (RepeatedReturns.spell (RepeatedReturns.traversed x.1.1 x.1.2)) : ℂ) *
        (Complex.I * r) ^ (x.1.2 * x.1.1.length) := by
  obtain ⟨⟨w, j⟩, hw, hj, hc⟩ := x
  have hw' : RepeatedReturns.IsFirstReturn w := hw
  have hj' : 1 ≤ j := hj
  have hc' : j = 1 ∨ RepeatedReturns.Repeatable w := hc
  show (4 / 5 : ℂ) * (-(RepeatedReturns.amplitude e (r / 4) w)) ^ j =
    (-1 : ℂ) ^ j * (Recurrence.wordProb (RepeatedReturns.traversed w j) : ℂ) *
      (sgnW e (RepeatedReturns.spell (RepeatedReturns.traversed w j)) : ℂ) *
      (Complex.I * r) ^ (j * w.length)
  have h4 : Complex.I * ((r / 4 : ℝ) : ℂ) = Complex.I * r / 4 := by
    push_cast
    ring
  have hamp : RepeatedReturns.amplitude e (r / 4) w =
      (sgnW e (RepeatedReturns.spell w) : ℂ) * (Complex.I * r / 4) ^ w.length := by
    rw [RepeatedReturns.amplitude, h4]
  have hprob : ((4 / 5 * (1 / 4) ^ (j * w.length) : ℚ) : ℂ) =
      (4 / 5 : ℂ) * (1 / 4 : ℂ) ^ (j * w.length) := by
    push_cast
    ring
  rw [wordProb_traversed hw' j hj', ite_eq_left hc', hprob, spell_traversed,
    sgnW_spell_pow e hw'.2.2.1 j, Int.cast_pow, hamp]
  exact term_algebra _ _ j w.length

/-! ## The sum over the words of the walk -/

/-- The record of the word `w` made `j` times: `(-1)^j` times its probability on the walk, its sign and its
phase at the factor `i r` of a step. -/
noncomputable def recordTerm (e : ZMod 2) (r : ℝ) (p : List (Fin 5) × ℕ) : ℂ :=
  (-1 : ℂ) ^ p.2 * (Recurrence.wordProb (RepeatedReturns.traversed p.1 p.2) : ℂ) *
    (sgnW e (RepeatedReturns.spell (RepeatedReturns.traversed p.1 p.2)) : ℂ) *
    (Complex.I * r) ^ (p.2 * p.1.length)

/-- A traversal as a pair of a first return and a number of times. -/
def traversalPair (x : RepeatedReturns.Traversal) :
    {p : List (Fin 5) × ℕ // RepeatedReturns.IsFirstReturn p.1 ∧ 1 ≤ p.2} :=
  ⟨x.1, x.2.1, x.2.2.1⟩

theorem traversalPair_injective : Function.Injective traversalPair := by
  intro x y h
  have h1 : (traversalPair x).1 = (traversalPair y).1 := congrArg Subtype.val h
  exact Subtype.ext h1

/-- A pair that is not a traversal has the record zero: the walk gives its word the probability zero. -/
theorem recordTerm_off (e : ZMod 2) (r : ℝ)
    (p : {p : List (Fin 5) × ℕ // RepeatedReturns.IsFirstReturn p.1 ∧ 1 ≤ p.2})
    (hp : p ∉ Set.range traversalPair) : recordTerm e r p.1 = 0 := by
  obtain ⟨⟨w, j⟩, hw, hj⟩ := p
  have hw' : RepeatedReturns.IsFirstReturn w := hw
  have hj' : 1 ≤ j := hj
  have hc : ¬ (j = 1 ∨ RepeatedReturns.Repeatable w) := fun hc => hp ⟨⟨(w, j), hw', hj', hc⟩, rfl⟩
  have h0 : Recurrence.wordProb (RepeatedReturns.traversed w j) = 0 := by
    rw [wordProb_traversed hw' j hj', ite_eq_right hc]
  show (-1 : ℂ) ^ j * (Recurrence.wordProb (RepeatedReturns.traversed w j) : ℂ) *
      (sgnW e (RepeatedReturns.spell (RepeatedReturns.traversed w j)) : ℂ) *
      (Complex.I * r) ^ (j * w.length) = 0
  rw [h0]
  simp

/-- **The sum over the words of the walk.** For `0 ≤ r ≤ 1`, the records of all first returns made any number
`j ≥ 1` of times add up to the weight of the repeated returns at the weight `r/4` of a step: the pairs that
are not traversals have the record zero. -/
theorem hasSum_recordTerm (e : ZMod 2) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasSum (fun p : {p : List (Fin 5) × ℕ // RepeatedReturns.IsFirstReturn p.1 ∧ 1 ≤ p.2} =>
      recordTerm e r p.1) (RepeatedReturns.weight e (r / 4)) := by
  have hq0 : 0 ≤ r / 4 := by positivity
  have hq1 : r / 4 ≤ 1 / 4 := by linarith
  have hcomp : (fun p : {p : List (Fin 5) × ℕ // RepeatedReturns.IsFirstReturn p.1 ∧ 1 ≤ p.2} =>
      recordTerm e r p.1) ∘ traversalPair = RepeatedReturns.traversalTerm e (r / 4) := by
    funext x
    exact (traversalTerm_eq_record e r x).symm
  rw [← traversalPair_injective.hasSum_iff (fun p hp => recordTerm_off e r p hp), hcomp]
  exact (RepeatedReturns.summable_traversalTerm e hq0 hq1).hasSum

/-- At the overlap, the weight of the repeated returns is the real part of the sum over the words of the
walk. -/
theorem repeatedReturns_eq_re (e : ZMod 2) :
    RepeatedReturns.repeatedReturns e =
      (∑' p : {p : List (Fin 5) × ℕ // RepeatedReturns.IsFirstReturn p.1 ∧ 1 ≤ p.2},
        recordTerm e (Real.sqrt RepeatedReturns.overlap) p.1).re := by
  rw [(hasSum_recordTerm e (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.2 RepeatedReturns.overlap_le_one)).tsum_eq]
  rfl

/-! ## In the names of matrices -/

section Matrices

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **The matrix of a return made again.** In a frame that names the quotient, the product of the matrices
of the lines of a first return made `j` times, the latest leftmost, is the `j`-th power of its result times
one. -/
theorem prod_traversed (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1)
    {w : List (Fin 5)} (hw : RepeatedReturns.IsFirstReturn w) (j : ℕ) :
    Problem.Words.P γ (RepeatedReturns.traversed w j).reverse =
      (sgnW e (RepeatedReturns.spell w) : ℂ) ^ j • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  induction j with
  | zero =>
    show Problem.Words.P γ ([] : List (Fin 5)).reverse = _
    rw [List.reverse_nil, Problem.Words.P_nil, pow_zero, one_smul]
  | succ j ih =>
    rw [RepeatedReturns.traversed_succ, List.reverse_append, P_append, ih,
      PathReturns.prod_firstReturn h he hw, PathReturns.pathResult_firstReturn e hw,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_succ]

end Matrices

/-! ## One statement -/

open Classical in
/-- **A return made again is the same return made twice.** For a word that ends at the origin the amplitude of
the word made `j` times is the `j`-th power of its amplitude; on the walk a first return made `j ≥ 1` times has
the probability `(4/5)(1/4)^{j l}` when it is a path and `0` when it is not; so the records of all first returns
and all numbers of times add up to the weight of the repeated returns, whose real part at the overlap is
`repeatedReturns`. -/
theorem return_made_again (e : ZMod 2) :
    (∀ (q : ℝ) (w : List (Fin 5)), RepeatedReturns.endpoint vEmpty w = vEmpty → ∀ j : ℕ,
        RepeatedReturns.amplitude e q (RepeatedReturns.traversed w j) =
          RepeatedReturns.amplitude e q w ^ j) ∧
    (∀ w : List (Fin 5), RepeatedReturns.IsFirstReturn w → ∀ j : ℕ, 1 ≤ j →
        Recurrence.wordProb (RepeatedReturns.traversed w j) =
          if j = 1 ∨ RepeatedReturns.Repeatable w then (4 / 5) * (1 / 4) ^ (j * w.length) else 0) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        HasSum (fun p : {p : List (Fin 5) × ℕ // RepeatedReturns.IsFirstReturn p.1 ∧ 1 ≤ p.2} =>
          recordTerm e r p.1) (RepeatedReturns.weight e (r / 4))) ∧
    RepeatedReturns.repeatedReturns e =
      (∑' p : {p : List (Fin 5) × ℕ // RepeatedReturns.IsFirstReturn p.1 ∧ 1 ≤ p.2},
        recordTerm e (Real.sqrt RepeatedReturns.overlap) p.1).re :=
  ⟨fun q _ hw j => amplitude_traversed e q hw j,
    fun _ hw j hj => wordProb_traversed hw j hj,
    fun _ hr0 hr1 => hasSum_recordTerm e hr0 hr1,
    repeatedReturns_eq_re e⟩

end ClosedDescription.TraversedWord
