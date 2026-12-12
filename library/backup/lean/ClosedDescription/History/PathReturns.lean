import Mathlib
import Problem.Graph
import Problem.Returns
import ClosedDescription.Unit.Paths
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Recurrence

/-!
# The first returns of the walk as sums over the paths of the description by signed paths

The walk of the changes of line on the eighty arrivals has its first returns to the origin as two power
series: `F` counts them and `Φ` counts them with the signs of their words (`Problem.Returns`). The
description by signed paths gives every path a result, read off its signed word alone: `1`, `-1` or `0`
(`pathResult`). This file joins the two.

* **Back at the origin is a result.** The word spelled along a path is its signed word
  (`spell_eq_word`), and a path has a result exactly when the walk along it is back at the origin
  (`pathResult_ne_zero_iff`). So the first returns of the walk (no line twice in succession, back at the
  origin for the first time at the end) are read off the results alone (`IsPathFirstReturn`,
  `isPathFirstReturn_iff`, `pathFirstReturns_eq`), in either quotient of the signed words, and the result
  of a first return is the sign of its word (`pathResult_firstReturn`).
* **The join.** The coefficient of `z^n` in `F` is the sum, over the first returns of `n` lines, of their
  probabilities on the walk; the coefficient of `z^n` in `Φ` is the same sum with every path multiplied by
  its result (`join`, `coeff_Phi_eq_sum_paths`). The probabilities of all paths of `n` lines add up to one
  (`sum_wordProb`); the two quotients give the same `Φ` (`Phi_quotients`); on a disc the two sums over the
  paths are the closed forms of `F` and `Φ` (`hasSum_F_paths`, `hasSum_Phi_paths`).
* **In the names of matrices.** In a frame that names the quotient, the product of the matrices of the
  lines of a first return, the latest leftmost, is its result times one (`prod_firstReturn`): the first
  system after the path gives back the pair times its result (`firstReturn_on_pair`). For every frame and
  either quotient, the coefficient of `z^n` in `Φ` is the sum of the probabilities times a quarter of the
  traces (`coeff_Phi_eq_sum_trace`), a quarter of the trace of one matrix (`coeff_Phi_eq_trace_sum`). As
  one amplitude on paths, the first returns of `n` lines with their probabilities have the result `Φ_n`
  (`firstReturnAmp`, `result_firstReturnAmp`) and a matrix whose quarter trace is `Φ_n`
  (`matrix_firstReturnAmp`, `coeff_Phi_eq_trace_matrix`).

Thing: the first returns of the walk without reversal, in the description by signed paths.
Unknown: the series of the first returns as sums over the paths, without and with their results.
Uses: `pathResult`, `Path.word`, `PathAmp.matrix`, `PathAmp.result`, `PathAmp.pathResult_eq_trace`, `PathAmp.result_eq_trace'` (`Paths`); `IsFrame.words`; `F`, `Phi` (`Problem.Returns`); `RepeatedReturns.IsFirstReturn`, `FRset`, `spell`, `omegaW_spell`, `sum_sgn_FRset`, `sretW_eq_sum_sretLines`, `coeff_Phi_closed`, `Phi_value`; `Recurrence.wordProb`, `coeff_F_eq_sum`, `hasSum_firstReturn`.
Gives: `PathReturns.isPathFirstReturn_iff` (the first returns read off the results); `PathReturns.join` (the coefficients of `F` and `Φ` as sums over the paths, without and with their results); `PathReturns.prod_firstReturn` (the matrix of a first return is its result times one); `PathReturns.coeff_Phi_eq_sum_trace` (the same sum as traces, in every frame).
-/

namespace ClosedDescription.PathReturns

open Problem.Words Problem.Returns PowerSeries
open Problem.Graph (vEmpty)

/-! ## The word spelled along a path -/

/-- Spelling a path onto a word multiplies the word from the left by the signed word of the path. -/
theorem foldl_gU (u : Path) (x : U 5) :
    u.foldl (fun y s => gU s * y) x = P gU u.reverse * x := by
  induction u generalizing x with
  | nil => simp
  | cons s u ih =>
    simp only [List.foldl_cons, List.reverse_cons, P_append, P_cons, P_nil, mul_one]
    rw [ih, mul_assoc]

/-- The word spelled along a path is its signed word. -/
theorem spell_eq_word (u : Path) : RepeatedReturns.spell u = Path.word u := by
  show u.foldl (fun y s => gU s * y) 1 = P gU u.reverse
  rw [foldl_gU, mul_one]

/-! ## Back at the origin is a result -/

theorem sgnW_ne_zero (e : ZMod 2) (x : U 5) : (sgnW e x : ℂ) ≠ 0 := by
  unfold sgnW
  split_ifs <;> norm_num

/-- A path has a result exactly when its signed word is one of the four words of the origin. -/
theorem pathResult_ne_zero_iff_omega (e : ZMod 2) (u : Path) :
    pathResult e u ≠ 0 ↔ OmegaW e (Path.word u) := by
  unfold pathResult
  by_cases h : OmegaW e (Path.word u)
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => sgnW_ne_zero e _⟩
  · rw [ite_eq_right h]
    exact ⟨fun h0 => absurd rfl h0, fun h1 => absurd h1 h⟩

/-- **A path has a result exactly when the walk along it is back at the origin.** -/
theorem pathResult_ne_zero_iff (e : ZMod 2) (u : Path) :
    pathResult e u ≠ 0 ↔ RepeatedReturns.endpoint vEmpty u = vEmpty := by
  rw [pathResult_ne_zero_iff_omega, RepeatedReturns.D_omega_SU, ← spell_eq_word,
    RepeatedReturns.SU_spell]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    rw [h]
    try rfl

theorem pathResult_eq_zero_iff (e : ZMod 2) (u : Path) :
    pathResult e u = 0 ↔ RepeatedReturns.endpoint vEmpty u ≠ vEmpty := by
  constructor
  · intro h0 hu
    exact (pathResult_ne_zero_iff e u).2 hu h0
  · intro hu
    by_contra h0
    exact hu ((pathResult_ne_zero_iff e u).1 h0)

/-! ## The first returns read off the results -/

/-- A first return in the description by signed paths: the path is not empty and takes no line twice in
succession; it has a result, and no shorter nonempty beginning of it has one. -/
def IsPathFirstReturn (e : ZMod 2) (u : Path) : Prop :=
  u ≠ [] ∧ RepeatedReturns.NoRepeat u ∧ pathResult e u ≠ 0 ∧
    ∀ k : ℕ, 0 < k → k < u.length → pathResult e (u.take k) = 0

/-- **The first returns read off the results.** A path is a first return of the walk (no line twice in
succession, back at the origin for the first time at the end) exactly when it is a first return of the
description by signed paths, in either quotient of the signed words. -/
theorem isPathFirstReturn_iff (e : ZMod 2) (u : Path) :
    IsPathFirstReturn e u ↔ RepeatedReturns.IsFirstReturn u := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, (pathResult_ne_zero_iff e u).1 h3,
      fun k hk hkl => (pathResult_eq_zero_iff e _).1 (h4 k hk hkl)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, (pathResult_ne_zero_iff e u).2 h3,
      fun k hk hkl => (pathResult_eq_zero_iff e _).2 (h4 k hk hkl)⟩

open Classical in
/-- The first returns of `n` lines of the description by signed paths. -/
noncomputable def pathFirstReturns (e : ZMod 2) (n : ℕ) : Finset Path :=
  (RepeatedReturns.words n).filter (IsPathFirstReturn e)

open Classical in
/-- They are the first returns of `n` lines of the walk. -/
theorem pathFirstReturns_eq (e : ZMod 2) (n : ℕ) :
    pathFirstReturns e n = RepeatedReturns.FRset n := by
  ext u
  rw [RepeatedReturns.mem_FRset, pathFirstReturns, Finset.mem_filter, RepeatedReturns.mem_words,
    isPathFirstReturn_iff]

theorem mem_pathFirstReturns {e : ZMod 2} {n : ℕ} {u : Path} :
    u ∈ pathFirstReturns e n ↔ u.length = n ∧ RepeatedReturns.IsFirstReturn u := by
  rw [pathFirstReturns_eq, RepeatedReturns.mem_FRset]

/-- **The result of a first return is the sign of its word.** -/
theorem pathResult_firstReturn (e : ZMod 2) {u : Path} (hu : RepeatedReturns.IsFirstReturn u) :
    pathResult e u = (sgnW e (RepeatedReturns.spell u) : ℂ) := by
  have hΩ : OmegaW e (Path.word u) := by
    rw [← spell_eq_word]
    exact RepeatedReturns.omegaW_spell e hu
  unfold pathResult
  rw [ite_eq_left hΩ, spell_eq_word]

/-! ## The probability of a path -/

/-- The probabilities of the paths of `l` lines from one arrival add up to one: at each step the walk
`B/4` goes on along one of the four other lines. -/
theorem sum_pathProb (l : ℕ) (x : Problem.Graph.Flag) :
    ∑ u ∈ RepeatedReturns.words l, Recurrence.pathProb x u = 1 := by
  induction l generalizing x with
  | zero =>
    rw [show RepeatedReturns.words 0 = {[]} from rfl, Finset.sum_singleton]
    rfl
  | succ l ih =>
    rw [RepeatedReturns.sum_words_succ]
    have h1 : ∀ s : Fin 5, ∑ w ∈ RepeatedReturns.words l, Recurrence.pathProb x (s :: w) =
        if s = x.2 then 0 else 1 / 4 := by
      intro s
      have h2 : ∀ w, Recurrence.pathProb x (s :: w) =
          ((Problem.Graph.B (Problem.Graph.step x.1 s, s) x : ℕ) : ℚ) / 4 *
            Recurrence.pathProb (Problem.Graph.step x.1 s, s) w := fun w => rfl
      simp only [h2]
      rw [← Finset.mul_sum, ih, Recurrence.B_step]
      split_ifs <;> norm_num
    simp only [h1]
    rw [Fin.sum_univ_five]
    rcases x with ⟨S, t⟩
    fin_cases t <;> simp <;> norm_num

/-- **The probabilities of all paths of `l` lines add up to one**; a path that takes a line twice in
succession has the probability zero. -/
theorem sum_wordProb (l : ℕ) : ∑ u ∈ RepeatedReturns.words l, Recurrence.wordProb u = 1 := by
  unfold Recurrence.wordProb
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_pathProb, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-! ## The join -/

/-- The coefficients of `Φ` as sums over the first returns: the probability of each path times the sign
of its word. -/
theorem coeff_Phi_eq_sum_sgn (e : ZMod 2) (n : ℕ) :
    coeff n (Phi e) = ∑ u ∈ RepeatedReturns.FRset n,
      Recurrence.wordProb u * (sgnW e (RepeatedReturns.spell u) : ℚ) := by
  have hsum : ∑ u ∈ RepeatedReturns.FRset n,
      Recurrence.wordProb u * (sgnW e (RepeatedReturns.spell u) : ℚ) =
      (4 / 5 * (1 / 4 : ℚ) ^ n) *
        ∑ u ∈ RepeatedReturns.FRset n, (sgnW e (RepeatedReturns.spell u) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hl, hfr⟩ := RepeatedReturns.mem_FRset.1 hu
    rw [Recurrence.wordProb_firstReturn hfr, hl]
  rw [hsum]
  match n with
  | 0 =>
    rw [RepeatedReturns.FRset_zero, (RepeatedReturns.coeff_Phi_low e).1]
    simp
  | 1 =>
    rw [RepeatedReturns.FRset_one, (RepeatedReturns.coeff_Phi_low e).2.1]
    simp
  | m + 2 =>
    have hc : coeff (m + 2) (Phi e) = (sretW e (m + 1) : ℚ) / (5 * 4 ^ (m + 2)) :=
      coeff_Phi_succ e (m + 1)
    have h1 : (∑ u ∈ RepeatedReturns.FRset (m + 2), sgnW e (RepeatedReturns.spell u)) * 4 =
        sretW e (m + 1) := by
      rw [RepeatedReturns.sum_sgn_FRset e m, RepeatedReturns.sretW_eq_sum_sretLines e m]
      ring
    have h2 : (∑ u ∈ RepeatedReturns.FRset (m + 2), (sgnW e (RepeatedReturns.spell u) : ℚ)) * 4 =
        (sretW e (m + 1) : ℚ) := by
      exact_mod_cast h1
    rw [hc, ← h2, one_div_pow]
    ring

/-- **The first returns with their results.** The coefficient of `z^n` in `Φ` is the sum, over the first
returns of `n` lines, of the probability of each path times its result. -/
theorem coeff_Phi_eq_sum_paths (e : ZMod 2) (n : ℕ) :
    ((coeff n (Phi e) : ℚ) : ℂ) =
      ∑ u ∈ pathFirstReturns e n, (Recurrence.wordProb u : ℂ) * pathResult e u := by
  rw [coeff_Phi_eq_sum_sgn, pathFirstReturns_eq]
  push_cast
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [pathResult_firstReturn e (RepeatedReturns.mem_FRset.1 hu).2]

/-- **The join.** The coefficient of `z^n` in `F` is the sum, over the first returns of `n` lines of the
description by signed paths, of their probabilities on the walk; the coefficient of `z^n` in `Φ` is the
same sum with every path multiplied by its result. -/
theorem join (e : ZMod 2) (n : ℕ) :
    coeff n F = ∑ u ∈ pathFirstReturns e n, Recurrence.wordProb u ∧
      ((coeff n (Phi e) : ℚ) : ℂ) =
        ∑ u ∈ pathFirstReturns e n, (Recurrence.wordProb u : ℂ) * pathResult e u := by
  refine ⟨?_, coeff_Phi_eq_sum_paths e n⟩
  rw [pathFirstReturns_eq]
  exact Recurrence.coeff_F_eq_sum n

/-- The two quotients of the signed words give the same `Φ`. -/
theorem Phi_quotients : Phi 0 = Phi 1 := by
  ext k
  by_cases hk : ∃ m, k = 2 * m + 4
  · obtain ⟨m, rfl⟩ := hk
    rw [(RepeatedReturns.coeff_Phi_closed 0 m).1, (RepeatedReturns.coeff_Phi_closed 1 m).1]
  · simp only [not_exists] at hk
    rw [RepeatedReturns.coeff_Phi_zero 0 k hk, RepeatedReturns.coeff_Phi_zero 1 k hk]

/-- The series over the first returns converges for `|z| ≤ 21/20` to
`F(z) = z⁴ (1 + z)/(16 - 8z - 3z² - 3z³)`. -/
theorem hasSum_F_paths (e : ZMod 2) {z : ℝ} (hz : |z| ≤ 21 / 20) :
    HasSum (fun n => ((∑ u ∈ pathFirstReturns e n, Recurrence.wordProb u : ℚ) : ℝ) * z ^ n)
      (Problem.System.Fz z) := by
  have hf : (fun n => ((∑ u ∈ pathFirstReturns e n, Recurrence.wordProb u : ℚ) : ℝ) * z ^ n) =
      fun n => Recurrence.firstReturn n * z ^ n := by
    funext n
    rw [Recurrence.firstReturn, (join e n).1]
  rw [hf]
  exact Recurrence.hasSum_firstReturn hz

/-- The series over the first returns with their results converges on the closed unit disc to
`Φ(z) = -z⁴/(16 + 3z²)`. -/
theorem hasSum_Phi_paths (e : ZMod 2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n => (∑ u ∈ pathFirstReturns e n, (Recurrence.wordProb u : ℂ) * pathResult e u) * z ^ n)
      (Problem.System.PhiC z) := by
  have hf : (fun n => (∑ u ∈ pathFirstReturns e n,
      (Recurrence.wordProb u : ℂ) * pathResult e u) * z ^ n) =
      fun n => ((coeff n (Phi e) : ℚ) : ℂ) * z ^ n := by
    funext n
    rw [coeff_Phi_eq_sum_paths]
  rw [hf]
  exact RepeatedReturns.Phi_value e hz

/-! ## In the names of matrices -/

section Matrices

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **The matrix of a first return.** In a frame that names the quotient `e`, the product of the matrices
of the lines of a first return, the latest leftmost, is its result times one. -/
theorem prod_firstReturn (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1) {u : Path}
    (hu : RepeatedReturns.IsFirstReturn u) :
    P γ u.reverse = pathResult e u • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : P γ u.reverse = h.words (Path.word u) := PathAmp.P_eq_phi h u.reverse
  have hΩ : Path.word u = 1 ∨ Path.word u = zU ∨ Path.word u = nU e ∨
      Path.word u = zU * nU e := by
    rw [← spell_eq_word]
    exact RepeatedReturns.omegaW_spell e hu
  rw [h1, pathResult_firstReturn e hu, spell_eq_word]
  obtain ⟨s1, s2, s3, s4⟩ := D_sg e
  rcases hΩ with hy | hy | hy | hy
  · rw [hy, map_one, s1]
    simp
  · rw [hy, h.words_z, s2]
    simp
  · rw [hy, he, s3]
    simp
  · rw [hy, map_mul, h.words_z, he, s4]
    simp

/-- The first system after a first return gives back the pair times the result of the path: for the
matrix of coefficients `B` of a pair, `Γ_u B = r(u) B`. -/
theorem firstReturn_on_pair (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1) {u : Path}
    (hu : RepeatedReturns.IsFirstReturn u) (Ω : PairState 4) :
    P γ u.reverse * Ω.B = pathResult e u • Ω.B := by
  rw [prod_firstReturn h he hu, Matrix.smul_mul, Matrix.one_mul]

/-- **The join in the names of matrices.** For every frame and either quotient, the coefficient of `z^n`
in `Φ` is the sum, over the first returns of `n` lines, of the probability of each path times a quarter of
the trace of the product of the matrices of its lines. -/
theorem coeff_Phi_eq_sum_trace (h : IsFrame J γ) (e : ZMod 2) (n : ℕ) :
    ((coeff n (Phi e) : ℚ) : ℂ) =
      ∑ u ∈ pathFirstReturns e n, (Recurrence.wordProb u : ℂ) * ((P γ u.reverse).trace / 4) := by
  obtain ⟨e0, he0⟩ := PathAmp.exists_quotient' h
  have hΦ : Phi e = Phi e0 := by
    rcases zmod2_cases e with rfl | rfl <;> rcases zmod2_cases e0 with rfl | rfl
    · rfl
    · exact Phi_quotients
    · exact Phi_quotients.symm
    · rfl
  rw [hΦ, coeff_Phi_eq_sum_paths e0 n]
  simp only [pathFirstReturns_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [PathAmp.pathResult_eq_trace h he0 u]

/-- The same as a quarter of the trace of one matrix: the sum of the matrices of the first returns of
`n` lines, each with its probability. -/
theorem coeff_Phi_eq_trace_sum (h : IsFrame J γ) (e : ZMod 2) (n : ℕ) :
    ((coeff n (Phi e) : ℚ) : ℂ) =
      (∑ u ∈ pathFirstReturns e n, (Recurrence.wordProb u : ℂ) • P γ u.reverse).trace / 4 := by
  rw [coeff_Phi_eq_sum_trace h e n, Matrix.trace_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

end Matrices

/-! ## As one amplitude on paths -/

/-- The first returns of `n` lines as one amplitude on paths: each path with its probability. -/
noncomputable def firstReturnAmp (n : ℕ) : PathAmp :=
  (RepeatedReturns.FRset n).toList.map fun u => ((Recurrence.wordProb u : ℂ), u)

/-- Its result is the coefficient of `z^n` in `Φ`. -/
theorem result_firstReturnAmp (e : ZMod 2) (n : ℕ) :
    (firstReturnAmp n).result e = ((coeff n (Phi e) : ℚ) : ℂ) := by
  rw [coeff_Phi_eq_sum_paths, pathFirstReturns_eq, PathAmp.result, firstReturnAmp, List.map_map]
  exact Finset.sum_map_toList _ _

/-- Its matrix in a frame is the sum of the matrices of the first returns, each with its probability. -/
theorem matrix_firstReturnAmp (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (n : ℕ) :
    PathAmp.matrix γ (firstReturnAmp n) =
      ∑ u ∈ RepeatedReturns.FRset n, (Recurrence.wordProb u : ℂ) • P γ u.reverse := by
  rw [PathAmp.matrix, firstReturnAmp, List.map_map]
  exact Finset.sum_map_toList _ _

/-- In a frame that names the quotient, the coefficient of `z^n` in `Φ` is a quarter of the trace of the
matrix of this amplitude on paths. -/
theorem coeff_Phi_eq_trace_matrix {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1) (n : ℕ) :
    ((coeff n (Phi e) : ℚ) : ℂ) = (PathAmp.matrix γ (firstReturnAmp n)).trace / 4 := by
  rw [← result_firstReturnAmp e n]
  exact PathAmp.result_eq_trace' h he (firstReturnAmp n)

end ClosedDescription.PathReturns
