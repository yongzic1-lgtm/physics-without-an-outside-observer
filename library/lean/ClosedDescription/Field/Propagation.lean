import Mathlib
import Problem.Graph
import Problem.PairDefs
import ClosedDescription.Laws.Motion

/-!
# Position and propagation

A walk on the sixteen joint outcomes is a word of lines. What a second system can tell apart about a
word is its **alternating count** `n(w) = ∑_r (-1)^(r-1) e_{t_r} ∈ ℤ⁵`: the count splits over
concatenation, does not change when a step is taken twice in succession, and has `𝟏 · n = 0` or `1`
according to the parity of the word (`altCount_append`, `altCount_append_cons_cons`, `sum_altCount`); the
end of the walk is read off it modulo two (`walkEnd_eq`).

**Telling the count apart.** When the second system answers the steps along one line `j ≠ h` by
`R_j = cos θ γ_h + sin θ γ_j` and every other step by `γ_h`, its record after the word is
`R_w = e^{(-1)^{|w|-1} θ n_j(w) K} γ_h^{|w|}` with `K = γ_j γ_h` (`answer_eq`). Two words to one end of equal
parity overlap with `cos²[θ (n_j(w) - n_j(w'))]`; words of opposite parity have orthogonal records
(`overlap_sq`, `quarter_trace_answer_odd`). So the record at all angles and lines fixes the whole count
(`altCount_eq_of_answers`); for the returns `hkahak` and `hakahk` at `θ = π/4` the overlaps with staying are
`0` and `1` (`overlap_words`).

**The position.** A displacement that adds over successive pairs of steps and is unchanged when a step is
inserted twice is `ξ · n(w)` (`Reading.eq_dot_count`); two readings agree when their `ξ` differ by a multiple of
`𝟏`, a space of dimension four (`readings_agree_iff`, `finrank_readings`). With five directions of Gram matrix
`δ_st - 1/5` (forced by the relabelling of the lines and the rank, `gram_alpha_beta`) the directions add up to
zero and `V Vᵀ = I` (`IsDirections.mul_transpose`), and the position `ε V n` determines the count
(`altCount_eq_of_position_eq`); the counts are exactly the integer vectors with `𝟏 · n ∈ {0, 1}`
(`range_altCount`), and the two sheets are disjoint (`sheets_disjoint`).

**The field on the positions.** A plane wave on the two sheets sees the symbol `[[5, -Z], [-Z̄, 5]]`
(`planeWave_laplacian`, `waveSymbol_eigen`); its lower band satisfies `|λ₋ - ϑ/2| ≤ ϑ²/3`, `ϑ = ε²|p|²`
(`band_directions`). For two sources at relative rest on a shared line `t`, the axis is `ℤ τ_t` with
`|τ_t| = 2√5 ε` (`axis`, `norm_tau`), the transverse steps `u_s` have Gram `ε²(δ - 1/4)` and are carried by an
orthogonal map onto the tetrahedron `(ε/2)(±1, ±1, ±1)` (`tetraMap_uvec`, `tetraMap_transpose_mul`), both sheets
project onto the body-centred cubic lattice (`bcc_iff`, `proj_sheet_iff`) with cell `ε³/2` (`det_latticeBasis`),
and the field of an invariant source is the field of the transverse graph (`neumann_proj`).

**The propagation pole.** With the shared scattering `Ξ = 2 d d† - I` and the steps `F_j` at transverse
momentum, `d† Uⁿ d = T_n(D)` (`dEmb_adj_Upow_dEmb`), even powers are `cos(nω) I` (`amplitude_even`), and for
`|z| < 1` the retarded inverse is `2z(2C(z) - I)/(5(1 - z²)) = [(5/2)(z + z⁻¹) - A_⊥(p)]⁻¹` (`wavepole`); its pole
gives `ω² = ε²|p|²/5` up to `ϑ²/5` (`dispersion`), and the receiving clock gives `ω_m² = θ₀² + q²` up to
`(θ₀² + q²)²` (`common_clock`).

**The static field.** The two-step walk on the transverse graph has covariance `(2/5) ε² P_⊥` (`cov_eq`), the
lattice covariance has `det Q = σ⁶/V_⊥²` (`det_cov_lattice`), and the constants of the far field combine to
`ε/(8π)` per unit weight and `1/(4π)` per unit flux (`far_constant`, `green_constant`). The asymptotic
`G₂(y) ~ V_⊥/(2πσ²|y|)` of the lattice Green function is proved in `FarField`. The energy of a source with a
symmetric kernel is the one scalar with `W(0) = 0` and differential `dq · φ` (`energy_unique`), and two opposite
unit fluxes have the work `-(2/ε) K(x₁, x₂)` (`work_opposite`).

Thing: a word of lines from a joint outcome, read by a second system that answers the steps along one line;
the five directions of the lines in the space of positions; two sources at relative rest on a shared line;
a shared scattering with a receiving pair.
Unknown: what the second system tells apart about a word; the positions; the field on the positions and on
the transverse graph; the propagation pole between two sources.
Uses: `Problem.Graph.step`, `Problem.Pair.γ`, `Problem.Pair.L`, `Problem.Pair.u`, `Problem.Pair.Om`;
`Motion.Frame` with `Frame.sq`, `Frame.anti`, `Frame.conj_ne`, `Frame.herm`, `Frame.trace_eq_zero`,
`Frame.trace_mul`.
Gives: `altCount_append`, `walkEnd_eq`, `overlap_sq`, `altCount_eq_of_answers`, `Reading.eq_dot_count`,
`IsDirections.mul_transpose`, `altCount_eq_of_position_eq`, `band_directions`, `axis`, `bcc_iff`,
`dEmb_adj_Upow_dEmb`, `wavepole`, `dispersion`, `common_clock`, `energy_unique`.
-/

namespace ClosedDescription.Propagation

open Finset Matrix
open scoped Kronecker
open Problem.Graph (Vtx step g vEmpty)

noncomputable section

/-! ## 1. The count of a word -/

/-- The alternating count of a word `w = t₁ ⋯ t_l` (the first step first):
`n(w) = ∑_r (-1)^(r-1) e_{t_r} ∈ ℤ⁵`. -/
def altCount : List (Fin 5) → Fin 5 → ℤ
  | [] => 0
  | t :: w => Pi.single t 1 - altCount w

@[simp] theorem altCount_nil : altCount [] = 0 := rfl

theorem altCount_cons (t : Fin 5) (w : List (Fin 5)) :
    altCount (t :: w) = Pi.single t 1 - altCount w := rfl

theorem sum_single (t : Fin 5) : ∑ s, (Pi.single t (1 : ℤ) : Fin 5 → ℤ) s = 1 := by
  simp [Pi.single_apply]

/-- **`𝟏 · n(w)`** is `0` for a word of even length and `1` for one of odd length. -/
theorem sum_altCount (w : List (Fin 5)) :
    ∑ s, altCount w s = if Even w.length then 0 else 1 := by
  induction w with
  | nil => simp
  | cons t w ih =>
    rw [altCount_cons]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_single, ih, List.length_cons,
      Nat.even_add_one]
    by_cases h : Even w.length <;> simp [h]

/-- **Splitting the count**: `n(w₁ w₂) = n(w₁) + (-1)^{|w₁|} n(w₂)`. -/
theorem altCount_append (w₁ w₂ : List (Fin 5)) :
    altCount (w₁ ++ w₂) = altCount w₁ + (-1 : ℤ) ^ w₁.length • altCount w₂ := by
  induction w₁ with
  | nil => simp
  | cons t w ih =>
    rw [List.cons_append, altCount_cons, altCount_cons, ih, List.length_cons, pow_succ]
    funext s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- A step taken twice in succession leaves the count unchanged. -/
theorem altCount_append_cons_cons (w₁ w₂ : List (Fin 5)) (t : Fin 5) :
    altCount (w₁ ++ t :: t :: w₂) = altCount (w₁ ++ w₂) := by
  rw [altCount_append, altCount_append, altCount_cons, altCount_cons, sub_sub_cancel]

theorem altCount_append_of_even {w₁ : List (Fin 5)} (h : Even w₁.length) (w₂ : List (Fin 5)) :
    altCount (w₁ ++ w₂) = altCount w₁ + altCount w₂ := by
  rw [altCount_append, h.neg_one_pow, one_smul]

/-- The counts of the two sheets: `𝟏 · n ∈ {0, 1}`. -/
def OnSheets (n : Fin 5 → ℤ) : Prop := ∑ s, n s = 0 ∨ ∑ s, n s = 1

theorem onSheets_altCount (w : List (Fin 5)) : OnSheets (altCount w) := by
  unfold OnSheets
  rw [sum_altCount]
  by_cases h : Even w.length <;> simp [h]

/-- The neighbour of a count along the line `t`: `n + e_t` on the even sheet, `n - e_t` on the odd one,
that is `n + (-1)^{𝟏·n} e_t`. -/
def nbr (t : Fin 5) (n : Fin 5 → ℤ) : Fin 5 → ℤ :=
  if ∑ s, n s = 0 then n + Pi.single t 1 else n - Pi.single t 1

/-- **The edge**: `n(w t) = n(w) + (-1)^{𝟏·n(w)} e_t`. -/
theorem altCount_append_single (w : List (Fin 5)) (t : Fin 5) :
    altCount (w ++ [t]) = altCount w + (-1 : ℤ) ^ (∑ s, altCount w s).natAbs • Pi.single t 1 := by
  have hs : ((-1 : ℤ) ^ w.length) = (-1) ^ (∑ s, altCount w s).natAbs := by
    rw [sum_altCount]
    rcases Nat.even_or_odd w.length with h | h
    · rw [h.neg_one_pow, if_pos h]; simp
    · rw [h.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 h)]; simp
  rw [altCount_append, ← hs, altCount_cons, altCount_nil, sub_zero]

theorem altCount_append_single_eq_nbr (w : List (Fin 5)) (t : Fin 5) :
    altCount (w ++ [t]) = nbr t (altCount w) := by
  rw [altCount_append, altCount_cons, altCount_nil, sub_zero, nbr, sum_altCount]
  rcases Nat.even_or_odd w.length with h | h
  · rw [h.neg_one_pow, if_pos h, if_pos rfl, one_smul]
  · rw [h.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 h), if_neg one_ne_zero, neg_one_smul,
      sub_eq_add_neg]

theorem sum_add_single (n : Fin 5 → ℤ) (t : Fin 5) :
    ∑ s, (n + Pi.single t (1 : ℤ) : Fin 5 → ℤ) s = ∑ s, n s + 1 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]

theorem sum_sub_single (n : Fin 5 → ℤ) (t : Fin 5) :
    ∑ s, (n - Pi.single t (1 : ℤ) : Fin 5 → ℤ) s = ∑ s, n s - 1 := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_single]

theorem onSheets_nbr (t : Fin 5) {n : Fin 5 → ℤ} (hn : OnSheets n) : OnSheets (nbr t n) := by
  unfold OnSheets nbr
  rcases hn with h | h
  · rw [if_pos h, sum_add_single, h]; right; norm_num
  · rw [if_neg (by rw [h]; norm_num), sum_sub_single, h]; left; norm_num

/-- Each neighbour map is an involution on the counts of the two sheets. -/
theorem nbr_nbr (t : Fin 5) {n : Fin 5 → ℤ} (hn : OnSheets n) : nbr t (nbr t n) = n := by
  rcases hn with h | h
  · have h1 : ∑ s, (n + Pi.single t (1 : ℤ) : Fin 5 → ℤ) s ≠ 0 := by
      rw [sum_add_single, h]; norm_num
    simp only [nbr, if_pos h, if_neg h1, add_sub_cancel_right]
  · have h0 : ∑ s, n s ≠ 0 := by rw [h]; norm_num
    have h2 : ∑ s, (n - Pi.single t (1 : ℤ) : Fin 5 → ℤ) s = 0 := by
      rw [sum_sub_single, h]; norm_num
    simp only [nbr, if_neg h0, if_pos h2, sub_add_cancel]

/-! ## 2. The end of a word -/

theorem mem_g {s t : Fin 5} : s ∈ g t ↔ s ≠ t := by
  simp [g]

/-- The end of the walk of a word from `S₀`: each step `t` takes `S` to `S △ t̄`. -/
def walkEnd (S₀ : Vtx) (w : List (Fin 5)) : Vtx := w.foldl step S₀

/-- The end read off a count: `S(n) = S₀ + (𝟏·n) 𝟏 + n (mod 2)`. -/
def endOfCount (S₀ : Finset (Fin 5)) (n : Fin 5 → ℤ) : Finset (Fin 5) :=
  univ.filter fun s => ((if s ∈ S₀ then 1 else 0) + ∑ u, n u + n s) % 2 = 1

/-- **The end of a word is read off its count modulo two**. -/
theorem walkEnd_eq (S₀ : Vtx) (w : List (Fin 5)) :
    (walkEnd S₀ w).1 = endOfCount S₀.1 (altCount w) := by
  induction w generalizing S₀ with
  | nil =>
    ext s
    by_cases hs : s ∈ S₀.1 <;> simp [walkEnd, endOfCount, hs]
  | cons t w ih =>
    have h := ih (step S₀ t)
    simp only [walkEnd, List.foldl_cons] at h ⊢
    rw [h]
    ext s
    have hstep : (step S₀ t).1 = symmDiff S₀.1 (g t) := rfl
    simp only [endOfCount, Finset.mem_filter, Finset.mem_univ, true_and, altCount_cons, Pi.sub_apply,
      Finset.sum_sub_distrib, sum_single, hstep]
    by_cases hs : s ∈ S₀.1 <;> by_cases hst : s = t <;>
      simp [Finset.mem_symmDiff, mem_g, hs, hst, Pi.single_apply] <;> omega

/-- `S(n ± e_t) = S(n) △ t̄`. -/
theorem endOfCount_add_single (S₀ : Finset (Fin 5)) (n : Fin 5 → ℤ) (t : Fin 5) :
    endOfCount S₀ (n + Pi.single t 1) = symmDiff (endOfCount S₀ n) (g t) := by
  ext s
  simp only [endOfCount, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and, mem_g,
    Pi.add_apply, Finset.sum_add_distrib, sum_single]
  by_cases hs : s ∈ S₀ <;> by_cases hst : s = t <;> simp [hs, hst, Pi.single_apply] <;> omega

theorem endOfCount_sub_single (S₀ : Finset (Fin 5)) (n : Fin 5 → ℤ) (t : Fin 5) :
    endOfCount S₀ (n - Pi.single t 1) = symmDiff (endOfCount S₀ n) (g t) := by
  ext s
  simp only [endOfCount, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and, mem_g,
    Pi.sub_apply, Finset.sum_sub_distrib, sum_single]
  by_cases hs : s ∈ S₀ <;> by_cases hst : s = t <;> simp [hs, hst, Pi.single_apply] <;> omega

/-- The end carries the edge `t` at the position of `n` to the edge `t` at `S(n)` (the
fibres of the fold). -/
theorem endOfCount_nbr (S₀ : Finset (Fin 5)) (n : Fin 5 → ℤ) (t : Fin 5) :
    endOfCount S₀ (nbr t n) = symmDiff (endOfCount S₀ n) (g t) := by
  unfold nbr
  split_ifs
  · exact endOfCount_add_single S₀ n t
  · exact endOfCount_sub_single S₀ n t

theorem walkEnd_append_single (S₀ : Vtx) (w : List (Fin 5)) (t : Fin 5) :
    walkEnd S₀ (w ++ [t]) = step (walkEnd S₀ w) t := by
  simp [walkEnd, List.foldl_append]

/-! ## 3. The records of the second system -/

section Answers

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- `K = γ_j γ_h`. -/
def Kmat (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h j : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  γ j * γ h

/-- `K² = -I`. -/
theorem Kmat_sq (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) : Kmat γ h j * Kmat γ h j = -1 := by
  calc Kmat γ h j * Kmat γ h j = (γ j * γ h * γ j) * γ h := by simp only [Kmat, mul_assoc]
    _ = -1 := by rw [hγ.conj_ne hj, neg_mul, hγ.sq]

/-- `γ_h K = -K γ_h`. -/
theorem gamma_mul_Kmat (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) :
    γ h * Kmat γ h j = -(Kmat γ h j * γ h) := by
  simp only [Kmat]
  rw [← mul_assoc, hγ.anti hj.symm, neg_mul]

theorem Kmat_conjTranspose (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) :
    (Kmat γ h j)ᴴ = -Kmat γ h j := by
  simp only [Kmat, Matrix.conjTranspose_mul, hγ.herm]
  exact hγ.anti hj.symm

theorem trace_Kmat (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) : (Kmat γ h j).trace = 0 := by
  rw [Kmat, hγ.trace_mul, if_neg hj]

/-- `e^{αK} = cos α + sin α K`: the exponential of `αK` for `K² = -1`. -/
def rot (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h j : Fin 5) (α : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.cos α : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (Real.sin α : ℂ) • Kmat γ h j

theorem rot_zero (h j : Fin 5) : rot γ h j 0 = 1 := by
  simp [rot]

theorem rot_mul_rot (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (a b : ℝ) :
    rot γ h j a * rot γ h j b = rot γ h j (a + b) := by
  have hK := Kmat_sq hγ hj
  simp only [rot, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hK, Real.cos_add,
    Real.sin_add, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  module

theorem rot_conjTranspose (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (a : ℝ) :
    (rot γ h j a)ᴴ = rot γ h j (-a) := by
  simp only [rot, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Kmat_conjTranspose hγ hj, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, smul_neg, neg_smul,
    Complex.star_def, Complex.conj_ofReal]

theorem trace_rot (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (a : ℝ) :
    (rot γ h j a).trace = 4 * (Real.cos a : ℂ) := by
  rw [rot, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_Kmat hγ hj, Matrix.trace_one,
    smul_zero, add_zero, smul_eq_mul, Fintype.card_fin]
  push_cast
  ring

theorem gamma_mul_rot (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (b : ℝ) :
    γ h * rot γ h j b = rot γ h j (-b) * γ h := by
  simp only [rot, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    gamma_mul_Kmat hγ hj, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, smul_neg, neg_mul]

theorem gamma_pow_mul_rot (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (l : ℕ) (b : ℝ) :
    γ h ^ l * rot γ h j b = rot γ h j ((-1) ^ l * b) * γ h ^ l := by
  induction l generalizing b with
  | zero => simp
  | succ l ih =>
    have e : ((-1 : ℝ) ^ l * -b) = (-1) ^ (l + 1) * b := by ring
    rw [pow_succ, mul_assoc, gamma_mul_rot hγ hj, ← mul_assoc, ih, e, mul_assoc, ← pow_succ]

theorem gamma_pow_even (hγ : Motion.Frame γ) (h : Fin 5) {m : ℕ} (hm : Even m) : γ h ^ m = 1 := by
  obtain ⟨r, rfl⟩ := hm
  rw [← two_mul, pow_mul, sq, hγ.sq, one_pow]

theorem gamma_pow_odd (hγ : Motion.Frame γ) (h : Fin 5) {m : ℕ} (hm : Odd m) : γ h ^ m = γ h := by
  obtain ⟨r, rfl⟩ := hm
  rw [pow_succ, pow_mul, sq, hγ.sq, one_pow, one_mul]

/-- The answer of the second system to a step: `R_j = cos θ γ_h + sin θ γ_j` on the line `j`, `γ_h` on
every other line. -/
def answerStep (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h j : Fin 5) (θ : ℝ) (t : Fin 5) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  if t = j then (Real.cos θ : ℂ) • γ h + (Real.sin θ : ℂ) • γ j else γ h

/-- The answers along a word, the latest step on the left: `R_w = R_{t_l} ⋯ R_{t_1}`. -/
def answer (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h j : Fin 5) (θ : ℝ) :
    List (Fin 5) → Matrix (Fin 4) (Fin 4) ℂ
  | [] => 1
  | t :: w => answer γ h j θ w * answerStep γ h j θ t

/-- `R_t = e^{[t = j] θ K} γ_h`. -/
theorem answerStep_eq (hγ : Motion.Frame γ) (h j : Fin 5) (θ : ℝ) (t : Fin 5) :
    answerStep γ h j θ t = rot γ h j (if t = j then θ else 0) * γ h := by
  by_cases ht : t = j
  · simp only [answerStep, if_pos ht, rot, Kmat, add_mul, smul_mul_assoc, one_mul, mul_assoc, hγ.sq,
      mul_one]
  · simp [answerStep, ht, rot_zero]

/-- **The record of a word**: `R_w = exp((-1)^{|w|-1} θ n_j(w) K) γ_h^{|w|}`. -/
theorem answer_eq (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (θ : ℝ) (w : List (Fin 5)) :
    answer γ h j θ w =
      rot γ h j ((-1) ^ (w.length + 1) * θ * (altCount w j : ℝ)) * γ h ^ w.length := by
  induction w with
  | nil => simp [answer, rot_zero]
  | cons t w ih =>
    have key : γ h ^ w.length * (rot γ h j (if t = j then θ else 0) * γ h) =
        rot γ h j ((-1) ^ w.length * (if t = j then θ else 0)) * γ h ^ (w.length + 1) := by
      rw [← mul_assoc, gamma_pow_mul_rot hγ hj, mul_assoc, ← pow_succ]
    rw [List.length_cons, answer, ih, answerStep_eq hγ, mul_assoc, key, ← mul_assoc,
      rot_mul_rot hγ hj]
    congr 2
    by_cases htj : t = j
    · subst htj
      simp only [altCount_cons, Pi.sub_apply, Pi.single_eq_same, Int.cast_sub, Int.cast_one,
        ↓reduceIte]
      ring
    · have hjt : j ≠ t := fun e => htj e.symm
      simp only [altCount_cons, Pi.sub_apply, Pi.single_eq_of_ne hjt, if_neg htj, Int.cast_sub,
        Int.cast_zero]
      ring

theorem cos_neg_one_pow_mul (m : ℕ) (x : ℝ) : Real.cos ((-1) ^ m * x) = Real.cos x := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [h.neg_one_pow, neg_one_mul, Real.cos_neg]

/-- The overlap of two records of equal parity: `¼ Tr((rot a' γ^{l'})† rot a γ^l) = cos(a - a')`. -/
theorem quarter_trace_rot_pow (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (a a' : ℝ) (l l' : ℕ)
    (hpar : Even (l + l')) :
    (1 / 4 : ℂ) * ((rot γ h j a' * γ h ^ l')ᴴ * (rot γ h j a * γ h ^ l)).trace =
      (Real.cos (a - a') : ℂ) := by
  have hherm : (γ h ^ l')ᴴ = γ h ^ l' := by rw [Matrix.conjTranspose_pow, hγ.herm]
  calc (1 / 4 : ℂ) * ((rot γ h j a' * γ h ^ l')ᴴ * (rot γ h j a * γ h ^ l)).trace
      = (1 / 4 : ℂ) * (γ h ^ l' * (rot γ h j (-a' + a) * γ h ^ l)).trace := by
        rw [Matrix.conjTranspose_mul, hherm, rot_conjTranspose hγ hj, ← rot_mul_rot hγ hj (-a') a]
        simp only [mul_assoc]
    _ = (1 / 4 : ℂ) * (rot γ h j (-a' + a) * γ h ^ (l + l')).trace := by
        rw [Matrix.trace_mul_comm, mul_assoc, ← pow_add]
    _ = (Real.cos (a - a') : ℂ) := by
        rw [gamma_pow_even hγ h hpar, mul_one, trace_rot hγ hj, show -a' + a = a - a' by ring]
        ring

/-- **The overlap of the records**: for words of equal parity,
`¼ Tr(R_{w'}† R_w) = cos[θ (n_j(w) - n_j(w'))]`. -/
theorem quarter_trace_answer (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (θ : ℝ)
    (w w' : List (Fin 5)) (hpar : Even (w.length + w'.length)) :
    (1 / 4 : ℂ) * ((answer γ h j θ w')ᴴ * answer γ h j θ w).trace =
      (Real.cos (θ * ((altCount w j : ℝ) - altCount w' j)) : ℂ) := by
  rw [answer_eq hγ hj, answer_eq hγ hj, quarter_trace_rot_pow hγ hj _ _ _ _ hpar]
  have hs : (-1 : ℝ) ^ (w'.length + 1) = (-1) ^ (w.length + 1) := by
    have hp := Nat.even_add.1 hpar
    rcases Nat.even_or_odd w.length with h1 | h1
    · have h2 : Even w'.length := hp.1 h1
      rw [pow_succ, pow_succ, h1.neg_one_pow, h2.neg_one_pow]
    · have h2 : Odd w'.length :=
        Nat.not_even_iff_odd.1 fun e => (Nat.not_even_iff_odd.2 h1) (hp.2 e)
      rw [pow_succ, pow_succ, h1.neg_one_pow, h2.neg_one_pow]
  rw [hs, show (-1 : ℝ) ^ (w.length + 1) * θ * (altCount w j : ℝ) -
      (-1) ^ (w.length + 1) * θ * (altCount w' j : ℝ) =
      (-1) ^ (w.length + 1) * (θ * ((altCount w j : ℝ) - altCount w' j)) by ring,
    cos_neg_one_pow_mul]

/-- **Opposite parities**: `Tr(e^{βK} γ_h) = cos β Tr γ_h + sin β Tr γ_j = 0`. -/
theorem trace_rot_mul_gamma (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (β : ℝ) :
    (rot γ h j β * γ h).trace = (Real.cos β : ℂ) * (γ h).trace + (Real.sin β : ℂ) * (γ j).trace ∧
      (rot γ h j β * γ h).trace = 0 := by
  have e : rot γ h j β * γ h = (Real.cos β : ℂ) • γ h + (Real.sin β : ℂ) • γ j := by
    simp only [rot, Kmat, add_mul, smul_mul_assoc, one_mul, mul_assoc, hγ.sq, mul_one]
  refine ⟨?_, ?_⟩
  · rw [e, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  · rw [e, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hγ.trace_eq_zero,
      hγ.trace_eq_zero, smul_zero, smul_zero, add_zero]

/-- Records of words of opposite parity are orthogonal. -/
theorem quarter_trace_answer_odd (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (θ : ℝ)
    (w w' : List (Fin 5)) (hpar : ¬ Even (w.length + w'.length)) :
    ((answer γ h j θ w')ᴴ * answer γ h j θ w).trace = 0 := by
  rw [answer_eq hγ hj, answer_eq hγ hj, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hγ.herm,
    rot_conjTranspose hγ hj]
  rw [show γ h ^ w'.length * rot γ h j (-((-1) ^ (w'.length + 1) * θ * (altCount w' j : ℝ))) *
      (rot γ h j ((-1) ^ (w.length + 1) * θ * (altCount w j : ℝ)) * γ h ^ w.length) =
      γ h ^ w'.length * (rot γ h j (-((-1) ^ (w'.length + 1) * θ * (altCount w' j : ℝ)) +
        (-1) ^ (w.length + 1) * θ * (altCount w j : ℝ)) * γ h ^ w.length) by
      rw [← rot_mul_rot hγ hj]; simp only [mul_assoc]]
  rw [Matrix.trace_mul_comm, mul_assoc, ← pow_add,
    gamma_pow_odd hγ h (Nat.not_even_iff_odd.1 hpar)]
  exact (trace_rot_mul_gamma hγ hj _).2

/-- The steps of the first system along a word, the latest on the left: `γ_w = γ_{t_l} ⋯ γ_{t_1}`. -/
def wordMat (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (w : List (Fin 5)) : Matrix (Fin 4) (Fin 4) ℂ :=
  (w.reverse.map γ).prod

theorem wordMat_cons (t : Fin 5) (w : List (Fin 5)) : wordMat γ (t :: w) = wordMat γ w * γ t := by
  simp [wordMat, List.reverse_cons, List.map_append, List.prod_append]

theorem conjTranspose_wordMat (hγ : Motion.Frame γ) (w : List (Fin 5)) :
    (wordMat γ w)ᴴ = (w.map γ).prod := by
  induction w with
  | nil => simp [wordMat]
  | cons t w ih =>
    rw [wordMat_cons, Matrix.conjTranspose_mul, ih, hγ.herm, List.map_cons, List.prod_cons]

/-- Moving `γ_t` past a word in which `t` does not occur: `γ_t w = (-1)^{|w|} w γ_t`. -/
theorem gamma_mul_prod_of_not_mem (hγ : Motion.Frame γ) (t : Fin 5) :
    ∀ l : List (Fin 5), t ∉ l →
      γ t * (l.map γ).prod = (-1 : ℂ) ^ l.length • ((l.map γ).prod * γ t)
  | [], _ => by simp
  | a :: l, hl => by
    have hta : t ≠ a := by rintro rfl; exact hl (by simp)
    have hl' : t ∉ l := fun e => hl (by simp [e])
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hγ.anti hta, neg_mul, mul_assoc,
      gamma_mul_prod_of_not_mem hγ t l hl', List.length_cons, pow_succ]
    simp only [mul_smul_comm, mul_assoc]
    module

theorem exists_split_first {t : Fin 5} : ∀ {r : List (Fin 5)}, t ∈ r → ∃ a b, r = a ++ t :: b ∧ t ∉ a
  | [], h => by simp at h
  | x :: r, h => by
    by_cases hx : x = t
    · exact ⟨[], r, by rw [hx]; rfl, by simp⟩
    · have hr : t ∈ r := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e.symm hx
        · exact e
      obtain ⟨a, b, hab, ha⟩ := exists_split_first hr
      exact ⟨x :: a, b, by rw [hab]; rfl, by simp [ha, Ne.symm hx]⟩

/-- A word in which every line occurs an even number of times is `1` or `-1`. -/
theorem prod_eq_one_or_neg (hγ : Motion.Frame γ) :
    ∀ (m : ℕ) (l : List (Fin 5)), l.length ≤ m → (∀ s, Even (l.count s)) →
      (l.map γ).prod = 1 ∨ (l.map γ).prod = -1 := by
  intro m
  induction m with
  | zero =>
    intro l hl _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
    left; rfl
  | succ m ih =>
    intro l hl hev
    rcases l with _ | ⟨t, r⟩
    · left; rfl
    · have hodd : ¬ Even (r.count t) := by
        have := hev t
        rw [List.count_cons_self] at this
        exact Nat.even_add_one.1 this
      have htr : t ∈ r := by
        by_contra hn
        exact hodd (by rw [List.count_eq_zero_of_not_mem hn]; exact ⟨0, rfl⟩)
      obtain ⟨a, b, rfl, ha⟩ := exists_split_first htr
      have hprod : ((t :: (a ++ t :: b)).map γ).prod =
          (-1 : ℂ) ^ a.length • ((a ++ b).map γ).prod := by
        simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append]
        rw [← mul_assoc, gamma_mul_prod_of_not_mem hγ t a ha, smul_mul_assoc, mul_assoc,
          ← mul_assoc (γ t), hγ.sq t, one_mul]
      have hlen : (a ++ b).length ≤ m := by
        simp only [List.length_cons, List.length_append] at hl ⊢
        omega
      have hev' : ∀ s, Even ((a ++ b).count s) := by
        intro s
        have h1 := hev s
        simp only [List.count_cons, List.count_append] at h1 ⊢
        rw [Nat.even_iff] at h1 ⊢
        split_ifs at h1 <;> omega
      rcases ih (a ++ b) hlen hev' with h1 | h1 <;> rw [hprod, h1] <;>
        rcases Nat.even_or_odd a.length with h2 | h2 <;> simp [h2.neg_one_pow]

/-- The occurrences of a line and the count of the line have the same parity. -/
theorem count_add_altCount_even (w : List (Fin 5)) (s : Fin 5) :
    ((w.count s : ℤ) + altCount w s) % 2 = 0 := by
  induction w with
  | nil => simp
  | cons t w ih =>
    rw [List.count_cons, altCount_cons, Pi.sub_apply]
    by_cases hts : t = s
    · subst hts
      simp only [beq_self_eq_true, if_true, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
      omega
    · have hst : s ≠ t := fun e => hts e.symm
      have hb : (t == s) = false := by simpa using hts
      simp only [hb, Pi.single_eq_of_ne hst, Bool.false_eq_true, if_false, add_zero]
      omega

/-- **Two words to one end** with equal parity have every line with the same parity of occurrences. -/
theorem count_even_of_walkEnd_eq (S₀ : Vtx) (w w' : List (Fin 5))
    (hend : walkEnd S₀ w = walkEnd S₀ w') (hpar : Even (w.length + w'.length)) (s : Fin 5) :
    Even (w.count s + w'.count s) := by
  have h1 := congrArg Subtype.val hend
  rw [walkEnd_eq, walkEnd_eq] at h1
  have h2 : s ∈ endOfCount S₀.1 (altCount w) ↔ s ∈ endOfCount S₀.1 (altCount w') := by rw [h1]
  simp only [endOfCount, Finset.mem_filter, Finset.mem_univ, true_and] at h2
  have hs : ∑ u, altCount w u = ∑ u, altCount w' u := by
    rw [sum_altCount, sum_altCount]
    have hp := Nat.even_add.1 hpar
    by_cases he : Even w.length
    · rw [if_pos he, if_pos (hp.1 he)]
    · rw [if_neg he, if_neg (fun e => he (hp.2 e))]
  rw [hs] at h2
  have c1 := count_add_altCount_even w s
  have c2 := count_add_altCount_even w' s
  rw [Nat.even_iff]
  by_cases hS : s ∈ S₀.1
  · rw [if_pos hS] at h2; omega
  · rw [if_neg hS] at h2; omega

/-- `γ_{w'}† γ_w = ±1` when every line occurs in the two words with the same parity. -/
theorem wordMat_adj_mul_eq (hγ : Motion.Frame γ) (w w' : List (Fin 5))
    (hcnt : ∀ s, Even (w.count s + w'.count s)) :
    (wordMat γ w')ᴴ * wordMat γ w = 1 ∨ (wordMat γ w')ᴴ * wordMat γ w = -1 := by
  have e : (wordMat γ w')ᴴ * wordMat γ w = ((w' ++ w.reverse).map γ).prod := by
    rw [conjTranspose_wordMat hγ, wordMat, List.map_append, List.prod_append]
  rw [e]
  refine prod_eq_one_or_neg hγ _ _ le_rfl fun s => ?_
  rw [List.count_append, List.count_reverse, add_comm]
  exact hcnt s

/-- The joint state after the word: `Ψ_w = (γ_w ⊗ R_w) ψ₀`. -/
def psiWord (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h j : Fin 5) (θ : ℝ) (ψ₀ : Fin 4 × Fin 4 → ℂ)
    (w : List (Fin 5)) : Fin 4 × Fin 4 → ℂ :=
  (wordMat γ w ⊗ₖ answer γ h j θ w) *ᵥ ψ₀

theorem star_mulVec_dot (ψ₀ : Fin 4 × Fin 4 → ℂ) (A B : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    star (A *ᵥ ψ₀) ⬝ᵥ (B *ᵥ ψ₀) = star ψ₀ ⬝ᵥ ((Aᴴ * B) *ᵥ ψ₀) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- **The overlap of two words to one end**: for a joint state `ψ₀` whose marginal on the
receiving system is `I/4`, two words of equal parity to one end overlap with
`|⟨Ψ_{w'}|Ψ_w⟩|² = cos²[θ (n_j(w) - n_j(w'))]`. -/
theorem overlap_sq (hγ : Motion.Frame γ) {h j : Fin 5} (hj : j ≠ h) (θ : ℝ)
    (ψ₀ : Fin 4 × Fin 4 → ℂ)
    (hψ : ∀ Y : Matrix (Fin 4) (Fin 4) ℂ, star ψ₀ ⬝ᵥ ((1 ⊗ₖ Y) *ᵥ ψ₀) = (1 / 4 : ℂ) * Y.trace)
    (S₀ : Vtx) (w w' : List (Fin 5)) (hend : walkEnd S₀ w = walkEnd S₀ w')
    (hpar : Even (w.length + w'.length)) :
    Complex.normSq (star (psiWord γ h j θ ψ₀ w') ⬝ᵥ psiWord γ h j θ ψ₀ w) =
      Real.cos (θ * ((altCount w j : ℝ) - altCount w' j)) ^ 2 := by
  have hcnt := count_even_of_walkEnd_eq S₀ w w' hend hpar
  rw [psiWord, psiWord, star_mulVec_dot, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rcases wordMat_adj_mul_eq hγ w w' hcnt with hσ | hσ
  · rw [hσ, hψ, quarter_trace_answer hγ hj θ w w' hpar, Complex.normSq_ofReal, sq]
  · rw [hσ, show ((-1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ ((answer γ h j θ w')ᴴ * answer γ h j θ w)) =
        (-1 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ ((answer γ h j θ w')ᴴ * answer γ h j θ w)) by
        rw [← Matrix.smul_kronecker, neg_one_smul]]
    rw [Matrix.smul_mulVec, dotProduct_smul, hψ, quarter_trace_answer hγ hj θ w w' hpar,
      smul_eq_mul, neg_one_mul, Complex.normSq_neg, Complex.normSq_ofReal, sq]

theorem altCount_hkhk (h k : Fin 5) :
    altCount [h, k, h, k] = 2 • Pi.single h 1 - 2 • Pi.single k 1 := by
  funext s
  simp only [altCount_cons, altCount_nil, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem altCount_hkahak (h k a : Fin 5) :
    altCount [h, k, a, h, a, k] = 2 • Pi.single a 1 - 2 • Pi.single k 1 := by
  funext s
  simp only [altCount_cons, altCount_nil, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem altCount_hakahk (h k a : Fin 5) :
    altCount [h, a, k, a, h, k] = 2 • Pi.single h 1 - 2 • Pi.single a 1 := by
  funext s
  simp only [altCount_cons, altCount_nil, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The three returns `hkhk`, `hkahak`, `hakahk` come back to `o`. -/
theorem walkEnd_returns : ∀ h k a : Fin 5,
    walkEnd vEmpty [h, k, h, k] = vEmpty ∧ walkEnd vEmpty [h, k, a, h, a, k] = vEmpty ∧
      walkEnd vEmpty [h, a, k, a, h, k] = vEmpty := by
  decide +kernel

theorem psiWord_nil (h j : Fin 5) (θ : ℝ) (ψ₀ : Fin 4 × Fin 4 → ℂ) : psiWord γ h j θ ψ₀ [] = ψ₀ := by
  simp [psiWord, wordMat, answer]

/-- **The overlaps of the two longer returns**: at `j = k`, `θ = π/4`, the return `hkahak` is orthogonal
to staying at `o` and `hakahk` is not told apart from it; `hkhk` overlaps with `cos²(2θ)`. -/
theorem overlap_words (hγ : Motion.Frame γ) {h k : Fin 5} (hk : k ≠ h) (a : Fin 5) (hak : a ≠ k)
    (ψ₀ : Fin 4 × Fin 4 → ℂ)
    (hψ : ∀ Y : Matrix (Fin 4) (Fin 4) ℂ, star ψ₀ ⬝ᵥ ((1 ⊗ₖ Y) *ᵥ ψ₀) = (1 / 4 : ℂ) * Y.trace)
    (θ : ℝ) :
    Complex.normSq (star ψ₀ ⬝ᵥ psiWord γ h k (Real.pi / 4) ψ₀ [h, k, a, h, a, k]) = 0 ∧
      Complex.normSq (star ψ₀ ⬝ᵥ psiWord γ h k (Real.pi / 4) ψ₀ [h, a, k, a, h, k]) = 1 ∧
      Complex.normSq (star ψ₀ ⬝ᵥ psiWord γ h k θ ψ₀ [h, k, h, k]) = Real.cos (2 * θ) ^ 2 := by
  obtain ⟨r1, r2, r3⟩ := walkEnd_returns h k a
  have hka : k ≠ a := Ne.symm hak
  have v2 : ((altCount [h, k, a, h, a, k] k : ℤ) : ℝ) - ((altCount [] k : ℤ) : ℝ) = -2 := by
    rw [altCount_hkahak]
    norm_num [Pi.single_apply, hka]
  have v3 : ((altCount [h, a, k, a, h, k] k : ℤ) : ℝ) - ((altCount [] k : ℤ) : ℝ) = 0 := by
    rw [altCount_hakahk]
    norm_num [Pi.single_apply, hka, hk]
  have v1 : ((altCount [h, k, h, k] k : ℤ) : ℝ) - ((altCount [] k : ℤ) : ℝ) = -2 := by
    rw [altCount_hkhk]
    norm_num [Pi.single_apply, hk]
  refine ⟨?_, ?_, ?_⟩
  · have := overlap_sq hγ hk (Real.pi / 4) ψ₀ hψ vEmpty [h, k, a, h, a, k] [] (by rw [r2]; rfl)
      ⟨3, rfl⟩
    rw [psiWord_nil] at this
    rw [this, v2, show Real.pi / 4 * -2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    norm_num
  · have := overlap_sq hγ hk (Real.pi / 4) ψ₀ hψ vEmpty [h, a, k, a, h, k] [] (by rw [r3]; rfl)
      ⟨3, rfl⟩
    rw [psiWord_nil] at this
    rw [this, v3, mul_zero, Real.cos_zero]
    norm_num
  · have := overlap_sq hγ hk θ ψ₀ hψ vEmpty [h, k, h, k] [] (by rw [r1]; rfl) ⟨2, rfl⟩
    rw [psiWord_nil] at this
    rw [this, v1, show θ * -2 = -(2 * θ) by ring, Real.cos_neg]

theorem cos_pi_div_two_abs_mul {d : ℝ} (hd : d ≠ 0) : Real.cos (Real.pi / (2 * |d|) * d) = 0 := by
  rcases lt_or_gt_of_ne hd with h | h
  · rw [abs_of_neg h, show Real.pi / (2 * -d) * d = -(Real.pi / 2) by field_simp, Real.cos_neg,
      Real.cos_pi_div_two]
  · rw [abs_of_pos h, show Real.pi / (2 * d) * d = Real.pi / 2 by field_simp, Real.cos_pi_div_two]

/-- **The count is what the records fix**: if for every answered line `j ≠ h` and every angle
the records of two words are not told apart, `|¼ Tr(R_{w'}† R_w)| = 1`, the two counts are equal. -/
theorem altCount_eq_of_answers (hγ : Motion.Frame γ) (h : Fin 5) (w w' : List (Fin 5))
    (hrec : ∀ j, j ≠ h → ∀ θ : ℝ,
      ‖(1 / 4 : ℂ) * ((answer γ h j θ w')ᴴ * answer γ h j θ w).trace‖ = 1) :
    altCount w = altCount w' := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 5, j ≠ h := (by decide : ∀ h : Fin 5, ∃ j : Fin 5, j ≠ h) h
  have hpar : Even (w.length + w'.length) := by
    by_contra hne
    have := hrec j₀ hj₀ 0
    rw [quarter_trace_answer_odd hγ hj₀ 0 w w' hne, mul_zero, norm_zero] at this
    exact zero_ne_one this
  have hj : ∀ j, j ≠ h → altCount w j = altCount w' j := by
    intro j hj
    by_contra hne
    have hd : ((altCount w j : ℝ) - altCount w' j) ≠ 0 := by
      intro e
      apply hne
      exact_mod_cast sub_eq_zero.1 e
    have := hrec j hj (Real.pi / (2 * |((altCount w j : ℝ) - altCount w' j)|))
    rw [quarter_trace_answer hγ hj _ w w' hpar, cos_pi_div_two_abs_mul hd] at this
    simp at this
  have hsum : ∑ u, altCount w u = ∑ u, altCount w' u := by
    rw [sum_altCount, sum_altCount]
    have hp := Nat.even_add.1 hpar
    by_cases he : Even w.length
    · rw [if_pos he, if_pos (hp.1 he)]
    · rw [if_neg he, if_neg (fun e => he (hp.2 e))]
  funext s
  by_cases hs : s = h
  · subst hs
    have e1 := Finset.add_sum_erase (Finset.univ) (altCount w) (Finset.mem_univ s)
    have e2 := Finset.add_sum_erase (Finset.univ) (altCount w') (Finset.mem_univ s)
    have e3 : ∑ u ∈ Finset.univ.erase s, altCount w u = ∑ u ∈ Finset.univ.erase s, altCount w' u :=
      Finset.sum_congr rfl fun u hu => hj u (Finset.ne_of_mem_erase hu)
    linarith
  · exact hj s hs

end Answers

/-! ## 4. The sign of a step in the frame of the pair -/

section ExplicitFrame

/-- `γ_S` in the explicit frame: the product of the matrices of the lines of `S` in increasing order. -/
def gammaSet (S : Finset (Fin 5)) : Matrix (Fin 4) (Fin 4) GaussianInt :=
  (((List.finRange 5).filter fun s => decide (s ∈ S)).map Problem.Pair.γ).prod

/-- `|S⟩ = (γ_S ⊗ I) Ω` in the explicit frame (unnormalized: `Om = 2Ω`). -/
def ketS (S : Finset (Fin 5)) : Fin 4 × Fin 4 → GaussianInt :=
  (gammaSet S ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) GaussianInt)) *ᵥ Problem.Pair.Om

/-- **The sign of a step**: `(γ_t ⊗ I)|S⟩ = ±|S △ t̄⟩`, the sign `+1` or `-1`. -/
theorem step_sign : ∀ S : Finset (Fin 5), Even S.card → ∀ t : Fin 5,
    Problem.Pair.L t *ᵥ ketS S = ketS (symmDiff S (Problem.Pair.g t)) ∨
      Problem.Pair.L t *ᵥ ketS S = -ketS (symmDiff S (Problem.Pair.g t)) := by
  decide +kernel

/-- `|S⟩ = (γ_S ⊗ I) Ω` is the joint outcome `u S` of the explicit frame up to its sign. -/
theorem ketS_eq_u : ∀ S : Finset (Fin 5), Even S.card →
    ketS S = Problem.Pair.u S ∨ ketS S = -Problem.Pair.u S := by
  decide +kernel

end ExplicitFrame

/-! ## 5. The reading of a displacement -/

/-- The displacement of a word, added over its successive pairs of steps. -/
def pairSum (κ : Fin 5 → Fin 5 → ℝ) : List (Fin 5) → ℝ
  | a :: b :: w => κ a b + pairSum κ w
  | _ => 0

/-- **A reading of the displacement**: an increment for each pair of successive steps,
such that a step inserted twice into an even word leaves the displacement unchanged. -/
structure Reading where
  κ : Fin 5 → Fin 5 → ℝ
  insert_twice : ∀ (w₁ w₂ : List (Fin 5)) (t : Fin 5), Even (w₁.length + w₂.length) →
    pairSum κ (w₁ ++ t :: t :: w₂) = pairSum κ (w₁ ++ w₂)

theorem sum_mul_single (f : Fin 5 → ℝ) (a : Fin 5) :
    ∑ s, f s * ((Pi.single a (1 : ℤ) : Fin 5 → ℤ) s : ℝ) = f a := by
  simp [Pi.single_apply]

theorem sum_mul_altCount_pair (f : Fin 5 → ℝ) (a b : Fin 5) :
    ∑ s, f s * (altCount [a, b] s : ℝ) = f a - f b := by
  simp only [altCount_cons, altCount_nil, sub_zero, Pi.sub_apply, Int.cast_sub, mul_sub,
    Finset.sum_sub_distrib, sum_mul_single]

namespace Reading

theorem κ_self (r : Reading) (t : Fin 5) : r.κ t t = 0 := by
  have := r.insert_twice [] [] t (by simp)
  simpa [pairSum] using this

theorem κ_add (r : Reading) (i t l : Fin 5) : r.κ i t + r.κ t l = r.κ i l := by
  have := r.insert_twice [i] [l] t ⟨1, rfl⟩
  simpa [pairSum] using this

/-- `κ(i, t) = ξ_i - ξ_t` with `ξ_i = κ(i, l₀)`. -/
theorem κ_eq (r : Reading) (l₀ i t : Fin 5) : r.κ i t = r.κ i l₀ - r.κ t l₀ := by
  have := r.κ_add i t l₀
  linarith

/-- **The reading is linear in the count**: `r(w) = ξ · n(w)`, `ξ_s = κ(s, l₀)`. -/
theorem eq_dot_count (r : Reading) (l₀ : Fin 5) :
    ∀ w : List (Fin 5), Even w.length → pairSum r.κ w = ∑ s, r.κ s l₀ * (altCount w s : ℝ)
  | [], _ => by simp [pairSum]
  | [_], h => by simp at h
  | a :: b :: w, h => by
    have hw : Even w.length := by
      simp only [List.length_cons] at h
      rwa [Nat.even_add_one, Nat.even_add_one, not_not] at h
    rw [pairSum, eq_dot_count r l₀ w hw, r.κ_eq l₀ a b]
    simp only [altCount_cons, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
      sum_mul_single]
    ring

end Reading

theorem pairSum_sub (ξ : Fin 5 → ℝ) :
    ∀ w : List (Fin 5), Even w.length →
      pairSum (fun i t => ξ i - ξ t) w = ∑ s, ξ s * (altCount w s : ℝ)
  | [], _ => by simp [pairSum]
  | [_], h => by simp at h
  | a :: b :: w, h => by
    have hw : Even w.length := by
      simp only [List.length_cons] at h
      rwa [Nat.even_add_one, Nat.even_add_one, not_not] at h
    rw [pairSum, pairSum_sub ξ w hw]
    simp only [altCount_cons, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
      sum_mul_single]
    ring

/-- Conversely, every `ξ` defines a reading, `κ(i, t) = ξ_i - ξ_t`. -/
def Reading.ofXi (ξ : Fin 5 → ℝ) : Reading where
  κ i t := ξ i - ξ t
  insert_twice w₁ w₂ t h := by
    have hl : (w₁ ++ t :: t :: w₂).length = (w₁.length + w₂.length) + 2 := by
      simp only [List.length_append, List.length_cons]; omega
    have h1 : Even (w₁ ++ t :: t :: w₂).length := by rw [hl]; exact h.add even_two
    have h2 : Even (w₁ ++ w₂).length := by rw [List.length_append]; exact h
    rw [pairSum_sub ξ _ h1, pairSum_sub ξ _ h2, altCount_append_cons_cons]

/-- **Two readings agree exactly when their `ξ` differ by a multiple of `𝟏`**. -/
theorem readings_agree_iff (ξ ξ' : Fin 5 → ℝ) :
    (∀ w : List (Fin 5), Even w.length →
      ∑ s, ξ s * (altCount w s : ℝ) = ∑ s, ξ' s * (altCount w s : ℝ)) ↔
      ∃ c : ℝ, ∀ s, ξ' s = ξ s + c := by
  constructor
  · intro h
    refine ⟨ξ' 0 - ξ 0, fun s => ?_⟩
    have := h [s, 0] ⟨1, rfl⟩
    rw [sum_mul_altCount_pair, sum_mul_altCount_pair] at this
    linarith
  · rintro ⟨c, hc⟩ w hw
    simp only [hc, add_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Int.cast_sum, sum_altCount, if_pos hw]
    simp

/-- **The space of readings** `ℝ⁵/ℝ𝟏` has dimension four. -/
theorem finrank_readings :
    Module.finrank ℝ ((Fin 5 → ℝ) ⧸ Submodule.span ℝ {(fun _ : Fin 5 => (1 : ℝ))}) = 4 := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {(fun _ : Fin 5 => (1 : ℝ))})
  have h2 : Module.finrank ℝ (Submodule.span ℝ {(fun _ : Fin 5 => (1 : ℝ))}) = 1 :=
    finrank_span_singleton (by intro h; have := congrFun h 0; simp at this)
  rw [h2, Module.finrank_fin_fun] at h1
  omega

/-- The word `(a b)^k`. -/
def pairWord (a b : Fin 5) : ℕ → List (Fin 5)
  | 0 => []
  | k + 1 => a :: b :: pairWord a b k

theorem length_pairWord (a b : Fin 5) (k : ℕ) : (pairWord a b k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pairWord, List.length_cons, ih]; ring

theorem altCount_pairWord (a b : Fin 5) (k : ℕ) :
    altCount (pairWord a b k) = (k : ℤ) • (Pi.single a 1 - Pi.single b 1) := by
  induction k with
  | zero => simp [pairWord]
  | succ k ih =>
    rw [pairWord, altCount_cons, altCount_cons, ih]
    funext s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- The block of the line `s` in the word of a count: `|n_s|` pairs `(s 0)` or `(0 s)`. -/
def blockWord (n : Fin 5 → ℤ) (s : Fin 5) : List (Fin 5) :=
  if 0 ≤ n s then pairWord s 0 (n s).toNat else pairWord 0 s (-n s).toNat

theorem even_blockWord (n : Fin 5 → ℤ) (s : Fin 5) : Even (blockWord n s).length := by
  unfold blockWord
  split_ifs <;> rw [length_pairWord] <;> exact even_two_mul _

theorem altCount_blockWord (n : Fin 5 → ℤ) (s : Fin 5) :
    altCount (blockWord n s) = n s • (Pi.single s 1 - Pi.single 0 1) := by
  unfold blockWord
  split_ifs with h
  · rw [altCount_pairWord, Int.toNat_of_nonneg h]
  · rw [altCount_pairWord, Int.toNat_of_nonneg (by omega)]
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- **The counts of the even words** are all the integer vectors of sum zero. -/
theorem exists_word_of_sum_zero (n : Fin 5 → ℤ) (hn : ∑ s, n s = 0) :
    ∃ w : List (Fin 5), Even w.length ∧ altCount w = n := by
  refine ⟨blockWord n 0 ++ blockWord n 1 ++ blockWord n 2 ++ blockWord n 3 ++ blockWord n 4, ?_, ?_⟩
  · simp only [List.length_append]
    exact ((((even_blockWord n 0).add (even_blockWord n 1)).add (even_blockWord n 2)).add
      (even_blockWord n 3)).add (even_blockWord n 4)
  · have e01 : Even (blockWord n 0 ++ blockWord n 1).length := by
      rw [List.length_append]; exact (even_blockWord n 0).add (even_blockWord n 1)
    have e012 : Even (blockWord n 0 ++ blockWord n 1 ++ blockWord n 2).length := by
      rw [List.length_append]; exact e01.add (even_blockWord n 2)
    have e0123 : Even (blockWord n 0 ++ blockWord n 1 ++ blockWord n 2 ++ blockWord n 3).length := by
      rw [List.length_append]; exact e012.add (even_blockWord n 3)
    rw [altCount_append_of_even e0123, altCount_append_of_even e012, altCount_append_of_even e01,
      altCount_append_of_even (even_blockWord n 0)]
    simp only [altCount_blockWord]
    rw [Fin.sum_univ_five] at hn
    funext x
    fin_cases x <;> simp [Pi.single_apply] <;> linarith

/-- **The counts of the words** are exactly the integer vectors with `𝟏 · n ∈ {0, 1}`. -/
theorem range_altCount : Set.range altCount = {n | OnSheets n} := by
  ext n
  constructor
  · rintro ⟨w, rfl⟩
    exact onSheets_altCount w
  · rintro (h | h)
    · obtain ⟨w, -, hw⟩ := exists_word_of_sum_zero n h
      exact ⟨w, hw⟩
    · obtain ⟨w, hw2, hw⟩ := exists_word_of_sum_zero (n - Pi.single 0 1)
        (by rw [sum_sub_single, h]; norm_num)
      refine ⟨w ++ [0], ?_⟩
      rw [altCount_append_of_even hw2, hw, altCount_cons, altCount_nil, sub_zero, sub_add_cancel]

/-! ## 6. The directions of the lines and the positions -/

/-- `J`, the `5 × 5` matrix of ones. -/
def onesMat : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun _ _ => 1

/-- **Five directions of the lines** in the space of positions: `v_s · v_t = δ_st - 1/5`. -/
def IsDirections (V : Matrix (Fin 4) (Fin 5) ℝ) : Prop :=
  Vᵀ * V = 1 - (1 / 5 : ℝ) • onesMat

/-- The direction `v_s` of the line `s`: the column `s` of `V`. -/
def lineDir (V : Matrix (Fin 4) (Fin 5) ℝ) (s : Fin 5) : Fin 4 → ℝ := fun i => V i s

theorem onesMat_mulVec (y : Fin 5 → ℝ) : onesMat *ᵥ y = fun _ => ∑ s, y s := by
  funext i
  simp [onesMat, Matrix.mulVec, dotProduct]

theorem dotProduct_const (x : Fin 5 → ℝ) (c : ℝ) : x ⬝ᵥ (fun _ => c) = (∑ s, x s) * c := by
  simp [dotProduct, Finset.sum_mul]

theorem dot_mulVec {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (x y : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ ((Mᵀ * M) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Mᵀ (M *ᵥ y), Matrix.vecMul_transpose]

variable {V : Matrix (Fin 4) (Fin 5) ℝ}

theorem IsDirections.gram_dot (hV : IsDirections V) (x y : Fin 5 → ℝ) :
    (V *ᵥ x) ⬝ᵥ (V *ᵥ y) = x ⬝ᵥ y - (1 / 5) * (∑ s, x s) * (∑ s, y s) := by
  rw [dot_mulVec, hV, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, onesMat_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_const, smul_eq_mul]
  ring

theorem IsDirections.dot (hV : IsDirections V) (s t : Fin 5) :
    lineDir V s ⬝ᵥ lineDir V t = (if s = t then 1 else 0) - 1 / 5 := by
  have := congrFun (congrFun hV s) t
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, onesMat, Matrix.of_apply, smul_eq_mul, mul_one] at this
  rw [← this]
  simp [lineDir, dotProduct]

/-- **The directions add up to zero**: `∑_t v_t = V 𝟏 = 0`. -/
theorem IsDirections.mulVec_ones (hV : IsDirections V) : V *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  have h : (V *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ (V *ᵥ fun _ => (1 : ℝ)) = 0 := by
    rw [hV.gram_dot]
    norm_num [dotProduct]
  exact dotProduct_self_eq_zero.1 h

theorem IsDirections.mul_onesMat (hV : IsDirections V) : V * onesMat = 0 := by
  have h1 := hV.mulVec_ones
  ext i s
  have := congrFun h1 i
  simpa [Matrix.mul_apply, onesMat, Matrix.mulVec, dotProduct] using this

/-- **`∑_t v_t v_tᵀ = V Vᵀ = I₄`**. -/
theorem IsDirections.mul_transpose (hV : IsDirections V) : V * Vᵀ = 1 := by
  have hPP : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    rw [show V * Vᵀ * (V * Vᵀ) = V * (Vᵀ * V) * Vᵀ by simp only [Matrix.mul_assoc], hV,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hV.mul_onesMat, smul_zero, sub_zero]
  have hPt : (V * Vᵀ)ᵀ = V * Vᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr : (V * Vᵀ).trace = 4 := by
    rw [Matrix.trace_mul_comm, hV, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul]
    simp [onesMat, Matrix.trace]
    norm_num
  set Q : Matrix (Fin 4) (Fin 4) ℝ := 1 - V * Vᵀ with hQ
  have hQQ : Q * Qᵀ = Q := by
    rw [hQ, Matrix.transpose_sub, Matrix.transpose_one, hPt, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hPP]
    abel
  have hQtr : Q.trace = 0 := by
    rw [hQ, Matrix.trace_sub, Matrix.trace_one, htr]; simp
  have hsum : ∑ i, ∑ k, Q i k * Q i k = 0 := by
    have := congrArg Matrix.trace hQQ
    rw [hQtr] at this
    simpa [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply] using this
  have hz : ∀ i k, Q i k = 0 := by
    intro i k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg (Q i k))).1 hsum i
      (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_self_nonneg (Q i k))).1 h1 k (Finset.mem_univ _)
    exact mul_self_eq_zero.1 h2
  have h0 : Q = 0 := by ext i k; exact hz i k
  rw [hQ, sub_eq_zero] at h0
  exact h0.symm

/-- The coefficients of an explicit set of directions (rows orthogonal to `𝟏`, before normalization). -/
def helmertA : Matrix (Fin 4) (Fin 5) ℝ :=
  !![1, -1, 0, 0, 0; 1, 1, -2, 0, 0; 1, 1, 1, -3, 0; 1, 1, 1, 1, -4]

/-- The squared lengths of the rows of `helmertA`. -/
def helmertK : Fin 4 → ℝ := ![2, 6, 12, 20]

/-- An explicit set of directions: the rows of `helmertA` normalized. -/
def helmert : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i s => helmertA i s / Real.sqrt (helmertK i)

/-- **Directions exist**. -/
theorem helmert_isDirections : IsDirections helmert := by
  have hk : ∀ i, 0 ≤ helmertK i := by intro i; fin_cases i <;> norm_num [helmertK]
  have e : ∀ i s t, helmert i s * helmert i t = helmertA i s * helmertA i t / helmertK i := by
    intro i s t
    simp only [helmert, Matrix.of_apply]
    rw [div_mul_div_comm, Real.mul_self_sqrt (hk i)]
  unfold IsDirections
  ext s t
  simp only [Matrix.mul_apply, Matrix.transpose_apply, e, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, onesMat, Matrix.of_apply, smul_eq_mul, mul_one]
  fin_cases s <;> fin_cases t <;> simp [Fin.sum_univ_four, helmertA, helmertK] <;> norm_num

/-- The vector `e_s - 𝟏/5` of `𝟏^⊥`. -/
def centred (s : Fin 5) : Fin 5 → ℝ := fun u => (if u = s then 1 else 0) - 1 / 5

theorem sum_centred (s : Fin 5) : ∑ u, centred s u = 0 := by
  simp only [centred, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem centred_dot (s t : Fin 5) : centred s ⬝ᵥ centred t = (if s = t then 1 else 0) - 1 / 5 := by
  fin_cases s <;> fin_cases t <;> norm_num [centred, dotProduct, Fin.sum_univ_five]

/-- **Any isometry of `𝟏^⊥` into `ℝ⁴` gives directions**: the images of `e_t - 𝟏/5`. -/
theorem isDirections_of_isometry (L : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hL : ∀ x y : Fin 5 → ℝ, ∑ s, x s = 0 → ∑ s, y s = 0 → L x ⬝ᵥ L y = x ⬝ᵥ y) :
    IsDirections (Matrix.of fun i s => L (centred s) i) := by
  unfold IsDirections
  ext s t
  have := hL _ _ (sum_centred s) (sum_centred t)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, onesMat, smul_eq_mul, mul_one]
  rw [show ∑ i, L (centred s) i * L (centred t) i = L (centred s) ⬝ᵥ L (centred t) from rfl, this,
    centred_dot]

/-- **Two realizations differ by an orthogonal map**: `V' = O V` with `O = V' Vᵀ`. -/
theorem directions_unique (hV : IsDirections V) {V' : Matrix (Fin 4) (Fin 5) ℝ}
    (hV' : IsDirections V') : (V' * Vᵀ)ᵀ * (V' * Vᵀ) = 1 ∧ V' = (V' * Vᵀ) * V := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      show V * V'ᵀ * (V' * Vᵀ) = V * (V'ᵀ * V') * Vᵀ by simp only [Matrix.mul_assoc], hV',
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hV.mul_onesMat, smul_zero, sub_zero,
      hV.mul_transpose]
  · rw [Matrix.mul_assoc, hV, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hV'.mul_onesMat,
      smul_zero, sub_zero]

/-- **All readings are realized by positions**: `ξ · n = (V ξ) · (V n)` on counts of sum
zero. -/
theorem readings_realized (hV : IsDirections V) (ξ n : Fin 5 → ℝ) (hn : ∑ s, n s = 0) :
    ξ ⬝ᵥ n = (V *ᵥ ξ) ⬝ᵥ (V *ᵥ n) := by
  rw [hV.gram_dot, hn, mul_zero, sub_zero]

/-- **`ker V = ℝ𝟏`**: `V n = V n'` gives `n - n' = ⅕ 𝟏·(n - n') 𝟏`. -/
theorem IsDirections.sub_eq_of_mulVec_eq (hV : IsDirections V) {x y : Fin 5 → ℝ}
    (h : V *ᵥ x = V *ᵥ y) : x - y = ((∑ s, (x - y) s) / 5) • fun _ => (1 : ℝ) := by
  have h0 : (Vᵀ * V) *ᵥ (x - y) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, h, sub_self, Matrix.mulVec_zero]
  rw [hV, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, onesMat_mulVec,
    sub_eq_zero] at h0
  funext i
  have h1 := congrFun h0 i
  simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
  rw [h1]
  ring

/-- **The position determines the count**. -/
theorem altCount_eq_of_position_eq (hV : IsDirections V) {ε : ℝ} (hε : ε ≠ 0) {n n' : Fin 5 → ℤ}
    (hn : OnSheets n) (hn' : OnSheets n')
    (h : ε • V *ᵥ (fun s => (n s : ℝ)) = ε • V *ᵥ (fun s => (n' s : ℝ))) : n = n' := by
  have h1 : V *ᵥ (fun s => (n s : ℝ)) = V *ᵥ (fun s => (n' s : ℝ)) := smul_right_injective _ hε h
  have h2 := hV.sub_eq_of_mulVec_eq h1
  have hd : ∀ s, 5 * (n s - n' s) = ∑ u, (n u - n' u) := by
    intro s
    have := congrFun h2 s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] at this
    have h3 : (5 : ℝ) * ((n s : ℝ) - n' s) = ∑ u, ((n u : ℝ) - n' u) := by rw [this]; ring
    exact_mod_cast h3
  have hs : ∑ u, (n u - n' u) = ∑ u, n u - ∑ u, n' u := by rw [Finset.sum_sub_distrib]
  have h0 := hd 0
  have hsum : ∑ u, (n u - n' u) = 0 := by
    rcases hn with a | a <;> rcases hn' with b | b <;> omega
  funext s
  have := hd s
  omega

/-- The position of a word: `x(w) = ε V n(w)`. -/
def position (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (w : List (Fin 5)) : Fin 4 → ℝ :=
  ε • V *ᵥ fun s => (altCount w s : ℝ)

/-- The sheet `L_a`: the positions of the words of even (`a = 0`) or odd (`a = 1`) length. -/
def sheet (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (a : ℕ) : Set (Fin 4 → ℝ) :=
  {x | ∃ w : List (Fin 5), w.length % 2 = a ∧ position ε V w = x}

theorem mulVec_single_one' (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) :
    V *ᵥ Pi.single t (1 : ℝ) = lineDir V t := by
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, lineDir]

/-- **The edge of the graph of positions**: `x(w t) = x(w) + (-1)^{𝟏·n(w)} ε v_t`. -/
theorem position_append_single (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (w : List (Fin 5)) (t : Fin 5) :
    position ε V (w ++ [t]) =
      position ε V w + ((-1 : ℝ) ^ (∑ s, altCount w s).natAbs * ε) • lineDir V t := by
  have hc : (fun s => (altCount (w ++ [t]) s : ℝ)) =
      (fun s => (altCount w s : ℝ)) + ((-1 : ℝ) ^ (∑ s, altCount w s).natAbs) • Pi.single t 1 := by
    funext s
    rw [altCount_append_single]
    by_cases hst : s = t
    · subst hst; simp
    · simp [Pi.single_eq_of_ne hst]
  rw [position, position, hc, Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_single_one', smul_add,
    smul_smul, mul_comm ε]

/-- **The two sheets are disjoint**. -/
theorem sheets_disjoint (hV : IsDirections V) {ε : ℝ} (hε : ε ≠ 0) :
    Disjoint (sheet ε V 0) (sheet ε V 1) := by
  rw [Set.disjoint_left]
  rintro x ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  have := altCount_eq_of_position_eq hV hε (onSheets_altCount w') (onSheets_altCount w) he
  have hs := congrArg (fun n : Fin 5 → ℤ => ∑ s, n s) this
  simp only [sum_altCount] at hs
  have h1 : Even w.length := Nat.even_iff.2 hw
  have h2 : ¬ Even w'.length := by rw [Nat.even_iff]; omega
  rw [if_pos h1, if_neg h2] at hs
  exact absurd hs (by norm_num)

/-! ## 7. Why the directions have this Gram matrix -/

section Relabelling

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **The shared reflection** `U = (γ_i - γ_j)/√2` relabels the lines with one common sign (words
line 66): `U γ_s U† = -γ_{(i j) s}`. -/
theorem reflection_conj (hγ : Motion.Frame γ) {i j : Fin 5} (hij : i ≠ j) (s : Fin 5) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (γ i - γ j) * γ s * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (γ i - γ j))ᴴ =
      -γ (Equiv.swap i j s) := by
  have hr : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hU : (γ i - γ j)ᴴ = γ i - γ j := by rw [Matrix.conjTranspose_sub, hγ.herm, hγ.herm]
  rw [Matrix.conjTranspose_smul, hU, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul, hr]
  have hji : j ≠ i := fun e => hij e.symm
  have sq' : ∀ (a : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ), γ a * (γ a * X) = X := fun a X => by
    rw [← mul_assoc, hγ.sq, one_mul]
  by_cases hsi : s = i
  · subst hsi
    rw [Equiv.swap_apply_left]
    have c1 : γ j * (γ s * γ j) = -γ s := by rw [← mul_assoc]; exact hγ.conj_ne hji
    have : (γ s - γ j) * γ s * (γ s - γ j) = -(2 : ℂ) • γ j := by
      simp only [sub_mul, mul_sub, mul_assoc, hγ.sq, mul_one, one_mul, sq', c1]
      module
    rw [this]; module
  · by_cases hsj : s = j
    · subst hsj
      rw [Equiv.swap_apply_right]
      have c2 : γ i * (γ s * γ i) = -γ s := by rw [← mul_assoc]; exact hγ.conj_ne hij
      have : (γ i - γ s) * γ s * (γ i - γ s) = -(2 : ℂ) • γ i := by
        simp only [sub_mul, mul_sub, mul_assoc, hγ.sq, mul_one, one_mul, sq', c2]
        module
      rw [this]; module
    · rw [Equiv.swap_apply_of_ne_of_ne hsi hsj]
      have h1 : (γ i - γ j) * γ s = -(γ s * (γ i - γ j)) := by
        rw [sub_mul, mul_sub, hγ.anti (Ne.symm hsi), hγ.anti (Ne.symm hsj)]; abel
      have h2 : (γ i - γ j) * (γ i - γ j) = (2 : ℂ) • 1 := by
        simp only [sub_mul, mul_sub, hγ.sq]
        rw [hγ.anti hij]
        module
      rw [h1, neg_mul, mul_assoc, h2, mul_smul_comm, mul_one]
      module

/-- **A Gram matrix invariant under the transpositions of the lines** has one diagonal and one
off-diagonal entry: `Γ = α I + β J`. -/
theorem gram_of_swap_invariant (Γ : Matrix (Fin 5) (Fin 5) ℝ)
    (hΓ : ∀ i j s t : Fin 5, Γ (Equiv.swap i j s) (Equiv.swap i j t) = Γ s t) :
    Γ = (Γ 0 0 - Γ 0 1) • 1 + Γ 0 1 • onesMat := by
  have hdiag : ∀ s, Γ s s = Γ 0 0 := by
    intro s
    have := hΓ 0 s 0 0
    rwa [Equiv.swap_apply_left] at this
  have hoff : ∀ s t, s ≠ t → Γ s t = Γ 0 1 := by
    intro s t hst
    have e1 := hΓ 0 s s t
    rw [Equiv.swap_apply_right] at e1
    set t' := Equiv.swap 0 s t with ht'
    have ht'0 : t' ≠ 0 := by
      intro e
      rw [ht', Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e
      exact hst e.symm
    have e2 := hΓ 1 t' 0 t'
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) (Ne.symm ht'0),
      Equiv.swap_apply_right] at e2
    rw [← e1, ← e2]
  ext s t
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, onesMat, Matrix.of_apply,
    smul_eq_mul]
  by_cases hst : s = t
  · subst hst; rw [hdiag, if_pos rfl]; ring
  · rw [hoff s t hst, if_neg hst]; ring

/-- **The rank fixes the Gram matrix**: spanning columns with `VᵀV = αI + βJ` have `α > 0` and
`α + 5β = 0`. -/
theorem gram_alpha_beta (V : Matrix (Fin 4) (Fin 5) ℝ) (hV : Function.Surjective V.mulVec) (α β : ℝ)
    (hΓ : Vᵀ * V = α • 1 + β • onesMat) : 0 < α ∧ α + 5 * β = 0 := by
  have key : ∀ x : Fin 5 → ℝ, V *ᵥ x = 0 → ∀ s, α * x s + β * ∑ u, x u = 0 := by
    intro x hx s
    have h1 : (Vᵀ * V) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    rw [hΓ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      onesMat_mulVec] at h1
    have := congrFun h1 s
    simpa using this
  have hα : α ≠ 0 := by
    intro h0
    have hy : ∀ y : Fin 5 → ℝ, V *ᵥ y = ((∑ u, y u) / 5) • (V *ᵥ fun _ => (1 : ℝ)) := by
      intro y
      have hzs : ∑ u, (y - ((∑ u, y u) / 5) • (fun _ : Fin 5 => (1 : ℝ))) u = 0 := by
        simp [Finset.sum_sub_distrib]; ring
      have hVz : (V *ᵥ (y - ((∑ u, y u) / 5) • (fun _ : Fin 5 => (1 : ℝ)))) ⬝ᵥ
          (V *ᵥ (y - ((∑ u, y u) / 5) • (fun _ : Fin 5 => (1 : ℝ)))) = 0 := by
        rw [dot_mulVec, hΓ, h0, zero_smul, zero_add, Matrix.smul_mulVec, onesMat_mulVec, hzs]
        simp [dotProduct]
      have h1 := dotProduct_self_eq_zero.1 hVz
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h1
      exact h1
    obtain ⟨y0, hy0⟩ := hV (Pi.single 0 1)
    obtain ⟨y1, hy1⟩ := hV (Pi.single 1 1)
    rw [hy] at hy0 hy1
    have e0 := congrFun hy0 0
    have e1 := congrFun hy1 1
    have e1' := congrFun hy1 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at e0 e1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1)] at e1'
    have hw0 : (V *ᵥ fun _ => (1 : ℝ)) 0 ≠ 0 := by
      intro h; rw [h, mul_zero] at e0; exact zero_ne_one e0
    have hc1 : (∑ u, y1 u) / 5 = 0 := by
      rcases mul_eq_zero.1 e1' with h | h
      · exact h
      · exact absurd h hw0
    rw [hc1, zero_mul] at e1
    exact zero_ne_one e1
  have h5 : α + 5 * β = 0 := by
    by_contra hne
    have hinj : Function.Injective V.mulVecLin := by
      intro x y hxy
      have hz : V *ᵥ (x - y) = 0 := by
        rw [Matrix.mulVec_sub]
        exact sub_eq_zero.2 hxy
      have hk := key (x - y) hz
      have h2 : ∑ s, (α * (x - y) s + β * ∑ u, (x - y) u) = 0 := Finset.sum_eq_zero fun s _ => hk s
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h2
      have hS : ∑ u, (x - y) u = 0 := by
        have : (α + 5 * β) * ∑ u, (x - y) u = 0 := by push_cast at h2; linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hne
        · exact h
      funext s
      have := hk s
      rw [hS, mul_zero, add_zero] at this
      have := (mul_eq_zero.1 this).resolve_left hα
      exact sub_eq_zero.1 this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    omega
  have hpos : 0 ≤ α := by
    have h := dot_mulVec V (Pi.single 0 1 - Pi.single 1 1) (Pi.single 0 1 - Pi.single 1 1)
    have hnn : 0 ≤ (V *ᵥ (Pi.single 0 1 - Pi.single 1 1)) ⬝ᵥ (V *ᵥ (Pi.single 0 1 - Pi.single 1 1)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [h, hΓ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      onesMat_mulVec] at hnn
    simp [dotProduct, Fin.sum_univ_five, Pi.single_apply] at hnn
    linarith
  exact ⟨lt_of_le_of_ne hpos (Ne.symm hα), h5⟩

/-- After absorbing `√α` in `ε`, the directions are normalized: `v_s · v_t = δ_st - 1/5`. -/
theorem gram_normalized (V : Matrix (Fin 4) (Fin 5) ℝ) {α β : ℝ} (hα : 0 < α) (h5 : α + 5 * β = 0)
    (hΓ : Vᵀ * V = α • 1 + β • onesMat) : IsDirections ((Real.sqrt α)⁻¹ • V) := by
  unfold IsDirections
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hΓ, smul_smul]
  have hs : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hα.le]
  have hβ : α⁻¹ * β = -(1 / 5) := by
    rw [show β = -(α / 5) by linarith]; field_simp
  rw [hs, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, hβ, neg_smul,
    sub_eq_add_neg]

end Relabelling

/-! ## 8. Plane waves on the two sheets and the band -/

/-- `Z = ∑_t e^{i y_t}`. -/
def zSum (y : Fin 5 → ℝ) : ℂ := ∑ t, Complex.exp ((y t : ℂ) * Complex.I)

/-- The symbol of `5 - Ã` on a plane wave over the two sheets: `[[5, -Z], [-Z̄, 5]]`. -/
def waveSymbol (Z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![5, -Z; -(starRingEnd ℂ Z), 5]

/-- A plane wave on the counts: `c_a e^{i y · n}` on the sheet `a`. -/
def planeWave (c : Fin 2 → ℂ) (y : Fin 5 → ℝ) (n : Fin 5 → ℤ) : ℂ :=
  c (if ∑ s, n s = 0 then 0 else 1) * Complex.exp ((∑ s, y s * (n s : ℝ) : ℝ) * Complex.I)

theorem phase_add_single (y : Fin 5 → ℝ) (n : Fin 5 → ℤ) (t : Fin 5) :
    ∑ s, y s * (((n + Pi.single t (1 : ℤ) : Fin 5 → ℤ) s : ℤ) : ℝ) = ∑ s, y s * (n s : ℝ) + y t := by
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, sum_mul_single]

theorem phase_sub_single (y : Fin 5 → ℝ) (n : Fin 5 → ℤ) (t : Fin 5) :
    ∑ s, y s * (((n - Pi.single t (1 : ℤ) : Fin 5 → ℤ) s : ℤ) : ℝ) = ∑ s, y s * (n s : ℝ) - y t := by
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, sum_mul_single]

theorem conj_zSum (y : Fin 5 → ℝ) :
    starRingEnd ℂ (zSum y) = ∑ t, Complex.exp (-((y t : ℂ) * Complex.I)) := by
  rw [zSum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

/-- **The plane wave on the two sheets**: `(5 - Ã) φ = (M c)_a e^{i y·n}` with
`M = [[5, -Z], [-Z̄, 5]]`. -/
theorem planeWave_laplacian (c : Fin 2 → ℂ) (y : Fin 5 → ℝ) {n : Fin 5 → ℤ} (hn : OnSheets n) :
    5 * planeWave c y n - ∑ t, planeWave c y (nbr t n) =
      (waveSymbol (zSum y) *ᵥ c) (if ∑ s, n s = 0 then 0 else 1) *
        Complex.exp ((∑ s, y s * (n s : ℝ) : ℝ) * Complex.I) := by
  have hW0 : (waveSymbol (zSum y) *ᵥ c) 0 = 5 * c 0 - zSum y * c 1 := by
    simp [waveSymbol, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hW1 : (waveSymbol (zSum y) *ᵥ c) 1 = 5 * c 1 - starRingEnd ℂ (zSum y) * c 0 := by
    simp [waveSymbol, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hz : ∑ t, Complex.exp ((y t : ℂ) * Complex.I) = zSum y := rfl
  rcases hn with h | h
  · have h1 : ∀ t, ∑ s, (n + Pi.single t (1 : ℤ) : Fin 5 → ℤ) s ≠ 0 := fun t => by
      rw [sum_add_single, h]; norm_num
    have hp : ∀ t, planeWave c y (nbr t n) =
        c 1 * Complex.exp ((∑ s, y s * (n s : ℝ) : ℝ) * Complex.I) *
          Complex.exp ((y t : ℂ) * Complex.I) := by
      intro t
      rw [planeWave, nbr, if_pos h, if_neg (h1 t), phase_add_single, Complex.ofReal_add, add_mul,
        Complex.exp_add, mul_assoc]
    rw [Finset.sum_congr rfl fun t _ => hp t, ← Finset.mul_sum, planeWave]
    simp only [if_pos h]
    rw [hW0, hz]
    ring
  · have h0 : ∑ s, n s ≠ 0 := by rw [h]; norm_num
    have h2 : ∀ t, ∑ s, (n - Pi.single t (1 : ℤ) : Fin 5 → ℤ) s = 0 := fun t => by
      rw [sum_sub_single, h]; norm_num
    have hp : ∀ t, planeWave c y (nbr t n) =
        c 0 * Complex.exp ((∑ s, y s * (n s : ℝ) : ℝ) * Complex.I) *
          Complex.exp (-((y t : ℂ) * Complex.I)) := by
      intro t
      rw [planeWave, nbr, if_neg h0, if_pos (h2 t), phase_sub_single, Complex.ofReal_sub, sub_mul,
        sub_eq_add_neg, Complex.exp_add, mul_assoc]
    rw [Finset.sum_congr rfl fun t _ => hp t, ← Finset.mul_sum, planeWave]
    simp only [if_neg h0]
    rw [hW1, conj_zSum]
    ring

/-- **The two bands**: `λ_∓ = 5 ∓ |Z|`, the lower one with `c₁/c₀ = Z̄/|Z|`. -/
theorem waveSymbol_eigen (Z : ℂ) (hZ : Z ≠ 0) :
    waveSymbol Z *ᵥ ![1, starRingEnd ℂ Z / (‖Z‖ : ℂ)] =
        ((5 - ‖Z‖ : ℝ) : ℂ) • ![1, starRingEnd ℂ Z / (‖Z‖ : ℂ)] ∧
      waveSymbol Z *ᵥ ![1, -(starRingEnd ℂ Z / (‖Z‖ : ℂ))] =
        ((5 + ‖Z‖ : ℝ) : ℂ) • ![1, -(starRingEnd ℂ Z / (‖Z‖ : ℂ))] := by
  have hn : (‖Z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hZ
  have hzz : Z * starRingEnd ℂ Z = (‖Z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hZu : Z * (starRingEnd ℂ Z / (‖Z‖ : ℂ)) = (‖Z‖ : ℂ) := by
    rw [mul_div_assoc', hzz, sq, mul_div_assoc, div_self hn, mul_one]
  have hnu : (‖Z‖ : ℂ) * (starRingEnd ℂ Z / (‖Z‖ : ℂ)) = starRingEnd ℂ Z := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hn]
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp [waveSymbol, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (-1 : ℂ) * hZu
    · simp [waveSymbol, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination hnu
  · ext i
    fin_cases i
    · simp [waveSymbol, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination hZu
    · simp [waveSymbol, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination hnu

/-! ## 9. The lower band -/

/-- `sin x ≥ x - x³/6` for `x ≥ 0`. -/
theorem sin_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.sin y - y + y ^ 3 / 6)
      (Real.cos y - 1 + y ^ 2 / 2) y := by
    intro y
    have h := ((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add
      ((hasDerivAt_pow 3 y).div_const 6)
    convert h using 1 <;> norm_num <;> ring
  have hmono : MonotoneOn (fun y => Real.sin y - y + y ^ 3 / 6) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      have := Real.one_sub_sq_div_two_le_cos (x := y)
      linarith
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  norm_num at this
  linarith

/-- **`cos x ≤ 1 - x²/2 + x⁴/24`** for every real `x` (Taylor's bound used in). -/
theorem cos_le_quartic (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
      (-y + y ^ 3 / 6 + Real.sin y) y := by
    intro y
    have h := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)
    convert h using 1 <;> norm_num <;> ring
  have hmono : MonotoneOn (fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      rw [interior_Ici] at hy
      have := sin_ge_cubic (le_of_lt hy)
      linarith
  have key : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
    norm_num at this
    linarith
  rcases le_total 0 x with hx | hx
  · exact key x hx
  · have := key (-x) (by linarith)
    rw [Real.cos_neg, show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring] at this
    exact this

theorem norm_zSum_le (y : Fin 5 → ℝ) : ‖zSum y‖ ≤ 5 := by
  calc ‖zSum y‖ ≤ ∑ t, ‖Complex.exp ((y t : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ = 5 := by simp [Complex.norm_exp_ofReal_mul_I]

/-- `|Z|² = ∑_{s,t} cos(y_s - y_t)`. -/
theorem normSq_zSum (y : Fin 5 → ℝ) : ‖zSum y‖ ^ 2 = ∑ s, ∑ t, Real.cos (y s - y t) := by
  have h1 : ((‖zSum y‖ ^ 2 : ℝ) : ℂ) = zSum y * starRingEnd ℂ (zSum y) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : zSum y * starRingEnd ℂ (zSum y) =
      ∑ s, ∑ t, Complex.exp (((y s - y t : ℝ) : ℂ) * Complex.I) := by
    rw [conj_zSum, zSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 := congrArg Complex.re (h1.trans h2)
  rw [Complex.ofReal_re, Complex.re_sum] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun t _ => Complex.exp_ofReal_mul_I_re _

/-- `∑_{s,t} (y_s - y_t)² = 10 ∑ y²` for `∑ y = 0`. -/
theorem sum_sq_sub (y : Fin 5 → ℝ) (h0 : ∑ s, y s = 0) :
    ∑ s, ∑ t, (y s - y t) ^ 2 = 10 * ∑ s, y s ^ 2 := by
  simp only [Fin.sum_univ_five] at h0 ⊢
  linear_combination (-2 * (y 0 + y 1 + y 2 + y 3 + y 4)) * h0

/-- `(y_s - y_t)² ≤ 2 ∑ y²`. -/
theorem sq_sub_le (y : Fin 5 → ℝ) (s t : Fin 5) : (y s - y t) ^ 2 ≤ 2 * ∑ u, y u ^ 2 := by
  have hnn : 0 ≤ ∑ u, y u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg (y u)
  by_cases hst : s = t
  · subst hst; nlinarith
  · have h2 : y s ^ 2 + y t ^ 2 ≤ ∑ u, y u ^ 2 := by
      have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {s, t})
        (fun i _ _ => sq_nonneg (y i))
      rwa [Finset.sum_pair hst] at h3
    nlinarith [sq_nonneg (y s + y t)]

theorem double_sum_affine (f : Fin 5 → Fin 5 → ℝ) (a b : ℝ) :
    ∑ s, ∑ t, (a + b * f s t) = 25 * a + b * ∑ s, ∑ t, f s t := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

/-- **The remainder of `|Z|²`**: `|Z|² = 25 - 5ϑ + R`, `|R| ≤ (5/6) ϑ²`, `ϑ = ∑ y²`. -/
theorem band_remainder (y : Fin 5 → ℝ) (h0 : ∑ s, y s = 0) :
    |∑ s, ∑ t, Real.cos (y s - y t) - (25 - 5 * ∑ s, y s ^ 2)| ≤ 5 / 6 * (∑ s, y s ^ 2) ^ 2 := by
  set θ := ∑ s, y s ^ 2 with hθ
  have hS : ∑ s, ∑ t, (y s - y t) ^ 2 = 10 * θ := sum_sq_sub y h0
  have hlo : 25 - 5 * θ ≤ ∑ s, ∑ t, Real.cos (y s - y t) := by
    have h1 : ∑ s, ∑ t, (1 + (-1 / 2) * (y s - y t) ^ 2) ≤ ∑ s, ∑ t, Real.cos (y s - y t) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => by
        have := Real.one_sub_sq_div_two_le_cos (x := y s - y t)
        linarith
    rw [double_sum_affine, hS] at h1
    linarith
  have hhi : ∑ s, ∑ t, Real.cos (y s - y t) ≤ 25 - 5 * θ + 5 / 6 * θ ^ 2 := by
    have h1 : ∑ s, ∑ t, Real.cos (y s - y t) ≤
        ∑ s, ∑ t, (1 + (-1 / 2 + θ / 12) * (y s - y t) ^ 2) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => by
        have h4 := cos_le_quartic (y s - y t)
        have h5 := sq_sub_le y s t
        have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (y s - y t))
        nlinarith
    rw [double_sum_affine, hS] at h1
    nlinarith
  have hθθ := sq_nonneg θ
  rw [abs_le]
  constructor <;> nlinarith

/-- The algebra of the lower band: from `x² = 25 - 5ϑ + R`, `|R| ≤ (5/6)ϑ²`, `0 ≤ x ≤ 5`, `0 ≤ ϑ ≤ 1`,
`|5 - x - ϑ/2| ≤ ϑ²/3`. -/
theorem band_algebra {x θ R : ℝ} (hx0 : 0 ≤ x) (hx5 : x ≤ 5) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hR : |R| ≤ 5 / 6 * θ ^ 2) (hxx : x ^ 2 = 25 - 5 * θ + R) : |5 - x - θ / 2| ≤ θ ^ 2 / 3 := by
  have hR1 := (abs_le.1 hR).1
  have hR2 := (abs_le.1 hR).2
  have hl0 : 0 ≤ 5 - x := by linarith
  have hl : (5 - x) * (5 + x) = 5 * θ - R := by linear_combination (-1 : ℝ) * hxx
  have hle : 5 - x ≤ θ + θ ^ 2 / 6 := by nlinarith [mul_nonneg hl0 hx0]
  have key : (5 + x) * (5 - x - θ / 2) = θ * (5 - x) / 2 - R := by linear_combination hl
  have hpos : 0 < 5 + x := by linarith
  have hθθ : θ ^ 2 * θ ≤ θ ^ 2 * 1 := mul_le_mul_of_nonneg_left hθ1 (sq_nonneg θ)
  rw [abs_le]
  constructor
  · have h1 : (5 + x) * (-(θ ^ 2 / 3)) ≤ (5 + x) * (5 - x - θ / 2) := by
      rw [key]; nlinarith [mul_nonneg hθ0 hl0, mul_nonneg hx0 (sq_nonneg θ)]
    exact le_of_mul_le_mul_left h1 hpos
  · have h1 : (5 + x) * (5 - x - θ / 2) ≤ (5 + x) * (θ ^ 2 / 3) := by
      rw [key]; nlinarith [mul_le_mul_of_nonneg_left hle hθ0, mul_nonneg hx0 (sq_nonneg θ)]
    exact le_of_mul_le_mul_left h1 hpos

/-- **The lower band**: for five phases with `∑ y = 0` and `ϑ = ∑ y² ≤ 1`,
`|λ₋ - ϑ/2| ≤ ϑ²/3`, `λ₋ = 5 - |Z|`. -/
theorem band (y : Fin 5 → ℝ) (h0 : ∑ s, y s = 0) (h1 : ∑ s, y s ^ 2 ≤ 1) :
    |(5 - ‖zSum y‖) - (∑ s, y s ^ 2) / 2| ≤ (∑ s, y s ^ 2) ^ 2 / 3 := by
  have hR := band_remainder y h0
  rw [← normSq_zSum] at hR
  exact band_algebra (norm_nonneg _) (norm_zSum_le y) (Finset.sum_nonneg fun s _ => sq_nonneg _) h1
    hR (by ring)

theorem IsDirections.sum_transpose_mulVec (hV : IsDirections V) (p : Fin 4 → ℝ) :
    ∑ s, (Vᵀ *ᵥ p) s = 0 := by
  have h := Matrix.dotProduct_mulVec p V (fun _ => (1 : ℝ))
  rw [hV.mulVec_ones, dotProduct_zero, ← Matrix.mulVec_transpose] at h
  rw [show ∑ s, (Vᵀ *ᵥ p) s = (Vᵀ *ᵥ p) ⬝ᵥ (fun _ => (1 : ℝ)) by simp [dotProduct]]
  exact h.symm

theorem IsDirections.sum_sq_transpose_mulVec (hV : IsDirections V) (p : Fin 4 → ℝ) :
    ∑ s, (Vᵀ *ᵥ p) s ^ 2 = p ⬝ᵥ p := by
  have h := dot_mulVec Vᵀ p p
  rw [Matrix.transpose_transpose, hV.mul_transpose, Matrix.one_mulVec] at h
  rw [← h]
  simp [dotProduct, sq]

/-- **The lower band of the plane waves on the positions**: with `ξ_t = p · v_t` and
`ϑ = ε²|p|² ≤ 1`, `|λ₋ - ϑ/2| ≤ ϑ²/3`. -/
theorem band_directions (hV : IsDirections V) (ε : ℝ) (p : Fin 4 → ℝ) (h1 : ε ^ 2 * (p ⬝ᵥ p) ≤ 1) :
    |(5 - ‖zSum (ε • (Vᵀ *ᵥ p))‖) - ε ^ 2 * (p ⬝ᵥ p) / 2| ≤ (ε ^ 2 * (p ⬝ᵥ p)) ^ 2 / 3 := by
  have hs0 : ∑ s, (ε • (Vᵀ *ᵥ p)) s = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hV.sum_transpose_mulVec, mul_zero]
  have hs2 : ∑ s, (ε • (Vᵀ *ᵥ p)) s ^ 2 = ε ^ 2 * (p ⬝ᵥ p) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hV.sum_sq_transpose_mulVec]
  have := band (ε • (Vᵀ *ᵥ p)) hs0 (by rw [hs2]; exact h1)
  rwa [hs2] at this

/-- **The long-wavelength band**: with `-s = ε²μ²/2`,
`|(λ₋ - s) - ½ ε² (|p|² + μ²)| ≤ ε⁴|p|⁴/3` for `ε²|p|² ≤ 1`. -/
theorem long_band (hV : IsDirections V) (ε μ : ℝ) (p : Fin 4 → ℝ) (h1 : ε ^ 2 * (p ⬝ᵥ p) ≤ 1) :
    |((5 - ‖zSum (ε • (Vᵀ *ᵥ p))‖) - (-(ε ^ 2 * μ ^ 2 / 2))) - ε ^ 2 * ((p ⬝ᵥ p) + μ ^ 2) / 2| ≤
      ε ^ 4 * (p ⬝ᵥ p) ^ 2 / 3 := by
  have := band_directions hV ε p h1
  rw [show ((5 - ‖zSum (ε • (Vᵀ *ᵥ p))‖) - (-(ε ^ 2 * μ ^ 2 / 2))) - ε ^ 2 * ((p ⬝ᵥ p) + μ ^ 2) / 2 =
    (5 - ‖zSum (ε • (Vᵀ *ᵥ p))‖) - ε ^ 2 * (p ⬝ᵥ p) / 2 by ring]
  calc _ ≤ (ε ^ 2 * (p ⬝ᵥ p)) ^ 2 / 3 := this
    _ = ε ^ 4 * (p ⬝ᵥ p) ^ 2 / 3 := by ring

/-- **Both sheets carry the same limiting field**: the amplitude ratio `Z̄/|Z|` of the
lower band tends to `1` as `x = εp` tends to `0`. -/
theorem tendsto_amplitude_ratio (V : Matrix (Fin 4) (Fin 5) ℝ) :
    Filter.Tendsto (fun x : Fin 4 → ℝ => starRingEnd ℂ (zSum (Vᵀ *ᵥ x)) / (‖zSum (Vᵀ *ᵥ x)‖ : ℂ))
      (nhds 0) (nhds 1) := by
  have hv : Continuous fun x : Fin 4 → ℝ => Vᵀ *ᵥ x := continuous_const.matrix_mulVec continuous_id
  have hc : Continuous fun x : Fin 4 → ℝ => zSum (Vᵀ *ᵥ x) := by
    unfold zSum
    refine continuous_finset_sum _ fun t _ => ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_apply t).comp hv)).mul continuous_const)
  have h0 : zSum (Vᵀ *ᵥ (0 : Fin 4 → ℝ)) = 5 := by
    simp [zSum, Matrix.mulVec_zero]
  have hz : Filter.Tendsto (fun x : Fin 4 → ℝ => zSum (Vᵀ *ᵥ x)) (nhds 0) (nhds 5) := by
    rw [← h0]; exact hc.tendsto 0
  have h1 := ((Complex.continuous_conj.tendsto _).comp hz).div
    ((Complex.continuous_ofReal.tendsto _).comp hz.norm) (by norm_num)
  have h5 : starRingEnd ℂ (5 : ℂ) / ((‖(5 : ℂ)‖ : ℝ) : ℂ) = 1 := by
    rw [map_ofNat, Complex.norm_ofNat]; norm_num
  rw [h5] at h1
  exact h1

/-! ## 10. Two sources at relative rest: the transverse geometry -/

theorem vecMulVec_mulVec' (u v x : Fin 4 → ℝ) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The orthogonal projector onto `v_t^⊥`: `P_⊥ = I - (5/4) v_t v_tᵀ`. -/
def projPerp (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 - (5 / 4 : ℝ) • vecMulVec (lineDir V t) (lineDir V t)

/-- The transverse step of the line `s`: `u_s = ε P_⊥ v_s`. -/
def uvec (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (t s : Fin 5) : Fin 4 → ℝ :=
  ε • (projPerp V t *ᵥ lineDir V s)

theorem projPerp_mulVec (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) (x : Fin 4 → ℝ) :
    projPerp V t *ᵥ x = x - ((5 / 4 : ℝ) * (lineDir V t ⬝ᵥ x)) • lineDir V t := by
  rw [projPerp, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec',
    smul_smul]

theorem IsDirections.dir_dot_self (hV : IsDirections V) (t : Fin 5) :
    lineDir V t ⬝ᵥ lineDir V t = 4 / 5 := by
  rw [hV.dot, if_pos rfl]; norm_num

theorem projPerp_dir_self (hV : IsDirections V) (t : Fin 5) : projPerp V t *ᵥ lineDir V t = 0 := by
  rw [projPerp_mulVec, hV.dir_dot_self]; norm_num

theorem projPerp_dir (hV : IsDirections V) {s t : Fin 5} (hst : s ≠ t) :
    projPerp V t *ᵥ lineDir V s = lineDir V s + (1 / 4 : ℝ) • lineDir V t := by
  rw [projPerp_mulVec, hV.dot t s, if_neg (Ne.symm hst)]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `u_s = ε (v_s + v_t/4)` for `s ≠ t`. -/
theorem uvec_ne (hV : IsDirections V) (ε : ℝ) {s t : Fin 5} (hst : s ≠ t) :
    uvec ε V t s = ε • (lineDir V s + (1 / 4 : ℝ) • lineDir V t) := by
  rw [uvec, projPerp_dir hV hst]

/-- `u_t = 0`. -/
theorem uvec_self (hV : IsDirections V) (ε : ℝ) (t : Fin 5) : uvec ε V t t = 0 := by
  rw [uvec, projPerp_dir_self hV, smul_zero]

/-- **`u_s · u_{s'} = ε² (δ_{ss'} - 1/4)`** for `s, s' ≠ t`. -/
theorem uvec_dot (hV : IsDirections V) (ε : ℝ) {s s' t : Fin 5} (hs : s ≠ t) (hs' : s' ≠ t) :
    uvec ε V t s ⬝ᵥ uvec ε V t s' = ε ^ 2 * ((if s = s' then 1 else 0) - 1 / 4) := by
  rw [uvec_ne hV ε hs, uvec_ne hV ε hs']
  simp only [dotProduct_smul, smul_dotProduct, add_dotProduct, dotProduct_add, hV.dot, smul_eq_mul,
    if_neg hs, if_neg (Ne.symm hs'), ↓reduceIte]
  split_ifs <;> ring

theorem mulVec_finset_sum {m n ι : Type*} [Fintype n] (M : Matrix m n ℝ) (s : Finset ι)
    (v : ι → n → ℝ) : M *ᵥ (∑ i ∈ s, v i) = ∑ i ∈ s, M *ᵥ v i :=
  Matrix.mulVec_sum M s v

theorem sum_lineDir (V : Matrix (Fin 4) (Fin 5) ℝ) : ∑ s, lineDir V s = V *ᵥ (fun _ => (1 : ℝ)) := by
  funext i
  simp [lineDir, Matrix.mulVec, dotProduct, Finset.sum_apply]

/-- **`∑_s u_s = 0`**. -/
theorem sum_uvec (hV : IsDirections V) (ε : ℝ) (t : Fin 5) : ∑ s, uvec ε V t s = 0 := by
  simp only [uvec, ← Finset.smul_sum, ← mulVec_finset_sum, sum_lineDir, hV.mulVec_ones,
    Matrix.mulVec_zero, smul_zero]

theorem projPerp_transpose (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) :
    (projPerp V t)ᵀ = projPerp V t := by
  ext i k
  simp only [projPerp, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  by_cases h : i = k
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

theorem projPerp_mul_self (hV : IsDirections V) (t : Fin 5) :
    projPerp V t * projPerp V t = projPerp V t := by
  have hvv : vecMulVec (lineDir V t) (lineDir V t) * vecMulVec (lineDir V t) (lineDir V t) =
      (4 / 5 : ℝ) • vecMulVec (lineDir V t) (lineDir V t) := by
    ext i k
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    have := hV.dir_dot_self t
    simp only [dotProduct] at this
    calc ∑ j, lineDir V t i * lineDir V t j * (lineDir V t j * lineDir V t k)
        = lineDir V t i * lineDir V t k * ∑ j, lineDir V t j * lineDir V t j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 4 / 5 * (lineDir V t i * lineDir V t k) := by rw [this]; ring
  simp only [projPerp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hvv, smul_smul]
  module

theorem sum_vecMulVec_cols {n : Type*} [Fintype n] (M : Matrix (Fin 4) n ℝ) :
    ∑ s, vecMulVec (fun i => M i s) (fun i => M i s) = M * Mᵀ := by
  ext i k
  simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply]

theorem uvec_eq_col (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (t s : Fin 5) :
    uvec ε V t s = fun i => (ε • (projPerp V t * V)) i s := by
  funext i
  simp [uvec, Matrix.mulVec, dotProduct, Matrix.mul_apply, lineDir]

/-- **`∑_s u_s u_sᵀ = ε² P_⊥`**. -/
theorem sum_outer_uvec (hV : IsDirections V) (ε : ℝ) (t : Fin 5) :
    ∑ s, vecMulVec (uvec ε V t s) (uvec ε V t s) = ε ^ 2 • projPerp V t := by
  simp only [uvec_eq_col]
  rw [sum_vecMulVec_cols, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.transpose_mul, projPerp_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc V,
    hV.mul_transpose, Matrix.one_mul, projPerp_mul_self hV, sq]

/-- The period of the shared line: `τ_t = 5 ε v_t`. -/
def tau (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) : Fin 4 → ℝ := (5 * ε) • lineDir V t

/-- `|τ_t|² = 20 ε²`. -/
theorem tau_dot (hV : IsDirections V) (ε : ℝ) (t : Fin 5) : tau ε V t ⬝ᵥ tau ε V t = 20 * ε ^ 2 := by
  rw [tau, dotProduct_smul, smul_dotProduct, hV.dir_dot_self, smul_eq_mul, smul_eq_mul]; ring

/-- **`|τ_t| = 2√5 ε`**. -/
theorem norm_tau (hV : IsDirections V) {ε : ℝ} (hε : 0 < ε) (t : Fin 5) :
    Real.sqrt (tau ε V t ⬝ᵥ tau ε V t) = 2 * Real.sqrt 5 * ε := by
  rw [tau_dot hV, show (20 : ℝ) * ε ^ 2 = (2 * Real.sqrt 5 * ε) ^ 2 by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring]
  exact Real.sqrt_sq (by positivity)

/-- **The axis**: the points of the even sheet on the line of `v_t` are the
integer multiples of `τ_t`. -/
theorem axis (hV : IsDirections V) {ε : ℝ} (hε : ε ≠ 0) (t : Fin 5) (x : Fin 4 → ℝ) :
    ((∃ n : Fin 5 → ℤ, ∑ s, n s = 0 ∧ x = ε • V *ᵥ (fun s => (n s : ℝ))) ∧
        ∃ c : ℝ, x = c • lineDir V t) ↔
      ∃ m : ℤ, x = (m : ℝ) • tau ε V t := by
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, c, hc⟩
    obtain ⟨s₀, hs₀⟩ : ∃ s : Fin 5, s ≠ t := (by decide : ∀ t : Fin 5, ∃ s : Fin 5, s ≠ t) t
    have h1 : V *ᵥ (ε • fun s => (n s : ℝ)) = V *ᵥ (c • Pi.single t (1 : ℝ)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, mulVec_single_one', ← hc]
    have h2 := hV.sub_eq_of_mulVec_eq h1
    have hsum : ∑ s, ((ε • fun s => (n s : ℝ)) - c • Pi.single t (1 : ℝ) : Fin 5 → ℝ) s = -c := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← Int.cast_sum, hn]
      simp
    rw [hsum] at h2
    have e0 := congrFun h2 s₀
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hs₀, mul_zero, sub_zero,
      mul_one] at e0
    refine ⟨-n s₀, ?_⟩
    rw [hc, tau, smul_smul]
    congr 1
    push_cast
    linarith
  · rintro ⟨m, rfl⟩
    refine ⟨⟨fun s => 5 * m * (if s = t then 1 else 0) - m, ?_, ?_⟩, (m : ℝ) * (5 * ε), ?_⟩
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    · have hc : (fun s => (((fun s => 5 * m * (if s = t then 1 else 0) - m) s : ℤ) : ℝ)) =
          ((5 * m : ℤ) : ℝ) • Pi.single t (1 : ℝ) - (m : ℝ) • fun _ => (1 : ℝ) := by
        funext s
        by_cases hst : s = t
        · subst hst; simp
        · simp [hst, Pi.single_eq_of_ne hst]
      rw [hc, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, mulVec_single_one',
        hV.mulVec_ones, smul_zero, sub_zero, tau, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
    · rw [tau, smul_smul]

/-- **The odd sheet is the even sheet shifted by `ε v_t`**: a count of sum one is a count of
sum zero plus `e_t`, and its position is shifted by `ε v_t`. -/
theorem sheet_one_eq (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) {n : Fin 5 → ℤ}
    (hn : ∑ s, n s = 1) :
    ∑ s, (n - Pi.single t (1 : ℤ) : Fin 5 → ℤ) s = 0 ∧
      ε • V *ᵥ (fun s => (n s : ℝ)) =
        ε • V *ᵥ (fun s => ((n - Pi.single t (1 : ℤ) : Fin 5 → ℤ) s : ℝ)) + ε • lineDir V t := by
  refine ⟨by rw [sum_sub_single, hn]; norm_num, ?_⟩
  rw [← smul_add, ← mulVec_single_one', ← Matrix.mulVec_add]
  congr 2
  funext s
  by_cases hst : s = t
  · subst hst; simp
  · simp [Pi.single_eq_of_ne hst]

/-- **The fibre of the projection**: two positions of one sheet with the same projection
differ by an integer multiple of `τ_t`. -/
theorem fibre (hV : IsDirections V) {ε : ℝ} (hε : ε ≠ 0) (t : Fin 5) {n n' : Fin 5 → ℤ}
    (hsum : ∑ s, n s = ∑ s, n' s)
    (hP : projPerp V t *ᵥ (ε • V *ᵥ (fun s => (n s : ℝ))) =
      projPerp V t *ᵥ (ε • V *ᵥ (fun s => (n' s : ℝ)))) :
    ∃ m : ℤ, ε • V *ᵥ (fun s => (n s : ℝ)) - ε • V *ᵥ (fun s => (n' s : ℝ)) = (m : ℝ) • tau ε V t := by
  have hx : ε • V *ᵥ (fun s => (n s : ℝ)) - ε • V *ᵥ (fun s => (n' s : ℝ)) =
      ε • V *ᵥ (fun s => ((n s - n' s : ℤ) : ℝ)) := by
    rw [← smul_sub, ← Matrix.mulVec_sub]
    congr 2
    funext s
    push_cast
    rfl
  have hd0 : ∑ s, (n s - n' s) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hPd : projPerp V t *ᵥ (ε • V *ᵥ (fun s => ((n s - n' s : ℤ) : ℝ))) = 0 := by
    rw [← hx, Matrix.mulVec_sub, hP, sub_self]
  rw [projPerp_mulVec, sub_eq_zero] at hPd
  rw [hx]
  exact (axis hV hε t _).1 ⟨⟨fun s => n s - n' s, hd0, rfl⟩, _, hPd⟩

/-- The four vectors `(±1, ±1, ±1)` with an even number of minus signs. -/
def tetraZ : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The tetrahedron `w_i = (ε/2) W_i`. -/
def wvec (ε : ℝ) (i : Fin 4) : Fin 3 → ℝ := fun k => ε / 2 * (tetraZ i k : ℝ)

/-- **The tetrahedron has the inner products of the transverse steps**. -/
theorem wvec_dot (ε : ℝ) (i i' : Fin 4) :
    wvec ε i ⬝ᵥ wvec ε i' = ε ^ 2 * ((if i = i' then 1 else 0) - 1 / 4) := by
  fin_cases i <;> fin_cases i' <;> simp [wvec, tetraZ, dotProduct, Fin.sum_univ_three] <;> ring

/-- `J₄`, the `4 × 4` matrix of ones. -/
def ones4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ => 1

/-- The matrix with the columns `w_i`. -/
def wMat (ε : ℝ) : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun k i => wvec ε i k

/-- The matrix with the columns `u_s`, `s ≠ t`, in the order of `t.succAbove`. -/
def uMat (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a i => uvec ε V t (t.succAbove i) a

/-- **The orthogonal map of `v_t^⊥` onto `ℝ³`** that carries the transverse steps to the tetrahedron: `M = ε⁻² W Uᵀ`. -/
def tetraMap (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) : Matrix (Fin 3) (Fin 4) ℝ :=
  (ε ^ 2)⁻¹ • (wMat ε * (uMat ε V t)ᵀ)

theorem wMat_transpose_mul (ε : ℝ) : (wMat ε)ᵀ * wMat ε = ε ^ 2 • (1 - (1 / 4 : ℝ) • ones4) := by
  ext i i'
  have := wvec_dot ε i i'
  simp only [dotProduct] at this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wMat, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, ones4, smul_eq_mul, mul_one]
  exact this

theorem wMat_mul_transpose (ε : ℝ) : wMat ε * (wMat ε)ᵀ = ε ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext k k'
  fin_cases k <;> fin_cases k' <;>
    simp [Matrix.mul_apply, wMat, wvec, tetraZ, Fin.sum_univ_four, Matrix.one_apply] <;> ring

theorem wMat_mul_ones (ε : ℝ) : wMat ε * ones4 = 0 := by
  ext k i
  fin_cases k <;> simp [Matrix.mul_apply, wMat, wvec, tetraZ, ones4, Fin.sum_univ_four] <;> ring

theorem uMat_transpose_mul (hV : IsDirections V) (ε : ℝ) (t : Fin 5) :
    (uMat ε V t)ᵀ * uMat ε V t = ε ^ 2 • (1 - (1 / 4 : ℝ) • ones4) := by
  ext i i'
  have := uvec_dot hV ε (Fin.succAbove_ne t i) (Fin.succAbove_ne t i')
  simp only [dotProduct, Fin.succAbove_right_inj] at this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, uMat, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, ones4, smul_eq_mul, mul_one]
  exact this

theorem uMat_mul_transpose (hV : IsDirections V) (ε : ℝ) (t : Fin 5) :
    uMat ε V t * (uMat ε V t)ᵀ = ε ^ 2 • projPerp V t := by
  rw [← sum_outer_uvec hV ε t]
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, uMat, Matrix.of_apply, Matrix.sum_apply,
    vecMulVec_apply]
  rw [Fin.sum_univ_succAbove (fun s => uvec ε V t s a * uvec ε V t s b) t, uvec_self hV]
  simp

theorem uMat_mul_ones (hV : IsDirections V) (ε : ℝ) (t : Fin 5) : uMat ε V t * ones4 = 0 := by
  ext a i
  have h0 := congrFun (sum_uvec hV ε t) a
  simp only [Finset.sum_apply, Pi.zero_apply] at h0
  rw [Fin.sum_univ_succAbove (fun s => uvec ε V t s a) t, uvec_self hV] at h0
  simp only [Matrix.mul_apply, uMat, Matrix.of_apply, ones4, mul_one, Matrix.zero_apply]
  simpa using h0

/-- **`Mᵀ M = P_⊥`**: the map is an isometry on `v_t^⊥` and vanishes on `v_t`. -/
theorem tetraMap_transpose_mul (hV : IsDirections V) {ε : ℝ} (hε : ε ≠ 0) (t : Fin 5) :
    (tetraMap ε V t)ᵀ * tetraMap ε V t = projPerp V t := by
  have h2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have e1 : (tetraMap ε V t)ᵀ * tetraMap ε V t =
      ((ε ^ 2)⁻¹ * (ε ^ 2)⁻¹) • (uMat ε V t * ((wMat ε)ᵀ * wMat ε) * (uMat ε V t)ᵀ) := by
    simp only [tetraMap, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have e2 : uMat ε V t * ((wMat ε)ᵀ * wMat ε) * (uMat ε V t)ᵀ = ε ^ 2 • (ε ^ 2 • projPerp V t) := by
    rw [wMat_transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, uMat_mul_ones hV, smul_zero, sub_zero, uMat_mul_transpose hV]
  rw [e1, e2, smul_smul, smul_smul]
  conv_rhs => rw [← one_smul ℝ (projPerp V t)]
  congr 1
  field_simp

/-- **`M Mᵀ = I₃`**: the map is onto `ℝ³`. -/
theorem tetraMap_mul_transpose (hV : IsDirections V) {ε : ℝ} (hε : ε ≠ 0) (t : Fin 5) :
    tetraMap ε V t * (tetraMap ε V t)ᵀ = 1 := by
  have h2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have e1 : tetraMap ε V t * (tetraMap ε V t)ᵀ =
      ((ε ^ 2)⁻¹ * (ε ^ 2)⁻¹) • (wMat ε * ((uMat ε V t)ᵀ * uMat ε V t) * (wMat ε)ᵀ) := by
    simp only [tetraMap, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have e2 : wMat ε * ((uMat ε V t)ᵀ * uMat ε V t) * (wMat ε)ᵀ =
      ε ^ 2 • (ε ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    rw [uMat_transpose_mul hV, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, wMat_mul_ones, smul_zero, sub_zero, wMat_mul_transpose]
  rw [e1, e2, smul_smul, smul_smul]
  conv_rhs => rw [← one_smul ℝ (1 : Matrix (Fin 3) (Fin 3) ℝ)]
  congr 1
  field_simp

theorem mulVec_single_one'' {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (j : n) :
    M *ᵥ Pi.single j 1 = fun i => M i j := by
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The map carries the transverse steps to the tetrahedron**: `M u_{s} = w_i`. -/
theorem tetraMap_uvec (hV : IsDirections V) {ε : ℝ} (hε : ε ≠ 0) (t : Fin 5) (i : Fin 4) :
    tetraMap ε V t *ᵥ uvec ε V t (t.succAbove i) = wvec ε i := by
  have h2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hu : uvec ε V t (t.succAbove i) = uMat ε V t *ᵥ Pi.single i 1 := by
    rw [mulVec_single_one'']; rfl
  have hw : wvec ε i = wMat ε *ᵥ Pi.single i 1 := by
    rw [mulVec_single_one'']; rfl
  rw [hu, tetraMap, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    uMat_transpose_mul hV, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    wMat_mul_ones, smul_zero, sub_zero, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ h2, one_smul,
    hw]

theorem projPerp_position (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) (n : Fin 5 → ℝ) :
    projPerp V t *ᵥ (ε • V *ᵥ n) = ∑ s, n s • uvec ε V t s := by
  have hVn : V *ᵥ n = ∑ s, n s • lineDir V s := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, lineDir, mul_comm]
  rw [hVn, Matrix.mulVec_smul, mulVec_finset_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mulVec_smul, uvec, smul_comm]

/-- **The projected position in the coordinates of the tetrahedron**: `M P_⊥ (ε V n) = ∑_i n_{s_i} w_i`. -/
theorem tetraMap_projPerp_position (hV : IsDirections V) {ε : ℝ} (hε : ε ≠ 0) (t : Fin 5)
    (n : Fin 5 → ℝ) :
    tetraMap ε V t *ᵥ (projPerp V t *ᵥ (ε • V *ᵥ n)) = ∑ i : Fin 4, n (t.succAbove i) • wvec ε i := by
  rw [projPerp_position, mulVec_finset_sum, Fin.sum_univ_succAbove _ t]
  simp only [Matrix.mulVec_smul, uvec_self hV, Matrix.mulVec_zero, smul_zero, zero_add,
    tetraMap_uvec hV hε]

/-- The coordinates of `c₀ W₀ + c₁ W₁ + c₂ W₂`. -/
theorem tetraZ_comb (c₀ c₁ c₂ : ℤ) :
    c₀ • tetraZ 0 + c₁ • tetraZ 1 + c₂ • tetraZ 2 = ![c₀ + c₁ - c₂, c₀ - c₁ + c₂, c₀ - c₁ - c₂] := by
  funext k
  fin_cases k <;> simp [tetraZ] <;> ring

/-- **The body-centred cubic lattice**: the integer combinations of `W₀, W₁, W₂` are the
integer vectors with coordinates of one parity. -/
theorem bcc_iff (m : Fin 3 → ℤ) :
    (∃ c₀ c₁ c₂ : ℤ, m = c₀ • tetraZ 0 + c₁ • tetraZ 1 + c₂ • tetraZ 2) ↔
      (m 0 - m 1) % 2 = 0 ∧ (m 1 - m 2) % 2 = 0 := by
  constructor
  · rintro ⟨c₀, c₁, c₂, rfl⟩
    have e0 : (c₀ • tetraZ 0 + c₁ • tetraZ 1 + c₂ • tetraZ 2) 0 = c₀ + c₁ - c₂ := by
      simp [tetraZ]; ring
    have e1 : (c₀ • tetraZ 0 + c₁ • tetraZ 1 + c₂ • tetraZ 2) 1 = c₀ - c₁ + c₂ := by
      simp [tetraZ]; ring
    have e2 : (c₀ • tetraZ 0 + c₁ • tetraZ 1 + c₂ • tetraZ 2) 2 = c₀ - c₁ - c₂ := by
      simp [tetraZ]; ring
    rw [e0, e1, e2]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(m 0 + m 1) / 2, (m 0 - m 2) / 2, (m 1 - m 2) / 2, ?_⟩
    rw [tetraZ_comb]
    funext k
    fin_cases k <;> simp <;> omega

theorem tetraZ_sum_coords (c : Fin 4 → ℤ) :
    (∑ i, c i • tetraZ i) 0 = c 0 + c 1 - c 2 - c 3 ∧ (∑ i, c i • tetraZ i) 1 = c 0 - c 1 + c 2 - c 3 ∧
      (∑ i, c i • tetraZ i) 2 = c 0 - c 1 - c 2 + c 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Finset.sum_apply, Fin.sum_univ_four, tetraZ] <;> ring

/-- **Both sheets project onto the body-centred cubic lattice**: in the coordinates of the
tetrahedron, the projections of the positions of either sheet are exactly the points `(ε/2) m`, `m ∈ ℤ³`
with coordinates of one parity. -/
theorem proj_sheet_iff (hV : IsDirections V) {ε : ℝ} (hε : ε ≠ 0) (t : Fin 5) (a : ℤ)
    (y : Fin 3 → ℝ) :
    (∃ n : Fin 5 → ℤ, ∑ s, n s = a ∧
        y = tetraMap ε V t *ᵥ (projPerp V t *ᵥ (ε • V *ᵥ fun s => (n s : ℝ)))) ↔
      ∃ m : Fin 3 → ℤ, (m 0 - m 1) % 2 = 0 ∧ (m 1 - m 2) % 2 = 0 ∧
        y = (ε / 2) • fun k => (m k : ℝ) := by
  constructor
  · rintro ⟨n, -, rfl⟩
    obtain ⟨e0, e1, e2⟩ := tetraZ_sum_coords (fun i => n (t.succAbove i))
    refine ⟨∑ i, n (t.succAbove i) • tetraZ i, by rw [e0, e1]; omega, by rw [e1, e2]; omega, ?_⟩
    rw [tetraMap_projPerp_position hV hε]
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wvec, Fin.sum_univ_four]
    push_cast
    ring
  · rintro ⟨m, h1, h2, rfl⟩
    obtain ⟨c₀, c₁, c₂, hm⟩ := (bcc_iff m).2 ⟨h1, h2⟩
    refine ⟨Fin.insertNth t (a - (c₀ + c₁ + c₂)) ![c₀, c₁, c₂, 0], ?_, ?_⟩
    · rw [Fin.sum_univ_succAbove _ t, Fin.insertNth_apply_same]
      simp [Fin.insertNth_apply_succAbove, Fin.sum_univ_four]
    · rw [tetraMap_projPerp_position hV hε]
      simp only [Fin.insertNth_apply_succAbove]
      rw [hm]
      funext k
      fin_cases k <;> simp [Fin.sum_univ_four, wvec, tetraZ] <;> ring

/-- `det(I₃ - J₃/4) = 1/4`. -/
theorem det_gram_three :
    Matrix.det (Matrix.of fun a b : Fin 3 => (if a = b then (1 : ℝ) else 0) - 1 / 4) = 1 / 4 := by
  norm_num [Matrix.det_fin_three]

/-- **The cell of the transverse lattice**: `V_⊥² = det(u_s · u_{s'}) = ε⁶/4`. -/
theorem det_gram_uvec (hV : IsDirections V) (ε : ℝ) (t : Fin 5) :
    Matrix.det (Matrix.of fun a b : Fin 3 =>
      uvec ε V t (t.succAbove (![0, 1, 2] a)) ⬝ᵥ uvec ε V t (t.succAbove (![0, 1, 2] b))) =
      ε ^ 6 / 4 := by
  have e : (Matrix.of fun a b : Fin 3 =>
      uvec ε V t (t.succAbove (![0, 1, 2] a)) ⬝ᵥ uvec ε V t (t.succAbove (![0, 1, 2] b))) =
      ε ^ 2 • Matrix.of fun a b : Fin 3 => (if a = b then (1 : ℝ) else 0) - 1 / 4 := by
    ext a b
    rw [Matrix.of_apply, uvec_dot hV ε (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _),
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simp only [Fin.succAbove_right_inj]
    fin_cases a <;> fin_cases b <;> simp
  rw [e, Matrix.det_smul, det_gram_three, Fintype.card_fin]
  ring

/-- `V_⊥ = ε³/2`. -/
theorem cell_volume {ε : ℝ} (hε : 0 < ε) : Real.sqrt (ε ^ 6 / 4) = ε ^ 3 / 2 := by
  rw [show ε ^ 6 / 4 = (ε ^ 3 / 2) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- The basis `w₀, w₁, w₂` of the transverse lattice, as columns. -/
def latticeBasis (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k i => wvec ε (![0, 1, 2] i) k

/-- The cell spanned by three tetrahedron vectors: `det = ε³/2`. -/
theorem det_latticeBasis (ε : ℝ) : (latticeBasis ε).det = ε ^ 3 / 2 := by
  rw [Matrix.det_fin_three]
  simp [latticeBasis, wvec, tetraZ]
  ring

/-! ## 11. The propagation pole -/

/-- A forward step along a line and its reverse at transverse momentum: `F_j`, with the phase
`φ_j = p · u_j`. -/
def stepPair (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.exp (-((φ : ℂ) * Complex.I)); Complex.exp ((φ : ℂ) * Complex.I), 0]

theorem stepPair_mul_self (φ : ℝ) : stepPair φ * stepPair φ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [stepPair, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]

theorem stepPair_conjTranspose (φ : ℝ) : (stepPair φ)ᴴ = stepPair φ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [stepPair, Matrix.conjTranspose_apply, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I]

/-- `F = diag_j F_j` on the lines and the sheets. -/
def Fdiag (φ : Fin 5 → ℝ) : Matrix (Fin 5 × Fin 2) (Fin 5 × Fin 2) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then stepPair (φ x.1) x.2 y.2 else 0

/-- `5^{-1/2}`. -/
def r5 : ℝ := (Real.sqrt 5)⁻¹

theorem r5_mul_r5 : (r5 : ℂ) * (r5 : ℂ) = 1 / 5 := by
  rw [← Complex.ofReal_mul, r5, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- `d ψ = 5^{-1/2} ∑_j |j⟩ ⊗ ψ`: equal incident amplitudes on the five lines. -/
def dEmb : Matrix (Fin 5 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun x b => if x.2 = b then (r5 : ℂ) else 0

/-- **The shared scattering** `Ξ = 2 d d† - I`. -/
def Xi : Matrix (Fin 5 × Fin 2) (Fin 5 × Fin 2) ℂ := (2 : ℂ) • (dEmb * dEmbᴴ) - 1

/-- `A_⊥(p) = ∑_j F_j`, the symbol of the transverse adjacency. -/
def Aperp (φ : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ j, stepPair (φ j)

/-- `D = d† F d`. -/
def Dmat (φ : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := dEmbᴴ * Fdiag φ * dEmb

/-- `U = F Ξ`: one shared scattering followed by the steps. -/
def Umat (φ : Fin 5 → ℝ) : Matrix (Fin 5 × Fin 2) (Fin 5 × Fin 2) ℂ := Fdiag φ * Xi

theorem dEmb_adj_mul : dEmbᴴ * dEmb = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dEmb, Matrix.of_apply,
    Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, Matrix.one_apply, r5_mul_r5, Complex.conj_ofReal] <;> norm_num

theorem Fdiag_mul_dEmb_apply (φ : Fin 5 → ℝ) (x : Fin 5 × Fin 2) (b : Fin 2) :
    (Fdiag φ * dEmb) x b = (r5 : ℂ) * stepPair (φ x.1) x.2 b := by
  simp only [Matrix.mul_apply, Fdiag, dEmb, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x.1 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
  simp [mul_comm]

/-- **`D = A_⊥(p)/5`**. -/
theorem Dmat_eq (φ : Fin 5 → ℝ) : Dmat φ = (1 / 5 : ℂ) • Aperp φ := by
  ext a b
  rw [Dmat, Matrix.mul_assoc, Matrix.mul_apply, Matrix.smul_apply, Aperp, Matrix.sum_apply,
    smul_eq_mul, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : ∀ c ∈ (Finset.univ : Finset (Fin 2)), c ≠ a →
      dEmbᴴ a (j, c) * (Fdiag φ * dEmb) (j, c) b = 0 := by
    intro c _ hc
    have hd : dEmb (j, c) a = 0 := by simp [dEmb, hc]
    rw [Matrix.conjTranspose_apply, hd, star_zero, zero_mul]
  rw [Finset.sum_eq_single a hz (fun h => absurd (Finset.mem_univ a) h), Fdiag_mul_dEmb_apply,
    Matrix.conjTranspose_apply]
  have hd : dEmb (j, a) a = (r5 : ℂ) := by simp [dEmb]
  have hs : star (r5 : ℂ) = (r5 : ℂ) := Complex.conj_ofReal r5
  rw [hd, hs, ← mul_assoc, r5_mul_r5]

theorem Aperp_eq (φ : Fin 5 → ℝ) : Aperp φ = !![0, starRingEnd ℂ (zSum φ); zSum φ, 0] := by
  rw [conj_zSum]
  ext a b
  rw [Aperp, Matrix.sum_apply]
  fin_cases a <;> fin_cases b <;> simp [stepPair, zSum]

/-- `A_⊥(p)² = |∑_j e^{i φ_j}|² I`. -/
theorem Aperp_mul_self (φ : Fin 5 → ℝ) : Aperp φ * Aperp φ = ((‖zSum φ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [Aperp_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj', Complex.conj_mul']

/-- **`D² = |f|² I`**, `f = (1/5) ∑_j e^{i φ_j}`. -/
theorem Dmat_mul_self (φ : Fin 5 → ℝ) :
    Dmat φ * Dmat φ = (((‖zSum φ‖ / 5) ^ 2 : ℝ) : ℂ) • 1 := by
  rw [Dmat_eq, Matrix.smul_mul, Matrix.mul_smul, Aperp_mul_self, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem Fdiag_mul_self (φ : Fin 5 → ℝ) : Fdiag φ * Fdiag φ = 1 := by
  ext ⟨j, a⟩ ⟨l, b⟩
  simp only [Matrix.mul_apply, Fdiag, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j (fun m _ hm => by simp [Ne.symm hm]) (by simp)]
  by_cases hjl : j = l
  · subst hjl
    have := congrFun (congrFun (stepPair_mul_self (φ j)) a) b
    simp only [Matrix.mul_apply] at this
    simp only [↓reduceIte]
    rw [this, Matrix.one_apply, Matrix.one_apply]
    simp
  · simp [hjl, Matrix.one_apply]

theorem Fdiag_conjTranspose (φ : Fin 5 → ℝ) : (Fdiag φ)ᴴ = Fdiag φ := by
  ext ⟨j, a⟩ ⟨l, b⟩
  simp only [Matrix.conjTranspose_apply, Fdiag, Matrix.of_apply]
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte]
    have := congrFun (congrFun (stepPair_conjTranspose (φ j)) a) b
    rw [Matrix.conjTranspose_apply] at this
    exact this
  · simp [hjl, Ne.symm hjl]

theorem Xi_conjTranspose : Xiᴴ = Xi := by
  simp [Xi, Matrix.conjTranspose_mul]

theorem Xi_mul_self : Xi * Xi = 1 := by
  have h : dEmb * dEmbᴴ * (dEmb * dEmbᴴ) = dEmb * dEmbᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc dEmbᴴ, dEmb_adj_mul, Matrix.one_mul]
  simp only [Xi, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, h, smul_smul]
  module

theorem Xi_mul_dEmb : Xi * dEmb = dEmb := by
  rw [Xi, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, dEmb_adj_mul, Matrix.mul_one,
    Matrix.one_mul]
  module

/-- `U` is unitary. -/
theorem Umat_unitary (φ : Fin 5 → ℝ) : (Umat φ)ᴴ * Umat φ = 1 := by
  rw [Umat, Matrix.conjTranspose_mul, Fdiag_conjTranspose, Xi_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Fdiag φ), Fdiag_mul_self, Matrix.one_mul, Xi_mul_self]

/-- **`U d = F d`**. -/
theorem Umat_mul_dEmb (φ : Fin 5 → ℝ) : Umat φ * dEmb = Fdiag φ * dEmb := by
  rw [Umat, Matrix.mul_assoc, Xi_mul_dEmb]

/-- **`U² d = 2 U d D - d`**. -/
theorem Umat_mul_F_dEmb (φ : Fin 5 → ℝ) :
    Umat φ * (Fdiag φ * dEmb) = (2 : ℂ) • (Fdiag φ * dEmb * Dmat φ) - dEmb := by
  have h1 : Xi * (Fdiag φ * dEmb) = (2 : ℂ) • (dEmb * Dmat φ) - Fdiag φ * dEmb := by
    rw [Xi, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Dmat]
    simp only [Matrix.mul_assoc]
  rw [Umat, Matrix.mul_assoc, h1, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc (Fdiag φ) (Fdiag φ),
    Fdiag_mul_self, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem Upow_dEmb_rec (φ : Fin 5 → ℝ) (n : ℕ) :
    Umat φ ^ (n + 2) * dEmb = (2 : ℂ) • (Umat φ ^ (n + 1) * dEmb * Dmat φ) - Umat φ ^ n * dEmb := by
  have e1 : Umat φ ^ (n + 2) * dEmb = Umat φ ^ n * (Umat φ * (Umat φ * dEmb)) := by
    rw [pow_add, sq]; simp only [Matrix.mul_assoc]
  have e2 : Umat φ ^ (n + 1) * dEmb = Umat φ ^ n * (Fdiag φ * dEmb) := by
    rw [pow_succ, Matrix.mul_assoc, Umat_mul_dEmb]
  rw [e1, e2, Umat_mul_dEmb, Umat_mul_F_dEmb, Matrix.mul_sub, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

/-- The Chebyshev polynomials of the first kind at a matrix, by their recurrence:
`T₀ = 1`, `T₁ = D`, `T_{n+2} = 2 T_{n+1} D - T_n`. -/
def chebT (D : Matrix (Fin 2) (Fin 2) ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => D
  | n + 2 => (2 : ℂ) • (chebT D (n + 1) * D) - chebT D n

/-- **The Chebyshev recurrence of the coherent amplitude**: `d† Uⁿ d = T_n(D)`. -/
theorem dEmb_adj_Upow_dEmb_cheb (φ : Fin 5 → ℝ) (n : ℕ) :
    dEmbᴴ * Umat φ ^ n * dEmb = chebT (Dmat φ) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [chebT, dEmb_adj_mul]
    | 1, _ => simp [chebT, Matrix.mul_assoc, Umat_mul_dEmb, Dmat]
    | n + 2, ih =>
      rw [Matrix.mul_assoc, Upow_dEmb_rec, Matrix.mul_sub, Matrix.mul_smul]
      simp only [chebT]
      rw [← ih (n + 1) (by omega), ← ih n (by omega)]
      simp only [Matrix.mul_assoc]

theorem chebT_comm (D : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : D * chebT D n = chebT D n * D := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [chebT]
    | 1, _ => simp [chebT]
    | n + 2, ih =>
      simp only [chebT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.mul_assoc, ih (n + 1) (by omega), ih n (by omega)]

/-- `T_n(D)` is the Chebyshev polynomial `T_n` evaluated at `D`. -/
theorem chebT_eq_aeval (D : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    chebT D n = Polynomial.aeval D (Polynomial.Chebyshev.T ℂ (n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [chebT, Polynomial.Chebyshev.T_zero]
    | 1, _ => simp [chebT, Polynomial.Chebyshev.T_one]
    | n + 2, ih =>
      have h := Polynomial.Chebyshev.T_add_two ℂ (n : ℤ)
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, h]
      simp only [map_sub, map_mul, Polynomial.aeval_X, map_ofNat]
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, ← ih (n + 1) (by omega),
        ← ih n (by omega)]
      simp only [chebT]
      rw [Matrix.mul_assoc, chebT_comm D (n + 1), two_smul, two_mul]

/-- **The coherent amplitude is the Chebyshev polynomial of `D`**: `d† Uⁿ d = T_n(D)`, with
`T_n` the Chebyshev polynomial of the first kind. -/
theorem dEmb_adj_Upow_dEmb (φ : Fin 5 → ℝ) (n : ℕ) :
    dEmbᴴ * Umat φ ^ n * dEmb = Polynomial.aeval (Dmat φ) (Polynomial.Chebyshev.T ℂ (n : ℤ)) := by
  rw [dEmb_adj_Upow_dEmb_cheb, chebT_eq_aeval]

theorem chebT_add_four (D : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (hD : D * D = c • 1) (n : ℕ) :
    chebT D (n + 4) = (4 * c - 2) • chebT D (n + 2) - chebT D n := by
  have e2 : chebT D (n + 2) = (2 : ℂ) • (chebT D (n + 1) * D) - chebT D n := rfl
  have e3 : chebT D (n + 3) = (2 : ℂ) • (chebT D (n + 2) * D) - chebT D (n + 1) := rfl
  have e4 : chebT D (n + 4) = (2 : ℂ) • (chebT D (n + 3) * D) - chebT D (n + 2) := rfl
  have h1 : chebT D (n + 1) * D = (1 / 2 : ℂ) • (chebT D (n + 2) + chebT D n) := by
    rw [e2]; module
  have hm : ((2 : ℂ) • (chebT D (n + 2) * D) - chebT D (n + 1)) * D =
      (2 * c) • chebT D (n + 2) - chebT D (n + 1) * D := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hD, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
  rw [e4, e3, hm, h1]
  module

theorem cos_step (A B : ℝ) : Real.cos (A + B) = 2 * Real.cos B * Real.cos A - Real.cos (A - B) := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- `T_{2m}(D) = cos(2mω) I` when `D² = cos²ω I`. -/
theorem chebT_even (D : Matrix (Fin 2) (Fin 2) ℂ) (ω : ℝ) (hD : D * D = ((Real.cos ω : ℂ) ^ 2) • 1) :
    ∀ m : ℕ, chebT D (2 * m) = (Real.cos (2 * m * ω) : ℂ) • 1 ∧
      chebT D (2 * m + 2) = (Real.cos (2 * (m + 1) * ω) : ℂ) • 1 := by
  intro m
  induction m with
  | zero =>
    refine ⟨by simp [chebT], ?_⟩
    show (2 : ℂ) • (D * D) - 1 = _
    rw [hD, smul_smul]
    have hc : Real.cos (2 * ((0 : ℕ) + 1 : ℝ) * ω) = 2 * Real.cos ω ^ 2 - 1 := by
      rw [show 2 * ((0 : ℕ) + 1 : ℝ) * ω = 2 * ω by push_cast; ring, Real.cos_two_mul]
    rw [hc]
    push_cast
    module
  | succ m ih =>
    refine ⟨by rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.cast_succ]; exact ih.2, ?_⟩
    have h4 := chebT_add_four D ((Real.cos ω : ℂ) ^ 2) hD (2 * m)
    rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring, h4, ih.1, ih.2]
    have hc : Real.cos (2 * ((m + 1 : ℕ) + 1 : ℝ) * ω) =
        (4 * Real.cos ω ^ 2 - 2) * Real.cos (2 * ((m : ℝ) + 1) * ω) - Real.cos (2 * (m : ℝ) * ω) := by
      have := cos_step (2 * ((m : ℝ) + 1) * ω) (2 * ω)
      rw [Real.cos_two_mul] at this
      rw [show 2 * ((m + 1 : ℕ) + 1 : ℝ) * ω = 2 * ((m : ℝ) + 1) * ω + 2 * ω by push_cast; ring, this,
        show 2 * ((m : ℝ) + 1) * ω - 2 * ω = 2 * (m : ℝ) * ω by ring]
      ring
    rw [hc]
    push_cast
    module

/-- **For even `n` the amplitude is `cos(nω) I`**, `cos ω = |f|`. -/
theorem amplitude_even (φ : Fin 5 → ℝ) (m : ℕ) :
    dEmbᴴ * Umat φ ^ (2 * m) * dEmb =
      (Real.cos (2 * m * Real.arccos (‖zSum φ‖ / 5)) : ℂ) • 1 := by
  rw [dEmb_adj_Upow_dEmb_cheb]
  refine (chebT_even (Dmat φ) (Real.arccos (‖zSum φ‖ / 5)) ?_ m).1
  have h0 := norm_nonneg (zSum φ)
  have h5 := norm_zSum_le φ
  rw [Real.cos_arccos (by linarith) (by linarith), Dmat_mul_self]
  push_cast
  ring_nf

theorem quad_ne_zero (c : ℝ) (hc : c ^ 2 ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) : z ^ 2 - 2 * c * z + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.one_im, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
  have hn : z.re * z.re + z.im * z.im < 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  rcases mul_eq_zero.1 (show z.im * (z.re - c) = 0 by linarith) with hy | hx
  · rw [hy] at hre hn
    nlinarith [sq_nonneg (z.re - c)]
  · have : z.re = c := by linarith
    rw [this] at hre hn
    nlinarith

/-- `1 - 2zD + z²` is invertible for `|z| < 1`. -/
theorem isUnit_pole (φ : Fin 5 → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    IsUnit (1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  set c : ℝ := ‖zSum φ‖ / 5 with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one (by norm_num)]; exact norm_zSum_le φ
  have hD : Dmat φ * Dmat φ = ((c : ℂ) ^ 2) • 1 := by
    rw [Dmat_mul_self, ← hcdef, Complex.ofReal_pow]
  have hk : (1 + z ^ 2) ^ 2 - 4 * z ^ 2 * (c : ℂ) ^ 2 ≠ 0 := by
    have e : (1 + z ^ 2) ^ 2 - 4 * z ^ 2 * (c : ℂ) ^ 2 =
        (z ^ 2 - 2 * c * z + 1) * (z ^ 2 - 2 * (-c) * z + 1) := by push_cast; ring
    rw [e]
    have q1 := quad_ne_zero c (by nlinarith) hz
    have q2 := quad_ne_zero (-c) (by nlinarith) hz
    exact mul_ne_zero q1 (by simpa using q2)
  have hprod : (1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (((1 + z ^ 2) ^ 2 - 4 * z ^ 2 * (c : ℂ) ^ 2)⁻¹ •
        (1 + (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) = 1 := by
    rw [Matrix.mul_smul]
    have e : (1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (1 + (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((1 + z ^ 2) ^ 2 - 4 * z ^ 2 * (c : ℂ) ^ 2) • 1 := by
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hD]
      module
    rw [e, smul_smul, inv_mul_cancel₀ hk, one_smul]
  exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hprod)

open scoped ComplexOrder in
/-- `1 - zU` is invertible for `|z| < 1` (`U` is unitary). -/
theorem isUnit_one_sub_smul_Umat (φ : Fin 5 → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    IsUnit (1 - z • Umat φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 : v = z • (Umat φ *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hv0
    exact hv0
  have h2 : star v ⬝ᵥ v = (starRingEnd ℂ z * z) * (star v ⬝ᵥ v) := by
    calc star v ⬝ᵥ v = star (z • (Umat φ *ᵥ v)) ⬝ᵥ (z • (Umat φ *ᵥ v)) := by rw [← h1]
      _ = (starRingEnd ℂ z * z) * (star (Umat φ *ᵥ v) ⬝ᵥ (Umat φ *ᵥ v)) := by
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def]
          ring
      _ = (starRingEnd ℂ z * z) * (star v ⬝ᵥ v) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Umat_unitary,
            Matrix.one_mulVec]
  have hz2 : starRingEnd ℂ z * z ≠ 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    intro h
    have : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg z]
  have h3 : (1 - starRingEnd ℂ z * z) * (star v ⬝ᵥ v) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact hz2 (sub_eq_zero.1 h).symm
  · exact hv (dotProduct_star_self_eq_zero.1 h)

/-- **The resolvent on the incident amplitudes**: for `|z| < 1`,
`(I - zU)⁻¹ d = d + z (F d - z d) M(z)⁻¹` with `M(z) = I - 2zD + z²`. -/
theorem resolvent_dEmb (φ : Fin 5 → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z • Umat φ)⁻¹ * dEmb = dEmb + z • ((Fdiag φ * dEmb - z • dEmb) *
      (1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹) := by
  set M := 1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hM
  have hMG : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_pole φ hz))
  have hU := isUnit_one_sub_smul_Umat φ hz
  have hA : (1 - z • Umat φ) * (Fdiag φ * dEmb - z • dEmb) = Fdiag φ * dEmb * M := by
    simp only [hM, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.mul_one, Umat_mul_dEmb, Umat_mul_F_dEmb, smul_sub, smul_smul]
    module
  have hYd : (1 - z • Umat φ) * (dEmb + z • ((Fdiag φ * dEmb - z • dEmb) * M⁻¹)) = dEmb := by
    rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hMG,
      Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Umat_mul_dEmb]
    module
  calc (1 - z • Umat φ)⁻¹ * dEmb
      = (1 - z • Umat φ)⁻¹ * ((1 - z • Umat φ) * (dEmb + z • ((Fdiag φ * dEmb - z • dEmb) * M⁻¹))) := by
        rw [hYd]
    _ = dEmb + z • ((Fdiag φ * dEmb - z • dEmb) * M⁻¹) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU),
          Matrix.one_mul]

/-- **The retarded inverse**: for `|z| < 1`,
`C(z) = d† (I - zU)⁻¹ d = (I - zD)(I - 2zD + z²)⁻¹`. -/
theorem wavepole_C (φ : Fin 5 → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    dEmbᴴ * (1 - z • Umat φ)⁻¹ * dEmb =
      (1 - z • Dmat φ) * (1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ := by
  set M := 1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hM
  have hMG : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_pole φ hz))
  have hdF : dEmbᴴ * (Fdiag φ * dEmb - z • dEmb) = Dmat φ - z • 1 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, dEmb_adj_mul, ← Matrix.mul_assoc]
    rfl
  have h1 : 1 - z • Dmat φ = M + z • (Dmat φ - z • 1) := by
    rw [hM]; module
  rw [Matrix.mul_assoc, resolvent_dEmb φ hz, ← hM, Matrix.mul_add, Matrix.mul_smul,
    ← Matrix.mul_assoc, hdF, dEmb_adj_mul, h1, Matrix.add_mul, hMG, Matrix.smul_mul]

/-- `(5/2)(z + z⁻¹) I - A_⊥(p) = (5/(2z)) (I - 2zD + z²)` for `z ≠ 0`. -/
theorem pole_eq_smul (φ : Fin 5 → ℝ) {z : ℂ} (hz0 : z ≠ 0) :
    (5 / 2 * (z + z⁻¹)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aperp φ =
      (5 / (2 * z)) • (1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hA5 : Aperp φ = (5 : ℂ) • Dmat φ := by
    rw [Dmat_eq, smul_smul]; norm_num
  have h1 : 5 / (2 * z) * (2 * z) = (5 : ℂ) := div_mul_cancel₀ 5 (mul_ne_zero two_ne_zero hz0)
  have hz' : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
  have h2 : (5 / 2 * (z + z⁻¹) : ℂ) = 5 / (2 * z) + 5 / (2 * z) * z ^ 2 := by
    linear_combination (-5 / 2 * z) * hz'
  rw [hA5, smul_add, smul_sub, smul_smul, smul_smul, h1, h2, add_smul]
  abel

/-- The pole inverse `R(z) = [(5/2)(z + z⁻¹) I - A_⊥(p)]⁻¹`. -/
def poleInv (φ : Fin 5 → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((5 / 2 * (z + z⁻¹)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aperp φ)⁻¹

theorem poleInv_eq (φ : Fin 5 → ℝ) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    poleInv φ z = (2 * z / 5) • (1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ := by
  rw [poleInv, pole_eq_smul φ hz0]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_pole φ hz)), smul_smul,
    show (5 / (2 * z) * (2 * z / 5) : ℂ) = 1 by linear_combination inv_mul_cancel₀ hz0, one_smul]

/-- **The propagation pole**: for `0 < |z| < 1`,
`2z (2C(z) - I)/(5(1 - z²)) = [(5/2)(z + z⁻¹) I - A_⊥(p)]⁻¹`. -/
theorem wavepole (φ : Fin 5 → ℝ) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    (2 * z / (5 * (1 - z ^ 2))) • ((2 : ℂ) • (dEmbᴴ * (1 - z • Umat φ)⁻¹ * dEmb) - 1) =
      ((5 / 2 * (z + z⁻¹)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aperp φ)⁻¹ := by
  have hz2 : (1 : ℂ) - z ^ 2 ≠ 0 := by
    intro h
    have h1 : z ^ 2 = 1 := (sub_eq_zero.1 h).symm
    have h2 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, h1, norm_one]
    nlinarith [norm_nonneg z]
  set M := 1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hM
  have hMG : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_pole φ hz))
  have e : (2 : ℂ) • (1 - z • Dmat φ) = M + (1 - z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hM]; module
  have h2C : (2 : ℂ) • (dEmbᴴ * (1 - z • Umat φ)⁻¹ * dEmb) - 1 = (1 - z ^ 2) • M⁻¹ := by
    rw [wavepole_C φ hz, ← hM, ← Matrix.smul_mul, e, Matrix.add_mul, hMG, Matrix.smul_mul,
      Matrix.one_mul]
    abel
  have hs : 2 * z / (5 * (1 - z ^ 2)) * (1 - z ^ 2) = 2 * z / 5 := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hz2]
  rw [h2C, smul_smul, hs]
  show (2 * z / 5) • M⁻¹ = poleInv φ z
  rw [poleInv_eq φ hz0 hz, ← hM]

/-- The read-out of the line `j`: `(E_j X)_{a b} = X_{(j, a) b}`. -/
def lineRow (j : Fin 5) : Matrix (Fin 2) (Fin 5 × Fin 2) ℂ :=
  Matrix.of fun a x => if x = (j, a) then 1 else 0

theorem lineRow_mul_apply {m : Type*} (j : Fin 5) (X : Matrix (Fin 5 × Fin 2) m ℂ) (a : Fin 2)
    (b : m) : (lineRow j * X) a b = X (j, a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, a)]
  · simp [lineRow]
  · intro x _ hx
    simp [lineRow, hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Two receiving lines at one arrival**: `B_{jl} = (E_j - E_l)/√2`, the
antisymmetric read-out of the lines `j` and `l`. -/
def Bjl (j l : Fin 5) : Matrix (Fin 2) (Fin 5 × Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (lineRow j - lineRow l)

/-- `B_{jl} d = 0`. -/
theorem Bjl_mul_dEmb (j l : Fin 5) : Bjl j l * dEmb = 0 := by
  ext a b
  simp [Bjl, Matrix.smul_mul, Matrix.sub_mul, lineRow_mul_apply, dEmb]

/-- `B_{jl} F d = (F_j - F_l)/√10`. -/
theorem Bjl_mul_F_dEmb (φ : Fin 5 → ℝ) (j l : Fin 5) :
    Bjl j l * (Fdiag φ * dEmb) =
      (((Real.sqrt 10)⁻¹ : ℝ) : ℂ) • (stepPair (φ j) - stepPair (φ l)) := by
  have hr : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (r5 : ℂ) = (((Real.sqrt 10)⁻¹ : ℝ) : ℂ) := by
    rw [r5, ← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) 5]
    norm_num
  ext a b
  simp only [Bjl, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_apply, Matrix.sub_apply,
    lineRow_mul_apply, Fdiag_mul_dEmb_apply, smul_eq_mul]
  rw [← hr]
  ring

/-- **The same inverse at two receiving lines**:
`B_{jl}(I - zU)⁻¹ d = (5/(2√10)) (F_j - F_l) R(z)`. -/
theorem Bjl_resolvent (φ : Fin 5 → ℝ) (j l : Fin 5) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    Bjl j l * ((1 - z • Umat φ)⁻¹ * dEmb) =
      ((5 / (2 * Real.sqrt 10) : ℝ) : ℂ) • ((stepPair (φ j) - stepPair (φ l)) * poleInv φ z) := by
  set M := 1 - (2 * z) • Dmat φ + (z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hM
  have hL : Bjl j l * ((1 - z • Umat φ)⁻¹ * dEmb) =
      z • ((((Real.sqrt 10)⁻¹ : ℝ) : ℂ) • ((stepPair (φ j) - stepPair (φ l)) * M⁻¹)) := by
    rw [resolvent_dEmb φ hz, ← hM, Matrix.mul_add, Bjl_mul_dEmb, zero_add, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Bjl_mul_dEmb, smul_zero, sub_zero,
      Bjl_mul_F_dEmb, Matrix.smul_mul]
  rw [hL, poleInv_eq φ hz0 hz, ← hM, Matrix.mul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **At zero frequency the pole reduces to `L_⊥(p)`**: at `z = 1`,
`(5/2)(z + z⁻¹) I - A_⊥(p) = 5 I - A_⊥(p)`. -/
theorem pole_at_one (φ : Fin 5 → ℝ) :
    (5 / 2 * ((1 : ℂ) + (1 : ℂ)⁻¹)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aperp φ =
      (5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aperp φ := by
  norm_num

/-- **The pole condition**: `det[(5/2)(z + z⁻¹) - A_⊥(p)] = ((5/2)(z + z⁻¹))² - |∑ e^{iφ}|²`;
on the circle `z = e^{iω}` it vanishes exactly when `5 cos ω = ±|∑_j e^{i φ_j}|`. -/
theorem det_pole (φ : Fin 5 → ℝ) (x : ℂ) :
    (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aperp φ).det = x ^ 2 - ((‖zSum φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Aperp_eq, Matrix.det_fin_two]
  have hz : starRingEnd ℂ (zSum φ) * zSum φ = ((‖zSum φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons]
  simp only [Fin.isValue, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, one_ne_zero,
    zero_ne_one]
  linear_combination (-1 : ℂ) * hz

theorem pole_condition (φ : Fin 5 → ℝ) (ω : ℝ) :
    ((5 / 2 * (Complex.exp ((ω : ℂ) * Complex.I) + (Complex.exp ((ω : ℂ) * Complex.I))⁻¹)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aperp φ).det = 0 ↔
      5 * Real.cos ω = ‖zSum φ‖ ∨ 5 * Real.cos ω = -‖zSum φ‖ := by
  have hx : (5 / 2 * (Complex.exp ((ω : ℂ) * Complex.I) + (Complex.exp ((ω : ℂ) * Complex.I))⁻¹)) =
      ((5 * Real.cos ω : ℝ) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  rw [det_pole, hx]
  constructor
  · intro h
    have h' : (5 * Real.cos ω) ^ 2 - ‖zSum φ‖ ^ 2 = 0 := by exact_mod_cast h
    have := mul_eq_zero.1 (show (5 * Real.cos ω - ‖zSum φ‖) * (5 * Real.cos ω + ‖zSum φ‖) = 0 by
      linear_combination h')
    rcases this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> push_cast <;> ring

/-! ## 12. The dispersion of the lower band and the receiving clock -/

/-- **The dispersion**: on the lower band `5 cos ω = |∑_j e^{i y_j}|`, and for five
transverse phases with `∑ y = 0`, `ϑ = ∑ y² ≤ 1`: `|5(1 - cos ω) - ϑ/2| ≤ ϑ²/3` and `|ω² - ϑ/5| ≤ ϑ²/5`. -/
theorem dispersion (y : Fin 5 → ℝ) (h0 : ∑ s, y s = 0) (h1 : ∑ s, y s ^ 2 ≤ 1) :
    |5 * (1 - Real.cos (Real.arccos (‖zSum y‖ / 5))) - (∑ s, y s ^ 2) / 2| ≤ (∑ s, y s ^ 2) ^ 2 / 3 ∧
      |Real.arccos (‖zSum y‖ / 5) ^ 2 - (∑ s, y s ^ 2) / 5| ≤ (∑ s, y s ^ 2) ^ 2 / 5 := by
  set θ := ∑ s, y s ^ 2 with hθ
  have hθ0 : 0 ≤ θ := Finset.sum_nonneg fun s _ => sq_nonneg _
  have hn0 := norm_nonneg (zSum y)
  have hn5 := norm_zSum_le y
  have hcos : Real.cos (Real.arccos (‖zSum y‖ / 5)) = ‖zSum y‖ / 5 :=
    Real.cos_arccos (by linarith) (by linarith)
  have hb := band y h0 h1
  have first : |5 * (1 - Real.cos (Real.arccos (‖zSum y‖ / 5))) - θ / 2| ≤ θ ^ 2 / 3 := by
    rw [hcos, show 5 * (1 - ‖zSum y‖ / 5) = 5 - ‖zSum y‖ by ring]
    exact hb
  refine ⟨first, ?_⟩
  set ω := Real.arccos (‖zSum y‖ / 5) with hω
  have hω0 : 0 ≤ ω := Real.arccos_nonneg _
  have hωπ : ω ≤ Real.pi := Real.arccos_le_pi _
  set c := 1 - Real.cos ω with hc
  have hc0 : 0 ≤ c := by have := Real.cos_le_one ω; linarith
  have hlo : 2 * c ≤ ω ^ 2 := by have := Real.one_sub_sq_div_two_le_cos (x := ω); linarith
  have hhi : ω ^ 2 ≤ 2 * c + ω ^ 4 / 12 := by have := cos_le_quartic ω; linarith
  have hpi : 2 / Real.pi ^ 2 * ω ^ 2 ≤ c := by
    have := Real.cos_le_one_sub_mul_cos_sq (x := ω) (by rw [abs_of_nonneg hω0]; exact hωπ)
    linarith
  have hπ2 : Real.pi ^ 2 < 10 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hp : 0 < Real.pi ^ 2 := by positivity
  have hpi' : ω ^ 2 ≤ Real.pi ^ 2 / 2 * c := by
    calc ω ^ 2 = Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * ω ^ 2) := by field_simp
      _ ≤ Real.pi ^ 2 / 2 * c := by gcongr
  have hω5 : ω ^ 2 ≤ 5 * c := by nlinarith
  have hf := abs_le.1 first
  have hθθ : θ ^ 2 ≤ θ := by nlinarith
  have hc6 : c ≤ θ / 6 := by linarith [hf.2]
  have hω2 : ω ^ 2 ≤ 5 * θ / 6 := by linarith
  have hω4 : ω ^ 4 ≤ (5 * θ / 6) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg ω) hω2 2
    rw [← pow_mul] at this
    exact this
  rw [abs_le]
  constructor <;> nlinarith [hf.1, hf.2]

/-- The phases of the five lines at transverse momentum `p ∈ ℝ³`: `0` on the shared line and `p · w_i` on
the four others. -/
def phases (ε : ℝ) (p : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![0, p ⬝ᵥ wvec ε 0, p ⬝ᵥ wvec ε 1, p ⬝ᵥ wvec ε 2, p ⬝ᵥ wvec ε 3]

theorem sum_phases (ε : ℝ) (p : Fin 3 → ℝ) : ∑ s, phases ε p s = 0 := by
  simp [phases, Fin.sum_univ_five, wvec, tetraZ, dotProduct, Fin.sum_univ_three]
  ring

/-- `∑_j (p · u_j)² = ε² |p|²`, from `∑_j u_j u_jᵀ = ε² I₃`. -/
theorem sum_sq_phases (ε : ℝ) (p : Fin 3 → ℝ) : ∑ s, phases ε p s ^ 2 = ε ^ 2 * (p ⬝ᵥ p) := by
  simp [phases, Fin.sum_univ_five, wvec, tetraZ, dotProduct, Fin.sum_univ_three]
  ring

/-- **The dispersion of the transverse band**: `|ω² - ε²|p|²/5| ≤ (ε²|p|²)²/5` for
`ε²|p|² ≤ 1`. -/
theorem dispersion_transverse (ε : ℝ) (p : Fin 3 → ℝ) (h : ε ^ 2 * (p ⬝ᵥ p) ≤ 1) :
    |Real.arccos (‖zSum (phases ε p)‖ / 5) ^ 2 - ε ^ 2 * (p ⬝ᵥ p) / 5| ≤ (ε ^ 2 * (p ⬝ᵥ p)) ^ 2 / 5 := by
  have := (dispersion (phases ε p) (sum_phases ε p) (by rw [sum_sq_phases]; exact h)).2
  rwa [sum_sq_phases] at this

/-- **A simultaneous rotation of `p` and of the steps keeps every phase `p · u_j`**. -/
theorem dot_orthogonal {n : Type*} [Fintype n] [DecidableEq n] (O : Matrix n n ℝ) (hO : Oᵀ * O = 1) (p u : n → ℝ) :
    (O *ᵥ p) ⬝ᵥ (O *ᵥ u) = p ⬝ᵥ u := by
  rw [dot_mulVec, hO, Matrix.one_mulVec]

/-- **The receiving clock**: for `cos ω_m = cos θ₀ cos q`,
`|ω_m² - (θ₀² + q²)| ≤ (θ₀² + q²)²`. -/
theorem common_clock (θ₀ q : ℝ) :
    |Real.arccos (Real.cos θ₀ * Real.cos q) ^ 2 - (θ₀ ^ 2 + q ^ 2)| ≤ (θ₀ ^ 2 + q ^ 2) ^ 2 := by
  set ρ := θ₀ ^ 2 + q ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hA1 := Real.cos_le_one θ₀
  have hAm := Real.neg_one_le_cos θ₀
  have hB1 := Real.cos_le_one q
  have hBm := Real.neg_one_le_cos q
  have hAB1 : Real.cos θ₀ * Real.cos q ≤ 1 := by nlinarith
  have hABm : -1 ≤ Real.cos θ₀ * Real.cos q := by nlinarith
  set ω := Real.arccos (Real.cos θ₀ * Real.cos q) with hω
  have hcos : Real.cos ω = Real.cos θ₀ * Real.cos q := Real.cos_arccos hABm hAB1
  have hω0 : 0 ≤ ω := Real.arccos_nonneg _
  have hωπ : ω ≤ Real.pi := Real.arccos_le_pi _
  set c := 1 - Real.cos ω with hc
  have hAlo := Real.one_sub_sq_div_two_le_cos (x := θ₀)
  have hAhi := cos_le_quartic θ₀
  have hBlo := Real.one_sub_sq_div_two_le_cos (x := q)
  have hBhi := cos_le_quartic q
  have ha0 : 0 ≤ 1 - Real.cos θ₀ := by linarith
  have hb0 : 0 ≤ 1 - Real.cos q := by linarith
  have hab : (1 - Real.cos θ₀) * (1 - Real.cos q) ≤ θ₀ ^ 2 / 2 * (q ^ 2 / 2) :=
    mul_le_mul (by linarith) (by linarith) hb0 (by positivity)
  have hcab : c = (1 - Real.cos θ₀) + (1 - Real.cos q) - (1 - Real.cos θ₀) * (1 - Real.cos q) := by
    rw [hc, hcos]; ring
  have hc1 : c ≤ ρ / 2 := by
    rw [hcab]; nlinarith [mul_nonneg ha0 hb0]
  have hc2 : ρ / 2 - ρ ^ 2 / 8 ≤ c := by
    rw [hcab]; nlinarith [sq_nonneg (θ₀ ^ 2), sq_nonneg (q ^ 2)]
  have hc0 : 0 ≤ c := by have := Real.cos_le_one ω; linarith
  have hlo : 2 * c ≤ ω ^ 2 := by have := Real.one_sub_sq_div_two_le_cos (x := ω); linarith
  have hhi : ω ^ 2 ≤ 2 * c + ω ^ 4 / 12 := by have := cos_le_quartic ω; linarith
  have hpi : 2 / Real.pi ^ 2 * ω ^ 2 ≤ c := by
    have := Real.cos_le_one_sub_mul_cos_sq (x := ω) (by rw [abs_of_nonneg hω0]; exact hωπ)
    linarith
  have hπ2 : Real.pi ^ 2 < 10 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hp : 0 < Real.pi ^ 2 := by positivity
  have hpi' : ω ^ 2 ≤ Real.pi ^ 2 / 2 * c := by
    calc ω ^ 2 = Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * ω ^ 2) := by field_simp
      _ ≤ Real.pi ^ 2 / 2 * c := by gcongr
  have hω5 : ω ^ 2 ≤ 5 * c := by nlinarith
  have hω2 : ω ^ 2 ≤ 5 * ρ / 2 := by linarith
  have hω4 : ω ^ 4 ≤ (5 * ρ / 2) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg ω) hω2 2
    rw [← pow_mul] at this
    exact this
  rw [abs_le]
  constructor <;> nlinarith

/-- The clock rotation `e^{-iδQ} = cos δ - i sin δ Q` for `Q² = 1`. -/
def clockRot (Q : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.cos δ : ℂ) • 1 - (Complex.I * Real.sin δ) • Q

theorem mul_one_sub_smul (g : Matrix (Fin 4) (Fin 4) ℂ) (hg : g * g = 1) (c₁ a₁ c₂ a₂ : ℂ) :
    (c₁ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a₁ • g) * (c₂ • 1 - a₂ • g) =
      (c₁ * c₂ + a₁ * a₂) • 1 - (c₁ * a₂ + a₁ * c₂) • g := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hg, smul_smul]
  module

theorem clockRot_mul {Q : Matrix (Fin 4) (Fin 4) ℂ} (hQ : Q * Q = 1) (a b : ℝ) :
    clockRot Q a * clockRot Q b = clockRot Q (a + b) := by
  rw [clockRot, clockRot, mul_one_sub_smul Q hQ, clockRot]
  congr 2
  · rw [Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination ((Real.sin a : ℂ) * (Real.sin b : ℂ)) * Complex.I_sq
  · rw [Real.sin_add]
    push_cast
    ring

/-- **Every route of `n` steps has the clock angle `nδ`**. -/
theorem clockRot_pow {Q : Matrix (Fin 4) (Fin 4) ℂ} (hQ : Q * Q = 1) (δ : ℝ) (n : ℕ) :
    clockRot Q δ ^ n = clockRot Q (n * δ) := by
  induction n with
  | zero => simp [clockRot]
  | succ n ih =>
    rw [pow_succ, ih, clockRot_mul hQ]
    congr 1
    push_cast
    ring

/-- **The two clock records**: with the amplitude `cos(nω)` and the clock rotation
`e^{-inδQ}` on the other member of the receiving pair, the records `Ω` and `(I ⊗ Q) Ω` (orthogonal) have the
probabilities `cos²(nω) cos²(nδ)` and `cos²(nω) sin²(nδ)`. -/
theorem clock_records {Q : Matrix (Fin 4) (Fin 4) ℂ} (hQ : Q * Q = 1) (hQh : Qᴴ = Q)
    (hQt : Q.trace = 0) (ψ₀ : Fin 4 × Fin 4 → ℂ)
    (hψ : ∀ Y : Matrix (Fin 4) (Fin 4) ℂ, star ψ₀ ⬝ᵥ ((1 ⊗ₖ Y) *ᵥ ψ₀) = (1 / 4 : ℂ) * Y.trace)
    (ω δ : ℝ) (n : ℕ) :
    Complex.normSq (star ψ₀ ⬝ᵥ (((Real.cos (n * ω) : ℂ) •
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (clockRot Q δ ^ n))) *ᵥ ψ₀)) =
        Real.cos (n * ω) ^ 2 * Real.cos (n * δ) ^ 2 ∧
      Complex.normSq (star (((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ Q) *ᵥ ψ₀) ⬝ᵥ
        (((Real.cos (n * ω) : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (clockRot Q δ ^ n))) *ᵥ ψ₀)) =
        Real.cos (n * ω) ^ 2 * Real.sin (n * δ) ^ 2 ∧
      star ψ₀ ⬝ᵥ (((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ Q) *ᵥ ψ₀) = 0 := by
  rw [clockRot_pow hQ]
  have hR : (clockRot Q (n * δ)).trace = 4 * (Real.cos (n * δ) : ℂ) := by
    rw [clockRot, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, hQt,
      Fintype.card_fin, smul_zero, sub_zero, smul_eq_mul]
    push_cast
    ring
  have hQR : (Q * clockRot Q (n * δ)).trace = -4 * Complex.I * (Real.sin (n * δ) : ℂ) := by
    rw [clockRot, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hQ,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hQt, Matrix.trace_one, Fintype.card_fin,
      smul_zero, zero_sub, smul_eq_mul]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.smul_mulVec, dotProduct_smul, hψ, hR, smul_eq_mul,
      show (Real.cos (n * ω) : ℂ) * (1 / 4 * (4 * (Real.cos (n * δ) : ℂ))) =
        ((Real.cos (n * ω) * Real.cos (n * δ) : ℝ) : ℂ) by push_cast; ring,
      Complex.normSq_ofReal]
    ring
  · rw [star_mulVec_dot, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh,
      Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.smul_mulVec, dotProduct_smul,
      hψ, hQR, smul_eq_mul,
      show (Real.cos (n * ω) : ℂ) * (1 / 4 * (-4 * Complex.I * (Real.sin (n * δ) : ℂ))) =
        -(Complex.I * ((Real.cos (n * ω) * Real.sin (n * δ) : ℝ) : ℂ)) by push_cast; ring,
      Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal]
    ring
  · rw [hψ, hQt, mul_zero]

/-! ## 13. The walk on the transverse graph and the constants of the static field -/

/-- The transverse steps in units of `ε/2`, the shared line being `0`: `u_0 = 0` and the tetrahedron. -/
def tWz : Fin 5 → Fin 3 → ℤ := ![0, ![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- A vertex of the transverse graph: a lattice point (in units of `ε/2`) and a sheet. -/
abbrev TVtx : Type := (Fin 3 → ℤ) × Fin 2

/-- The step along the line `s` on the transverse graph: `(y, 0) ↔ (y + u_s, 1)`. -/
def tStep (s : Fin 5) (x : TVtx) : TVtx :=
  if x.2 = 0 then (x.1 + tWz s, 1) else (x.1 - tWz s, 0)

theorem tStep_tStep (s : Fin 5) (x : TVtx) : tStep s (tStep s x) = x := by
  obtain ⟨y, a⟩ := x
  fin_cases a <;> simp [tStep]

/-- **Translations preserve every edge label**. -/
theorem tStep_translate (s : Fin 5) (y c : Fin 3 → ℤ) (a : Fin 2) :
    tStep s (y + c, a) = ((tStep s (y, a)).1 + c, (tStep s (y, a)).2) := by
  fin_cases a <;> simp [tStep] <;> abel

/-- **The inversion `(y, a) ↦ (-y, 1 - a)` preserves every edge label**. -/
theorem tStep_invert (s : Fin 5) (y : Fin 3 → ℤ) (a : Fin 2) :
    tStep s (-y, 1 - a) = (-(tStep s (y, a)).1, 1 - (tStep s (y, a)).2) := by
  fin_cases a <;> simp [tStep] <;> abel

/-- **After two moves the walk is back on sheet zero, displaced by `u_s - u_{s'}`**. -/
theorem tStep_two (s s' : Fin 5) (y : Fin 3 → ℤ) :
    tStep s' (tStep s (y, 0)) = (y + tWz s - tWz s', 0) := by
  simp [tStep]

/-- **The two-step increments have mean zero**. -/
theorem cov_mean (ε : ℝ) (V : Matrix (Fin 4) (Fin 5) ℝ) (t : Fin 5) :
    (1 / 25 : ℝ) • ∑ s, ∑ s', (uvec ε V t s - uvec ε V t s') = 0 := by
  simp [Finset.sum_sub_distrib, Finset.smul_sum]

/-- **The covariance of the two-step walk**:
`(1/25) ∑_{s,s'} (u_s - u_{s'})(u_s - u_{s'})ᵀ = (2/5) ε² P_⊥`. -/
theorem cov_eq (hV : IsDirections V) (ε : ℝ) (t : Fin 5) :
    (1 / 25 : ℝ) • ∑ s, ∑ s', vecMulVec (uvec ε V t s - uvec ε V t s') (uvec ε V t s - uvec ε V t s') =
      (2 / 5 * ε ^ 2) • projPerp V t := by
  have hS := sum_outer_uvec hV ε t
  have h0 := sum_uvec hV ε t
  ext i k
  have hik := congrFun (congrFun hS i) k
  simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] at hik
  have h0i := congrFun h0 i
  have h0k := congrFun h0 k
  simp only [Finset.sum_apply, Pi.zero_apply] at h0i h0k
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.sub_apply, smul_eq_mul]
  have e : ∑ s, ∑ s', (uvec ε V t s i - uvec ε V t s' i) * (uvec ε V t s k - uvec ε V t s' k) =
      10 * ∑ s, uvec ε V t s i * uvec ε V t s k -
        2 * (∑ s, uvec ε V t s i) * (∑ s, uvec ε V t s k) := by
    simp only [Fin.sum_univ_five]; ring
  rw [e, h0i, h0k, hik]
  ring

/-- **The covariance in a lattice basis**: `det Q = σ⁶/V_⊥²` with `σ² = 2ε²/5`, `V_⊥ = ε³/2`. -/
theorem det_cov_lattice {ε : ℝ} (hε : ε ≠ 0) :
    ((latticeBasis ε)⁻¹ * ((2 / 5 * ε ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        ((latticeBasis ε)⁻¹)ᵀ).det = (2 / 5 * ε ^ 2) ^ 3 / (ε ^ 3 / 2) ^ 2 := by
  have hd : (latticeBasis ε).det ≠ 0 := by rw [det_latticeBasis]; positivity
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one,
    Matrix.det_nonsing_inv, det_latticeBasis, Fintype.card_fin, Ring.inverse_eq_inv']
  field_simp

/-- **The constants of the far field**: with `σ² = 2ε²/5` and `V_⊥ = ε³/2`,
`V_⊥/(2πσ²)/5 = V_⊥/(4πε²) = ε/(8π)`. -/
theorem far_constant {ε : ℝ} (hε : ε ≠ 0) :
    (ε ^ 3 / 2) / (2 * Real.pi * (2 / 5 * ε ^ 2)) / 5 = (ε ^ 3 / 2) / (4 * Real.pi * ε ^ 2) ∧
      (ε ^ 3 / 2) / (4 * Real.pi * ε ^ 2) = ε / (8 * Real.pi) := by
  have hπ := Real.pi_ne_zero
  constructor <;> (field_simp; try ring)

/-- **The unit flux**: a weight `b₀` at one vertex has the flux `4π b₀ ε/(8π) = ε b₀/2`,
and unit flux needs `b₀ = 2/ε`. -/
theorem unit_flux {ε : ℝ} (hε : ε ≠ 0) (b₀ : ℝ) :
    4 * Real.pi * (b₀ * (ε / (8 * Real.pi))) = ε * b₀ / 2 ∧ ε * (2 / ε) / 2 = 1 := by
  have hπ := Real.pi_ne_zero
  constructor <;> (field_simp; try ring)

/-- **`G(r) = 1/(4πr)` per unit flux, and the energy `-G(r)` of two opposite unit fluxes**: the constants: `(2/ε)(ε/(8π)) = 1/(4π)` and `-(2/ε)(ε/(8π)) = -1/(4π)`. -/
theorem green_constant {ε : ℝ} (hε : ε ≠ 0) :
    (2 / ε) * (ε / (8 * Real.pi)) = 1 / (4 * Real.pi) ∧
      -(2 / ε) * (ε / (8 * Real.pi)) = -(1 / (4 * Real.pi)) := by
  have hπ := Real.pi_ne_zero
  constructor <;> (field_simp; try ring)

/-- **The level of the source equation**: `s = 5 - 4/z - z ≤ 0` for `0 < z ≤ 1`. -/
theorem level_nonpos {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) : 5 - 4 / z - z ≤ 0 := by
  have h : (5 - 4 / z - z) * z = -((1 - z) * (4 - z)) := by
    rw [sub_mul, sub_mul, div_mul_cancel₀ (4 : ℝ) hz0.ne']; ring
  have h2 : 0 ≤ (1 - z) * (4 - z) := mul_nonneg (by linarith) (by linarith)
  by_contra hc
  push_neg at hc
  have : 0 < (5 - 4 / z - z) * z := mul_pos hc hz0
  linarith

/-! ## 14. The energy of two sources -/

section Energy

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The field of the charges `q` for the symmetric kernel `K`: `φ = (2/ε) K q`. -/
def fieldOf (K : Matrix X X ℝ) (ε : ℝ) (q : X → ℝ) : X → ℝ := (2 / ε) • (K *ᵥ q)

/-- The static interaction energy `W = (1/ε) qᵀ K q`. -/
def energy (K : Matrix X X ℝ) (ε : ℝ) (q : X → ℝ) : ℝ := (1 / ε) * (q ⬝ᵥ (K *ᵥ q))

theorem energy_zero (K : Matrix X X ℝ) (ε : ℝ) : energy K ε 0 = 0 := by
  simp [energy]

/-- `W = ½ ∑ q φ`. -/
theorem energy_eq_half (K : Matrix X X ℝ) (ε : ℝ) (q : X → ℝ) :
    energy K ε q = (1 / 2) * (q ⬝ᵥ fieldOf K ε q) := by
  simp only [energy, fieldOf, dotProduct_smul, smul_eq_mul]
  ring

theorem dot_mulVec_symm (K : Matrix X X ℝ) (hK : Kᵀ = K) (q₁ q₂ : X → ℝ) :
    q₂ ⬝ᵥ (K *ᵥ q₁) = q₁ ⬝ᵥ (K *ᵥ q₂) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, dotProduct_comm]

/-- **Polarization**: `W(b₁ + b₂) - W(b₁) - W(b₂) = q₁ᵀ φ₂ = q₂ᵀ φ₁`. -/
theorem energy_polarization (K : Matrix X X ℝ) (hK : Kᵀ = K) (ε : ℝ) (q₁ q₂ : X → ℝ) :
    energy K ε (q₁ + q₂) - energy K ε q₁ - energy K ε q₂ = q₁ ⬝ᵥ fieldOf K ε q₂ ∧
      q₁ ⬝ᵥ fieldOf K ε q₂ = q₂ ⬝ᵥ fieldOf K ε q₁ := by
  have hs := dot_mulVec_symm K hK q₁ q₂
  have e1 : energy K ε (q₁ + q₂) = (1 / ε) * (q₁ ⬝ᵥ (K *ᵥ q₁) + q₁ ⬝ᵥ (K *ᵥ q₂) +
      (q₂ ⬝ᵥ (K *ᵥ q₁) + q₂ ⬝ᵥ (K *ᵥ q₂))) := by
    rw [energy, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have e2 : ∀ q q' : X → ℝ, q ⬝ᵥ fieldOf K ε q' = (2 / ε) * (q ⬝ᵥ (K *ᵥ q')) := by
    intro q q'
    rw [fieldOf, dotProduct_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [e1, energy, energy, e2, hs]
    ring
  · rw [e2, e2, hs]

/-- **The work of two opposite unit fluxes**: with the charges `δ_{x₁}` and `-δ_{x₂}`
(the sources `±(2/ε) δ`), the energy beyond what each has alone is `-(2/ε) K(x₁, x₂)`. -/
theorem work_opposite (K : Matrix X X ℝ) (hK : Kᵀ = K) (ε : ℝ) (x₁ x₂ : X) :
    energy K ε (Pi.single x₁ 1 + -Pi.single x₂ 1) - energy K ε (Pi.single x₁ 1) -
        energy K ε (-Pi.single x₂ 1) = -(2 / ε) * K x₁ x₂ := by
  rw [(energy_polarization K hK ε _ _).1, fieldOf, Matrix.mulVec_neg, dotProduct_smul,
    dotProduct_neg, single_dotProduct]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The derivative of the energy along a line is the field**: along `p + t dq` the derivative of
`W` at `t = m` is `dq · φ(p + m dq)`. -/
theorem hasDerivAt_energy_line (K : Matrix X X ℝ) (hK : Kᵀ = K) (ε : ℝ) (p dq : X → ℝ) (m : ℝ) :
    HasDerivAt (fun t : ℝ => energy K ε (p + t • dq)) (dq ⬝ᵥ fieldOf K ε (p + m • dq)) m := by
  have hs := dot_mulVec_symm K hK dq p
  have e : (fun t : ℝ => energy K ε (p + t • dq)) = fun t => (1 / ε) * (p ⬝ᵥ (K *ᵥ p)) +
      t * ((2 / ε) * (dq ⬝ᵥ (K *ᵥ p))) + t * t * ((1 / ε) * (dq ⬝ᵥ (K *ᵥ dq))) := by
    funext t
    simp only [energy, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hs]
    ring
  have hd := (((hasDerivAt_id' m).mul_const ((2 / ε) * (dq ⬝ᵥ (K *ᵥ p)))).const_add
    ((1 / ε) * (p ⬝ᵥ (K *ᵥ p)))).add
    (((hasDerivAt_id' m).mul (hasDerivAt_id' m)).mul_const ((1 / ε) * (dq ⬝ᵥ (K *ᵥ dq))))
  rw [e]
  refine hd.congr_deriv ?_
  simp only [fieldOf, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_smul, dotProduct_add,
    smul_eq_mul]
  ring

/-- **The partial derivatives of the energy are the field**: `∂W/∂q(x) = φ(x)`. -/
theorem partial_energy (K : Matrix X X ℝ) (hK : Kᵀ = K) (ε : ℝ) (q : X → ℝ) (x : X) :
    HasDerivAt (fun t : ℝ => energy K ε (q + t • Pi.single x 1)) (fieldOf K ε q x) 0 := by
  have h := hasDerivAt_energy_line K hK ε q (Pi.single x 1) 0
  rw [zero_smul, add_zero, single_dotProduct, one_mul] at h
  exact h

/-- **The energy is the one scalar with `W(0) = 0` and `dW = dq · φ`**: a function whose
derivative along every line `p + t dq` is `dq · φ` is the energy (which has this property,
`hasDerivAt_energy_line`). Along the sources `λ q` the derivative is `λ (2/ε) qᵀ K q`. -/
theorem energy_unique (K : Matrix X X ℝ) (ε : ℝ) (W : (X → ℝ) → ℝ) (hW0 : W 0 = 0)
    (hW : ∀ p dq : X → ℝ, ∀ m : ℝ,
      HasDerivAt (fun t : ℝ => W (p + t • dq)) (dq ⬝ᵥ fieldOf K ε (p + m • dq)) m)
    (q : X → ℝ) : W q = energy K ε q := by
  have hg : ∀ l : ℝ, HasDerivAt (fun l : ℝ => W (l • q)) (l * ((2 / ε) * (q ⬝ᵥ (K *ᵥ q)))) l := by
    intro l
    have h := hW 0 q l
    simp only [zero_add] at h
    refine h.congr_deriv ?_
    simp only [fieldOf, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  have hh : ∀ l : ℝ, HasDerivAt (fun l : ℝ => l ^ 2 * energy K ε q)
      (l * ((2 / ε) * (q ⬝ᵥ (K *ᵥ q)))) l := by
    intro l
    have := (hasDerivAt_pow 2 l).mul_const (energy K ε q)
    convert this using 1
    simp only [energy]
    push_cast
    ring
  have heq := eq_of_has_deriv_right_eq (a := 0) (b := 1)
    (fun x _ => (hg x).hasDerivWithinAt) (fun x _ => (hh x).hasDerivWithinAt)
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hh x).continuousAt.continuousWithinAt) (by simp [hW0]) 1 (by norm_num)
  simpa using heq

end Energy

/-! ## 15. The field on a graph with five neighbour maps -/

section Neumann

variable {X : Type*} (ν : Fin 5 → X → X)

/-- `(Ã f)(x) = ∑_t f(ν_t x)`: the sum over the five neighbours. -/
def nbrSum (f : X → ℝ) (x : X) : ℝ := ∑ t, f (ν t x)

theorem nbrSum_iterate_bound (b : X → ℝ) (M : ℝ) (hb : ∀ x, |b x| ≤ M) :
    ∀ (m : ℕ) (x : X), |(nbrSum ν)^[m] b x| ≤ 5 ^ m * M := by
  intro m
  induction m with
  | zero => intro x; simpa using hb x
  | succ m ih =>
    intro x
    rw [Function.iterate_succ_apply', nbrSum]
    calc |∑ t, (nbrSum ν)^[m] b (ν t x)| ≤ ∑ t, |(nbrSum ν)^[m] b (ν t x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin 5, 5 ^ m * M := Finset.sum_le_sum fun t _ => ih (ν t x)
      _ = 5 ^ (m + 1) * M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

/-- **The field of a bounded source** for `s < 0`: `φ = ∑_m Ã^m b/(5 - s)^{m+1}`. -/
def neumann (s : ℝ) (b : X → ℝ) (x : X) : ℝ := ∑' m : ℕ, (nbrSum ν)^[m] b x / (5 - s) ^ (m + 1)

theorem neumann_term_bound {s : ℝ} (hs : s < 0) {b : X → ℝ} {M : ℝ} (hb : ∀ x, |b x| ≤ M) (m : ℕ)
    (x : X) :
    |(nbrSum ν)^[m] b x / (5 - s) ^ (m + 1)| ≤ M / (5 - s) * (5 / (5 - s)) ^ m := by
  have h5 : 0 < 5 - s := by linarith
  rw [abs_div, abs_of_pos (pow_pos h5 _)]
  calc |(nbrSum ν)^[m] b x| / (5 - s) ^ (m + 1) ≤ 5 ^ m * M / (5 - s) ^ (m + 1) :=
        (div_le_div_iff_of_pos_right (pow_pos h5 _)).2 (nbrSum_iterate_bound ν b M hb m x)
    _ = M / (5 - s) * (5 / (5 - s)) ^ m := by
        rw [div_pow, pow_succ]
        field_simp

theorem neumann_summable {s : ℝ} (hs : s < 0) {b : X → ℝ} {M : ℝ} (hb : ∀ x, |b x| ≤ M) (x : X) :
    Summable fun m : ℕ => (nbrSum ν)^[m] b x / (5 - s) ^ (m + 1) := by
  have h5 : 0 < 5 - s := by linarith
  have hr0 : 0 ≤ 5 / (5 - s) := by positivity
  have hr1 : 5 / (5 - s) < 1 := by rw [div_lt_one h5]; linarith
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left (M / (5 - s)))
    fun m => by rw [Real.norm_eq_abs]; exact neumann_term_bound ν hs hb m x

/-- **The Neumann field solves the source equation**: `(5 - s) φ - Ã φ = b`. -/
theorem neumann_solves {s : ℝ} (hs : s < 0) {b : X → ℝ} {M : ℝ} (hb : ∀ x, |b x| ≤ M) (x : X) :
    (5 - s) * neumann ν s b x - nbrSum ν (neumann ν s b) x = b x := by
  have h5 : (5 - s) ≠ 0 := by linarith
  have hsum := fun y => neumann_summable ν hs hb y
  have hs' : Summable fun m : ℕ => (nbrSum ν)^[m] b x / (5 - s) ^ m := by
    have := (hsum x).mul_left (5 - s)
    convert this using 1
    funext m
    rw [pow_succ]
    field_simp
  have e1 : (5 - s) * neumann ν s b x =
      b x + ∑' m : ℕ, (nbrSum ν)^[m + 1] b x / (5 - s) ^ (m + 1) := by
    calc (5 - s) * neumann ν s b x = ∑' m : ℕ, (nbrSum ν)^[m] b x / (5 - s) ^ m := by
          rw [neumann, ← tsum_mul_left]
          refine tsum_congr fun m => ?_
          rw [pow_succ]
          field_simp
      _ = b x + ∑' m : ℕ, (nbrSum ν)^[m + 1] b x / (5 - s) ^ (m + 1) := by
          rw [hs'.tsum_eq_zero_add]
          simp
  have e2 : nbrSum ν (neumann ν s b) x =
      ∑' m : ℕ, (nbrSum ν)^[m + 1] b x / (5 - s) ^ (m + 1) := by
    simp only [nbrSum, neumann]
    rw [← Summable.tsum_finsetSum (fun t _ => hsum (ν t x))]
    refine tsum_congr fun m => ?_
    rw [Function.iterate_succ_apply', nbrSum, Finset.sum_div]
  rw [e1, e2]
  ring

/-- **The Neumann field is bounded**: `|φ| ≤ M/(-s)`. -/
theorem neumann_bound {s : ℝ} (hs : s < 0) {b : X → ℝ} {M : ℝ} (hb : ∀ x, |b x| ≤ M) (x : X) :
    |neumann ν s b x| ≤ M / (-s) := by
  have h5 : 0 < 5 - s := by linarith
  have hr0 : 0 ≤ 5 / (5 - s) := by positivity
  have hr1 : 5 / (5 - s) < 1 := by rw [div_lt_one h5]; linarith
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left (M / (5 - s))
  have habs : Summable fun m : ℕ => |(nbrSum ν)^[m] b x / (5 - s) ^ (m + 1)| :=
    Summable.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => neumann_term_bound ν hs hb m x) hg
  calc |neumann ν s b x| ≤ ∑' m : ℕ, |(nbrSum ν)^[m] b x / (5 - s) ^ (m + 1)| := by
        have hn : Summable fun m : ℕ => ‖(nbrSum ν)^[m] b x / (5 - s) ^ (m + 1)‖ := by
          simpa only [Real.norm_eq_abs] using habs
        have := norm_tsum_le_tsum_norm hn
        simp only [Real.norm_eq_abs] at this
        rw [neumann]
        exact this
    _ ≤ ∑' m : ℕ, M / (5 - s) * (5 / (5 - s)) ^ m :=
        Summable.tsum_le_tsum (fun m => neumann_term_bound ν hs hb m x) habs hg
    _ = M / (-s) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        field_simp
        ring

/-- **The bounded solution is unique**: a bounded `ψ` with `(5 - s) ψ = Ã ψ`, `s < 0`,
vanishes. -/
theorem bounded_solution_unique {s : ℝ} (hs : s < 0) (ψ : X → ℝ) (K : ℝ) (hψ : ∀ x, |ψ x| ≤ K)
    (h : ∀ x, (5 - s) * ψ x - nbrSum ν ψ x = 0) (x : X) : ψ x = 0 := by
  have h5 : 0 < 5 - s := by linarith
  set r := 5 / (5 - s) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one h5]; linarith
  have key : ∀ k : ℕ, ∀ y, |ψ y| ≤ r ^ k * K := by
    intro k
    induction k with
    | zero => intro y; simpa using hψ y
    | succ k ih =>
      intro y
      have hy : (5 - s) * ψ y = nbrSum ν ψ y := by linarith [h y]
      have h1 : |nbrSum ν ψ y| ≤ 5 * (r ^ k * K) := by
        calc |nbrSum ν ψ y| ≤ ∑ t, |ψ (ν t y)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t : Fin 5, r ^ k * K := Finset.sum_le_sum fun t _ => ih (ν t y)
          _ = 5 * (r ^ k * K) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              ring
      have h2 : (5 - s) * |ψ y| ≤ 5 * (r ^ k * K) := by
        rw [← abs_of_pos h5, ← abs_mul, hy]
        exact h1
      calc |ψ y| ≤ 5 * (r ^ k * K) / (5 - s) := by rw [le_div_iff₀ h5]; linarith
        _ = r ^ (k + 1) * K := by rw [hr, pow_succ]; field_simp
  have hlim : Filter.Tendsto (fun k : ℕ => r ^ k * K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const K
  have hle : |ψ x| ≤ 0 := ge_of_tendsto' hlim fun k => key k x
  exact abs_nonpos_iff.1 hle

/-- The iterates commute with a map that carries neighbours to neighbours. -/
theorem iterate_comp {Y : Type*} (ν' : Fin 5 → Y → Y) (π : X → Y)
    (hπ : ∀ s x, π (ν s x) = ν' s (π x)) (b : Y → ℝ) (m : ℕ) :
    (nbrSum ν)^[m] (b ∘ π) = ((nbrSum ν')^[m] b) ∘ π := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    simp [nbrSum, hπ]

/-- **The field of a source pulled back along a covering is the pulled-back field**. -/
theorem neumann_comp {Y : Type*} (ν' : Fin 5 → Y → Y) (π : X → Y)
    (hπ : ∀ s x, π (ν s x) = ν' s (π x)) (s : ℝ) (b : Y → ℝ) (x : X) :
    neumann ν s (b ∘ π) x = neumann ν' s b (π x) := by
  simp only [neumann, iterate_comp ν ν' π hπ, Function.comp]

theorem iterate_add (f g : X → ℝ) (m : ℕ) :
    (nbrSum ν)^[m] (f + g) = (nbrSum ν)^[m] f + (nbrSum ν)^[m] g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [show nbrSum ν (f + g) = nbrSum ν f + nbrSum ν g by
      funext x; simp [nbrSum, Finset.sum_add_distrib]]
    exact ih _ _

theorem iterate_finset_sum {ι : Type*} (S : Finset ι) (f : ι → X → ℝ) (m : ℕ) :
    (nbrSum ν)^[m] (∑ i ∈ S, f i) = ∑ i ∈ S, (nbrSum ν)^[m] (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, show nbrSum ν (0 : X → ℝ) = 0 by funext x; simp [nbrSum], ih]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, iterate_add, ih]

/-- **The path counts are symmetric**: for involutive neighbour maps,
`(Ã^m δ_y)(x) = (Ã^m δ_x)(y)`, so the kernel `∑ Pⁿ` is symmetric. -/
theorem iterate_indicator_symm [DecidableEq X] (hν : ∀ t x, ν t (ν t x) = x) (m : ℕ) :
    ∀ x y : X, (nbrSum ν)^[m] (fun z => if z = y then (1 : ℝ) else 0) x =
      (nbrSum ν)^[m] (fun z => if z = x then (1 : ℝ) else 0) y := by
  induction m with
  | zero => intro x y; simp [eq_comm]
  | succ m ih =>
    intro x y
    have hδ : nbrSum ν (fun z => if z = y then (1 : ℝ) else 0) =
        ∑ t, fun z => if z = ν t y then (1 : ℝ) else 0 := by
      funext z
      simp only [nbrSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : ν t z = y
      · have : z = ν t y := by rw [← h, hν]
        rw [if_pos h, if_pos this]
      · have : z ≠ ν t y := fun e => h (by rw [e, hν])
        simp [h, this]
    rw [Function.iterate_succ_apply, hδ, iterate_finset_sum, Finset.sum_apply,
      Function.iterate_succ_apply', nbrSum]
    exact Finset.sum_congr rfl fun t _ => ih x (ν t y)

/-! ### The sixteen joint outcomes, the counts, and the transverse graph -/

theorem sum_step_eq_adj (v : Vtx → ℝ) (S : Vtx) :
    ∑ t, v (step S t) = (Problem.Graph.G.adjMatrix ℝ *ᵥ v) S := by
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  have hinj : Function.Injective (step S) := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [step] at this
    exact Problem.Graph.g_inj a b (symmDiff_right_injective _ this)
  rw [show Problem.Graph.G.neighborFinset S = Finset.univ.image (step S) by
      ext T
      simp [SimpleGraph.mem_neighborFinset, Problem.Graph.adj_iff_step],
    Finset.sum_image (fun a _ b _ h => hinj h)]

/-- **The field on the sixteen joint outcomes** (on the finite graph): for `s < 0` the Neumann
field solves `(L - s) φ = b`, `L = 5 - A`. -/
theorem neumann_sixteen {s : ℝ} (hs : s < 0) (b : Vtx → ℝ) (S : Vtx) :
    (5 - s) * neumann (fun t S => step S t) s b S -
        (Problem.Graph.G.adjMatrix ℝ *ᵥ neumann (fun t S => step S t) s b) S = b S := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, |b x| ≤ M :=
    ⟨∑ x, |b x|, fun x => Finset.single_le_sum (fun y _ => abs_nonneg (b y)) (Finset.mem_univ x)⟩
  rw [← sum_step_eq_adj]
  exact neumann_solves (fun t S => step S t) hs hM S

/-- The counts of the words: the vertices of the graph of positions. -/
abbrev Count : Type := {n : Fin 5 → ℤ // OnSheets n}

/-- The neighbour maps on the counts. -/
def nbrC (t : Fin 5) (n : Count) : Count := ⟨nbr t n.1, onSheets_nbr t n.2⟩

theorem nbrC_nbrC (t : Fin 5) (n : Count) : nbrC t (nbrC t n) = n :=
  Subtype.ext (nbr_nbr t n.2)

/-- The neighbour map along `t` as an involution of the counts. -/
def nbrEquiv (t : Fin 5) : Count ≃ Count where
  toFun := nbrC t
  invFun := nbrC t
  left_inv n := nbrC_nbrC t n
  right_inv n := nbrC_nbrC t n

/-- The fibre sum of a function on the counts over the counts that end at `S`. -/
def fibreSum (S₀ : Finset (Fin 5)) (f : Count → ℝ) (S : Finset (Fin 5)) : ℝ :=
  ∑' n : Count, if endOfCount S₀ n.1 = S then f n else 0

/-- **The fold**: summing a summable function over the fibres turns the neighbour sum on the
positions into the neighbour sum on the joint outcomes, `ϖ_* Ã f = A ϖ_* f`. -/
theorem fibreSum_nbrSum (S₀ : Finset (Fin 5)) (f : Count → ℝ) (hf : Summable f) (S : Finset (Fin 5)) :
    fibreSum S₀ (nbrSum nbrC f) S = ∑ t, fibreSum S₀ f (symmDiff S (g t)) := by
  have h1 : ∀ t, Summable fun n : Count => if endOfCount S₀ n.1 = S then f (nbrC t n) else 0 := by
    intro t
    have hc : Summable fun n : Count => |f (nbrC t n)| :=
      summable_abs_iff.2 (hf.comp_injective (nbrEquiv t).injective)
    refine Summable.of_norm_bounded hc fun n => ?_
    split_ifs <;> simp [Real.norm_eq_abs]
  simp only [fibreSum, nbrSum]
  rw [show (fun n : Count => if endOfCount S₀ n.1 = S then ∑ t, f (nbrC t n) else 0) =
      fun n => ∑ t, (if endOfCount S₀ n.1 = S then f (nbrC t n) else 0) by
    funext n; split_ifs <;> simp]
  rw [Summable.tsum_finsetSum (fun t _ => h1 t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← (nbrEquiv t).tsum_eq (fun m : Count => if endOfCount S₀ m.1 = symmDiff S (g t) then f m else 0)]
  refine tsum_congr fun n => ?_
  simp only [nbrEquiv, Equiv.coe_fn_mk, nbrC, endOfCount_nbr, nbrC_nbrC]
  simp [symmDiff_left_inj]

/-- `ϖ_* Ã f = A ϖ_* f` with the adjacency matrix of the sixteen joint outcomes. -/
theorem fibreSum_adj (S₀ : Finset (Fin 5)) (f : Count → ℝ) (hf : Summable f) (S : Vtx) :
    fibreSum S₀ (nbrSum nbrC f) S.1 = (Problem.Graph.G.adjMatrix ℝ *ᵥ fun T : Vtx => fibreSum S₀ f T.1) S := by
  rw [fibreSum_nbrSum S₀ f hf, ← sum_step_eq_adj]
  rfl

theorem summable_nbrSum {f : Count → ℝ} (hf : Summable f) : Summable (nbrSum nbrC f) := by
  have h : ∀ t ∈ (Finset.univ : Finset (Fin 5)), Summable fun n : Count => f (nbrC t n) :=
    fun t _ => hf.comp_injective (nbrEquiv t).injective
  exact summable_sum h

theorem summable_iterate_nbrSum {f : Count → ℝ} (hf : Summable f) (m : ℕ) :
    Summable ((nbrSum nbrC)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact summable_nbrSum ih

/-- **The fold of the iterates** (term by term): `ϖ_* Ãᵐ f = Aᵐ ϖ_* f` for summable `f`. -/
theorem fibreSum_iterate (S₀ : Finset (Fin 5)) {f : Count → ℝ} (hf : Summable f) (m : ℕ) (S : Vtx) :
    fibreSum S₀ ((nbrSum nbrC)^[m] f) S.1 =
      ((Problem.Graph.G.adjMatrix ℝ ^ m) *ᵥ fun T : Vtx => fibreSum S₀ f T.1) S := by
  induction m generalizing S with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', fibreSum_adj S₀ _ (summable_iterate_nbrSum hf m), pow_succ',
      ← Matrix.mulVec_mulVec]
    congr 2
    funext T
    exact ih T

/-- The transverse steps of the shared line `0` in the coordinates of the tetrahedron. -/
theorem sum_single_succ_smul (s : Fin 5) :
    ∑ i : Fin 4, (Pi.single s (1 : ℤ) : Fin 5 → ℤ) i.succ • tWz i.succ = tWz s := by
  fin_cases s <;> simp [Fin.sum_univ_four, tWz, Pi.single_apply]

/-- The projection of a count onto the transverse graph of the shared line `0`: the lattice point
`∑_i n_{i+1} W_i` (in units of `ε/2`) and the sheet. -/
def projT (n : Count) : TVtx :=
  (∑ i : Fin 4, n.1 i.succ • tWz i.succ, if ∑ s, n.1 s = 0 then 0 else 1)

/-- **The projection carries the edges of the positions to the edges of the transverse graph**. -/
theorem projT_nbr (s : Fin 5) (n : Count) : projT (nbrC s n) = tStep s (projT n) := by
  obtain ⟨n, hn⟩ := n
  rcases hn with h | h
  · have h1 : ∑ u, (n + Pi.single s (1 : ℤ) : Fin 5 → ℤ) u ≠ 0 := by
      rw [sum_add_single, h]; norm_num
    simp only [projT, nbrC, nbr, if_pos h, if_neg h1, tStep, Pi.add_apply, add_smul,
      Finset.sum_add_distrib, sum_single_succ_smul, ↓reduceIte]
    simp [h]
  · have h0 : ∑ u, n u ≠ 0 := by rw [h]; norm_num
    have h2 : ∑ u, (n - Pi.single s (1 : ℤ) : Fin 5 → ℤ) u = 0 := by
      rw [sum_sub_single, h]; norm_num
    simp only [projT, nbrC, nbr, if_neg h0, if_pos h2, tStep, Pi.sub_apply, sub_smul,
      Finset.sum_sub_distrib, sum_single_succ_smul, ↓reduceIte, one_ne_zero]
    simp [h]

/-- **The field of a source invariant along the shared line is the field of the transverse graph**: `φ̃(x) = φ(P_⊥ x, a)` and `(L_⊥ - s) φ = b`. -/
theorem neumann_proj (s : ℝ) (b : TVtx → ℝ) (n : Count) :
    neumann nbrC s (b ∘ projT) n = neumann tStep s b (projT n) :=
  neumann_comp nbrC tStep projT (fun s n => projT_nbr s n) s b n

end Neumann

/-! ## 16. Two spins -/

/-- Three directions in the plane for two spins: `v_s · v_t = δ_st - 1/3`. -/
def IsDirections3 (V : Matrix (Fin 2) (Fin 3) ℝ) : Prop :=
  Vᵀ * V = 1 - (1 / 3 : ℝ) • Matrix.of (fun _ _ : Fin 3 => (1 : ℝ))

/-- **The honeycomb**: the three directions add up to zero and meet at `120°`
(`v_s · v_t = -½ |v_s|²`), and the generators `v₀ - v₂`, `v₁ - v₂` of the even sheet have the Gram
matrix `[[2, 1], [1, 2]]` of the triangular lattice. -/
theorem honeycomb (V : Matrix (Fin 2) (Fin 3) ℝ) (hV : IsDirections3 V) :
    (∀ i, ∑ s, V i s = 0) ∧
      (∑ i, (V i 0 - V i 2) * (V i 0 - V i 2) = 2 ∧ ∑ i, (V i 0 - V i 2) * (V i 1 - V i 2) = 1 ∧
        ∑ i, (V i 1 - V i 2) * (V i 1 - V i 2) = 2) ∧
      ∀ s t : Fin 3, s ≠ t → ∑ i, V i s * V i t = -(1 / 2) * ∑ i, V i s * V i s := by
  have hG : ∀ s t, ∑ i, V i s * V i t = (if s = t then 1 else 0) - 1 / 3 := by
    intro s t
    have := congrFun (congrFun hV s) t
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have g00 := hG 0 0
  have g11 := hG 1 1
  have g22 := hG 2 2
  have g01 := hG 0 1
  have g02 := hG 0 2
  have g12 := hG 1 2
  simp only [Fin.sum_univ_two] at g00 g11 g22 g01 g02 g12
  norm_num at g00 g11 g22 g01 g02 g12
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hsq : (V 0 0 + V 0 1 + V 0 2) ^ 2 + (V 1 0 + V 1 1 + V 1 2) ^ 2 = 0 := by
      nlinarith
    have e0 : V 0 0 + V 0 1 + V 0 2 = 0 := by
      nlinarith [sq_nonneg (V 0 0 + V 0 1 + V 0 2), sq_nonneg (V 1 0 + V 1 1 + V 1 2)]
    have e1 : V 1 0 + V 1 1 + V 1 2 = 0 := by
      nlinarith [sq_nonneg (V 0 0 + V 0 1 + V 0 2), sq_nonneg (V 1 0 + V 1 1 + V 1 2)]
    intro i
    rw [Fin.sum_univ_three]
    fin_cases i
    · exact e0
    · exact e1
  · simp only [Fin.sum_univ_two]; nlinarith
  · simp only [Fin.sum_univ_two]; nlinarith
  · simp only [Fin.sum_univ_two]; nlinarith
  · intro s t hst
    rw [hG s t, hG s s, if_neg hst, if_pos rfl]
    norm_num

end

end ClosedDescription.Propagation
