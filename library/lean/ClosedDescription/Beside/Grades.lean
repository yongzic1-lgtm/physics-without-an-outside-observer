import Mathlib
import Problem.Graph
import Problem.System
import Problem.Returns
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Recurrence
import ClosedDescription.Return.CompleteReturn
import ClosedDescription.Laws.Motion

/-!
# The three grades of the sixteen joint outcomes, and one signed first return on each

Seen from one of the sixteen joint outcomes, every other one differs from it on an even number of the
five lines: on none (itself), on two (ten outcomes, two different lines away) or on four (five outcomes,
one line away); `1 + 10 + 5 = 16`, so there are three grades and no fourth (`card_gradeTwo`,
`card_gradeFour`, `gradeOf_values`, `gradeOf_two_iff`, `gradeOf_four_iff`).

* **One turn on a grade.** In a frame `γ`, the turn `γ_j γ_i` (`i ≠ j`) conjugates the product `γ_S` of the
  lines of a set `S` into `(-1)^{|S ∩ {i, j}|} γ_S` (`conj_blade`); over the twenty ordered pairs the signs
  add up to `(5 - 2r)² - 5` on a set of `r` lines: `20, -4, +4` (`turnSum_eq`, `turnSum_grades`).
* **One function at two weights.** `a(u) = (F(4u) - Φ(4u))/8` is `5/38` at `u = 1/4`, minus the weight of a
  label, and `1/56` at `u = 1/5` (`returnFunction_quarter`, `returnFunction_fifth`); it is a quarter of
  the generating function of the first returns whose word has the sign `-1` (`hasSum_negProb`).
* **The twenty turns carry the same.** At the weight `u` of every step (`|u| ≤ 1/4`), the first returns of
  sign `-1` that leave along `i` and then along `j` weigh `a(u)/4`, for each of the twenty ordered pairs:
  the walk, its first returns and the signs of their words are carried into themselves by the even
  relabellings of the five lines (`card_negReturns`). At `u = 1/5`: `1/224` each, `5/56` together
  (`hasSum_negReturns`, `negReturns_fifth`, `allNegReturns_fifth`).
* **The response of a grade.** `R = (a/4) Σ_{i ≠ j} T_ij` acts on the grade `r` as `((5 - 2r)² - 5) a/4`; at
  `a = 1/56`: `5/56, -1/56, 1/56`; with the common component removed, its trace is `-9/56` on the ten and
  `1/14` on the five (`turnResponse_blade`, `turnResponse_grades`, `trace_ten`, `trace_five`).
* **The ten as a graph.** Joined when they share no line, the ten pairs have three neighbours each; the
  Laplacian has `0, 2, 5` with the multiplicities `1, 5, 4` (`tenLaplacian_charpoly`), and the trace of
  `x^L = exp(L ln x)` with the common component removed is `5x² + 4x⁵` (`trace_tenPower_nine`).
* **The clock on the ten.** The ten separations of the marks `0, 1, 2, 3, 19` add up to `80` quarter
  steps; with `w = e^{-ν D/8}` the geometric mean of `w⁻²` over the ten is `e^{2ν}`
  (`sum_separations`, `clock_geometric_mean`), and `M(ν) = (1/10) Σ w²` (`clockMean`).
* **Two specified ratios.** `ratioTen = 3⁵ e^{-9/56} M(ν)^{1/6}` and `ratioFive = 3^{5/2} e^{1/14 + 2ν}` are
  definitions. That these products are the ratios of rest energies of the charged leptons is how they are
  specified, not something derived. Each factor is a piece proved here (`ratioTen_pieces`,
  `ratioFive_pieces`); their values are enclosed (`ratioTen_enclosure`, `ratioFive_enclosure`).
* **The elimination.** With `q = e^{-ν/4}`: `P(q)/q¹⁰⁸ = (x⁴ r⁹/3^{85/2})^{3/2}` for every `κ, ν`; the left
  side decreases strictly from `+∞` to `0` on `q > 0`, so the two ratios determine `ν` and `κ`
  (`elimination`, `clockRatio_strictAntiOn`, `ratios_determine`).

Thing: the sixteen joint outcomes seen from one of them, in their three grades; one signed first return of the walk.
Unknown: how many grades there are; what one signed first return does on each; the two specified ratios.
Uses: `Problem.Graph` (`Vtx`, `step`, `vEmpty`, `card_vertices`); `Problem.System` (`Fz`, `Phiz`, `PhiC`, `F_one`, `Phi_one`); `Problem.Returns` (`F`, `Phi`, `sgnW`, `lmul`, `D_lmul`, `coeff_Phi_succ`); `Problem.Words` (`U`, `gU`, `rel_U`); `RepeatedReturns` (`IsFirstReturn`, `NoRepeat`, `endpoint`, `spell`, `FRset`, `mem_FRset`, `FRset_zero`, `FRset_one`, `sum_sgn_FRset`, `sretW_eq_sum_sretLines`, `coeff_Phi_low`, `Phi_value`, `stepWeight`, `spans`, `spanSum`, `spanSum_minus_bounds`, `step_vEmpty_ne`); `Recurrence` (`wordProb`, `wordProb_firstReturn`, `coeff_F_eq_sum`, `firstReturn`, `hasSum_firstReturn`, the marks `markN` with their `separation` over `pairsLT`, `sum_pairs_eq_spans`); `CompleteReturn.label_weight`; `Motion.Frame` (`Frame.sq`, `Frame.anti`); Mathlib (the matrix exponential, `Matrix.charpoly_eq_of_mul_eq_mul`, real powers).
Gives: `gradeOf_values`, `card_gradeTwo`, `card_gradeFour`, `gradeOf_two_iff`, `gradeOf_four_iff`; `conj_blade`, `turnSum_eq`; `returnFunction_quarter`, `returnFunction_fifth`; `hasSum_negReturns`, `negReturns_fifth`; `turnResponse_blade`, `trace_ten`, `trace_five`; `tenLaplacian_charpoly`, `trace_tenPower_nine`; `clock_geometric_mean`; `ratioTen`, `ratioFive`, `ratioTen_pieces`, `ratioFive_pieces`, `ratioTen_enclosure`, `ratioFive_enclosure`; `elimination`, `ratios_determine`.
-/

namespace ClosedDescription.Grades

open Problem.Graph Problem.Words Problem.Returns PowerSeries Finset
open ClosedDescription.RepeatedReturns
open scoped Matrix

/-! ## 1. The three grades -/

/-- The number of lines on which two joint outcomes differ. -/
def gradeOf (S T : Vtx) : ℕ := (symmDiff S.1 T.1).card

/-- Seen from any outcome, every outcome differs from it on `0`, `2` or `4` lines. -/
theorem gradeOf_values : ∀ S T : Vtx, gradeOf S T = 0 ∨ gradeOf S T = 2 ∨ gradeOf S T = 4 := by
  decide +kernel

/-- An even number of the five lines is `0`, `2` or `4`. -/
theorem even_card_values :
    ∀ S : Finset (Fin 5), Even S.card → S.card = 0 ∨ S.card = 2 ∨ S.card = 4 := by
  decide +kernel

/-- The outcome that differs on no line is the outcome itself. -/
theorem gradeOf_zero_iff : ∀ S T : Vtx, gradeOf S T = 0 ↔ T = S := by decide +kernel

theorem card_gradeZero : ∀ S : Vtx, (univ.filter fun T => gradeOf S T = 0).card = 1 := by
  decide +kernel

/-- Ten outcomes differ from a given one on exactly two lines. -/
theorem card_gradeTwo : ∀ S : Vtx, (univ.filter fun T => gradeOf S T = 2).card = 10 := by
  decide +kernel

/-- Five outcomes differ from a given one on exactly four lines. -/
theorem card_gradeFour : ∀ S : Vtx, (univ.filter fun T => gradeOf S T = 4).card = 5 := by
  decide +kernel

/-- `1 + 10 + 5` is all sixteen: there is no fourth grade. -/
theorem three_grades (S : Vtx) :
    (univ.filter fun T => gradeOf S T = 0).card + (univ.filter fun T => gradeOf S T = 2).card +
      (univ.filter fun T => gradeOf S T = 4).card = Fintype.card Vtx := by
  rw [card_gradeZero, card_gradeTwo, card_gradeFour, card_vertices]

/-- The five outcomes of grade four are the points one line away. -/
theorem gradeOf_four_iff : ∀ S T : Vtx, gradeOf S T = 4 ↔ ∃ t, step S t = T := by decide +kernel

/-- The ten outcomes of grade two are the points two different lines away. -/
theorem gradeOf_two_iff :
    ∀ S T : Vtx, gradeOf S T = 2 ↔ ∃ s t, s ≠ t ∧ step (step S s) t = T := by
  decide +kernel

/-- The product `γ_S` of the members of a frame for the lines of `S`, in the order of the lines. -/
def blade {R : Type*} [Monoid R] (γ : Fin 5 → R) (S : Finset (Fin 5)) : R :=
  (((List.finRange 5).filter fun s => decide (s ∈ S)).map γ).prod

/-! ## 2. One turn on a grade -/

/-- The sign that the turn `(i, j)` puts on the product of the lines of `S`. -/
def turnSign (i j : Fin 5) (S : Finset (Fin 5)) : ℤ := (-1) ^ (S ∩ {i, j}).card

/-- The signs of the twenty turns on `S`, added up. -/
def turnSum (S : Finset (Fin 5)) : ℤ := ∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else turnSign i j S

section Turn

variable {R : Type*} [Ring R] {γ : Fin 5 → R}

/-- One member of a frame moved through a product of members, from the left to the right. -/
theorem mul_prod_map (hanti : ∀ s t, s ≠ t → γ s * γ t = -(γ t * γ s)) (i : Fin 5) :
    ∀ l : List (Fin 5), γ i * (l.map γ).prod =
      ((-1 : ℤ) ^ (l.filter fun t => decide (t ≠ i)).length) • ((l.map γ).prod * γ i)
  | [] => by simp
  | t :: l => by
      have ih := mul_prod_map hanti i l
      rw [List.map_cons, List.prod_cons, List.filter_cons]
      split_ifs with hc
      · have h : t ≠ i := by simpa using hc
        rw [List.length_cons, ← mul_assoc, hanti i t (Ne.symm h), neg_mul, mul_assoc, ih, mul_smul_comm,
          pow_succ, mul_neg_one, neg_smul, mul_assoc]
      · have h : t = i := by simpa using hc
        rw [h]
        conv_lhs => rw [ih]
        rw [mul_smul_comm, ← mul_assoc]

theorem filter_blade_length : ∀ (S : Finset (Fin 5)) (i : Fin 5),
    (((List.finRange 5).filter fun s => decide (s ∈ S)).filter fun t => decide (t ≠ i)).length =
      (S.erase i).card := by
  decide +kernel

/-- One member of a frame moved through `γ_S`: the sign `(-1)^{|S - {i}|}`. -/
theorem mul_blade (hanti : ∀ s t, s ≠ t → γ s * γ t = -(γ t * γ s)) (i : Fin 5)
    (S : Finset (Fin 5)) :
    γ i * blade γ S = ((-1 : ℤ) ^ (S.erase i).card) • (blade γ S * γ i) := by
  rw [blade, mul_prod_map hanti i, filter_blade_length]

theorem parity_pair : ∀ (S : Finset (Fin 5)) (i j : Fin 5), i ≠ j →
    (-1 : ℤ) ^ ((S.erase i).card + (S.erase j).card) = (-1) ^ (S ∩ {i, j}).card := by
  decide +kernel

/-- The turn `(i, j)` on `γ_S`, in a ring: `(γ_j γ_i) γ_S (γ_i γ_j) = (-1)^{|S ∩ {i, j}|} γ_S`. -/
theorem turn_conj_blade (hsq : ∀ s, γ s * γ s = 1)
    (hanti : ∀ s t, s ≠ t → γ s * γ t = -(γ t * γ s)) {i j : Fin 5} (hij : i ≠ j)
    (S : Finset (Fin 5)) :
    (γ j * γ i) * blade γ S * (γ i * γ j) = turnSign i j S • blade γ S := by
  have e1 : (γ j * γ i) * blade γ S * (γ i * γ j) = γ j * ((γ i * blade γ S) * γ i) * γ j := by
    simp only [mul_assoc]
  rw [e1, mul_blade hanti i S, smul_mul_assoc, mul_assoc (blade γ S), hsq, mul_one, mul_smul_comm,
    smul_mul_assoc, mul_blade hanti j S, smul_mul_assoc, mul_assoc (blade γ S), hsq, mul_one, smul_smul,
    ← pow_add, parity_pair S i j hij, turnSign]

end Turn

/-- **One turn on a grade.** In a frame of five anticommuting matrices of square one, the turn
`γ_j γ_i` (`i ≠ j`) conjugates `γ_S` into `(-1)^{|S ∩ {i, j}|} γ_S`. -/
theorem conj_blade {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : Motion.Frame γ) {i j : Fin 5}
    (hij : i ≠ j) (S : Finset (Fin 5)) :
    (γ j * γ i) * blade γ S * (γ j * γ i)⁻¹ = turnSign i j S • blade γ S := by
  have hinv : (γ j * γ i)⁻¹ = γ i * γ j := by
    apply Matrix.inv_eq_right_inv
    rw [mul_assoc, ← mul_assoc (γ i), hγ.sq i, one_mul, hγ.sq j]
  rw [hinv]
  exact turn_conj_blade hγ.sq (fun s t h => hγ.anti h) hij S

/-- **The twenty turns on a set of `r` lines**: `(5 - 2r)² - 5`. -/
theorem turnSum_eq : ∀ S : Finset (Fin 5), turnSum S = (5 - 2 * (S.card : ℤ)) ^ 2 - 5 := by
  decide +kernel

/-- `20, -4, +4` on the three grades. -/
theorem turnSum_grades : turnSum ∅ = 20 ∧ (∀ S : Finset (Fin 5), S.card = 2 → turnSum S = -4) ∧
    (∀ S : Finset (Fin 5), S.card = 4 → turnSum S = 4) := by
  refine ⟨by decide +kernel, fun S hS => ?_, fun S hS => ?_⟩ <;> rw [turnSum_eq, hS] <;> norm_num

/-- On a set of two lines: eight turns with the sign `+1`, twelve with `-1`. -/
theorem turnSign_two : ∀ S : Finset (Fin 5), S.card = 2 →
    (univ.filter fun p : Fin 5 × Fin 5 => p.1 ≠ p.2 ∧ turnSign p.1 p.2 S = 1).card = 8 ∧
      (univ.filter fun p : Fin 5 × Fin 5 => p.1 ≠ p.2 ∧ turnSign p.1 p.2 S = -1).card = 12 := by
  decide +kernel

/-- On a set of four lines: twelve turns with the sign `+1`, eight with `-1`. -/
theorem turnSign_four : ∀ S : Finset (Fin 5), S.card = 4 →
    (univ.filter fun p : Fin 5 × Fin 5 => p.1 ≠ p.2 ∧ turnSign p.1 p.2 S = 1).card = 12 ∧
      (univ.filter fun p : Fin 5 × Fin 5 => p.1 ≠ p.2 ∧ turnSign p.1 p.2 S = -1).card = 8 := by
  decide +kernel

/-! ## 3. One function at two weights -/

/-- `a(u) = (F(4u) - Φ(4u))/8`: the first returns without and with the signs of their words, at the
weight `u` of a step. -/
noncomputable def returnFunction (u : ℝ) : ℝ :=
  (Problem.System.Fz (4 * u) - Problem.System.Phiz (4 * u)) / 8

/-- `a(1/4) = 5/38`. -/
theorem returnFunction_quarter : returnFunction (1 / 4) = 5 / 38 := by
  rw [returnFunction, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Problem.System.F_one,
    Problem.System.Phi_one]
  norm_num

/-- `a(1/4)` is minus the signed weight of an arrival label. -/
theorem returnFunction_quarter_label :
    returnFunction (1 / 4) = -(((-1 / 95 : ℚ) / ((2 / 5) / 5) : ℚ) : ℝ) := by
  rw [returnFunction_quarter, CompleteReturn.label_weight]
  norm_num

/-- `a(1/5) = 1/56`. -/
theorem returnFunction_fifth : returnFunction (1 / 5) = 1 / 56 := by
  norm_num [returnFunction, Problem.System.Fz, Problem.System.Phiz]

/-! ## 4. The twenty turns carry the same -/

open Classical in
/-- The first returns of `l` steps that leave along `i` and then along `j`, and whose word has the sign
`-1` (in the quotient `e`). -/
noncomputable def negReturns (e : ZMod 2) (i j : Fin 5) (l : ℕ) : Finset (List (Fin 5)) :=
  (FRset l).filter fun w => w.take 2 = [i, j] ∧ sgnW e (spell w) = -1

open Classical in
/-- All the first returns of `l` steps whose word has the sign `-1`. -/
noncomputable def allNegReturns (e : ZMod 2) (l : ℕ) : Finset (List (Fin 5)) :=
  (FRset l).filter fun w => sgnW e (spell w) = -1

/-- For every ordered pair `(i, j)`, `i ≠ j`, an even relabelling of the five lines taking the lines
`0, 1` to `i, j` (the identity when `i = j`). -/
def relab : Fin 5 → Fin 5 → Fin 5 → Fin 5 :=
  ![![![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], ![0, 2, 1, 4, 3], ![0, 3, 1, 2, 4], ![0, 4, 1, 3, 2]],
    ![![1, 0, 2, 4, 3], ![0, 1, 2, 3, 4], ![1, 2, 0, 3, 4], ![1, 3, 0, 4, 2], ![1, 4, 0, 2, 3]],
    ![![2, 0, 1, 3, 4], ![2, 1, 0, 4, 3], ![0, 1, 2, 3, 4], ![2, 3, 0, 1, 4], ![2, 4, 0, 3, 1]],
    ![![3, 0, 1, 4, 2], ![3, 1, 0, 2, 4], ![3, 2, 0, 4, 1], ![0, 1, 2, 3, 4], ![3, 4, 0, 1, 2]],
    ![![4, 0, 1, 2, 3], ![4, 1, 0, 3, 2], ![4, 2, 0, 1, 3], ![4, 3, 0, 2, 1], ![0, 1, 2, 3, 4]]]

theorem relab_injective : ∀ i j a b : Fin 5, relab i j a = relab i j b → a = b := by
  decide +kernel

theorem relab_zero_one : ∀ i j : Fin 5, i ≠ j → relab i j 0 = i ∧ relab i j 1 = j := by
  decide +kernel

/-- A relabelling of the lines on the signed words: the support is carried along, and the sign changes
with the number of pairs of the support that the relabelling puts in the other order. -/
def relabW (f : Fin 5 → Fin 5) (x : U 5) : U 5 :=
  ⟨x.a + ∑ p : Fin 5, ∑ q : Fin 5, (if p < q ∧ f q < f p then x.u p * x.u q else 0),
    fun k => ∑ p : Fin 5, if f p = k then x.u p else 0⟩

theorem relabW_one : ∀ i j : Fin 5, relabW (relab i j) 1 = 1 := by decide +kernel

/-- The even relabellings intertwine the steps of the walk on the words. -/
theorem relabW_lmul : ∀ i j : Fin 5, i ≠ j → ∀ (s : Fin 5) (x : U 5),
    relabW (relab i j) (lmul s x) = lmul (relab i j s) (relabW (relab i j) x) := by
  decide +kernel

/-- The even relabellings keep the signs of the words, in both quotients. -/
theorem relabW_sgn : ∀ (e : ZMod 2) (i j : Fin 5), i ≠ j → ∀ x : U 5,
    sgnW e (relabW (relab i j) x) = sgnW e x := by
  decide +kernel

theorem gU_mul_eq_lmul (s : Fin 5) (x : U 5) : gU s * x = lmul s x := by
  rw [← D_lmul s x, inv_eq_of_mul_eq_one_right ((rel_U (m := 5)).sq s)]

theorem relabW_foldl (f : Fin 5 → Fin 5) (hf : ∀ s x, relabW f (gU s * x) = gU (f s) * relabW f x) :
    ∀ (w : List (Fin 5)) (x : U 5),
      relabW f (w.foldl (fun x s => gU s * x) x) = (w.map f).foldl (fun x s => gU s * x) (relabW f x)
  | [], _ => rfl
  | s :: w, x => by
      rw [List.foldl_cons, List.map_cons, List.foldl_cons, relabW_foldl f hf w, hf]

/-- The word of a relabelled path is the relabelled word. -/
theorem spell_map (f : Fin 5 → Fin 5) (hf : ∀ s x, relabW f (gU s * x) = gU (f s) * relabW f x)
    (h1 : relabW f 1 = 1) (w : List (Fin 5)) : spell (w.map f) = relabW f (spell w) := by
  rw [spell, spell, relabW_foldl f hf w 1, h1]

/-- A relabelling of the lines acting on the outcomes. -/
def actV (f : Fin 5 → Fin 5) (hf : Function.Injective f) (S : Vtx) : Vtx :=
  ⟨S.1.image f, by rw [Finset.card_image_of_injective _ hf]; exact S.2⟩

theorem step_actV (f : Fin 5 → Fin 5) (hf : Function.Injective f) (S : Vtx) (t : Fin 5) :
    step (actV f hf S) (f t) = actV f hf (step S t) := by
  have hs : Function.Surjective f := Finite.injective_iff_surjective.1 hf
  apply Subtype.ext
  show symmDiff (S.1.image f) (g (f t)) = (symmDiff S.1 (g t)).image f
  ext x
  obtain ⟨y, rfl⟩ := hs x
  simp only [Finset.mem_symmDiff, hf.mem_finset_image, g, Finset.mem_erase, Finset.mem_univ,
    and_true, hf.ne_iff]

theorem foldl_actV (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    ∀ (w : List (Fin 5)) (S : Vtx), (w.map f).foldl step (actV f hf S) = actV f hf (w.foldl step S)
  | [], _ => rfl
  | t :: w, S => by
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, step_actV, foldl_actV f hf w]

theorem actV_vEmpty (f : Fin 5 → Fin 5) (hf : Function.Injective f) : actV f hf vEmpty = vEmpty := by
  apply Subtype.ext
  simp [actV, vEmpty]

theorem actV_eq_vEmpty (f : Fin 5 → Fin 5) (hf : Function.Injective f) (S : Vtx) :
    actV f hf S = vEmpty ↔ S = vEmpty := by
  constructor
  · intro h
    apply Subtype.ext
    have h1 := congrArg Subtype.val h
    simpa [actV, vEmpty] using h1
  · rintro rfl
    exact actV_vEmpty f hf

theorem endpoint_map (f : Fin 5 → Fin 5) (hf : Function.Injective f) (w : List (Fin 5)) :
    endpoint vEmpty (w.map f) = actV f hf (endpoint vEmpty w) := by
  rw [endpoint, endpoint, ← foldl_actV f hf w vEmpty, actV_vEmpty]

theorem noRepeat_map (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    ∀ w : List (Fin 5), NoRepeat (w.map f) ↔ NoRepeat w
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: w => by
      show (f a ≠ f b ∧ NoRepeat ((b :: w).map f)) ↔ (a ≠ b ∧ NoRepeat (b :: w))
      rw [hf.ne_iff, noRepeat_map f hf (b :: w)]

/-- A relabelling of the lines carries the first returns into the first returns. -/
theorem isFirstReturn_map (f : Fin 5 → Fin 5) (hf : Function.Injective f) (w : List (Fin 5)) :
    IsFirstReturn (w.map f) ↔ IsFirstReturn w := by
  have hpre : ∀ k, endpoint vEmpty ((w.map f).take k) = vEmpty ↔
      endpoint vEmpty (w.take k) = vEmpty := by
    intro k
    rw [← List.map_take, endpoint_map f hf, actV_eq_vEmpty]
  have hend : endpoint vEmpty (w.map f) = vEmpty ↔ endpoint vEmpty w = vEmpty := by
    rw [endpoint_map f hf, actV_eq_vEmpty]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun h => h1 (by rw [h]; rfl), (noRepeat_map f hf w).1 h2, hend.1 h3, fun k hk hk' h => ?_⟩
    exact h4 k hk (by rwa [List.length_map]) ((hpre k).2 h)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun h => h1 (List.map_eq_nil_iff.1 h), (noRepeat_map f hf w).2 h2, hend.2 h3,
      fun k hk hk' h => ?_⟩
    exact h4 k hk (by rwa [List.length_map] at hk') ((hpre k).1 h)

/-- **The twenty turns carry the same, step by step.** For every number `l` of steps, the first returns of
sign `-1` that leave along `i` and then along `j` are as many as those that leave along `0` and then
along `1`: an even relabelling carries the one onto the other. -/
theorem card_negReturns (e : ZMod 2) {i j : Fin 5} (hij : i ≠ j) (l : ℕ) :
    (negReturns e i j l).card = (negReturns e 0 1 l).card := by
  classical
  set f := relab i j with hfdef
  have hf : Function.Injective f := fun a b h => relab_injective i j a b h
  have hfs : Function.Surjective f := Finite.injective_iff_surjective.1 hf
  have hW : ∀ s x, relabW f (gU s * x) = gU (f s) * relabW f x := by
    intro s x
    rw [gU_mul_eq_lmul, gU_mul_eq_lmul, hfdef, relabW_lmul i j hij]
  have hsg : ∀ w, sgnW e (spell (w.map f)) = sgnW e (spell w) := fun w => by
    rw [spell_map f hW (relabW_one i j) w, hfdef, relabW_sgn e i j hij]
  obtain ⟨h0, h1⟩ := relab_zero_one i j hij
  have htake : ∀ w : List (Fin 5), (w.map f).take 2 = [i, j] ↔ w.take 2 = [0, 1] := by
    intro w
    have hl : [i, j] = [0, 1].map f := by simp [hfdef, h0, h1]
    rw [← List.map_take, hl]
    exact (List.map_injective_iff.2 hf).eq_iff
  symm
  apply Finset.card_bij (fun w _ => w.map f)
  · intro w hw
    simp only [negReturns, Finset.mem_filter, mem_FRset] at hw ⊢
    exact ⟨⟨by rw [List.length_map]; exact hw.1.1, (isFirstReturn_map f hf w).2 hw.1.2⟩,
      (htake w).2 hw.2.1, by rw [hsg]; exact hw.2.2⟩
  · intro a _ b _ h
    exact (List.map_injective_iff.2 hf) h
  · intro w hw
    obtain ⟨gi, hgi⟩ : ∃ gi : Fin 5 → Fin 5, ∀ x, f (gi x) = x :=
      ⟨Function.surjInv hfs, Function.surjInv_eq hfs⟩
    have hwv : (w.map gi).map f = w := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left fun x _ => hgi x
    refine ⟨w.map gi, ?_, hwv⟩
    simp only [negReturns, Finset.mem_filter, mem_FRset] at hw ⊢
    rw [← hwv] at hw
    refine ⟨⟨?_, (isFirstReturn_map f hf _).1 hw.1.2⟩, (htake _).1 hw.2.1, ?_⟩
    · rw [List.length_map] at hw
      exact hw.1.1
    · rw [← hsg]
      exact hw.2.2

/-- A first return has at least two steps, and its first two lines differ. -/
theorem firstTwo {w : List (Fin 5)} (hw : IsFirstReturn w) :
    ∃ a b rest, w = a :: b :: rest ∧ a ≠ b := by
  match w, hw with
  | [], hw => exact absurd rfl hw.1
  | [a], hw => exact absurd hw.2.2.1 (step_vEmpty_ne a)
  | a :: b :: rest, hw => exact ⟨a, b, rest, rfl, hw.2.1.1⟩

/-- The ordered pairs of distinct lines. -/
def turns : Finset (Fin 5 × Fin 5) := univ.filter fun p => p.1 ≠ p.2

theorem card_turns : turns.card = 20 := by decide +kernel

/-- The first returns of sign `-1`, sorted by their first two lines, fall into the twenty classes. -/
theorem card_allNegReturns (e : ZMod 2) (l : ℕ) :
    (allNegReturns e l).card = 20 * (negReturns e 0 1 l).card := by
  classical
  have hmaps : ((allNegReturns e l : Finset (List (Fin 5))) : Set (List (Fin 5))).MapsTo
      (fun w => (w.getD 0 0, w.getD 1 0)) (turns : Set (Fin 5 × Fin 5)) := by
    intro w hw
    rw [Finset.mem_coe, allNegReturns, Finset.mem_filter, mem_FRset] at hw
    obtain ⟨a, b, rest, rfl, hab⟩ := firstTwo hw.1.2
    simp [turns, hab]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ p ∈ turns, ((allNegReturns e l).filter fun w => (w.getD 0 0, w.getD 1 0) = p) =
      negReturns e p.1 p.2 l := by
    intro p _
    ext w
    simp only [allNegReturns, negReturns, Finset.mem_filter, mem_FRset]
    constructor
    · rintro ⟨⟨⟨hl, hfr⟩, hs⟩, hp⟩
      obtain ⟨a, b, rest, rfl, _⟩ := firstTwo hfr
      refine ⟨⟨hl, hfr⟩, ?_, hs⟩
      rw [← hp]
      rfl
    · rintro ⟨⟨hl, hfr⟩, ht, hs⟩
      obtain ⟨a, b, rest, rfl, _⟩ := firstTwo hfr
      refine ⟨⟨⟨hl, hfr⟩, hs⟩, ?_⟩
      have ht' : [a, b] = [p.1, p.2] := ht
      simp only [List.cons.injEq, and_true] at ht'
      show (a, b) = p
      rw [ht'.1, ht'.2]
  rw [Finset.sum_congr rfl (fun p hp => by rw [hfib p hp])]
  have hc : ∀ p ∈ turns, (negReturns e p.1 p.2 l).card = (negReturns e 0 1 l).card := by
    intro p hp
    exact card_negReturns e (Finset.mem_filter.1 hp).2 l
  rw [Finset.sum_congr rfl hc, Finset.sum_const, card_turns, smul_eq_mul]

/-- The sum of the signs over the first returns of `l` steps: those of sign `+1` less those of sign `-1`. -/
theorem sum_sgn_eq (e : ZMod 2) (l : ℕ) :
    ∑ w ∈ FRset l, sgnW e (spell w) = ((FRset l).card : ℤ) - 2 * (allNegReturns e l).card := by
  classical
  have h : ∀ x : U 5, sgnW e x = 1 - 2 * (if sgnW e x = -1 then 1 else 0) := by
    intro x
    unfold sgnW
    split_ifs with h1 h2 h2 <;> norm_num at *
  rw [Finset.sum_congr rfl (fun w _ => h (spell w)), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp [allNegReturns]

/-- The number of first returns of `l` steps from the coefficient of `F`. -/
theorem card_FRset_eq (l : ℕ) : ((FRset l).card : ℚ) = (5 / 4) * 4 ^ l * coeff l F := by
  rw [Recurrence.coeff_F_eq_sum]
  have hw : ∀ w ∈ FRset l, Recurrence.wordProb w = 4 / 5 * (1 / 4) ^ l := fun w hw => by
    obtain ⟨hl, hfr⟩ := mem_FRset.1 hw
    rw [Recurrence.wordProb_firstReturn hfr, hl]
  rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul]
  have h4 : (4 : ℚ) ^ l * (1 / 4) ^ l = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(FRset l).card : ℚ) * h4

/-- The signed sum over the first returns of `l` steps from the coefficient of `Φ`. -/
theorem coeff_Phi_eq_sum (e : ZMod 2) (l : ℕ) :
    coeff l (Phi e) = (4 / 5 : ℚ) * (1 / 4) ^ l * ∑ w ∈ FRset l, (sgnW e (spell w) : ℚ) := by
  rcases l with _ | _ | n
  · simp [FRset_zero, (coeff_Phi_low e).1]
  · simp [FRset_one, (coeff_Phi_low e).2.1]
  · rw [coeff_Phi_succ e (n + 1), sretW_eq_sum_sretLines e n, show n + 1 + 1 = n + 2 from rfl,
      ← sum_sgn_FRset e n]
    push_cast
    rw [one_div_pow]
    ring

/-- **The count of one turn**: `N_{ij}(l) = 4^l (f_l - φ_l)/32`. -/
theorem negReturns_count (e : ZMod 2) {i j : Fin 5} (hij : i ≠ j) (l : ℕ) :
    ((negReturns e i j l).card : ℚ) = 4 ^ l * (coeff l F - coeff l (Phi e)) / 32 := by
  have h20 : ((allNegReturns e l).card : ℚ) = 20 * (negReturns e 0 1 l).card := by
    exact_mod_cast card_allNegReturns e l
  have hs : (∑ w ∈ FRset l, (sgnW e (spell w) : ℚ)) =
      ((FRset l).card : ℚ) - 2 * (allNegReturns e l).card := by
    exact_mod_cast sum_sgn_eq e l
  have hF := card_FRset_eq l
  have hP := coeff_Phi_eq_sum e l
  rw [hs, hF, h20] at hP
  rw [card_negReturns e hij l]
  have h4 : (4 : ℚ) ^ l * (1 / 4) ^ l = 1 := by rw [← mul_pow]; norm_num
  linear_combination (4 ^ l / 32 : ℚ) * hP +
    ((coeff l F * 4 ^ l - 32 * (negReturns e 0 1 l).card) / 32) * h4

theorem returnFunction_series (e : ZMod 2) {u : ℝ} (hu : |u| ≤ 1 / 4) :
    HasSum (fun l => (((coeff l F : ℚ) : ℝ) - ((coeff l (Phi e) : ℚ) : ℝ)) * (4 * u) ^ l)
      (8 * returnFunction u) := by
  have hz : |4 * u| ≤ 21 / 20 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hF := Recurrence.hasSum_firstReturn hz
  have hz1 : ‖((4 * u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hc := Phi_value e hz1
  have hfun : (fun k => ((coeff k (Phi e) : ℚ) : ℂ) * ((4 * u : ℝ) : ℂ) ^ k) =
      fun k => ((((coeff k (Phi e) : ℚ) : ℝ) * (4 * u) ^ k : ℝ) : ℂ) := by
    funext k
    push_cast
    ring
  have hval : Problem.System.PhiC ((4 * u : ℝ) : ℂ) = ((Problem.System.Phiz (4 * u) : ℝ) : ℂ) := by
    simp only [Problem.System.PhiC, Problem.System.Phiz]
    push_cast
    ring
  rw [hfun, hval] at hc
  have hP := Complex.hasSum_ofReal.mp hc
  have hsum := hF.sub hP
  convert hsum using 1
  · funext l
    simp only [Recurrence.firstReturn]
    ring
  · rw [returnFunction]
    ring

/-- **The twenty turns carry the same.** At the weight `u` of every step (`|u| ≤ 1/4`), the first returns
of sign `-1` that leave along `i` and then along `j` weigh `a(u)/4`. -/
theorem hasSum_negReturns (e : ZMod 2) {i j : Fin 5} (hij : i ≠ j) {u : ℝ} (hu : |u| ≤ 1 / 4) :
    HasSum (fun l => ((negReturns e i j l).card : ℝ) * u ^ l) (returnFunction u / 4) := by
  have h := (returnFunction_series e hu).div_const 32
  convert h using 1
  · funext l
    have hc := negReturns_count e hij l
    have hc' : ((negReturns e i j l).card : ℝ) =
        4 ^ l * (((coeff l F : ℚ) : ℝ) - ((coeff l (Phi e) : ℚ) : ℝ)) / 32 := by
      exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) hc
    rw [hc', mul_pow]
    ring
  · ring

/-- At the weight `1/5` of a step: `1/224` for each of the twenty ordered pairs. -/
theorem negReturns_fifth (e : ZMod 2) {i j : Fin 5} (hij : i ≠ j) :
    HasSum (fun l => ((negReturns e i j l).card : ℝ) * (1 / 5) ^ l) (1 / 224) := by
  have h := hasSum_negReturns e hij (u := 1 / 5) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [returnFunction_fifth] at h
  convert h using 1
  norm_num

/-- All the first returns of sign `-1` together weigh `5 a(u)`. -/
theorem hasSum_allNegReturns (e : ZMod 2) {u : ℝ} (hu : |u| ≤ 1 / 4) :
    HasSum (fun l => ((allNegReturns e l).card : ℝ) * u ^ l) (5 * returnFunction u) := by
  have h := (hasSum_negReturns e (show (0 : Fin 5) ≠ 1 by decide) hu).mul_left 20
  convert h using 1
  · funext l
    rw [card_allNegReturns]
    push_cast
    ring
  · ring

/-- At the weight `1/5`: `5/56` together. -/
theorem allNegReturns_fifth (e : ZMod 2) :
    HasSum (fun l => ((allNegReturns e l).card : ℝ) * (1 / 5) ^ l) (5 / 56) := by
  have h := hasSum_allNegReturns e (u := 1 / 5) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [returnFunction_fifth] at h
  convert h using 1
  norm_num

/-- **`a(u)` is a quarter of the generating function of the first returns of sign `-1`**: with the
probability `(4/5) 4^{-l}` of a word of `l` lines, their series at `4u` is `4 a(u)`. -/
theorem hasSum_negProb (e : ZMod 2) {u : ℝ} (hu : |u| ≤ 1 / 4) :
    HasSum (fun l => ((∑ w ∈ allNegReturns e l, Recurrence.wordProb w : ℚ) : ℝ) * (4 * u) ^ l)
      (4 * returnFunction u) := by
  have h := (hasSum_allNegReturns e hu).mul_left (4 / 5)
  convert h using 1
  · funext l
    have hw : ∀ w ∈ allNegReturns e l, Recurrence.wordProb w = 4 / 5 * (1 / 4) ^ l := by
      intro w hw
      rw [allNegReturns, Finset.mem_filter, mem_FRset] at hw
      rw [Recurrence.wordProb_firstReturn hw.1.2, hw.1.1]
    rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, mul_pow]
    push_cast
    have h4 : (4 : ℝ) ^ l * (1 / 4) ^ l = 1 := by rw [← mul_pow]; norm_num
    linear_combination (4 / 5 * ((allNegReturns e l).card : ℝ) * u ^ l) * h4
  · ring

/-! ## 5. The response of a grade -/

/-- The response of the twenty turns: `R X = (a/4) Σ_{i ≠ j} (γ_j γ_i) X (γ_j γ_i)⁻¹`. -/
noncomputable def turnResponse (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a : ℝ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((a / 4 : ℝ) : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else (γ j * γ i) * X * (γ j * γ i)⁻¹

/-- **The response of a grade**: `R γ_S = ((5 - 2|S|)² - 5) (a/4) γ_S`. -/
theorem turnResponse_blade {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : Motion.Frame γ) (a : ℝ)
    (S : Finset (Fin 5)) :
    turnResponse γ a (blade γ S) =
      ((((5 - 2 * (S.card : ℝ)) ^ 2 - 5) * a / 4 : ℝ) : ℂ) • blade γ S := by
  have h : ∀ i j : Fin 5,
      (if i = j then 0 else (γ j * γ i) * blade γ S * (γ j * γ i)⁻¹) =
        (((if i = j then 0 else turnSign i j S : ℤ) : ℂ)) • blade γ S := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij, ite_eq_right hij, conj_blade hγ hij S, Int.cast_smul_eq_zsmul]
  simp only [turnResponse, h, ← Finset.sum_smul, smul_smul]
  congr 1
  have hs : ((∑ i : Fin 5, ∑ j : Fin 5, ((if i = j then 0 else turnSign i j S : ℤ) : ℂ))) =
      ((turnSum S : ℤ) : ℂ) := by
    simp only [turnSum, Int.cast_sum]
  rw [hs, turnSum_eq S]
  push_cast
  ring

/-- At `a = 1/56`: `5/56`, `-1/56`, `+1/56` on the three grades. -/
theorem turnResponse_grades {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : Motion.Frame γ) :
    turnResponse γ (1 / 56) (blade γ ∅) = ((5 / 56 : ℝ) : ℂ) • blade γ ∅ ∧
    (∀ S : Finset (Fin 5), S.card = 2 →
      turnResponse γ (1 / 56) (blade γ S) = ((-1 / 56 : ℝ) : ℂ) • blade γ S) ∧
    (∀ S : Finset (Fin 5), S.card = 4 →
      turnResponse γ (1 / 56) (blade γ S) = ((1 / 56 : ℝ) : ℂ) • blade γ S) := by
  refine ⟨?_, fun S hS => ?_, fun S hS => ?_⟩
  · rw [turnResponse_blade hγ, Finset.card_empty]
    norm_num
  · rw [turnResponse_blade hγ, hS]
    norm_num
  · rw [turnResponse_blade hγ, hS]
    norm_num

/-- The sets of `r` lines. -/
abbrev LineSets (r : ℕ) : Type := {S : Finset (Fin 5) // S.card = r}

theorem card_lineSets_two : Fintype.card (LineSets 2) = 10 := by decide +kernel

theorem card_lineSets_four : Fintype.card (LineSets 4) = 5 := by decide +kernel

/-- The matrix of the response on the products `γ_S` of the sets of `r` lines (`turnResponse_blade`). -/
def gradeMatrix (a : ℚ) (r : ℕ) : Matrix (LineSets r) (LineSets r) ℚ :=
  Matrix.diagonal fun S => (turnSum S.1 : ℚ) * a / 4

/-- The response in its matrix on a grade. -/
theorem turnResponse_gradeMatrix {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : Motion.Frame γ)
    (a : ℚ) (r : ℕ) (S : LineSets r) :
    turnResponse γ (a : ℝ) (blade γ S.1) = ∑ T : LineSets r, ((gradeMatrix a r T S : ℚ) : ℂ) • blade γ T.1 := by
  rw [Finset.sum_eq_single S]
  · rw [turnResponse_blade hγ, gradeMatrix, Matrix.diagonal_apply_eq, turnSum_eq S.1]
    congr 1
    push_cast
    ring
  · intro T _ hT
    rw [gradeMatrix, Matrix.diagonal_apply_ne _ hT]
    simp
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- The removal of the common component of a grade: `1 - J/n`. -/
def commonRemoved (r : ℕ) : Matrix (LineSets r) (LineSets r) ℚ :=
  1 - (1 / (Fintype.card (LineSets r) : ℚ)) • Matrix.of fun _ _ => 1

theorem commonRemoved_idem (r : ℕ) (hr : Fintype.card (LineSets r) ≠ 0) :
    commonRemoved r * commonRemoved r = commonRemoved r := by
  have hJ : (Matrix.of fun _ _ => (1 : ℚ) : Matrix (LineSets r) (LineSets r) ℚ) *
      Matrix.of (fun _ _ => 1) = (Fintype.card (LineSets r) : ℚ) • Matrix.of fun _ _ => 1 := by
    ext S T
    simp [Matrix.mul_apply]
  have hn : (Fintype.card (LineSets r) : ℚ) ≠ 0 := by exact_mod_cast hr
  simp only [commonRemoved, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hJ,
    smul_smul]
  rw [one_div_mul_cancel hn, one_smul, sub_self, smul_zero, sub_zero]

/-- The removal of the common component sends the common component (the constant) to zero. -/
theorem commonRemoved_const (r : ℕ) (hr : Fintype.card (LineSets r) ≠ 0) :
    commonRemoved r *ᵥ (fun _ => 1) = 0 := by
  have hn : (Fintype.card (LineSets r) : ℚ) ≠ 0 := by exact_mod_cast hr
  have key : ∀ S : LineSets r, ∑ T, commonRemoved r S T = 0 := by
    intro S
    simp only [commonRemoved, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_one_div_cancel hn, sub_self]
  funext S
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  exact key S

theorem trace_commonRemoved (r : ℕ) (hr : Fintype.card (LineSets r) ≠ 0) :
    (commonRemoved r).trace = Fintype.card (LineSets r) - 1 := by
  have hn : (Fintype.card (LineSets r) : ℚ) ≠ 0 := by exact_mod_cast hr
  have hJ : (Matrix.of fun _ _ => (1 : ℚ) : Matrix (LineSets r) (LineSets r) ℚ).trace =
      Fintype.card (LineSets r) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [commonRemoved, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hJ, smul_eq_mul,
    one_div_mul_cancel hn]

theorem gradeMatrix_eq (a : ℚ) (r : ℕ) :
    gradeMatrix a r = (((5 - 2 * (r : ℚ)) ^ 2 - 5) * a / 4) • (1 : Matrix (LineSets r) (LineSets r) ℚ) := by
  ext S T
  by_cases h : S = T
  · subst h
    rw [gradeMatrix, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, turnSum_eq S.1,
      S.2]
    push_cast
    ring
  · rw [gradeMatrix, Matrix.diagonal_apply_ne _ h, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero]

/-- **On the ten with their common component removed** (nine dimensions) the trace is `-9/56`. -/
theorem trace_ten : (gradeMatrix (1 / 56) 2 * commonRemoved 2).trace = -9 / 56 := by
  rw [gradeMatrix_eq, smul_mul_assoc, one_mul, Matrix.trace_smul,
    trace_commonRemoved 2 (by rw [card_lineSets_two]; norm_num), card_lineSets_two]
  norm_num

/-- **On the five with their common component removed** (four dimensions) the trace is `1/14`. -/
theorem trace_five : (gradeMatrix (1 / 56) 4 * commonRemoved 4).trace = 1 / 14 := by
  rw [gradeMatrix_eq, smul_mul_assoc, one_mul, Matrix.trace_smul,
    trace_commonRemoved 4 (by rw [card_lineSets_four]; norm_num), card_lineSets_four]
  norm_num

/-! ## 6. The ten as a graph -/

/-- The ten pairs of lines, in the order `01, 02, 03, 04, 12, 13, 14, 23, 24, 34`. -/
def tenPair : Fin 10 → Finset (Fin 5) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

/-- They are the ten sets of two lines, each once. -/
theorem tenPair_bij : (∀ a b : Fin 10, tenPair a = tenPair b → a = b) ∧ (∀ a, (tenPair a).card = 2) ∧
    ∀ S : Finset (Fin 5), S.card = 2 → ∃ a, tenPair a = S := by
  decide +kernel

/-- Two of the ten are joined when their pairs of lines are disjoint. -/
def tenAdj : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun a b => if Disjoint (tenPair a) (tenPair b) then 1 else 0

/-- Each of the ten has three neighbours. -/
theorem tenAdj_degree : ∀ a : Fin 10, ∑ b, tenAdj a b = 3 := by decide +kernel

/-- The Laplacian `L = 3 - A` of the ten. -/
def tenLaplacian : Matrix (Fin 10) (Fin 10) ℤ := 3 - tenAdj

/-- An eigenbasis: the constant; five alternating four-cycles of pairs (value `2`); four differences of
the stars of two lines (value `5`). -/
def tenP : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 1, 1, 1, 0, 0, 1, 1, 0, 0;
     1, 0, 0, 0, 1, 1, 1, 0, 1, 0;
     1, -1, 0, 0, -1, 0, 1, 0, 0, 1;
     1, 0, -1, -1, 0, -1, 0, -1, -1, -1;
     1, -1, -1, 0, -1, -1, 0, 1, 1, 0;
     1, 0, 0, -1, 1, 0, 0, 1, 0, 1;
     1, 0, 0, 0, 0, 1, -1, 0, -1, -1;
     1, 1, 0, 0, 0, 0, 0, 0, 1, 1;
     1, 0, 1, 0, 0, 0, -1, -1, 0, -1;
     1, 0, 0, 1, 0, 0, -1, -1, -1, 0]

/-- The values of the eigenbasis. -/
def tenEig : Fin 10 → ℕ := ![0, 2, 2, 2, 2, 2, 5, 5, 5, 5]

/-- An integer left inverse of `tenP` up to the factor `30`. -/
def tenQ : Matrix (Fin 10) (Fin 10) ℤ :=
  !![3, 3, 3, 3, 3, 3, 3, 3, 3, 3;
     5, -5, -5, 5, -5, -5, 5, 15, -5, -5;
     5, -5, 5, -5, -5, 5, -5, -5, 15, -5;
     5, 5, -5, -5, 5, -5, -5, -5, -5, 15;
     0, 10, -10, 0, 0, 10, -10, -10, 0, 10;
     -5, 5, 5, -5, -5, -5, 15, 5, -5, -5;
     6, 6, 6, 6, -4, -4, -4, -4, -4, -4;
     6, -4, -4, -4, 6, 6, 6, -4, -4, -4;
     -4, 6, -4, -4, 6, -4, -4, 6, 6, -4;
     -4, -4, 6, -4, -4, 6, -4, 6, -4, 6]

theorem tenLaplacian_mul_P :
    tenLaplacian * tenP = tenP * Matrix.diagonal (fun k => (tenEig k : ℤ)) := by
  decide +kernel

theorem tenQ_mul_P : tenQ * tenP = (30 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  decide +kernel

theorem det_tenP_ne_zero : tenP.det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det tenQ_mul_P
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at h1
  norm_num at h1

/-- **The Laplacian of the ten** has the values `0, 2, 5` with the multiplicities `1, 5, 4`. -/
theorem tenLaplacian_charpoly :
    tenLaplacian.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) ^ 5 *
      (Polynomial.X - Polynomial.C 5) ^ 4 := by
  rw [Matrix.charpoly_eq_of_mul_eq_mul det_tenP_ne_zero tenLaplacian_mul_P, Matrix.charpoly_diagonal]
  simp [Fin.prod_univ_succ, tenEig]
  ring

/-- The Laplacian of the ten over the reals. -/
noncomputable def tenLaplacianR : Matrix (Fin 10) (Fin 10) ℝ := (Int.castRingHom ℝ).mapMatrix tenLaplacian

/-- `x^L = exp(L ln x)` on the ten, with the matrix exponential. -/
noncomputable def tenPower (x : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  NormedSpace.exp (Real.log x • tenLaplacianR)

/-- The removal of the common component of the ten: `1 - J/10`. -/
noncomputable def tenRemoved : Matrix (Fin 10) (Fin 10) ℝ :=
  1 - (1 / 10 : ℝ) • Matrix.of fun _ _ => 1

theorem exp_pi_apply (v : Fin 10 → ℝ) (k : Fin 10) : NormedSpace.exp v k = Real.exp (v k) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin 10 => ℝ) k) (continuous_apply k) v

/-- **The trace of `x^L` on the nine**: with the common component removed, `5x² + 4x⁵`. -/
theorem trace_tenPower_nine {x : ℝ} (hx : 0 < x) :
    (tenPower x * tenRemoved).trace = 5 * x ^ 2 + 4 * x ^ 5 := by
  set Pr : Matrix (Fin 10) (Fin 10) ℝ := (Int.castRingHom ℝ).mapMatrix tenP with hPr
  have hdet : Pr.det ≠ 0 := by
    rw [hPr, ← RingHom.map_det, eq_intCast]
    exact Int.cast_ne_zero.2 det_tenP_ne_zero
  have hdetU : IsUnit Pr.det := isUnit_iff_ne_zero.2 hdet
  have hunit : IsUnit Pr := (Matrix.isUnit_iff_isUnit_det Pr).2 hdetU
  have hD : (Int.castRingHom ℝ).mapMatrix (Matrix.diagonal fun k => (tenEig k : ℤ)) =
      Matrix.diagonal fun k => (tenEig k : ℝ) := by
    rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    simp
  have hLP : tenLaplacianR * Pr = Pr * Matrix.diagonal (fun k => (tenEig k : ℝ)) := by
    rw [tenLaplacianR, hPr, ← map_mul, tenLaplacian_mul_P, map_mul, hD]
  have hL : tenLaplacianR = Pr * Matrix.diagonal (fun k => (tenEig k : ℝ)) * Pr⁻¹ := by
    rw [← hLP, Matrix.mul_nonsing_inv_cancel_right _ _ hdetU]
  have hd : Real.log x • Matrix.diagonal (fun k => (tenEig k : ℝ)) =
      Matrix.diagonal (fun k => Real.log x * (tenEig k : ℝ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [Matrix.diagonal_apply_ne _ hab]
  have hsmul : Real.log x • tenLaplacianR =
      Pr * Matrix.diagonal (fun k => Real.log x * (tenEig k : ℝ)) * Pr⁻¹ := by
    rw [hL, ← hd, Matrix.mul_smul, Matrix.smul_mul]
  have hexpv : NormedSpace.exp (fun k => Real.log x * (tenEig k : ℝ)) = fun k => x ^ tenEig k := by
    funext k
    rw [exp_pi_apply]
    show Real.exp (Real.log x * (tenEig k : ℝ)) = x ^ tenEig k
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hx]
  have hpow : tenPower x = Pr * Matrix.diagonal (fun k => x ^ tenEig k) * Pr⁻¹ := by
    rw [tenPower, hsmul, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hexpv]
  -- the constant vector is the first column of the eigenbasis
  have hcol0 : ∀ a, tenP a 0 = 1 := by decide +kernel
  have hcol : Pr *ᵥ Pi.single 0 1 = fun _ => 1 := by
    funext a
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hPr, hcol0]
  have hDe : Matrix.diagonal (fun k => x ^ tenEig k) *ᵥ (Pi.single 0 1 : Fin 10 → ℝ) = Pi.single 0 1 := by
    funext k
    rw [Matrix.mulVec_diagonal]
    by_cases hk : k = 0
    · subst hk
      simp [tenEig]
    · simp [hk]
  have hfix : tenPower x *ᵥ (fun _ => 1) = fun _ => 1 := by
    calc tenPower x *ᵥ (fun _ => 1)
        = (Pr * Matrix.diagonal (fun k => x ^ tenEig k) * Pr⁻¹) *ᵥ (Pr *ᵥ Pi.single 0 1) := by
          rw [hpow, hcol]
      _ = Pr *ᵥ (Matrix.diagonal (fun k => x ^ tenEig k) *ᵥ ((Pr⁻¹ * Pr) *ᵥ Pi.single 0 1)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Pr *ᵥ Pi.single 0 1 := by
          rw [Matrix.nonsing_inv_mul _ hdetU, Matrix.one_mulVec, hDe]
      _ = fun _ => 1 := hcol
  have htr : (tenPower x).trace = 1 + 5 * x ^ 2 + 4 * x ^ 5 := by
    rw [hpow, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hdetU, one_mul, Matrix.trace_diagonal]
    simp [Fin.sum_univ_succ, tenEig]
    ring
  have hJ : (tenPower x * Matrix.of fun _ _ => (1 : ℝ)).trace = 10 := by
    have h1 : ∀ a, ∑ b, tenPower x a b = 1 := fun a => by
      have := congrFun hfix a
      simpa [Matrix.mulVec, dotProduct] using this
    simp [Matrix.trace, Matrix.mul_apply, h1]
  rw [tenRemoved, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    htr, hJ, smul_eq_mul]
  ring

/-- At `x = a²`, `a = 5/38`: `5a⁴ + 4a¹⁰`. -/
theorem trace_tenPower_label :
    (tenPower ((5 / 38) ^ 2) * tenRemoved).trace = 5 * (5 / 38 : ℝ) ^ 4 + 4 * (5 / 38) ^ 10 := by
  rw [trace_tenPower_nine (x := (5 / 38) ^ 2) (by positivity)]
  ring

/-! ## 7. The clock on the ten -/

/-- `w = e^{-ν D/8}` for the separation `D` (in quarter steps) of a pair of marks. -/
noncomputable def clockWeight (ν : ℝ) (p : Fin 5 × Fin 5) : ℝ :=
  Real.exp (-(ν * Recurrence.separation p / 8))

/-- `M(ν) = (1/10) Σ w²` over the ten pairs. -/
noncomputable def clockMean (ν : ℝ) : ℝ :=
  (1 / 10) * ∑ p ∈ Recurrence.pairsLT, clockWeight ν p ^ 2

/-- The ten separations of the marks `0, 1, 2, 3, 19` add up to `80` quarter steps. -/
theorem sum_separations : ∑ p ∈ Recurrence.pairsLT, Recurrence.separation p = 80 := by
  decide +kernel

/-- **The clock on the ten**: the geometric mean of `w⁻²` over the ten is `e^{2ν}`. -/
theorem clock_geometric_mean (ν : ℝ) :
    (∏ p ∈ Recurrence.pairsLT, (clockWeight ν p)⁻¹ ^ 2) ^ ((1 : ℝ) / 10) = Real.exp (2 * ν) := by
  have hterm : ∀ p ∈ Recurrence.pairsLT, (clockWeight ν p)⁻¹ ^ 2 =
      Real.exp (ν * Recurrence.separation p / 4) := by
    intro p _
    rw [clockWeight, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Finset.prod_congr rfl hterm, ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
  have hs : (∑ p ∈ Recurrence.pairsLT, (Recurrence.separation p : ℝ)) = 80 := by
    exact_mod_cast sum_separations
  rw [hs, ← Real.exp_mul]
  congr 1
  ring

/-- `M(ν)` is the ten pair weights at the factor `e^{-ν/4}` per quarter step. -/
theorem clockMean_eq (ν : ℝ) :
    clockMean ν = RepeatedReturns.spanSum (Real.exp (-ν / 4)) / 10 := by
  have hterm : ∀ p : Fin 5 × Fin 5, clockWeight ν p ^ 2 = Real.exp (-ν / 4) ^ Recurrence.separation p := by
    intro p
    rw [clockWeight, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [clockMean, Finset.sum_congr rfl (fun p _ => hterm p),
    Recurrence.sum_pairs_eq_spans (fun t => Real.exp (-ν / 4) ^ t)]
  simp only [spans, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RepeatedReturns.spanSum]
  ring

/-- At the rate of a detection `ν = 9/4000`: the library's pair weights. -/
theorem clockMean_rate :
    clockMean (stepWeight : ℝ) = RepeatedReturns.spanSum (Real.exp (9 / 16000))⁻¹ / 10 := by
  rw [clockMean_eq, ← Real.exp_neg]
  congr 3
  rw [stepWeight]
  norm_num

theorem clockMean_bounds :
    (995519711045334849147 / 1000000000000000000000 : ℝ) ≤ clockMean (stepWeight : ℝ) ∧
      clockMean (stepWeight : ℝ) ≤ 995519711045334850100 / 1000000000000000000000 := by
  obtain ⟨h1, h2⟩ := RepeatedReturns.spanSum_minus_bounds
  rw [clockMean_rate]
  constructor <;> linarith

/-! ## 8. The two specified ratios -/

/-- The ratio specified for the turn that keeps the ten: `3⁵ e^{-9/56} M(ν)^{1/6}`, `ν = 9/4000`.
Specified, not derived: that this product is a ratio of rest energies is how it is chosen. -/
noncomputable def ratioTen : ℝ :=
  3 ^ 5 * Real.exp (-9 / 56) * clockMean (stepWeight : ℝ) ^ ((1 : ℝ) / 6)

/-- The ratio specified for the turn that also keeps the five: `3^{5/2} e^{1/14 + 2ν}`, `ν = 9/4000`.
Specified, not derived, as `ratioTen`. -/
noncomputable def ratioFive : ℝ :=
  3 ^ ((5 : ℝ) / 2) * Real.exp (1 / 14 + 2 * (stepWeight : ℝ))

/-- **The pieces of the first ratio**: one factor `√3` for each of the ten outcomes of the grade, the
exponential of the trace on the nine, and the clock. -/
theorem ratioTen_pieces :
    ratioTen = Real.sqrt 3 ^ (univ.filter fun T : Vtx => gradeOf vEmpty T = 2).card *
      Real.exp (((gradeMatrix (1 / 56) 2 * commonRemoved 2).trace : ℚ) : ℝ) *
        clockMean (stepWeight : ℝ) ^ ((1 : ℝ) / 6) := by
  rw [card_gradeTwo, trace_ten, ratioTen]
  have h3 : Real.sqrt 3 ^ 10 = 3 ^ 5 := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [h3]
  push_cast
  ring_nf

theorem rpow_five_halves : (3 : ℝ) ^ ((5 : ℝ) / 2) = Real.sqrt 3 ^ 5 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **The pieces of the second ratio**: one factor `√3` for each of the five outcomes of the grade, the
exponential of the trace on the four, and the geometric mean of the clock. -/
theorem ratioFive_pieces :
    ratioFive = Real.sqrt 3 ^ (univ.filter fun T : Vtx => gradeOf vEmpty T = 4).card *
      Real.exp (((gradeMatrix (1 / 56) 4 * commonRemoved 4).trace : ℚ) : ℝ) *
        (∏ p ∈ Recurrence.pairsLT, (clockWeight (stepWeight : ℝ) p)⁻¹ ^ 2) ^ ((1 : ℝ) / 10) := by
  rw [card_gradeFour, trace_five, clock_geometric_mean, ratioFive, rpow_five_halves, Real.exp_add]
  push_cast
  ring

theorem exp_nine_bounds :
    (1174349392478826 / 1000000000000000 : ℝ) ≤ Real.exp (9 / 56) ∧
      Real.exp (9 / 56) ≤ 1174349392478827 / 1000000000000000 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg (x := (9 / 56 : ℝ)) (by norm_num) 12
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := Real.exp_bound' (x := (9 / 56 : ℝ)) (by norm_num) (by norm_num) (n := 12) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

theorem clockMean_root_bounds :
    (9992518873878988 / 10000000000000000 : ℝ) ≤ clockMean (stepWeight : ℝ) ^ ((1 : ℝ) / 6) ∧
      clockMean (stepWeight : ℝ) ^ ((1 : ℝ) / 6) ≤ 9992518873878989 / 10000000000000000 := by
  obtain ⟨h1, h2⟩ := clockMean_bounds
  have hM0 : 0 ≤ clockMean (stepWeight : ℝ) := le_trans (by norm_num) h1
  have h6 : (1 : ℝ) / 6 = ((6 : ℕ) : ℝ)⁻¹ := by norm_num
  constructor
  · calc (9992518873878988 / 10000000000000000 : ℝ)
        = ((9992518873878988 / 10000000000000000 : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
          rw [h6, Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
      _ ≤ clockMean (stepWeight : ℝ) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) h1) (by norm_num)
  · calc clockMean (stepWeight : ℝ) ^ ((1 : ℝ) / 6)
        ≤ ((9992518873878989 / 10000000000000000 : ℝ) ^ 6) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow hM0 (le_trans h2 (by norm_num)) (by norm_num)
      _ = 9992518873878989 / 10000000000000000 := by
          rw [h6, Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]

/-- **The first ratio**: `206.768283945 < ratioTen < 206.768283946`. -/
theorem ratioTen_enclosure : (206.768283945 : ℝ) < ratioTen ∧ ratioTen < 206.768283946 := by
  obtain ⟨e1, e2⟩ := exp_nine_bounds
  obtain ⟨r1, r2⟩ := clockMean_root_bounds
  have hpos : 0 < Real.exp (9 / 56) := Real.exp_pos _
  have hE : Real.exp (-9 / 56) = (Real.exp (9 / 56))⁻¹ := by
    rw [← Real.exp_neg]
    norm_num
  have i1 : (1174349392478827 / 1000000000000000 : ℝ)⁻¹ ≤ (Real.exp (9 / 56))⁻¹ :=
    (inv_le_inv₀ (by norm_num) hpos).2 e2
  have i2 : (Real.exp (9 / 56))⁻¹ ≤ (1174349392478826 / 1000000000000000 : ℝ)⁻¹ :=
    (inv_le_inv₀ hpos (by norm_num)).2 e1
  have hM : 0 ≤ clockMean (stepWeight : ℝ) ^ ((1 : ℝ) / 6) := le_trans (by norm_num) r1
  rw [ratioTen, hE]
  constructor
  · calc (206.768283945 : ℝ)
        < 3 ^ 5 * (1174349392478827 / 1000000000000000 : ℝ)⁻¹ *
            (9992518873878988 / 10000000000000000) := by norm_num
      _ ≤ 3 ^ 5 * (Real.exp (9 / 56))⁻¹ * clockMean (stepWeight : ℝ) ^ ((1 : ℝ) / 6) := by
          gcongr
  · calc 3 ^ 5 * (Real.exp (9 / 56))⁻¹ * clockMean (stepWeight : ℝ) ^ ((1 : ℝ) / 6)
        ≤ 3 ^ 5 * (1174349392478826 / 1000000000000000 : ℝ)⁻¹ *
            (9992518873878989 / 10000000000000000) := by
          gcongr
      _ < 206.768283946 := by norm_num

theorem exp_five_bounds :
    (1078885508154376 / 1000000000000000 : ℝ) ≤ Real.exp (1063 / 14000) ∧
      Real.exp (1063 / 14000) ≤ 1078885508154377 / 1000000000000000 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg (x := (1063 / 14000 : ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := Real.exp_bound' (x := (1063 / 14000 : ℝ)) (by norm_num) (by norm_num) (n := 10)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

theorem sqrt_three_bounds :
    (1732050807568877 / 1000000000000000 : ℝ) ≤ Real.sqrt 3 ∧
      Real.sqrt 3 ≤ 1732050807568878 / 1000000000000000 := by
  constructor
  · calc (1732050807568877 / 1000000000000000 : ℝ)
        = Real.sqrt ((1732050807568877 / 1000000000000000 : ℝ) ^ 2) := by
          rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
  · calc Real.sqrt 3 ≤ Real.sqrt ((1732050807568878 / 1000000000000000 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num)
      _ = 1732050807568878 / 1000000000000000 := by rw [Real.sqrt_sq (by norm_num)]

/-- **The second ratio**: `16.81816064 < ratioFive < 16.81816065`. -/
theorem ratioFive_enclosure : (16.81816064 : ℝ) < ratioFive ∧ ratioFive < 16.81816065 := by
  obtain ⟨s1, s2⟩ := sqrt_three_bounds
  obtain ⟨e1, e2⟩ := exp_five_bounds
  have hexp : Real.exp (1 / 14 + 2 * (stepWeight : ℝ)) = Real.exp (1063 / 14000) := by
    rw [stepWeight]
    norm_num
  rw [ratioFive, rpow_five_halves, hexp]
  constructor
  · calc (16.81816064 : ℝ)
        < (1732050807568877 / 1000000000000000 : ℝ) ^ 5 * (1078885508154376 / 1000000000000000) := by
          norm_num
      _ ≤ Real.sqrt 3 ^ 5 * Real.exp (1063 / 14000) := by gcongr
  · calc Real.sqrt 3 ^ 5 * Real.exp (1063 / 14000)
        ≤ (1732050807568878 / 1000000000000000 : ℝ) ^ 5 * (1078885508154377 / 1000000000000000) := by
          gcongr
      _ < 16.81816065 := by norm_num

/-! ## 9. The elimination -/

/-- `P(q) = (3q + 2q² + q³ + q¹⁶ + q¹⁷ + q¹⁸ + q¹⁹)/10`. -/
noncomputable def clockPoly (q : ℝ) : ℝ :=
  (3 * q + 2 * q ^ 2 + q ^ 3 + q ^ 16 + q ^ 17 + q ^ 18 + q ^ 19) / 10

/-- The first ratio for the coefficients `κ` and `ν`: `x = 3⁵ e^{-9κ} P(e^{-ν/4})^{1/6}`. -/
noncomputable def tenRatio (κ ν : ℝ) : ℝ :=
  3 ^ 5 * Real.exp (-9 * κ) * clockPoly (Real.exp (-ν / 4)) ^ ((1 : ℝ) / 6)

/-- The second ratio for the coefficients `κ` and `ν`: `r = 3^{5/2} e^{4κ + 2ν}`. -/
noncomputable def fiveRatio (κ ν : ℝ) : ℝ := 3 ^ ((5 : ℝ) / 2) * Real.exp (4 * κ + 2 * ν)

theorem clockPoly_pos {q : ℝ} (hq : 0 < q) : 0 < clockPoly q := by
  unfold clockPoly
  positivity

theorem clockMean_eq_clockPoly (ν : ℝ) : clockMean ν = clockPoly (Real.exp (-ν / 4)) := by
  rw [clockMean_eq, RepeatedReturns.spanSum, clockPoly]

/-- The specified ratios are the two at `κ = 1/56` and `ν = 9/4000`. -/
theorem ratios_at_model :
    tenRatio (1 / 56) (stepWeight : ℝ) = ratioTen ∧ fiveRatio (1 / 56) (stepWeight : ℝ) = ratioFive := by
  constructor
  · rw [tenRatio, ratioTen, clockMean_eq_clockPoly]
    norm_num
  · rw [fiveRatio, ratioFive]
    norm_num

/-- **The elimination**: `P(q)/q¹⁰⁸ = (x⁴ r⁹/3^{85/2})^{3/2}` with `q = e^{-ν/4}`, for all `κ, ν`. -/
theorem elimination (κ ν : ℝ) :
    clockPoly (Real.exp (-ν / 4)) / Real.exp (-ν / 4) ^ 108 =
      (tenRatio κ ν ^ 4 * fiveRatio κ ν ^ 9 / 3 ^ ((85 : ℝ) / 2)) ^ ((3 : ℝ) / 2) := by
  have hq : 0 < Real.exp (-ν / 4) := Real.exp_pos _
  have hP : 0 < clockPoly (Real.exp (-ν / 4)) := clockPoly_pos hq
  have hx : 0 < tenRatio κ ν := by unfold tenRatio; positivity
  have hr : 0 < fiveRatio κ ν := by unfold fiveRatio; positivity
  have h3 : (0 : ℝ) < 3 ^ ((85 : ℝ) / 2) := by positivity
  have hR : 0 < tenRatio κ ν ^ 4 * fiveRatio κ ν ^ 9 / 3 ^ ((85 : ℝ) / 2) := by positivity
  have hL : 0 < clockPoly (Real.exp (-ν / 4)) / Real.exp (-ν / 4) ^ 108 := by positivity
  rw [← Real.exp_log hL, ← Real.exp_log (Real.rpow_pos_of_pos hR _)]
  congr 1
  have lx : Real.log (tenRatio κ ν) =
      5 * Real.log 3 + (-9 * κ) + (1 / 6) * Real.log (clockPoly (Real.exp (-ν / 4))) := by
    rw [tenRatio, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_rpow hP]
    push_cast
    ring
  have lr : Real.log (fiveRatio κ ν) = (5 / 2) * Real.log 3 + (4 * κ + 2 * ν) := by
    rw [fiveRatio, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num), Real.log_exp]
  rw [Real.log_rpow hR, Real.log_div (by positivity) h3.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, lx, lr, Real.log_rpow (by norm_num), Real.log_div hP.ne' (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem clockRatio_eq {q : ℝ} (hq : 0 < q) :
    clockPoly q / q ^ 108 = (3 * (q ^ 107)⁻¹ + 2 * (q ^ 106)⁻¹ + (q ^ 105)⁻¹ + (q ^ 92)⁻¹ + (q ^ 91)⁻¹ +
      (q ^ 90)⁻¹ + (q ^ 89)⁻¹) / 10 := by
  unfold clockPoly
  field_simp

/-- `q ↦ P(q)/q¹⁰⁸` decreases strictly on `q > 0`. -/
theorem clockRatio_strictAntiOn : StrictAntiOn (fun q => clockPoly q / q ^ 108) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  simp only
  rw [clockRatio_eq ha, clockRatio_eq hb]
  have h : ∀ n : ℕ, n ≠ 0 → (b ^ n)⁻¹ < (a ^ n)⁻¹ := fun n hn =>
    (inv_lt_inv₀ (pow_pos hb n) (pow_pos ha n)).2 (pow_lt_pow_left₀ hab ha.le hn)
  have h1 := h 107 (by norm_num)
  have h2 := h 106 (by norm_num)
  have h3 := h 105 (by norm_num)
  have h4 := h 92 (by norm_num)
  have h5 := h 91 (by norm_num)
  have h6 := h 90 (by norm_num)
  have h7 := h 89 (by norm_num)
  linarith

/-- `P(q)/q¹⁰⁸ → +∞` as `q → 0+`. -/
theorem clockRatio_tendsto_zero :
    Filter.Tendsto (fun q => clockPoly q / q ^ 108) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hlow : Filter.Tendsto (fun q : ℝ => (3 / 10) * (q⁻¹) ^ 107) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by norm_num : (107 : ℕ) ≠ 0)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
      (by norm_num)
  refine Filter.tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [Set.mem_Ioi] at hq
  rw [clockRatio_eq hq, inv_pow]
  have : 0 ≤ 2 * (q ^ 106)⁻¹ + (q ^ 105)⁻¹ + (q ^ 92)⁻¹ + (q ^ 91)⁻¹ + (q ^ 90)⁻¹ + (q ^ 89)⁻¹ := by
    positivity
  linarith

/-- `P(q)/q¹⁰⁸ → 0` as `q → ∞`. -/
theorem clockRatio_tendsto_atTop :
    Filter.Tendsto (fun q => clockPoly q / q ^ 108) Filter.atTop (nhds 0) := by
  have hi : ∀ n : ℕ, n ≠ 0 → Filter.Tendsto (fun q : ℝ => (q ^ n)⁻¹) Filter.atTop (nhds 0) :=
    fun n hn => tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop hn)
  have s0 := ((hi 107 (by norm_num)).const_mul 3).add ((hi 106 (by norm_num)).const_mul 2)
  have s1 := s0.add (hi 105 (by norm_num))
  have s2 := s1.add (hi 92 (by norm_num))
  have s3 := s2.add (hi 91 (by norm_num))
  have s4 := s3.add (hi 90 (by norm_num))
  have s5 := s4.add (hi 89 (by norm_num))
  have hsum := s5.div_const 10
  simp only [mul_zero, add_zero, zero_div] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with q hq
  rw [clockRatio_eq hq]

/-- **The two ratios determine `ν` and `κ`.** -/
theorem ratios_determine {κ ν κ' ν' : ℝ} (hx : tenRatio κ ν = tenRatio κ' ν')
    (hr : fiveRatio κ ν = fiveRatio κ' ν') : κ = κ' ∧ ν = ν' := by
  have h1 := elimination κ ν
  have h2 := elimination κ' ν'
  rw [hx, hr] at h1
  have hq : Real.exp (-ν / 4) = Real.exp (-ν' / 4) :=
    clockRatio_strictAntiOn.injOn (Real.exp_pos _) (Real.exp_pos _) (h1.trans h2.symm)
  have hν : ν = ν' := by
    have := Real.exp_injective hq
    linarith
  subst hν
  have h3 : (0 : ℝ) < 3 ^ ((5 : ℝ) / 2) := by positivity
  have h4 := Real.exp_injective (mul_left_cancel₀ h3.ne' hr)
  exact ⟨by linarith, rfl⟩

end ClosedDescription.Grades
