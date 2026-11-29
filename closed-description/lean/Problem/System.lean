import Mathlib
import Problem.Graph

/-!
# Problems 12 (b) and 13: the identities, the equation of the marks, the weights, `F` and `Φ` at `1`

Seat LC5. `B`, `Flag`, `Vtx` are those of `Problem.Graph` (Problem 7). For `m = 5`:
`F(z) = z⁴(1+z)/(16 − 8z − 3z² − 3z³)` and `Φ(z) = −z⁴/(16 + 3z²)` (Problem 11 (b)).

* 12 (b): `P12b_first` (the masses arriving at the ten two-sets), `P12b_second` (`s₃ = 1/13`),
  `P12b_third` (`(5 − z²)(15 + 3z²) = 72` when `z⁴ = 1`).
* 13, the equation of the five marks `0, 1, 2, 3, x`: `P13_marks` (exactly `x = 19`, `x = −16`),
  `P13_same_distances` (the two multisets of ten distances agree), `P13_reflection`.
* 13, the weights: `P13_weights_two` (`w₂` is the indicator of `(m', n) = (5, 10)`),
  `P13_weights_three` (`w₃` is the indicator of `(3, 8)`), `P13_o` (`o = 1/72`),
  `P13_A` (`A₂ = 9/250`, `A₃ = 1/72 = 8 (1/24)²`).
* `F_one`, `F_hasDerivAt_one` (`F'(1) = 16`), `Phi_one` (`Φ(1) = −1/19`).
-/

namespace Problem.System

open Problem.Graph

/-! ## Problem 12 (b) -/

/-- The fifty flags over the ten sets of size two. -/
def over2 : Finset Flag := Finset.univ.filter fun x => x.1.1.card = 2

/-- The number of `B`-moves from the fifty flags `over2` into the flags over `y`. -/
def arrive (y : Vtx) : ℕ := ∑ s : Fin 5, ∑ x ∈ over2, B (y, s) x

theorem card_over2 : over2.card = 50 := by decide +kernel

theorem card_two_sets : (Finset.univ.filter fun y : Vtx => y.1.card = 2).card = 10 := by
  decide +kernel

theorem arrive_eq : ∀ y : Vtx, y.1.card = 2 → arrive y = 12 := by decide +kernel

/-- After one step of `¼ B` from the uniform distribution on the fifty flags, the mass arriving at a
two-set `y` is `12/200`. -/
theorem mass_eq (y : Vtx) (hy : y.1.card = 2) :
    ∑ s : Fin 5, ∑ x ∈ over2, (1 / 4 : ℚ) * (B (y, s) x : ℚ) * (1 / 50) = 12 / 200 := by
  rw [show (12 / 200 : ℚ) = (arrive y : ℚ) / 200 by rw [arrive_eq y hy]; norm_num]
  simp only [arrive, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **Problem 12 (b)**, first identity. "`9/250 = 10 (12/200)²` is the sum of the squares of the
masses arriving at the ten sets of size two after one step of `¼ B` from the uniform distribution on
the fifty elements over them." -/
theorem P12b_first :
    ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
        (∑ s : Fin 5, ∑ x ∈ over2, (1 / 4 : ℚ) * (B (y, s) x : ℚ) * (1 / 50)) ^ 2 = 9 / 250 ∧
      (9 / 250 : ℚ) = 10 * (12 / 200) ^ 2 := by
  have h : ∀ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
      (∑ s : Fin 5, ∑ x ∈ over2, (1 / 4 : ℚ) * (B (y, s) x : ℚ) * (1 / 50)) ^ 2 =
        (12 / 200 : ℚ) ^ 2 := fun y hy => by
    rw [mass_eq y (Finset.mem_filter.1 hy).2]
  refine ⟨?_, by norm_num⟩
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_two_sets]
  norm_num

/-- `Φ(z) = −z⁴/(16 + 3z²)` over `ℂ` (`m = 5`). -/
noncomputable def PhiC (z : ℂ) : ℂ := -z ^ 4 / (16 + 3 * z ^ 2)

theorem neg_PhiC_cube (χ : ℂ) (hχ : χ ^ 2 = -1) : -PhiC (χ ^ 3) = 1 / 13 := by
  have h2 : (χ ^ 3) ^ 2 = -1 := by
    calc (χ ^ 3) ^ 2 = (χ ^ 2) ^ 3 := by ring
      _ = -1 := by rw [hχ]; norm_num
  have h4 : (χ ^ 3) ^ 4 = 1 := by
    calc (χ ^ 3) ^ 4 = ((χ ^ 3) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h2]; norm_num
  unfold PhiC
  rw [h4, h2]
  norm_num

/-- **Problem 12 (b)**, second identity: "`s₃ = −Φ(χ³) = 1/13` for `χ = ±i`". -/
theorem P12b_second (χ : ℂ) (hχ : χ = Complex.I ∨ χ = -Complex.I) : -PhiC (χ ^ 3) = 1 / 13 := by
  apply neg_PhiC_cube
  rcases hχ with rfl | rfl
  · exact Complex.I_sq
  · rw [neg_sq, Complex.I_sq]

/-- **Problem 12 (b)**, third identity: "`(5 − z²)(15 + 3z²) = 72` whenever `z⁴ = 1`". -/
theorem P12b_third (z : ℂ) (hz : z ^ 4 = 1) : (5 - z ^ 2) * (15 + 3 * z ^ 2) = 72 := by
  have h : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.1 h with h1 | h1
  · have h2 : z ^ 2 = 1 := by linear_combination h1
    rw [h2]
    norm_num
  · have h2 : z ^ 2 = -1 := by linear_combination h1
    rw [h2]
    norm_num

/-! ## Problem 13: the equation of the five marks -/

/-- The ten distances among the marks `0, 1, 2, 3, x`. -/
noncomputable def dists (x : ℝ) : Multiset ℝ :=
  ↑[|(0 : ℝ) - 1|, |(0 : ℝ) - 2|, |(0 : ℝ) - 3|, |(1 : ℝ) - 2|, |(1 : ℝ) - 3|, |(2 : ℝ) - 3|,
    |(0 : ℝ) - x|, |(1 : ℝ) - x|, |(2 : ℝ) - x|, |(3 : ℝ) - x|]

theorem dists_sum (x : ℝ) : (dists x).sum = 10 + (|x| + |x - 1| + |x - 2| + |x - 3|) := by
  have e1 : |(0 : ℝ) - x| = |x| := by rw [zero_sub, abs_neg]
  have e2 : |(1 : ℝ) - x| = |x - 1| := abs_sub_comm _ _
  have e3 : |(2 : ℝ) - x| = |x - 2| := abs_sub_comm _ _
  have e4 : |(3 : ℝ) - x| = |x - 3| := abs_sub_comm _ _
  simp only [dists, Multiset.sum_coe, List.sum_cons, List.sum_nil, e1, e2, e3, e4]
  norm_num
  ring

/-- **Problem 13**, the equation of the five marks: `(1/10) ∑_{d ∈ 𝒟(x)} d = N/2` with `N = 16`
has exactly the two real solutions `x = 19` and `x = −16`. -/
theorem P13_marks (x : ℝ) : (dists x).sum / 10 = 16 / 2 ↔ x = 19 ∨ x = -16 := by
  rw [dists_sum]
  constructor
  · intro h
    have h' : |x| + |x - 1| + |x - 2| + |x - 3| = 70 := by linarith
    rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases (x - 1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases abs_cases (x - 2) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rcases abs_cases (x - 3) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
    rw [h1, h2, h3, h4] at h' <;>
    first
    | (left; linarith)
    | (right; linarith)
    | (exfalso; linarith)
  · rintro (rfl | rfl) <;> norm_num [abs_of_nonneg]

/-- The two solutions are exchanged by `x ↦ 3 − x`. -/
theorem P13_reflection : (3 : ℝ) - 19 = -16 ∧ (3 : ℝ) - (-16) = 19 := by norm_num

/-- **Problem 13**: the two solutions give the same ten distances (as a multiset). -/
theorem P13_same_distances : dists 19 = dists (-16) := by
  have a1 : |(0 : ℝ) - 19| = 19 := by norm_num
  have a2 : |(1 : ℝ) - 19| = 18 := by norm_num [abs_of_nonpos]
  have a3 : |(2 : ℝ) - 19| = 17 := by norm_num [abs_of_nonpos]
  have a4 : |(3 : ℝ) - 19| = 16 := by norm_num [abs_of_nonpos]
  have b1 : |(0 : ℝ) - -16| = 16 := by norm_num
  have b2 : |(1 : ℝ) - -16| = 17 := by norm_num
  have b3 : |(2 : ℝ) - -16| = 18 := by norm_num
  have b4 : |(3 : ℝ) - -16| = 19 := by norm_num
  simp only [dists, a1, a2, a3, a4, b1, b2, b3, b4]
  rw [Multiset.coe_eq_coe]
  exact List.Perm.append_left
    [|(0 : ℝ) - 1|, |(0 : ℝ) - 2|, |(0 : ℝ) - 3|, |(1 : ℝ) - 2|, |(1 : ℝ) - 3|, |(2 : ℝ) - 3|]
    (List.reverse_perm [(16 : ℝ), 17, 18, 19])

/-! ## Problem 13: the selection of the weights among the 25 candidates -/

/-- The five values of `n`: `1, 3, 6, 8, 10`. -/
def nn : Fin 5 → ℝ := ![1, 3, 6, 8, 10]

/-- `a_j = (1 − 2/m')² / n` for the candidate `j = (m' − 1, index of n)`. -/
noncomputable def aw (j : Fin 5 × Fin 5) : ℝ := (1 - 2 / ((j.1.val : ℝ) + 1)) ^ 2 / nn j.2

theorem aw_eq_f_iff : ∀ j : Fin 5 × Fin 5, aw j = 9 / 250 ↔ j = (4, 4) := by
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> norm_num [aw, nn]

theorem aw_eq_o_iff : ∀ j : Fin 5 × Fin 5, aw j = 1 / 72 ↔ j = (2, 3) := by
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> norm_num [aw, nn]

theorem weights_select (f : ℝ) (j0 : Fin 5 × Fin 5) (hf : ∀ j, aw j = f ↔ j = j0)
    (w : Fin 5 × Fin 5 → ℝ) (hsum : ∑ j, w j = 1) (hw : ∀ j, (aw j - f) * w j = 0) :
    w = fun j => if j = j0 then 1 else 0 := by
  have hz : ∀ j, j ≠ j0 → w j = 0 := fun j hj =>
    (mul_eq_zero.1 (hw j)).resolve_left (sub_ne_zero.2 (fun h => hj ((hf j).1 h)))
  have h0 : w j0 = 1 := by
    rw [← hsum, Finset.sum_eq_single j0 (fun j _ hj => hz j hj)
      (fun h => absurd (Finset.mem_univ j0) h)]
  funext j
  by_cases hj : j = j0
  · subst hj
    simp [h0]
  · simp [hj, hz j hj]

/-- **Problem 13**: `∑_j w_{2j} = 1` and `(a_j − f) w_{2j} = 0` with `f = 9/250` select the candidate
`(m', n) = (5, 10)`. -/
theorem P13_weights_two (w : Fin 5 × Fin 5 → ℝ) (hsum : ∑ j, w j = 1)
    (hw : ∀ j, (aw j - 9 / 250) * w j = 0) : w = fun j => if j = (4, 4) then 1 else 0 :=
  weights_select _ _ aw_eq_f_iff w hsum hw

/-- `6 (1 − s₃) o = s₃` with `s₃ = 1/13` gives `o = 1/72`. -/
theorem P13_o (o : ℝ) : 6 * (1 - 1 / 13) * o = 1 / 13 ↔ o = 1 / 72 := by
  constructor
  · intro h
    linarith
  · rintro rfl
    norm_num

/-- **Problem 13**: `∑_j w_{3j} = 1` and `(a_j − o) w_{3j} = 0` with `o = 1/72` select the candidate
`(m', n) = (3, 8)`. -/
theorem P13_weights_three (w : Fin 5 × Fin 5 → ℝ) (hsum : ∑ j, w j = 1)
    (hw : ∀ j, (aw j - 1 / 72) * w j = 0) : w = fun j => if j = (2, 3) then 1 else 0 :=
  weights_select _ _ aw_eq_o_iff w hsum hw

/-- With the selected weights: `A₂ = 9/250`, `A₃ = 1/72 = 8 (1/24)²`. -/
theorem P13_A :
    ∑ j, aw j * (if j = ((4, 4) : Fin 5 × Fin 5) then 1 else 0) = 9 / 250 ∧
    ∑ j, aw j * (if j = ((2, 3) : Fin 5 × Fin 5) then 1 else 0) = 1 / 72 ∧
    (1 / 72 : ℝ) = 8 * (1 / 24) ^ 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (aw_eq_f_iff (4, 4)).2 rfl
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (aw_eq_o_iff (2, 3)).2 rfl

/-! ## `F` and `Φ` at `1` (`m = 5`) -/

/-- `F(z) = z⁴(1 + z)/(16 − 8z − 3z² − 3z³)`. -/
noncomputable def Fz (z : ℝ) : ℝ := z ^ 4 * (1 + z) / (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3)

/-- `Φ(z) = −z⁴/(16 + 3z²)`. -/
noncomputable def Phiz (z : ℝ) : ℝ := -z ^ 4 / (16 + 3 * z ^ 2)

theorem F_one : Fz 1 = 1 := by norm_num [Fz]

theorem Phi_one : Phiz 1 = -1 / 19 := by norm_num [Phiz]

/-- `F'(1) = 16`. -/
theorem F_hasDerivAt_one : HasDerivAt Fz 16 1 := by
  have hFz : Fz = fun z : ℝ => (z ^ 4 + z ^ 5) / (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) := by
    funext z
    unfold Fz
    ring
  have hN : HasDerivAt (fun z : ℝ => z ^ 4 + z ^ 5) 9 1 := by
    have h := (hasDerivAt_pow 4 (1 : ℝ)).add (hasDerivAt_pow 5 (1 : ℝ))
    convert h using 1
    norm_num
  have hD : HasDerivAt (fun z : ℝ => 16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) (-23) 1 := by
    have h := (((hasDerivAt_const (1 : ℝ) (16 : ℝ)).sub ((hasDerivAt_id' (1 : ℝ)).const_mul 8)).sub
      ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3)).sub ((hasDerivAt_pow 3 (1 : ℝ)).const_mul 3)
    convert h using 1
    norm_num
  rw [hFz]
  convert hN.div hD (by norm_num) using 1
  norm_num

theorem F_deriv_one : deriv Fz 1 = 16 := F_hasDerivAt_one.deriv

end Problem.System
