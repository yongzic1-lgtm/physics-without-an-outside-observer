import Mathlib
import ClosedDescription.Field.Propagation
import ClosedDescription.Field.StaticField
import ClosedDescription.Field.FarField

/-!
# The paths along the lines and the field on the points

On the transverse graph every vertex has five lines, and the step along a line, taken twice, comes back
(`Propagation.tStep_tStep`). A unit source at the vertex `x₀` is spread equally over its five lines; every later
change of line has four exits, each with the weight `z/4`: a path never takes a line twice in succession.
`passage z x₀ r x s` is the weight of the paths of `r + 1` lines from `x₀` whose last line `s` is taken out of `x`;
it lies between `0` and `z^r/5` (`passage_bounds`). For `0 ≤ z < 1` the sums over the number of lines converge:
`outflow z x₀ x s` is what passes out of `x` along `s`, `arrivals z x₀ x` what arrives at `x`, and

  `f(x, s) = [x = x₀]/5 + (z/4) (a(x) - f(step_s x, s))`          (`balance`).

Eliminating the passages leaves one equation on the points: `φ = z (4 [x = x₀] + 5 z a)/(16 - z²)` solves the
source equation `(5 - s) φ - Σ_t φ(step_t ·) = [· = x₀]` with `s = 5 - 4/z - z < 0`, and it is bounded, so it is the
field of the source (`pathField_equation`, `pathField_bounded`, `pathField_eq_neumann`). Hence

  `a = (16 - z²)/(5 z²) φ - 4/(5 z) [x = x₀]`          (`arrivals_eq`),

and the passage along a line and the passage back differ by `(4 + z)/(5 z)` times the difference of the field
(`outflow_sub`).

At `z = 1` the weights are `1/5` and `1/4`; every passage at `z` is `z^r` times the passage at `1`
(`passage_eq_pow`), and none is negative. The fields of the source equation tend to the static field of the source
as `s → 0` from below (`tendsto_neumann_from`), and a series of terms that are not negative whose power series
tends to `L` as `z → 1` from below sums to `L` (`hasSum_of_tendsto_powerSeries`). So the sum over the paths that
never take a line twice in succession is three times the static field, less `4/5` at the source itself
(`hasSum_arrivals`), and far from a source at the origin `|y|` times it tends to `3/(4π)` (`arrivals_far`). At the
source the sum is below three times the field, and after one line no path is at the source (`arrivals_at_source`,
`passage_one_source`). `paths_and_field` states the relation at `z < 1`, the sum at `z = 1` and its far field.

Thing: the paths along the lines of the graph across the common displacement that never take a line twice in
succession.
Unknown: what arrives at a vertex, against the field of the source equation.
Uses: `Propagation` (`TVtx`, `tStep`, `tStep_tStep`, `nbrSum`, `neumann`, `neumann_solves`, `neumann_bound`,
`bounded_solution_unique`, `neumann_comp`); `StaticField` (`origin`, `unitSource`, `unitSource_apply`,
`OneParity`, `staticField`, `fin2_cases`, `tStep_sheet_zero`, `tStep_sheet_one`, `tendsto_neumann`); `FarField`
(`symbol_lower_pos`, `symbol_lower`, `staticField_far_uniform`, `fieldFrom`, `fieldFrom_origin`, `carry`,
`carry_origin`, `carry_injective`, `carry_surjective`, `carry_tStep`, `fieldFrom_carry`); Mathlib.
Gives: `passage`, `passage_bounds` (1); `outflow`, `arrivals`, `summable_passage`, `summable_arrivals`, `balance`
(2); `pathField`, `pathField_equation`, `pathField_bounded`, `pathField_eq_neumann` (3); `arrivals_eq` (4);
`outflow_sub` (5); `hasSum_arrivals` (6); `arrivals_far` (7); `arrivals_at_source`, `passage_one_source` (8);
`paths_and_field` (9).
-/

namespace ClosedDescription.PathsAndField

noncomputable section

/-! ## 1. The passages -/

/-- **The passages**: `passage z x₀ r x s` is the weight of the paths of `r + 1` lines from `x₀` whose last line
`s` is taken out of `x`; the line before it, another one, came into `x`. The first line has the weight `1/5`, every
later one `z/4`. -/
def passage (z : ℝ) (x₀ : Propagation.TVtx) : ℕ → Propagation.TVtx → Fin 5 → ℝ
  | 0, x, _ => if x = x₀ then 1 / 5 else 0
  | r + 1, x, t => z / 4 * ∑ s ∈ Finset.univ.erase t, passage z x₀ r (Propagation.tStep s x) s

theorem passage_zero (z : ℝ) (x₀ x : Propagation.TVtx) (s : Fin 5) :
    passage z x₀ 0 x s = if x = x₀ then 1 / 5 else 0 := rfl

theorem passage_succ (z : ℝ) (x₀ : Propagation.TVtx) (r : ℕ) (x : Propagation.TVtx) (t : Fin 5) :
    passage z x₀ (r + 1) x t =
      z / 4 * ∑ s ∈ Finset.univ.erase t, passage z x₀ r (Propagation.tStep s x) s := rfl

/-- **The bound of the passages**: for `0 ≤ z`, `0 ≤ passage z x₀ r x s ≤ z^r/5`. -/
theorem passage_bounds {z : ℝ} (hz : 0 ≤ z) (x₀ : Propagation.TVtx) (r : ℕ) (x : Propagation.TVtx)
    (s : Fin 5) : 0 ≤ passage z x₀ r x s ∧ passage z x₀ r x s ≤ z ^ r / 5 := by
  induction r generalizing x s with
  | zero =>
    rw [passage_zero, pow_zero]
    split_ifs <;> norm_num
  | succ r ih =>
    rw [passage_succ]
    have hcard : ((Finset.univ : Finset (Fin 5)).erase s).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    have hz4 : 0 ≤ z / 4 := div_nonneg hz (by norm_num)
    constructor
    · exact mul_nonneg hz4 (Finset.sum_nonneg fun t _ => (ih _ t).1)
    · calc z / 4 * ∑ t ∈ Finset.univ.erase s, passage z x₀ r (Propagation.tStep t x) t
          ≤ z / 4 * ∑ _t ∈ Finset.univ.erase s, z ^ r / 5 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => (ih _ t).2) hz4
        _ = z ^ (r + 1) / 5 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
            push_cast
            ring

/-- **Every passage is `z^r` times the passage at `z = 1`.** -/
theorem passage_eq_pow (z : ℝ) (x₀ : Propagation.TVtx) (r : ℕ) (x : Propagation.TVtx) (s : Fin 5) :
    passage z x₀ r x s = z ^ r * passage 1 x₀ r x s := by
  induction r generalizing x s with
  | zero => rw [passage_zero, passage_zero, pow_zero, one_mul]
  | succ r ih =>
    rw [passage_succ, passage_succ, pow_succ]
    simp only [ih]
    rw [← Finset.mul_sum]
    ring

/-! ## 2. The sums over the number of lines and the balance -/

/-- **What passes out of `x` along `s`**: the sum over the number of lines. -/
def outflow (z : ℝ) (x₀ x : Propagation.TVtx) (s : Fin 5) : ℝ := ∑' r : ℕ, passage z x₀ r x s

/-- **What arrives at `x`**: along `s`, out of `step_s x`. -/
def arrivals (z : ℝ) (x₀ x : Propagation.TVtx) : ℝ :=
  ∑' r : ℕ, ∑ s, passage z x₀ r (Propagation.tStep s x) s

/-- The geometric bound of the passages. -/
theorem hasSum_geometric_fifth {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun r : ℕ => z ^ r / 5) ((1 - z)⁻¹ / 5) :=
  (hasSum_geometric_of_lt_one hz0 hz1).div_const 5

/-- **For `0 ≤ z < 1` the sum over the number of lines converges.** -/
theorem summable_passage {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) (s : Fin 5) :
    Summable fun r : ℕ => passage z x₀ r x s :=
  Summable.of_nonneg_of_le (fun r => (passage_bounds hz0 x₀ r x s).1)
    (fun r => (passage_bounds hz0 x₀ r x s).2) (hasSum_geometric_fifth hz0 hz1).summable

/-- **For `0 ≤ z < 1` the sum of what arrives converges.** -/
theorem summable_arrivals {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) :
    Summable fun r : ℕ => ∑ s, passage z x₀ r (Propagation.tStep s x) s :=
  summable_sum fun s _ => summable_passage hz0 hz1 x₀ (Propagation.tStep s x) s

/-- What arrives at `x` is the sum of what passes along the five lines into `x`. -/
theorem arrivals_eq_sum {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) :
    arrivals z x₀ x = ∑ s, outflow z x₀ (Propagation.tStep s x) s := by
  unfold arrivals outflow
  exact Summable.tsum_finsetSum fun s _ => summable_passage hz0 hz1 x₀ (Propagation.tStep s x) s

/-- **The balance of the passages**: `f(x, s) = [x = x₀]/5 + (z/4) (a(x) - f(step_s x, s))`. -/
theorem balance {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) (s : Fin 5) :
    outflow z x₀ x s = (if x = x₀ then 1 / 5 else 0) +
      z / 4 * (arrivals z x₀ x - outflow z x₀ (Propagation.tStep s x) s) := by
  have hsum := summable_passage hz0 hz1 x₀ x s
  have h0 : outflow z x₀ x s = passage z x₀ 0 x s + ∑' r : ℕ, passage z x₀ (r + 1) x s :=
    hsum.tsum_eq_zero_add
  have h1 : ∑' r : ℕ, passage z x₀ (r + 1) x s =
      z / 4 * ∑ t ∈ Finset.univ.erase s, outflow z x₀ (Propagation.tStep t x) t := by
    calc ∑' r : ℕ, passage z x₀ (r + 1) x s
        = ∑' r : ℕ, z / 4 * ∑ t ∈ Finset.univ.erase s, passage z x₀ r (Propagation.tStep t x) t :=
          tsum_congr fun r => passage_succ z x₀ r x s
      _ = z / 4 * ∑' r : ℕ, ∑ t ∈ Finset.univ.erase s, passage z x₀ r (Propagation.tStep t x) t :=
          tsum_mul_left
      _ = z / 4 * ∑ t ∈ Finset.univ.erase s, outflow z x₀ (Propagation.tStep t x) t := by
          rw [Summable.tsum_finsetSum fun t _ => summable_passage hz0 hz1 x₀ (Propagation.tStep t x) t]
          rfl
  rw [h0, passage_zero, h1, Finset.sum_erase_eq_sub (Finset.mem_univ s), ← arrivals_eq_sum hz0 hz1]

/-! ## 3. The field of the passages -/

/-- `s = 5 - 4/z - z` is negative for `0 < z < 1`. -/
theorem level_lt_zero {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 5 - 4 / z - z < 0 := by
  have h : (5 - 4 / z - z) * z = -((1 - z) * (4 - z)) := by
    rw [sub_mul, sub_mul, div_mul_cancel₀ (4 : ℝ) hz0.ne']
    ring
  have h2 : 0 < (1 - z) * (4 - z) := mul_pos (by linarith) (by linarith)
  by_contra hc
  have : 0 ≤ (5 - 4 / z - z) * z := mul_nonneg (not_lt.1 hc) hz0.le
  linarith

/-- `16 - z²` is positive for `0 < z < 1`. -/
theorem sixteen_sub_sq_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < 16 - z ^ 2 := by
  have h := pow_le_one₀ (n := 2) hz0.le hz1.le
  linarith

theorem ite_fifth (p : Prop) [Decidable p] : (if p then (1 : ℝ) / 5 else 0) = (if p then 1 else 0) / 5 := by
  split_ifs <;> norm_num

/-- **What leaves `x` along its five lines**: `Σ_s f(x, s) = [x = x₀] + z a(x)`. -/
theorem sum_outflow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) :
    ∑ s, outflow z x₀ x s = (if x = x₀ then 1 else 0) + z * arrivals z x₀ x := by
  rw [Finset.sum_congr rfl fun s _ => balance hz0 hz1 x₀ x s, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← arrivals_eq_sum hz0 hz1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ite_fifth]
  push_cast
  ring

/-- **A line and its way back**: `(20 - 5z) (f(x, s) - f(step_s x, s)) = 4 (b x - b y) + 5z (a x - a y)` with
`y = step_s x`. -/
theorem outflow_sub_aux {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) (s : Fin 5) :
    (20 - 5 * z) * (outflow z x₀ x s - outflow z x₀ (Propagation.tStep s x) s) =
      4 * ((if x = x₀ then 1 else 0) - (if Propagation.tStep s x = x₀ then 1 else 0)) +
        5 * z * (arrivals z x₀ x - arrivals z x₀ (Propagation.tStep s x)) := by
  have h1 := balance hz0 hz1 x₀ x s
  have h2 := balance hz0 hz1 x₀ (Propagation.tStep s x) s
  rw [Propagation.tStep_tStep, ite_fifth] at h2
  rw [ite_fifth] at h1
  linear_combination 20 * h1 - 20 * h2

/-- **What the five neighbours receive**:
`Σ_s (4 b(step_s x) + 5 z a(step_s x)) = 20 a(x) + 5 z (b(x) + z a(x))`. -/
theorem sum_neighbours {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) :
    ∑ s, (4 * (if Propagation.tStep s x = x₀ then (1 : ℝ) else 0) +
        5 * z * arrivals z x₀ (Propagation.tStep s x)) =
      20 * arrivals z x₀ x + 5 * z * ((if x = x₀ then 1 else 0) + z * arrivals z x₀ x) := by
  have h : ∀ s, 4 * (if Propagation.tStep s x = x₀ then (1 : ℝ) else 0) +
      5 * z * arrivals z x₀ (Propagation.tStep s x) =
      20 * outflow z x₀ (Propagation.tStep s x) s + 5 * z * outflow z x₀ x s := by
    intro s
    have h2 := balance hz0 hz1 x₀ (Propagation.tStep s x) s
    rw [Propagation.tStep_tStep, ite_fifth] at h2
    linear_combination (-20) * h2
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← arrivals_eq_sum hz0 hz1, sum_outflow hz0 hz1]

/-- **The field of the passages**: `φ = z (4 [x = x₀] + 5 z a)/(16 - z²)`. -/
def pathField (z : ℝ) (x₀ x : Propagation.TVtx) : ℝ :=
  z * (4 * (if x = x₀ then 1 else 0) + 5 * z * arrivals z x₀ x) / (16 - z ^ 2)

/-- **The field of the passages solves the source equation** `(5 - s) φ - Σ_t φ(step_t ·) = [· = x₀]`,
`s = 5 - 4/z - z`. -/
theorem pathField_equation {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) :
    (5 - (5 - 4 / z - z)) * pathField z x₀ x - Propagation.nbrSum Propagation.tStep (pathField z x₀) x =
      if x = x₀ then 1 else 0 := by
  have hz : z ≠ 0 := hz0.ne'
  have h16 : (16 : ℝ) - z ^ 2 ≠ 0 := (sixteen_sub_sq_pos hz0 hz1).ne'
  have hsum : Propagation.nbrSum Propagation.tStep (pathField z x₀) x =
      z * (∑ s, (4 * (if Propagation.tStep s x = x₀ then (1 : ℝ) else 0) +
        5 * z * arrivals z x₀ (Propagation.tStep s x))) / (16 - z ^ 2) := by
    simp only [Propagation.nbrSum, pathField]
    rw [Finset.mul_sum, Finset.sum_div]
  rw [hsum, sum_neighbours hz0.le hz1]
  simp only [pathField]
  generalize (if x = x₀ then (1 : ℝ) else 0) = B
  generalize arrivals z x₀ x = A
  field_simp
  ring

/-- What passes out along a line lies between `0` and `(1 - z)⁻¹/5`. -/
theorem outflow_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) (s : Fin 5) :
    0 ≤ outflow z x₀ x s ∧ outflow z x₀ x s ≤ (1 - z)⁻¹ / 5 := by
  have hg := hasSum_geometric_fifth hz0 hz1
  refine ⟨tsum_nonneg fun r => (passage_bounds hz0 x₀ r x s).1, ?_⟩
  calc outflow z x₀ x s ≤ ∑' r : ℕ, z ^ r / 5 :=
        Summable.tsum_le_tsum (fun r => (passage_bounds hz0 x₀ r x s).2)
          (summable_passage hz0 hz1 x₀ x s) hg.summable
    _ = (1 - z)⁻¹ / 5 := hg.tsum_eq

/-- What arrives lies between `0` and `(1 - z)⁻¹`. -/
theorem arrivals_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) :
    0 ≤ arrivals z x₀ x ∧ arrivals z x₀ x ≤ (1 - z)⁻¹ := by
  rw [arrivals_eq_sum hz0 hz1]
  constructor
  · exact Finset.sum_nonneg fun s _ => (outflow_bounds hz0 hz1 x₀ _ s).1
  · calc ∑ s, outflow z x₀ (Propagation.tStep s x) s ≤ ∑ _s : Fin 5, (1 - z)⁻¹ / 5 :=
          Finset.sum_le_sum fun s _ => (outflow_bounds hz0 hz1 x₀ _ s).2
      _ = (1 - z)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

/-- **The field of the passages is bounded.** -/
theorem pathField_bounded {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) :
    |pathField z x₀ x| ≤ z * (4 + 5 * z * (1 - z)⁻¹) / (16 - z ^ 2) := by
  obtain ⟨hA0, hA1⟩ := arrivals_bounds hz0.le hz1 x₀ x
  have h16 := sixteen_sub_sq_pos hz0 hz1
  have hB0 : (0 : ℝ) ≤ if x = x₀ then 1 else 0 := by split_ifs <;> norm_num
  have hB1 : (if x = x₀ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hzA : z * arrivals z x₀ x ≤ z * (1 - z)⁻¹ := mul_le_mul_of_nonneg_left hA1 hz0.le
  have hzA0 : 0 ≤ z * arrivals z x₀ x := mul_nonneg hz0.le hA0
  have hnum0 : 0 ≤ z * (4 * (if x = x₀ then 1 else 0) + 5 * z * arrivals z x₀ x) := by
    refine mul_nonneg hz0.le ?_
    linarith
  have hnum1 : z * (4 * (if x = x₀ then 1 else 0) + 5 * z * arrivals z x₀ x) ≤
      z * (4 + 5 * z * (1 - z)⁻¹) := by
    refine mul_le_mul_of_nonneg_left ?_ hz0.le
    linarith
  unfold pathField
  rw [abs_of_nonneg (div_nonneg hnum0 h16.le)]
  exact (div_le_div_iff_of_pos_right h16).2 hnum1

/-- **The field of the passages is the field of the source**: the bounded solution of the source equation is
unique for `s < 0`. -/
theorem pathField_eq_neumann {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) :
    pathField z x₀ x =
      Propagation.neumann Propagation.tStep (5 - 4 / z - z) (fun w => if w = x₀ then 1 else 0) x := by
  have hs := level_lt_zero hz0 hz1
  have hb : ∀ w : Propagation.TVtx, |(if w = x₀ then (1 : ℝ) else 0)| ≤ 1 := fun w => by
    split_ifs <;> norm_num
  -- the difference of the two fields is bounded and solves the equation without source
  have hbound : ∀ w : Propagation.TVtx, |pathField z x₀ w -
      Propagation.neumann Propagation.tStep (5 - 4 / z - z) (fun w => if w = x₀ then 1 else 0) w| ≤
        z * (4 + 5 * z * (1 - z)⁻¹) / (16 - z ^ 2) + 1 / -(5 - 4 / z - z) := by
    intro w
    have h1 := abs_le.1 (pathField_bounded hz0 hz1 x₀ w)
    have h2 := abs_le.1 (Propagation.neumann_bound Propagation.tStep hs hb w)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hzero : ∀ w : Propagation.TVtx, (5 - (5 - 4 / z - z)) * (pathField z x₀ w -
      Propagation.neumann Propagation.tStep (5 - 4 / z - z) (fun w => if w = x₀ then 1 else 0) w) -
      Propagation.nbrSum Propagation.tStep (fun w => pathField z x₀ w -
        Propagation.neumann Propagation.tStep (5 - 4 / z - z) (fun w => if w = x₀ then 1 else 0) w) w = 0 := by
    intro w
    have e1 := pathField_equation hz0 hz1 x₀ w
    have e2 := Propagation.neumann_solves Propagation.tStep hs hb w
    simp only [Propagation.nbrSum] at e1 e2 ⊢
    rw [Finset.sum_sub_distrib]
    linear_combination e1 - e2
  have h := Propagation.bounded_solution_unique Propagation.tStep hs
    (fun w => pathField z x₀ w -
      Propagation.neumann Propagation.tStep (5 - 4 / z - z) (fun w => if w = x₀ then 1 else 0) w)
    _ hbound hzero x
  exact sub_eq_zero.1 h

/-! ## 4. What arrives -/

/-- **What arrives at a vertex**: for `0 < z < 1`,
`a = (16 - z²)/(5 z²) φ - 4/(5 z) [x = x₀]`, `φ` the field of the source equation at `s = 5 - 4/z - z`. -/
theorem arrivals_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) :
    arrivals z x₀ x = (16 - z ^ 2) / (5 * z ^ 2) *
        Propagation.neumann Propagation.tStep (5 - 4 / z - z) (fun w => if w = x₀ then 1 else 0) x -
      4 / (5 * z) * (if x = x₀ then 1 else 0) := by
  have hz : z ≠ 0 := hz0.ne'
  have h16 : (16 : ℝ) - z ^ 2 ≠ 0 := (sixteen_sub_sq_pos hz0 hz1).ne'
  rw [← pathField_eq_neumann hz0 hz1 x₀ x]
  unfold pathField
  generalize (if x = x₀ then (1 : ℝ) else 0) = B
  generalize arrivals z x₀ x = A
  field_simp
  ring

/-! ## 5. The lines resolved -/

/-- **The passage along a line and the passage back differ by the difference of the field**:
`f(x, s) - f(step_s x, s) = (4 + z)/(5 z) (φ x - φ (step_s x))`. -/
theorem outflow_sub {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (x₀ x : Propagation.TVtx) (s : Fin 5) :
    outflow z x₀ x s - outflow z x₀ (Propagation.tStep s x) s =
      (4 + z) / (5 * z) * (pathField z x₀ x - pathField z x₀ (Propagation.tStep s x)) := by
  have h := outflow_sub_aux hz0.le hz1 x₀ x s
  have hz : z ≠ 0 := hz0.ne'
  have h20 : (20 : ℝ) - 5 * z ≠ 0 := by
    have : (0 : ℝ) < 20 - 5 * z := by linarith
    exact this.ne'
  have h16 : (16 : ℝ) - z ^ 2 ≠ 0 := (sixteen_sub_sq_pos hz0 hz1).ne'
  have hf : outflow z x₀ x s - outflow z x₀ (Propagation.tStep s x) s =
      (4 * ((if x = x₀ then 1 else 0) - (if Propagation.tStep s x = x₀ then 1 else 0)) +
        5 * z * (arrivals z x₀ x - arrivals z x₀ (Propagation.tStep s x))) / (20 - 5 * z) := by
    rw [eq_div_iff h20]
    linear_combination h
  rw [hf]
  unfold pathField
  generalize (if x = x₀ then (1 : ℝ) else 0) = B1
  generalize (if Propagation.tStep s x = x₀ then (1 : ℝ) else 0) = B2
  generalize arrivals z x₀ x = A1
  generalize arrivals z x₀ (Propagation.tStep s x) = A2
  field_simp
  ring

/-! ## 6. The weights `1/5` and `1/4`: the limit `z → 1` -/

/-- **A series of terms that are not negative** whose power series converges on `(0, 1)` and tends to `L` as
`z → 1` from below sums to `L`. -/
theorem hasSum_of_tendsto_powerSeries {c : ℕ → ℝ} {L : ℝ} (hc : ∀ r, 0 ≤ c r)
    (hs : ∀ z : ℝ, 0 < z → z < 1 → Summable fun r => c r * z ^ r)
    (hL : Filter.Tendsto (fun z : ℝ => ∑' r, c r * z ^ r) (nhdsWithin 1 (Set.Iio 1)) (nhds L)) :
    HasSum c L := by
  -- every finite part of the sum is at most `L`
  have hpart : ∀ u : Finset ℕ, ∑ r ∈ u, c r ≤ L := by
    intro u
    have hcont : Continuous fun z : ℝ => ∑ r ∈ u, c r * z ^ r := by fun_prop
    have h1 : Filter.Tendsto (fun z : ℝ => ∑ r ∈ u, c r * z ^ r) (nhdsWithin 1 (Set.Iio 1))
        (nhds (∑ r ∈ u, c r * 1 ^ r)) := (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    simp only [one_pow, mul_one] at h1
    refine le_of_tendsto_of_tendsto h1 hL ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    exact (hs z hz.1 hz.2).sum_le_tsum u fun r _ => mul_nonneg (hc r) (pow_nonneg hz.1.le r)
  have hsum : Summable c := summable_of_sum_le hc hpart
  -- the sum is at most `L`, and at least `L`
  have hle : ∑' r, c r ≤ L := le_of_tendsto' hsum.hasSum.tendsto_sum_nat fun n => hpart _
  have hge : L ≤ ∑' r, c r := by
    refine le_of_tendsto hL ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    exact Summable.tsum_le_tsum
      (fun r => mul_le_of_le_one_right (hc r) (pow_le_one₀ hz.1.le hz.2.le)) (hs z hz.1 hz.2) hsum
  have heq : ∑' r, c r = L := le_antisymm hle hge
  rw [← heq]
  exact hsum.hasSum

/-- **As `z → 1` from below, the level `s = 5 - 4/z - z` tends to `0` from below.** -/
theorem tendsto_level :
    Filter.Tendsto (fun z : ℝ => 5 - 4 / z - z) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Iio 0)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun z : ℝ => 5 - 4 / z - z) 1 :=
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)).sub continuousAt_id
    have h : Filter.Tendsto (fun z : ℝ => 5 - 4 / z - z) (nhdsWithin 1 (Set.Iio 1))
        (nhds (5 - 4 / 1 - 1)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [show (5 : ℝ) - 4 / 1 - 1 = 0 by norm_num] at h
    exact h
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    exact Set.mem_Iio.2 (level_lt_zero hz.1 hz.2)

/-- **The fields of the source at `x₀` tend to its static field** as `s → 0` from below: the source is carried to
`x₀` by a map that keeps every step. -/
theorem tendsto_neumann_from (x₀ x : Propagation.TVtx) :
    Filter.Tendsto
      (fun s : ℝ => Propagation.neumann Propagation.tStep s (fun w => if w = x₀ then 1 else 0) x)
      (nhdsWithin 0 (Set.Iio 0)) (nhds (FarField.fieldFrom x₀ x)) := by
  obtain ⟨w, rfl⟩ := FarField.carry_surjective x₀ x
  have hsrc : (fun v : Propagation.TVtx => if v = x₀ then (1 : ℝ) else 0) ∘ FarField.carry x₀ =
      StaticField.unitSource := by
    funext v
    show (if FarField.carry x₀ v = x₀ then (1 : ℝ) else 0) = StaticField.unitSource v
    rw [StaticField.unitSource_apply]
    by_cases hv : v = StaticField.origin
    · subst hv
      rw [FarField.carry_origin]
      simp
    · have hc : FarField.carry x₀ v ≠ x₀ := fun h =>
        hv (FarField.carry_injective x₀ (h.trans (FarField.carry_origin x₀).symm))
      simp [hv, hc]
  have h := StaticField.tendsto_neumann _ FarField.symbol_lower_pos FarField.symbol_lower w
  rw [FarField.fieldFrom_carry]
  refine Filter.Tendsto.congr (fun s => ?_) h
  rw [← hsrc]
  exact Propagation.neumann_comp Propagation.tStep Propagation.tStep (FarField.carry x₀)
    (fun s x => FarField.carry_tStep x₀ s x) s _ w

/-- **What arrives tends to three times the static field, less `4/5` at the source**, as `z → 1` from below. -/
theorem tendsto_arrivals (x₀ x : Propagation.TVtx) :
    Filter.Tendsto (fun z : ℝ => arrivals z x₀ x) (nhdsWithin 1 (Set.Iio 1))
      (nhds (3 * FarField.fieldFrom x₀ x - 4 / 5 * (if x = x₀ then 1 else 0))) := by
  have hN := (tendsto_neumann_from x₀ x).comp tendsto_level
  have hc1 : ContinuousAt (fun z : ℝ => (16 - z ^ 2) / (5 * z ^ 2)) 1 :=
    (continuousAt_const.sub (continuousAt_id.pow 2)).div (continuousAt_const.mul (continuousAt_id.pow 2))
      (by norm_num)
  have hc2 : ContinuousAt (fun z : ℝ => 4 / (5 * z)) 1 :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by norm_num)
  have h1 : Filter.Tendsto (fun z : ℝ => (16 - z ^ 2) / (5 * z ^ 2)) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((16 - 1 ^ 2) / (5 * 1 ^ 2))) := hc1.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun z : ℝ => 4 / (5 * z)) (nhdsWithin 1 (Set.Iio 1)) (nhds (4 / (5 * 1))) :=
    hc2.tendsto.mono_left nhdsWithin_le_nhds
  rw [show ((16 : ℝ) - 1 ^ 2) / (5 * 1 ^ 2) = 3 by norm_num] at h1
  rw [show (4 : ℝ) / (5 * 1) = 4 / 5 by norm_num] at h2
  have hlim := (h1.mul hN).sub (h2.mul_const (if x = x₀ then (1 : ℝ) else 0))
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  exact (arrivals_eq hz.1 hz.2 x₀ x).symm

/-- One term of what arrives, as `z^r` times the term at `z = 1`. -/
theorem arrivals_term (z : ℝ) (x₀ x : Propagation.TVtx) (r : ℕ) :
    ∑ s, passage z x₀ r (Propagation.tStep s x) s =
      (∑ s, passage 1 x₀ r (Propagation.tStep s x) s) * z ^ r := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by rw [passage_eq_pow, mul_comm]

/-- What arrives as a power series in `z`. -/
theorem arrivals_eq_tsum (z : ℝ) (x₀ x : Propagation.TVtx) :
    arrivals z x₀ x = ∑' r : ℕ, (∑ s, passage 1 x₀ r (Propagation.tStep s x) s) * z ^ r :=
  tsum_congr fun r => arrivals_term z x₀ x r

/-- **The sum over the paths that never take a line twice in succession, with the weights `1/5` and `1/4`, is
three times the static field of the source, less `4/5` at the source itself.** -/
theorem hasSum_arrivals (x₀ x : Propagation.TVtx) :
    HasSum (fun r : ℕ => ∑ s, passage 1 x₀ r (Propagation.tStep s x) s)
      (3 * FarField.fieldFrom x₀ x - 4 / 5 * (if x = x₀ then 1 else 0)) := by
  refine hasSum_of_tendsto_powerSeries
    (fun r => Finset.sum_nonneg fun s _ => (passage_bounds zero_le_one x₀ r _ s).1)
    (fun z hz0 hz1 => (summable_arrivals hz0.le hz1 x₀ x).congr fun r => arrivals_term z x₀ x r) ?_
  exact Filter.Tendsto.congr (fun z => arrivals_eq_tsum z x₀ x) (tendsto_arrivals x₀ x)

/-! ## 7. The far field of what arrives -/

/-- **The far field of what arrives**: for the source at the origin, `|y|` times the sum over the paths tends to
`3/(4π)` on both sheets of the lattice of one parity. -/
theorem arrivals_far :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), StaticField.OneParity y →
      R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) *
          (∑' r : ℕ, ∑ s, passage 1 StaticField.origin r (Propagation.tStep s (y, a)) s) -
        3 / (4 * Real.pi)| < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := FarField.staticField_far_uniform (ε / 3) (by positivity)
  refine ⟨max R 1, fun y a hy hRy => ?_⟩
  have hne : ((y, a) : Propagation.TVtx) ≠ StaticField.origin := by
    intro h
    have hy0 : y = 0 := congrArg Prod.fst h
    have h1 : (1 : ℝ) ≤ ∑ i, (y i : ℝ) ^ 2 := le_trans (le_max_right _ _) hRy
    rw [hy0] at h1
    norm_num at h1
  have hsum := (hasSum_arrivals StaticField.origin (y, a)).tsum_eq
  rw [hsum, FarField.fieldFrom_origin]
  have hz : (if ((y, a) : Propagation.TVtx) = StaticField.origin then (1 : ℝ) else 0) = 0 := by
    simp [hne]
  rw [hz, mul_zero, sub_zero]
  have h := hR y a hy (le_trans (le_max_left _ _) hRy)
  have e : Real.sqrt (∑ i, (y i : ℝ) ^ 2) * (3 * StaticField.staticField (y, a)) - 3 / (4 * Real.pi) =
      3 * (Real.sqrt (∑ i, (y i : ℝ) ^ 2) * StaticField.staticField (y, a) - 1 / (4 * Real.pi)) := by
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-! ## 8. Two controls -/

/-- A step changes the sheet: it never stays at its vertex. -/
theorem tStep_ne (s : Fin 5) (x : Propagation.TVtx) : Propagation.tStep s x ≠ x := by
  obtain ⟨y, a⟩ := x
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases StaticField.fin2_cases a with rfl | rfl
  · rw [StaticField.tStep_sheet_zero]
    intro h
    exact h10 (congrArg Prod.snd h)
  · rw [StaticField.tStep_sheet_one]
    intro h
    exact h10 (congrArg Prod.snd h).symm

/-- **At the source** the sum over the paths is `3 K(x₀, x₀) - 4/5`, below three times the field. -/
theorem arrivals_at_source (x₀ : Propagation.TVtx) :
    HasSum (fun r : ℕ => ∑ s, passage 1 x₀ r (Propagation.tStep s x₀) s)
        (3 * FarField.fieldFrom x₀ x₀ - 4 / 5) ∧
      3 * FarField.fieldFrom x₀ x₀ - 4 / 5 < 3 * FarField.fieldFrom x₀ x₀ := by
  refine ⟨?_, by linarith⟩
  have h := hasSum_arrivals x₀ x₀
  have e : (if x₀ = x₀ then (1 : ℝ) else 0) = 1 := by simp
  rw [e, mul_one] at h
  exact h

/-- **After one line no path is at the source**: a step changes the sheet. -/
theorem passage_one_source (z : ℝ) (x₀ : Propagation.TVtx) (t : Fin 5) : passage z x₀ 1 x₀ t = 0 := by
  show passage z x₀ (0 + 1) x₀ t = 0
  rw [passage_succ]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ?_)
  rw [passage_zero]
  simp [tStep_ne s x₀]

/-! ## 9. The paths and the field -/

/-- **The paths and the field**: for `0 < z < 1` what arrives is `(16 - z²)/(5 z²)` times the field of the source
equation, less `4/(5z)` at the source; at `z = 1` the sum over the paths that never take a line twice in succession
is three times the static field, less `4/5` at the source; and far from a source at the origin `|y|` times it tends
to `3/(4π)`. -/
theorem paths_and_field :
    (∀ z : ℝ, 0 < z → z < 1 → ∀ x₀ x : Propagation.TVtx,
      arrivals z x₀ x = (16 - z ^ 2) / (5 * z ^ 2) *
          Propagation.neumann Propagation.tStep (5 - 4 / z - z) (fun w => if w = x₀ then 1 else 0) x -
        4 / (5 * z) * (if x = x₀ then 1 else 0)) ∧
    (∀ x₀ x : Propagation.TVtx,
      HasSum (fun r : ℕ => ∑ s, passage 1 x₀ r (Propagation.tStep s x) s)
        (3 * FarField.fieldFrom x₀ x - 4 / 5 * (if x = x₀ then 1 else 0))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (y : Fin 3 → ℤ) (a : Fin 2), StaticField.OneParity y →
      R ≤ ∑ i, (y i : ℝ) ^ 2 →
      |Real.sqrt (∑ i, (y i : ℝ) ^ 2) *
          (∑' r : ℕ, ∑ s, passage 1 StaticField.origin r (Propagation.tStep s (y, a)) s) -
        3 / (4 * Real.pi)| < ε) :=
  ⟨fun _ hz0 hz1 x₀ x => arrivals_eq hz0 hz1 x₀ x, hasSum_arrivals, arrivals_far⟩

end

end ClosedDescription.PathsAndField
