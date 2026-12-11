import Mathlib
import ClosedDescription.Equations.Kernel
import ClosedDescription.Equations.OneDenominator
import ClosedDescription.Strength.RootMotions
import ClosedDescription.History.Recurrence
import ClosedDescription.History.ClosedLoops
import ClosedDescription.Return.RestEnergy

/-!
# The cycle of the source turn: the weight of one recurrence as the ratio of two motions of one root

The weight of one recurrence of a detection, `δ = ν H/(1 + 296 + N)` (`Recurrence.recurrenceWeight`), is stated
here once, on the matrix of the `320` turns (`RootMotions.wholeC`), in the way the strengths are stated there: as
the motion of the unit root of `det (1 - z T) = 0` under a phase. No list of lines is followed and no vector is
normalized.

* **One theorem for a weight on every state** (`weighted_rate`). For a matrix with unit row and column sums whose
  unit root is simple, the phase `e^{-i v c_i}` at every state `i` moves the root at the rate
  `-i z'(0)/z(0) = (Σ_i c_i)/m`; at any simple unit root with right vector `r` and left vector `l` the rate is
  `l ⬝ᵥ diag(c) r` (`weighted_rate_of_simpleRoot`). A phase on a set of states is the weight `c` on the set and
  `0` elsewhere (`rootFunction_iff_weighted`), and its rate `c |A|/m` is a case (`rootFunction_rate_of_weighted`).
  Both hypotheses are needed (`weighted_rate_needs`): with unit row
  sums alone the rate is the share of the marked state in the stationary vector (`2/3` for `[[1/2, 1/2], [1, 0]]`,
  not `1/2`); at a root that is not simple (`T = 1`) two root functions move at the rates `1` and `0`.
* **Two motions of the unit root of the 320 turns.** The mark of a successful detection, `ν H` on one turn, moves
  it at `ν H/320`, whichever turn carries the mark (`motion_of_detection`). What the source registers on one cycle
  of its turn, one on each of the `296` kept turns and `1 + N` on its own turn (`registered`, adding up to
  `1 + 296 + N`, `sum_registered`), moves it at `(1 + 296 + N)/320` (`motion_of_registered`).
* **The cycle of the source turn** (`cycle_of_source`). The turn of the source, at the outcome of equal answers
  along its line of departure `h`, is not kept (`isSourceTurn_not_retained`); between two of its occurrences every
  kept turn occurs once in the mean, `296` in all.
* **The loops whose first line is the line of departure.** An entry of the inverse that gives the loops through
  the outcome of equal answers depends only on whether the last line is the first (`loop_first_line`); the loops
  whose first line is `h`, counted with the law conditional on that line, are therefore the loops of all first
  lines (`windingTermFrom_eq`), and with their windings they add up to `1 + N` (`hasSum_windingTermFrom`): the
  weight that `registered` puts on the source turn.
* **The ratio** (`recurrence_is_ratio`). The two motions of the one root have the ratio `δ`: the size `320` of the
  matrix cancels, and so does a common factor of the two weights (`ratio_common_factor`). With the count one on
  all the turns the ratio would be `ν H/320`, with the kept turns alone `ν H/296`; neither is `δ`, since
  `297 < 1 + 296 + N < 320` (`ratio_controls`). The equation `x = π + δ x` has the one solution `π/(1 - δ)`, the
  sum of `π δⁿ`; at `π = 27/3700 = (60/296)(9/250)` it is the strength `g₂` (`closed_equation`). Together:
  `source_cycle`.

Thing: the matrix of the 320 turns with a weight on its turns; the turn of a source at the outcome of equal answers; the loops through that outcome.
Unknown: the motions of the unit root under the mark of a detection and under what the source registers on one cycle of its turn, and their ratio.
Uses: `Kernel.kernel`; `OneDenominator` (`SimpleRoot`, `simpleRoot_unitSums`, `root_of_family`, `shift_value`, `kernel_apply`); `RootMotions` (`IsRootFunction`, `wholeC`, `wholeC_row_sum`, `wholeC_col_sum`, `wholeC_isUnit`); `RestEnergy` (`Turn`, `turnWalk`, `card_turn`, `mean_visits_eq_one`); `Recurrence` (`Retained`, `retainedTurns`, `card_retainedTurns`, `historyLength`, `historyLength_gt`, `recurrenceWeight`, `recurrenceWeight_eq`, `recurrenceWeight_bounds`, `stepWeight_pos`, `overlap_pos`, `inverse_strengthTwo`); `ClosedLoops` (`T`, `loop`, `loop_mul_denominator`, `denominator_ne_zero`, `sum_all`, `sum_ne`, `sum_classValue`, `classValue`, `denominator`, `isUnit_of_norm_lt`, `isUnit_one`, `windingWeight`, `norm_windingWeight_lt`, `woundLoops`, `windingTerm`, `hasSum_windingTerm`); `RepeatedReturns` (`stepWeight`, `overlap`, `repeatedReturns`, `repeatedReturns_enclosure`); `Strengths.strengthTwo`.
Gives: `IsWeightedRootFunction`, `weighted_rate`, `rootFunction_iff_weighted`, `weighted_rate_needs`, `registered`, `sum_registered`, `windingTermFrom`, `hasSum_windingTermFrom`, `recurrence_is_ratio`, `closed_equation`, `source_cycle`.
-/

namespace ClosedDescription.SourceCycle

open Filter Topology
open scoped Matrix
open ClosedDescription.Kernel (kernel)

noncomputable section

/-! ## One theorem for a weight on every state -/

section Weight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A root function for a weight on every state: the phase `exp (-i v c_i)` at the state `i`, placed as in
`RootMotions.IsRootFunction`. -/
def IsWeightedRootFunction (T : Matrix ι ι ℂ) (c : ι → ℂ) (zs : ℂ → ℂ) : Prop :=
  zs 0 = 1 ∧ ContinuousAt zs 0 ∧
    ∀ᶠ v in 𝓝 (0 : ℂ), (kernel (T * Matrix.diagonal fun i => Complex.exp (-Complex.I * v * c i)) (zs v)).det = 0

/-- The entries of `T diag(e^{-i v c})` are continuously differentiable in `v`. -/
theorem weighted_smooth (T : Matrix ι ι ℂ) (c : ι → ℂ) (i j : ι) :
    ContDiff ℂ 1 fun v : ℂ => (T * Matrix.diagonal fun k => Complex.exp (-Complex.I * v * c k)) i j := by
  simp only [Matrix.mul_diagonal]
  exact contDiff_const.mul (Complex.contDiff_exp.comp ((contDiff_const.mul contDiff_id).mul contDiff_const))

/-- The derivative of `T diag(e^{-i v c})` at `v = 0` is `-i T diag(c)`. -/
theorem weighted_deriv (T : Matrix ι ι ℂ) (c : ι → ℂ) (i j : ι) :
    HasDerivAt (fun v : ℂ => (T * Matrix.diagonal fun k => Complex.exp (-Complex.I * v * c k)) i j)
      (((-Complex.I) • (T * Matrix.diagonal c)) i j) 0 := by
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  have h1 := ((((hasDerivAt_id' (0 : ℂ)).const_mul (-Complex.I)).mul_const (c j)).cexp).const_mul (T i j)
  refine h1.congr_deriv ?_
  simp only [mul_zero, zero_mul, Complex.exp_zero]
  ring

/-- **The rate at a simple unit root.** At a simple root `z₀ = 1` with the right vector `r` and the left vector
`l`, a weighted root function exists, and every one moves at the rate `-i zs'(0)/zs(0) = l ⬝ᵥ diag(c) r`. -/
theorem weighted_rate_of_simpleRoot {T : Matrix ι ι ℂ} {r l : ι → ℂ} (h : OneDenominator.SimpleRoot T 1 r l)
    (c : ι → ℂ) :
    (∃ zs, IsWeightedRootFunction T c zs) ∧
      ∀ zs, IsWeightedRootFunction T c zs →
        -Complex.I * (deriv zs 0 / zs 0) = l ⬝ᵥ (Matrix.diagonal c *ᵥ r) := by
  obtain ⟨zs, hz0, hderiv, hroot, hiff⟩ := OneDenominator.root_of_family h
    (fun v => T * Matrix.diagonal fun i => Complex.exp (-Complex.I * v * c i))
    ((-Complex.I) • (T * Matrix.diagonal c)) (by simp) (weighted_smooth T c) (weighted_deriv T c)
  rw [inv_one] at hz0 hiff
  have hval : -(l ⬝ᵥ ((-((1 : ℂ)⁻¹ • ((-Complex.I) • (T * Matrix.diagonal c)))) *ᵥ r)) /
      (l ⬝ᵥ ((-T) *ᵥ r)) = Complex.I * (l ⬝ᵥ (Matrix.diagonal c *ᵥ r)) := by
    rw [OneDenominator.shift_value h, Matrix.smul_mulVec (-Complex.I) (T * Matrix.diagonal c) r,
      ← Matrix.mulVec_mulVec r T (Matrix.diagonal c), dotProduct_smul,
      Matrix.dotProduct_mulVec l T (Matrix.diagonal c *ᵥ r), h.left, one_smul, smul_eq_mul, inv_one, one_pow]
    ring
  have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hzs : -Complex.I * (deriv zs 0 / zs 0) = l ⬝ᵥ (Matrix.diagonal c *ᵥ r) := by
    rw [(hderiv.congr_deriv hval).deriv, hz0, div_one]
    linear_combination (l ⬝ᵥ (Matrix.diagonal c *ᵥ r)) * hI
  refine ⟨⟨zs, hz0, hderiv.continuousAt, hroot⟩, fun zs' hz' => ?_⟩
  obtain ⟨hz0', hzc', hroot'⟩ := hz'
  have ht : Tendsto (fun v : ℂ => (v, zs' v)) (𝓝 0) (𝓝 ((0 : ℂ), (1 : ℂ))) := by
    have h2 := hzc'.tendsto
    rw [hz0'] at h2
    exact tendsto_id.prodMk_nhds h2
  have heq : zs' =ᶠ[𝓝 0] zs := by
    filter_upwards [ht.eventually hiff, hroot'] with v hv1 hv2
    exact hv1.1 hv2
  have hzs1 := hzs
  rw [hz0] at hzs1
  rw [heq.deriv_eq, hz0']
  exact hzs1

/-- **Statement 1: one theorem for a weight on every state.** For a matrix on `m > 0` states with unit row and
column sums and `K(1) + 𝟙𝟙ᵀ/m` invertible, and every weight `c`: a weighted root function exists, and every
weighted root function moves at the rate `-i zs'(0)/zs(0) = (Σ_i c_i)/m`. -/
theorem weighted_rate {T : Matrix ι ι ℂ} {m : ℕ} (hm : Fintype.card ι = m) (hm0 : 0 < m)
    (hrow : ∀ i, ∑ j, T i j = 1) (hcol : ∀ j, ∑ i, T i j = 1)
    (hN : IsUnit (kernel T 1 + Matrix.vecMulVec (fun _ => (m : ℂ)⁻¹) (fun _ => 1))) (c : ι → ℂ) :
    (∃ zs, IsWeightedRootFunction T c zs) ∧
      ∀ zs, IsWeightedRootFunction T c zs → -Complex.I * (deriv zs 0 / zs 0) = (∑ i, c i) / m := by
  obtain ⟨hex, hall⟩ :=
    weighted_rate_of_simpleRoot (OneDenominator.simpleRoot_unitSums hm hm0 hrow hcol hN) c
  have hv : (fun _ => (1 : ℂ)) ⬝ᵥ (Matrix.diagonal c *ᵥ fun _ => (m : ℂ)⁻¹) = (∑ i, c i) / m := by
    simp only [dotProduct, Matrix.mulVec_diagonal, one_mul]
    rw [← Finset.sum_mul, div_eq_mul_inv]
  exact ⟨hex, fun zs hz => (hall zs hz).trans hv⟩

/-- **Statement 2: a phase on a set is a weight.** The root functions of a phase `c` on the states of `A` are
the weighted root functions of the weight `c` on `A` and `0` elsewhere. -/
theorem rootFunction_iff_weighted (T : Matrix ι ι ℂ) (A : Finset ι) (c : ℂ) (zs : ℂ → ℂ) :
    RootMotions.IsRootFunction T A c zs ↔ IsWeightedRootFunction T (fun i => if i ∈ A then c else 0) zs :=
  Iff.rfl

/-- The rate `c |A|/m` of a phase on a set (`RootMotions.rootFunction_rate`) as a case of statement 1. -/
theorem rootFunction_rate_of_weighted {T : Matrix ι ι ℂ} {m : ℕ} (hm : Fintype.card ι = m) (hm0 : 0 < m)
    (hrow : ∀ i, ∑ j, T i j = 1) (hcol : ∀ j, ∑ i, T i j = 1)
    (hN : IsUnit (kernel T 1 + Matrix.vecMulVec (fun _ => (m : ℂ)⁻¹) (fun _ => 1))) (A : Finset ι) (c : ℂ) :
    (∃ zs, RootMotions.IsRootFunction T A c zs) ∧
      ∀ zs, RootMotions.IsRootFunction T A c zs → -Complex.I * (deriv zs 0 / zs 0) = c * A.card / m := by
  obtain ⟨hex, hall⟩ := weighted_rate hm hm0 hrow hcol hN (fun i => if i ∈ A then c else 0)
  refine ⟨hex, fun zs hz => ?_⟩
  rw [hall zs ((rootFunction_iff_weighted T A c zs).1 hz), Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring

omit [Fintype ι] in
/-- The kernel of a diagonal matrix is diagonal. -/
theorem kernel_diagonal (d : ι → ℂ) (z : ℂ) :
    kernel (Matrix.diagonal d) z = Matrix.diagonal fun i => 1 - z * d i := by
  ext i j
  rw [OneDenominator.kernel_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

end Weight

/-! ## The two hypotheses are needed -/

/-- The matrix `[[1/2, 1/2], [1, 0]]` has the simple unit root with the right vector `(1, 1)` and the left
vector `(2/3, 1/3)`, its stationary vector. -/
theorem simpleRoot_rowStochastic :
    OneDenominator.SimpleRoot (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 ![1, 1] ![2 / 3, 1 / 3] where
  right := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  left := by
    ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  dot_eq_one := by
    norm_num [dotProduct, Fin.sum_univ_two]
  ne_zero := one_ne_zero
  isUnit := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    norm_num [OneDenominator.kernel_apply, Matrix.vecMulVec_apply, Matrix.one_apply]

/-- **Statement 3 (a): unit row sums without unit column sums.** For `T = [[1/2, 1/2], [1, 0]]` the rows add up
to one, the first column does not, and `K(1) + 𝟙𝟙ᵀ/2` is invertible; for the weight `(1, 0)` every weighted
root function moves at `2/3`, the share of the first state in the stationary vector `(2/3, 1/3)`, and not at
`(Σ c)/2 = 1/2`. -/
theorem weighted_rate_needs_columns :
    (∀ i, ∑ j, (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j = 1) ∧
    ¬ (∀ j, ∑ i, (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j = 1) ∧
    IsUnit (kernel (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 +
      Matrix.vecMulVec (fun _ => ((2 : ℕ) : ℂ)⁻¹) (fun _ => 1)) ∧
    (∃ zs, IsWeightedRootFunction (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] zs ∧
      -Complex.I * (deriv zs 0 / zs 0) ≠ (∑ i, (![1, 0] : Fin 2 → ℂ) i) / 2) ∧
    ∀ zs, IsWeightedRootFunction (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] zs →
      -Complex.I * (deriv zs 0 / zs 0) = 2 / 3 := by
  obtain ⟨⟨zs, hz⟩, hall⟩ := weighted_rate_of_simpleRoot simpleRoot_rowStochastic ![1, 0]
  have hv : (![2 / 3, 1 / 3] : Fin 2 → ℂ) ⬝ᵥ (Matrix.diagonal ![1, 0] *ᵥ ![1, 1]) = 2 / 3 := by
    norm_num [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hrate : ∀ zs, IsWeightedRootFunction (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] zs →
      -Complex.I * (deriv zs 0 / zs 0) = 2 / 3 := fun zs hz => (hall zs hz).trans hv
  refine ⟨fun i => ?_, fun hcol => ?_, ?_, ⟨zs, hz, ?_⟩, hrate⟩
  · fin_cases i <;> norm_num [Fin.sum_univ_two]
  · have h0 := hcol 0
    norm_num [Fin.sum_univ_two] at h0
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    norm_num [OneDenominator.kernel_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
  · rw [hrate zs hz]
    norm_num [Fin.sum_univ_two]

/-- `det (1 - z · 1 · diag(d))` on two states. -/
theorem det_kernel_one_mul_diagonal (d : Fin 2 → ℂ) (z : ℂ) :
    (kernel (1 * Matrix.diagonal d) z).det = (1 - z * d 0) * (1 - z * d 1) := by
  rw [Matrix.one_mul, kernel_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]

/-- The rate of `v ↦ e^{i v}` at `0`. -/
theorem rate_exp :
    -Complex.I * (deriv (fun v : ℂ => Complex.exp (Complex.I * v)) 0 / Complex.exp (Complex.I * 0)) = 1 := by
  have hd : HasDerivAt (fun v : ℂ => Complex.exp (Complex.I * v))
      (Complex.exp (Complex.I * 0) * (Complex.I * 1)) 0 :=
    ((hasDerivAt_id' (0 : ℂ)).const_mul Complex.I).cexp
  rw [hd.deriv]
  simp only [mul_zero, Complex.exp_zero, one_mul, mul_one, div_one]
  rw [neg_mul, Complex.I_mul_I, neg_neg]

/-- **Statement 3 (b): a root that is not simple.** For `T = 1` on two states the rows and the columns add up
to one, but `K(1) + 𝟙𝟙ᵀ/2` is not invertible; for the weight `(1, 0)` both `v ↦ e^{i v}` and `v ↦ 1` are
weighted root functions, with the rates `1` and `0`: no rate is common to all of them, and the rate
`(Σ c)/2` fails. -/
theorem weighted_rate_needs_simple :
    (∀ i, ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = 1) ∧
    (∀ j, ∑ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = 1) ∧
    ¬ IsUnit (kernel (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 + Matrix.vecMulVec (fun _ => ((2 : ℕ) : ℂ)⁻¹) (fun _ => 1)) ∧
    IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] (fun v => Complex.exp (Complex.I * v)) ∧
    IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] (fun _ => 1) ∧
    -Complex.I * (deriv (fun v : ℂ => Complex.exp (Complex.I * v)) 0 / Complex.exp (Complex.I * 0)) = 1 ∧
    -Complex.I * (deriv (fun _ : ℂ => (1 : ℂ)) 0 / 1) = 0 ∧
    (¬ ∃ w : ℂ, ∀ zs, IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] zs →
      -Complex.I * (deriv zs 0 / zs 0) = w) ∧
    ¬ ∀ zs, IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] zs →
      -Complex.I * (deriv zs 0 / zs 0) = (∑ i, (![1, 0] : Fin 2 → ℂ) i) / 2 := by
  have hexp : IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0]
      (fun v => Complex.exp (Complex.I * v)) := by
    refine ⟨by simp, (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt,
      Filter.Eventually.of_forall fun v => ?_⟩
    try dsimp only
    rw [det_kernel_one_mul_diagonal]
    apply mul_eq_zero_of_left
    have e : (![1, 0] : Fin 2 → ℂ) 0 = 1 := by simp
    rw [e, mul_one, ← Complex.exp_add, show Complex.I * v + -Complex.I * v = 0 by ring, Complex.exp_zero,
      sub_self]
  have hone : IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] (fun _ => 1) := by
    refine ⟨rfl, continuousAt_const, Filter.Eventually.of_forall fun v => ?_⟩
    try dsimp only
    rw [det_kernel_one_mul_diagonal]
    apply mul_eq_zero_of_right
    have e : (![1, 0] : Fin 2 → ℂ) 1 = 0 := by simp
    rw [e, mul_zero, Complex.exp_zero, mul_one, sub_self]
  have hr1 := rate_exp
  have hr0 : -Complex.I * (deriv (fun _ : ℂ => (1 : ℂ)) 0 / 1) = 0 := by
    rw [deriv_const]
    simp
  refine ⟨fun i => ?_, fun j => ?_, ?_, hexp, hone, hr1, hr0, ?_, ?_⟩
  · fin_cases i <;> simp [Matrix.one_apply]
  · fin_cases j <;> simp [Matrix.one_apply]
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [OneDenominator.kernel_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
  · rintro ⟨w, hw⟩
    have h1 : -Complex.I * (deriv (fun v : ℂ => Complex.exp (Complex.I * v)) 0 /
        Complex.exp (Complex.I * 0)) = w := hw _ hexp
    have h0 : -Complex.I * (deriv (fun _ : ℂ => (1 : ℂ)) 0 / 1) = w := hw _ hone
    rw [hr1] at h1
    rw [hr0] at h0
    exact one_ne_zero (h1.trans h0.symm)
  · intro hw
    have h1 : -Complex.I * (deriv (fun v : ℂ => Complex.exp (Complex.I * v)) 0 /
        Complex.exp (Complex.I * 0)) = (∑ i, (![1, 0] : Fin 2 → ℂ) i) / 2 := hw _ hexp
    rw [hr1] at h1
    norm_num [Fin.sum_univ_two] at h1

/-- **Statement 3: the two hypotheses are needed** ((a) and (b) together). -/
theorem weighted_rate_needs :
    ((∀ i, ∑ j, (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j = 1) ∧
      ¬ (∀ j, ∑ i, (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j = 1) ∧
      IsUnit (kernel (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 +
        Matrix.vecMulVec (fun _ => ((2 : ℕ) : ℂ)⁻¹) (fun _ => 1)) ∧
      (∃ zs, IsWeightedRootFunction (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] zs ∧
        -Complex.I * (deriv zs 0 / zs 0) ≠ (∑ i, (![1, 0] : Fin 2 → ℂ) i) / 2) ∧
      ∀ zs, IsWeightedRootFunction (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] zs →
        -Complex.I * (deriv zs 0 / zs 0) = 2 / 3) ∧
    ((∀ i, ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = 1) ∧
      (∀ j, ∑ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = 1) ∧
      ¬ IsUnit (kernel (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 +
        Matrix.vecMulVec (fun _ => ((2 : ℕ) : ℂ)⁻¹) (fun _ => 1)) ∧
      IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] (fun v => Complex.exp (Complex.I * v)) ∧
      IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] (fun _ => 1) ∧
      -Complex.I * (deriv (fun v : ℂ => Complex.exp (Complex.I * v)) 0 / Complex.exp (Complex.I * 0)) = 1 ∧
      -Complex.I * (deriv (fun _ : ℂ => (1 : ℂ)) 0 / 1) = 0 ∧
      (¬ ∃ w : ℂ, ∀ zs, IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] zs →
        -Complex.I * (deriv zs 0 / zs 0) = w) ∧
      ¬ ∀ zs, IsWeightedRootFunction (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] zs →
        -Complex.I * (deriv zs 0 / zs 0) = (∑ i, (![1, 0] : Fin 2 → ℂ) i) / 2) :=
  ⟨weighted_rate_needs_columns, weighted_rate_needs_simple⟩

/-! ## The two motions on the 320 turns -/

/-- Statement 1 on the matrix of the `320` turns: every weight `c` on the turns moves the unit root at
`(Σ_τ c_τ)/320`. -/
theorem wholeC_rate (c : RestEnergy.Turn → ℂ) :
    (∃ zs, IsWeightedRootFunction RootMotions.wholeC c zs) ∧
      ∀ zs, IsWeightedRootFunction RootMotions.wholeC c zs →
        -Complex.I * (deriv zs 0 / zs 0) = (∑ τ, c τ) / 320 := by
  have key := weighted_rate (T := RootMotions.wholeC) (m := 320) RestEnergy.card_turn (by norm_num)
    RootMotions.wholeC_row_sum RootMotions.wholeC_col_sum RootMotions.wholeC_isUnit c
  rw [Nat.cast_ofNat] at key
  exact key

/-- **Statement 4: the mark of a detection.** A weight `b` on one turn `α` moves the unit root of the `320`
turns at `b/320`, whichever turn carries it. -/
theorem motion_of_detection (α : RestEnergy.Turn) (b : ℂ) :
    (∃ zs, IsWeightedRootFunction RootMotions.wholeC (fun τ => if τ = α then b else 0) zs) ∧
      ∀ zs, IsWeightedRootFunction RootMotions.wholeC (fun τ => if τ = α then b else 0) zs →
        -Complex.I * (deriv zs 0 / zs 0) = b / 320 := by
  obtain ⟨hex, hall⟩ := wholeC_rate fun τ => if τ = α then b else 0
  refine ⟨hex, fun zs hz => ?_⟩
  rw [hall zs hz]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The turn of a source that leaves along `h`: a turn at the outcome of equal answers whose line out is `h`. -/
def IsSourceTurn (h : Fin 5) (τ : RestEnergy.Turn) : Prop := τ.1.1.1.1 = ∅ ∧ τ.1.2 = h

instance decidableIsSourceTurn (h : Fin 5) : DecidablePred (IsSourceTurn h) := fun τ =>
  inferInstanceAs (Decidable (τ.1.1.1.1 = ∅ ∧ τ.1.2 = h))

/-- What the source registers on one cycle of its turn: one on every kept turn, and on its own turn the
loops whose first line is its line of departure, with their windings. -/
noncomputable def registered (h : Fin 5) (τe : RestEnergy.Turn) (e : ZMod 2) : RestEnergy.Turn → ℝ :=
  fun τ => (if τ ∈ Recurrence.retainedTurns h then 1 else 0) +
    (if τ = τe then 1 + RepeatedReturns.repeatedReturns e else 0)

/-- One on each kept turn adds up to `296`. -/
theorem sum_kept_one (h : Fin 5) :
    ∑ τ : RestEnergy.Turn, (if τ ∈ Recurrence.retainedTurns h then (1 : ℝ) else 0) = 296 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Recurrence.card_retainedTurns, nsmul_eq_mul,
    mul_one]
  norm_num

/-- **Statement 5: what the source registers adds up to the length of its history**, `1 + 296 + N`. -/
theorem sum_registered (h : Fin 5) (τe : RestEnergy.Turn) (e : ZMod 2) :
    ∑ τ, registered h τe e τ = Recurrence.historyLength e := by
  simp only [registered]
  rw [Finset.sum_add_distrib, sum_kept_one, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ τe),
    Recurrence.historyLength]
  ring

/-- **A source turn is not kept.** -/
theorem isSourceTurn_not_retained {h : Fin 5} {τe : RestEnergy.Turn} (hs : IsSourceTurn h τe) :
    τe ∉ Recurrence.retainedTurns h := by
  rw [Recurrence.retainedTurns, Finset.mem_filter, not_and]
  intro _ hr
  exact hr (Or.inl hs.1)

/-- **There are four source turns along every line**: one for each line of arrival other than `h`. -/
theorem card_sourceTurns :
    ∀ h : Fin 5, (Finset.univ.filter fun τ : RestEnergy.Turn => IsSourceTurn h τ).card = 4 := by
  decide +kernel

/-- **Statement 6: what the source registers moves the root at `(1 + 296 + N)/320`.** -/
theorem motion_of_registered (h : Fin 5) (τe : RestEnergy.Turn) (e : ZMod 2) :
    (∃ zs, IsWeightedRootFunction RootMotions.wholeC (fun τ => ((registered h τe e τ : ℝ) : ℂ)) zs) ∧
      ∀ zs, IsWeightedRootFunction RootMotions.wholeC (fun τ => ((registered h τe e τ : ℝ) : ℂ)) zs →
        -Complex.I * (deriv zs 0 / zs 0) = (Recurrence.historyLength e : ℂ) / 320 := by
  obtain ⟨hex, hall⟩ := wholeC_rate fun τ => ((registered h τe e τ : ℝ) : ℂ)
  refine ⟨hex, fun zs hz => ?_⟩
  rw [hall zs hz, ← sum_registered h τe e, Complex.ofReal_sum]

/-! ## The cycle of the source turn -/

-- A hypothesis `α ∈ Recurrence.retainedTurns h` (a set of the `320` turns, given by their enumeration) reaches
-- the default recursion limit, and the comparison of the names of variables with the names of constructors
-- fails on it: the limit is raised, and that comparison is not made.
set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
/-- **Statement 7: the cycle of the source turn.** For the mean visits `v` between two occurrences of a source
turn `τe`, every kept turn occurs once in the mean, and the kept turns `296` times in all. -/
theorem cycle_of_source (h : Fin 5) (τe : RestEnergy.Turn) (hs : IsSourceTurn h τe) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ, τ ≠ τe → v τ = RestEnergy.turnWalk τ τe +
      ∑ σ ∈ Finset.univ.erase τe, RestEnergy.turnWalk τ σ * v σ) :
    ∑ τ ∈ Recurrence.retainedTurns h, v τ = 296 ∧ ∀ α ∈ Recurrence.retainedTurns h, v α = 1 := by
  have hall : ∀ α ∈ Recurrence.retainedTurns h, v α = 1 := by
    intro α hα
    refine RestEnergy.mean_visits_eq_one τe v hv α fun hαe => ?_
    rw [hαe] at hα
    exact isSourceTurn_not_retained hs hα
  refine ⟨?_, hall⟩
  rw [Finset.sum_congr rfl hall, Finset.sum_const, Recurrence.card_retainedTurns, nsmul_eq_mul, mul_one]
  norm_num

/-! ## The loops whose first line is the line of departure -/

/-- **Statement 8: the first line.** Wherever `1 - T z σ` is invertible, the loops whose first line is `h`,
taken five times, are all the loops, and the same holds for the loops whose last line differs from their first:
an entry depends only on whether the last line is the first (`ClosedLoops.loop_mul_denominator`). -/
theorem loop_first_line (σ : Bool) (z : ℂ) (hz : IsUnit (1 - ClosedLoops.T z σ)) (h : Fin 5) :
    5 * ∑ s', ClosedLoops.loop z σ h s' = ∑ s, ∑ s', ClosedLoops.loop z σ s s' ∧
      5 * ∑ s' ∈ Finset.univ.erase h, ClosedLoops.loop z σ h s' =
        ∑ s, ∑ s' ∈ Finset.univ.erase s, ClosedLoops.loop z σ s s' := by
  have hD := ClosedLoops.denominator_ne_zero σ z hz
  constructor
  · apply mul_right_cancel₀ hD
    rw [ClosedLoops.sum_all σ z hz, mul_assoc, Finset.sum_mul,
      Finset.sum_congr rfl fun s' _ => ClosedLoops.loop_mul_denominator σ z hz h s', ClosedLoops.sum_classValue]
    ring
  · apply mul_right_cancel₀ hD
    have e : ∀ s' ∈ Finset.univ.erase h, ClosedLoops.loop z σ h s' * ClosedLoops.denominator σ z =
        z / 5 * ClosedLoops.classValue σ z 3 := by
      intro s' hs'
      rw [ClosedLoops.loop_mul_denominator σ z hz, ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hs'))]
    rw [ClosedLoops.sum_ne σ z hz, mul_assoc, Finset.sum_mul, Finset.sum_congr rfl e, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : ((5 - 1 : ℕ) : ℂ) = 4 := by norm_num
    rw [h4]
    ring

/-- The loops wound `j` times whose first line is `h`, with the law conditional on the first line:
`ClosedLoops.woundLoops` with the sum over the first line replaced by five times its term at `h`. -/
noncomputable def woundLoopsFrom (h : Fin 5) (j : ℕ) : ℂ :=
  if j = 1 then 5 * ∑ s', ClosedLoops.loop (ClosedLoops.windingWeight 1) true h s'
  else 5 * ∑ s' ∈ Finset.univ.erase h, ClosedLoops.loop (ClosedLoops.windingWeight j) (decide (Odd j)) h s'

/-- The winding terms of the loops whose first line is `h`, with the law conditional on the first line:
`ClosedLoops.windingTerm` with the sum over the first line replaced by five times its term at `h`. -/
noncomputable def windingTermFrom (h : Fin 5) (j : ℕ) : ℂ :=
  if j = 0 then 5 * ∑ s', ClosedLoops.loop 1 false h s' else (-1) ^ j * woundLoopsFrom h j

theorem woundLoopsFrom_eq (h : Fin 5) {j : ℕ} (hj : 1 ≤ j) : woundLoopsFrom h j = ClosedLoops.woundLoops j := by
  have hz : ∀ σ, IsUnit (1 - ClosedLoops.T (ClosedLoops.windingWeight j) σ) := fun σ =>
    ClosedLoops.isUnit_of_norm_lt σ (ClosedLoops.norm_windingWeight_lt hj)
  rw [woundLoopsFrom, ClosedLoops.woundLoops]
  split_ifs with h1
  · subst h1
    exact (loop_first_line true _ (hz true) h).1
  · exact (loop_first_line _ _ (hz _) h).2

/-- **Statement 9: the winding terms from the line of departure are the winding terms.** -/
theorem windingTermFrom_eq (h : Fin 5) (j : ℕ) : windingTermFrom h j = ClosedLoops.windingTerm j := by
  rw [windingTermFrom, ClosedLoops.windingTerm]
  split_ifs with h0
  · exact (loop_first_line false 1 (ClosedLoops.isUnit_one false) h).1
  · rw [woundLoopsFrom_eq h (by omega)]

/-- **Statement 9: the loops that leave along `h`, with their windings, add up to `1 + N`**, the weight that
`registered` puts on the source turn. -/
theorem hasSum_windingTermFrom (h : Fin 5) (e : ZMod 2) :
    HasSum (windingTermFrom h) ((1 + RepeatedReturns.repeatedReturns e : ℝ) : ℂ) := by
  have hf : windingTermFrom h = ClosedLoops.windingTerm := funext (windingTermFrom_eq h)
  rw [hf]
  exact ClosedLoops.hasSum_windingTerm e

/-! ## The weight of one recurrence is the ratio of two motions of one root -/

/-- `(a/320)/(b/320) = a/b`. -/
theorem ratio_320 (a b : ℂ) : (a / 320) / (b / 320) = a / b := by
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ (by norm_num : (320 : ℂ) ≠ 0)]

/-- **Statement 10: the weight of one recurrence is the ratio of two motions of one root.** The motion of the
unit root of the `320` turns under the mark `ν H` of a successful detection on a turn `α`, over its motion under
what the source registers on one cycle of its turn, is `δ`; both root functions exist. -/
theorem recurrence_is_ratio (h : Fin 5) (τe α : RestEnergy.Turn) (e : ZMod 2) :
    (∃ zd, IsWeightedRootFunction RootMotions.wholeC (fun τ => if τ = α then
        (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0) zd) ∧
    (∃ zr, IsWeightedRootFunction RootMotions.wholeC (fun τ => ((registered h τe e τ : ℝ) : ℂ)) zr) ∧
    ∀ zd zr, IsWeightedRootFunction RootMotions.wholeC (fun τ => if τ = α then
        (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0) zd →
      IsWeightedRootFunction RootMotions.wholeC (fun τ => ((registered h τe e τ : ℝ) : ℂ)) zr →
      (-Complex.I * (deriv zd 0 / zd 0)) / (-Complex.I * (deriv zr 0 / zr 0)) =
        (Recurrence.recurrenceWeight e : ℂ) := by
  obtain ⟨hd, hda⟩ :=
    motion_of_detection α (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ)
  obtain ⟨hr, hra⟩ := motion_of_registered h τe e
  refine ⟨hd, hr, fun zd zr hzd hzr => ?_⟩
  rw [hda zd hzd, hra zr hzr, ratio_320, Recurrence.recurrenceWeight_eq, Complex.ofReal_div]

/-- **Statement 11: a common factor cancels.** With both weights multiplied by one `k`, the two motions are
multiplied by `k`; for `k ≠ 0` their ratio is still `δ`; for `k = 0` both motions vanish, and the ratio, `0/0`
in the convention of the division, is `0`. -/
theorem ratio_common_factor (h : Fin 5) (τe α : RestEnergy.Turn) (e : ZMod 2) (k : ℂ) :
    (∃ zd, IsWeightedRootFunction RootMotions.wholeC (fun τ => k * (if τ = α then
        (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0)) zd) ∧
    (∃ zr, IsWeightedRootFunction RootMotions.wholeC (fun τ => k * ((registered h τe e τ : ℝ) : ℂ)) zr) ∧
    ∀ zd zr, IsWeightedRootFunction RootMotions.wholeC (fun τ => k * (if τ = α then
        (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0)) zd →
      IsWeightedRootFunction RootMotions.wholeC (fun τ => k * ((registered h τe e τ : ℝ) : ℂ)) zr →
      -Complex.I * (deriv zd 0 / zd 0) =
          k * ((((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) / 320) ∧
        -Complex.I * (deriv zr 0 / zr 0) = k * ((Recurrence.historyLength e : ℂ) / 320) ∧
        (k ≠ 0 → (-Complex.I * (deriv zd 0 / zd 0)) / (-Complex.I * (deriv zr 0 / zr 0)) =
          (Recurrence.recurrenceWeight e : ℂ)) ∧
        (k = 0 → -Complex.I * (deriv zd 0 / zd 0) = 0 ∧ -Complex.I * (deriv zr 0 / zr 0) = 0 ∧
          (-Complex.I * (deriv zd 0 / zd 0)) / (-Complex.I * (deriv zr 0 / zr 0)) = 0) := by
  obtain ⟨hdx, hda⟩ := wholeC_rate fun τ => k * (if τ = α then
    (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0)
  obtain ⟨hrx, hra⟩ := wholeC_rate fun τ => k * ((registered h τe e τ : ℝ) : ℂ)
  have hsd : ∑ τ : RestEnergy.Turn, k * (if τ = α then
      (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0) =
      k * (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ α)]
  have hsr : ∑ τ : RestEnergy.Turn, k * ((registered h τe e τ : ℝ) : ℂ) =
      k * (Recurrence.historyLength e : ℂ) := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_registered]
  refine ⟨hdx, hrx, fun zd zr hzd hzr => ?_⟩
  have e1 : -Complex.I * (deriv zd 0 / zd 0) =
      k * ((((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) / 320) := by
    rw [hda zd hzd, hsd, mul_div_assoc]
  have e2 : -Complex.I * (deriv zr 0 / zr 0) = k * ((Recurrence.historyLength e : ℂ) / 320) := by
    rw [hra zr hzr, hsr, mul_div_assoc]
  refine ⟨e1, e2, fun hk => ?_, fun hk => ?_⟩
  · rw [e1, e2, mul_div_mul_left _ _ hk, ratio_320, Recurrence.recurrenceWeight_eq, Complex.ofReal_div]
  · rw [e1, e2, hk, zero_mul, zero_mul, div_zero]
    exact ⟨rfl, rfl, rfl⟩

/-- **Statement 12: the controls.** With the count one on all the turns in the place of the registered count
the ratio is `ν H/320`; with the count on the kept turns alone it is `ν H/296`; neither is `δ`, since
`297 < 1 + 296 + N < 320` (the lower bound `Recurrence.historyLength_gt`, the upper bound from
`RepeatedReturns.repeatedReturns_enclosure`). -/
theorem ratio_controls (h : Fin 5) (α : RestEnergy.Turn) (e : ZMod 2) :
    (∃ zr, IsWeightedRootFunction RootMotions.wholeC (fun _ => 1) zr) ∧
    (∃ zr, IsWeightedRootFunction RootMotions.wholeC
      (fun τ => if τ ∈ Recurrence.retainedTurns h then 1 else 0) zr) ∧
    (∀ zd zr, IsWeightedRootFunction RootMotions.wholeC (fun τ => if τ = α then
        (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0) zd →
      IsWeightedRootFunction RootMotions.wholeC (fun _ => 1) zr →
      (-Complex.I * (deriv zd 0 / zd 0)) / (-Complex.I * (deriv zr 0 / zr 0)) =
        (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap / 320 : ℝ) : ℂ)) ∧
    (∀ zd zr, IsWeightedRootFunction RootMotions.wholeC (fun τ => if τ = α then
        (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0) zd →
      IsWeightedRootFunction RootMotions.wholeC
        (fun τ => if τ ∈ Recurrence.retainedTurns h then 1 else 0) zr →
      (-Complex.I * (deriv zd 0 / zd 0)) / (-Complex.I * (deriv zr 0 / zr 0)) =
        (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap / 296 : ℝ) : ℂ)) ∧
    (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap / 320 ≠ Recurrence.recurrenceWeight e ∧
    (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap / 296 ≠ Recurrence.recurrenceWeight e ∧
    297 < Recurrence.historyLength e ∧ Recurrence.historyLength e < 320 := by
  obtain ⟨hd, hda⟩ :=
    motion_of_detection α (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ)
  obtain ⟨ha, haa⟩ := wholeC_rate fun _ => (1 : ℂ)
  obtain ⟨hk, hka⟩ := wholeC_rate fun τ => if τ ∈ Recurrence.retainedTurns h then (1 : ℂ) else 0
  have hsa : ∑ _τ : RestEnergy.Turn, (1 : ℂ) = 320 := by
    rw [Finset.sum_const, Finset.card_univ, RestEnergy.card_turn, nsmul_eq_mul, mul_one]
    norm_num
  have hsk : ∑ τ : RestEnergy.Turn, (if τ ∈ Recurrence.retainedTurns h then (1 : ℂ) else 0) = 296 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Recurrence.card_retainedTurns, nsmul_eq_mul,
      mul_one]
    norm_num
  have hνH : (0 : ℝ) < (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap :=
    mul_pos Recurrence.stepWeight_pos Recurrence.overlap_pos
  have hD1 := Recurrence.historyLength_gt e
  have hD2 : Recurrence.historyLength e < 320 := by
    have h1 : RepeatedReturns.repeatedReturns e < 1 :=
      lt_trans (RepeatedReturns.repeatedReturns_enclosure e).2 (by norm_num)
    rw [Recurrence.historyLength]
    linarith
  refine ⟨ha, hk, fun zd zr hzd hzr => ?_, fun zd zr hzd hzr => ?_, fun heq => ?_, fun heq => ?_, hD1, hD2⟩
  · rw [hda zd hzd, haa zr hzr, hsa, ratio_320, Complex.ofReal_div, Complex.ofReal_ofNat]
  · rw [hda zd hzd, hka zr hzr, hsk, ratio_320, Complex.ofReal_div, Complex.ofReal_ofNat]
  · have hDne : Recurrence.historyLength e ≠ 0 := ne_of_gt (by linarith)
    rw [Recurrence.recurrenceWeight_eq, div_eq_div_iff (by norm_num) hDne] at heq
    have h1 := mul_left_cancel₀ hνH.ne' heq
    linarith
  · have hDne : Recurrence.historyLength e ≠ 0 := ne_of_gt (by linarith)
    rw [Recurrence.recurrenceWeight_eq, div_eq_div_iff (by norm_num) hDne] at heq
    have h1 := mul_left_cancel₀ hνH.ne' heq
    linarith

/-- **Statement 13: the closed equation.** For every `π`, `x = π + δ x` has the one solution `π/(1 - δ)`, the
sum of `π δ^n`; at `π = 27/3700 = (60/296)(9/250)` the solution is the strength `Strengths.strengthTwo`. -/
theorem closed_equation (e : ZMod 2) (π : ℝ) :
    (∀ x : ℝ, x = π + Recurrence.recurrenceWeight e * x ↔ x = π / (1 - Recurrence.recurrenceWeight e)) ∧
    HasSum (fun n : ℕ => π * Recurrence.recurrenceWeight e ^ n) (π / (1 - Recurrence.recurrenceWeight e)) ∧
    (27 / 3700 : ℝ) = 60 / 296 * (9 / 250) ∧
    (27 / 3700 : ℝ) / (1 - Recurrence.recurrenceWeight e) = Strengths.strengthTwo e := by
  obtain ⟨h0, h1, h2⟩ := Recurrence.recurrenceWeight_bounds e
  have hδ1 : Recurrence.recurrenceWeight e < 1 := by linarith
  have hne : (1 : ℝ) - Recurrence.recurrenceWeight e ≠ 0 := (sub_pos.2 hδ1).ne'
  refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_, by norm_num, ?_⟩
  · rw [eq_div_iff hne]
    linear_combination hx
  · have hx' := (eq_div_iff hne).1 hx
    linear_combination hx'
  · have hg := (hasSum_geometric_of_lt_one h0.le hδ1).mul_left π
    rw [div_eq_mul_inv]
    exact hg
  · rw [← inv_inv (Strengths.strengthTwo e), Recurrence.inverse_strengthTwo e, mul_inv, div_eq_mul_inv]
    norm_num

/-- **Statement 14: the cycle of the source turn, in one statement.** What the source registers adds up to
`1 + 296 + N` and its turn is not kept; the loops that leave along its line, with their windings, add up to
`1 + N`; the weight of one recurrence is the ratio of the two motions of the unit root; and the closed
equation `x = π + δ x` gives the strength. -/
theorem source_cycle (h : Fin 5) (τe α : RestEnergy.Turn) (hs : IsSourceTurn h τe) (e : ZMod 2) :
    (∑ τ, registered h τe e τ = Recurrence.historyLength e ∧ τe ∉ Recurrence.retainedTurns h) ∧
    HasSum (windingTermFrom h) ((1 + RepeatedReturns.repeatedReturns e : ℝ) : ℂ) ∧
    ((∃ zd, IsWeightedRootFunction RootMotions.wholeC (fun τ => if τ = α then
        (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0) zd) ∧
      (∃ zr, IsWeightedRootFunction RootMotions.wholeC (fun τ => ((registered h τe e τ : ℝ) : ℂ)) zr) ∧
      ∀ zd zr, IsWeightedRootFunction RootMotions.wholeC (fun τ => if τ = α then
          (((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap : ℝ) : ℂ) else 0) zd →
        IsWeightedRootFunction RootMotions.wholeC (fun τ => ((registered h τe e τ : ℝ) : ℂ)) zr →
        (-Complex.I * (deriv zd 0 / zd 0)) / (-Complex.I * (deriv zr 0 / zr 0)) =
          (Recurrence.recurrenceWeight e : ℂ)) ∧
    ((∀ π x : ℝ, x = π + Recurrence.recurrenceWeight e * x ↔ x = π / (1 - Recurrence.recurrenceWeight e)) ∧
      (∀ π : ℝ, HasSum (fun n : ℕ => π * Recurrence.recurrenceWeight e ^ n)
        (π / (1 - Recurrence.recurrenceWeight e))) ∧
      (27 / 3700 : ℝ) = 60 / 296 * (9 / 250) ∧
      (27 / 3700 : ℝ) / (1 - Recurrence.recurrenceWeight e) = Strengths.strengthTwo e) :=
  ⟨⟨sum_registered h τe e, isSourceTurn_not_retained hs⟩, hasSum_windingTermFrom h e,
    recurrence_is_ratio h τe α e,
    ⟨fun π => (closed_equation e π).1, fun π => (closed_equation e π).2.1, (closed_equation e 0).2.2.1,
      (closed_equation e 0).2.2.2⟩⟩

end

end ClosedDescription.SourceCycle
