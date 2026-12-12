import Mathlib
import Problem.System
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Strengths
import ClosedDescription.History.Recurrence
import ClosedDescription.History.OneShift

/-!
# The history as a realization, and the exponents of the overlap

The library writes the source in its two roles, the end that detects (index `0`) and its own history (index
`1`), as the symmetric matrix `Recurrence.historyMatrix b D = [[1, b], [b, D]]`: equal couplings in the two
directions are written into the definition. Here the couplings are two, `u` from the history to the end and
`v` from the end to the history, and nothing rests on that choice.

* **The entry at the detecting end.** `det [[1, u], [v, D]] = D - u v`; the entry `(0, 0)` of the inverse is
  `D/(D - u v)` for every `u v D` (where the matrix is singular both sides are `0`), and `(1 - u v/D)⁻¹` for
  `D ≠ 0`; it is `1` when a coupling vanishes and `0` when `D = 0`, `u v ≠ 0` (`inv_entry`,
  `detecting_entry`). The second form needs `D ≠ 0` (`second_form_needs_history`).
* **A rescaling of the history coordinate.** `[[1, u/l], [l v, D]] = diag(1, l) [[1, u], [v, D]] diag(1, 1/l)`
  for `l ≠ 0`; every closed product at the detecting end, the determinant and the entry of the inverse are
  unchanged (`history_rescaling`).
* **The product alone.** The entry depends on `u v` only (`entry_of_product`). For `u v > 0` the symmetric
  matrix `historyMatrix (√(u v)) D` is one of the coordinates (`symmetric_coordinate`); for `u v < 0` no real
  symmetric coordinate exists (`no_symmetric_coordinate`); for `u ≠ 0`, `v = 0` no rescaling makes the two
  couplings equal (`no_rescaling_of_one_coupling`). A rescaling with equal couplings exists exactly when
  `u v > 0` or `u = v = 0` (`exists_equal_couplings_iff`). The only number of the couplings that the response
  holds is their product, measured on a round trip.
* **The sum over the round trips.** For `D ≠ 0`, `|u v/D| < 1`, the entry is `Σ_j (u v/D)^j`
  (`hasSum_round_trips`).
* **The numbers of the library.** For every splitting `u v = ν H` the entry is `1/(1 - δ)`, the sum of the
  recurrences `Σ δ^j`, and `1/g₂ = (3700/27)/entry`: the second strength is the same in every coordinate of
  the history (`entry_of_library`).
* **The exponents of the overlap.** A root `zf` with `zf 0 = 1` that moves at the rate `-ν`, taken `m + 1`
  times at the insertion `a/(m + 1)`, tends to `e^{-ν a}` (`tendsto_root_pow`). For a root of the rate of a
  detection on a step, at `a = ±τ/4`, the limits are the two weights `heldRight τ`, `heldLeft τ` of a joint
  outcome held for `τ` quarter turns, whose product is `1` (`held_limits`); such a root exists
  (`exists_held_family`); the overlap `H` is the limit of its own formula in these powers (`overlap_limit`).
* **One statement.** The product alone with the symmetric coordinate, the numbers of the library and the
  overlap as a limit (`history_realization`).

Thing: the source in its two roles, the end that detects and its own history; a joint outcome held for a number of quarter turns.
Unknown: what of the two couplings the response holds; the two weights of a held outcome.
Uses: `Recurrence` (`historyMatrix`, `historyLength`, `recurrenceWeight`, `recurrenceFactor_eq`, `hasSum_recurrence`, `inverse_strengthTwo`, `heldRight`, `heldLeft`, `sameOutcome`, `Zplus_eq`, `Zminus_eq`, `Zplus_pos`, `Zminus_pos`); `RepeatedReturns` (`stepWeight`, `spans`, `overlap`); `Strengths.strengthTwo`; `OneShift` (`rate_of_detection`, `rate_hypotheses_met`); `Problem.System.Fz`; Mathlib (the determinant, adjugate and inverse of a 2 × 2 matrix, diagonal matrices, the geometric series, the derivative of the logarithm, slopes, limits of sums, quotients, square roots and powers).
Gives: `inv_entry`, `detecting_entry`, `history_rescaling`, `entry_of_product`, `symmetric_coordinate`, `no_symmetric_coordinate`, `no_rescaling_of_one_coupling`, `exists_equal_couplings_iff`, `hasSum_round_trips`, `entry_of_library`, `tendsto_root_pow`, `held_limits`, `exists_held_family`, `overlap_limit`, `history_realization`.
-/

namespace ClosedDescription.HistoryRealization

open Filter Topology
open scoped Matrix

/-! ## The entry at the detecting end depends on the product alone -/

/-- The determinant of the source in its two roles. -/
theorem det_eq (u v D : ℝ) :
    (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ).det = D - u * v := by
  rw [Matrix.det_fin_two_of, one_mul]

/-- **The entry at the detecting end of the inverse, for every pair of couplings**: the inverse is the
inverse of the determinant times the adjugate `[[D, -u], [-v, 1]]`. Where the matrix is singular (`D = u v`)
the inverse is `0` and so is `D / 0`: the formula needs no hypothesis. -/
theorem inv_entry (u v D : ℝ) :
    (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = D / (D - u * v) := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of, one_mul, Ring.inverse_eq_inv']
  simp [div_eq_inv_mul]

/-- The second form of the entry, for `D ≠ 0`: `D/(D - u v) = (1 - u v/D)⁻¹`. -/
theorem entry_eq_inv (u v D : ℝ) (hD : D ≠ 0) : D / (D - u * v) = (1 - u * v / D)⁻¹ := by
  rw [one_sub_div hD, inv_div]

/-- **The entry at the detecting end.** The determinant is `D - u v`; for `D - u v ≠ 0` the entry `(0, 0)` of
the inverse is `D/(D - u v)`, and `(1 - u v/D)⁻¹` if also `D ≠ 0`; for `D ≠ 0` and a vanishing coupling it is
`1`; for `D = 0` and `u v ≠ 0` it is `0`. -/
theorem detecting_entry (u v D : ℝ) :
    (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ).det = D - u * v ∧
      (D - u * v ≠ 0 → (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = D / (D - u * v) ∧
        (D ≠ 0 → (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = (1 - u * v / D)⁻¹)) ∧
      (D ≠ 0 → (u = 0 ∨ v = 0) → (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = 1) ∧
      (D = 0 → u * v ≠ 0 → (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = 0) := by
  refine ⟨det_eq u v D, fun _ => ⟨inv_entry u v D, fun hD => ?_⟩, fun hD huv => ?_, fun hD _ => ?_⟩
  · rw [inv_entry, entry_eq_inv u v D hD]
  · rw [inv_entry]
    rcases huv with h | h <;> rw [h] <;> simp [hD]
  · rw [inv_entry, hD, zero_div]

/-- Without `D ≠ 0` the second form fails: at `D = 0`, `u v = 6` the entry is `0` and `(1 - u v/D)⁻¹ = 1`. -/
theorem second_form_needs_history :
    ¬ ∀ u v D : ℝ, (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = (1 - u * v / D)⁻¹ := by
  intro h
  have h1 := h 2 3 0
  rw [inv_entry] at h1
  norm_num at h1

/-! ### A rescaling of the history coordinate -/

/-- The rescaled couplings are the conjugate by `diag(1, l)`. -/
theorem rescaling (u v D l : ℝ) (hl : l ≠ 0) :
    (!![1, u / l; l * v, D] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![1, l] * !![1, u; v, D] * Matrix.diagonal ![1, l⁻¹] := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem diag_inv_mul {l : ℝ} (hl : l ≠ 0) :
    Matrix.diagonal ![(1 : ℝ), l⁻¹] * Matrix.diagonal ![1, l] = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [hl]

theorem diag_mul_inv {l : ℝ} (hl : l ≠ 0) :
    Matrix.diagonal ![(1 : ℝ), l] * Matrix.diagonal ![1, l⁻¹] = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [hl]

/-- The powers of a conjugate are the conjugates of the powers. -/
theorem conj_pow_of_mul_eq_one {R : Type*} [Monoid R] (S S' X : R) (h1 : S' * S = 1) (h2 : S * S' = 1)
    (n : ℕ) : (S * X * S') ^ n = S * X ^ n * S' := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, h2]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc S * X ^ k * S' * (S * X * S') = S * X ^ k * (S' * S) * X * S' := by
          simp only [mul_assoc]
      _ = S * (X ^ k * X) * S' := by
          rw [h1, mul_one]
          simp only [mul_assoc]

theorem rescaling_pow (u v D l : ℝ) (hl : l ≠ 0) (n : ℕ) :
    ((!![1, u / l; l * v, D] : Matrix (Fin 2) (Fin 2) ℝ) ^ n) 0 0 =
      ((!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ) ^ n) 0 0 := by
  rw [rescaling u v D l hl,
    conj_pow_of_mul_eq_one _ _ _ (diag_inv_mul hl) (diag_mul_inv hl) n,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp

/-- The rescaling keeps the product of the couplings. -/
theorem rescaling_product (u v l : ℝ) (hl : l ≠ 0) : u / l * (l * v) = u * v := by
  calc u / l * (l * v) = l / l * (u * v) := by ring
    _ = u * v := by rw [div_self hl, one_mul]

theorem rescaling_entry (u v D l : ℝ) (hl : l ≠ 0) :
    (!![1, u / l; l * v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 =
      (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 := by
  rw [inv_entry, inv_entry, rescaling_product u v l hl]

/-- **A rescaling of the history coordinate.** For `l ≠ 0`, `[[1, u/l], [l v, D]]` is the conjugate of
`[[1, u], [v, D]]` by `diag(1, l)`; every closed product at the detecting end, the determinant and the entry
of the inverse are the same for the two matrices. -/
theorem history_rescaling (u v D l : ℝ) (hl : l ≠ 0) :
    (!![1, u / l; l * v, D] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![1, l] * !![1, u; v, D] * Matrix.diagonal ![1, l⁻¹] ∧
      (∀ n : ℕ, ((!![1, u / l; l * v, D] : Matrix (Fin 2) (Fin 2) ℝ) ^ n) 0 0 =
        ((!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ) ^ n) 0 0) ∧
      (!![1, u / l; l * v, D] : Matrix (Fin 2) (Fin 2) ℝ).det =
        (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ).det ∧
      (!![1, u / l; l * v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 =
        (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 :=
  ⟨rescaling u v D l hl, rescaling_pow u v D l hl,
    by rw [det_eq, det_eq, rescaling_product u v l hl], rescaling_entry u v D l hl⟩

/-! ### The product alone -/

/-- **The product alone.** Two pairs of couplings with the same product give the same entry. -/
theorem entry_of_product (u v u' v' D : ℝ) (h : u * v = u' * v') :
    (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 =
      (!![1, u'; v', D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 := by
  rw [inv_entry, inv_entry, h]

/-- **The symmetric coordinate.** For `u v > 0` the rescaling `l = u/√(u v)` makes both couplings `√(u v)`:
the library's `historyMatrix (√(u v)) D` is one of the coordinates, with the same entry. -/
theorem symmetric_coordinate (u v D : ℝ) (h : 0 < u * v) :
    ∃ l : ℝ, l ≠ 0 ∧ u / l = Real.sqrt (u * v) ∧ l * v = Real.sqrt (u * v) ∧
      Recurrence.historyMatrix (Real.sqrt (u * v)) D =
        Matrix.diagonal ![1, l] * !![1, u; v, D] * Matrix.diagonal ![1, l⁻¹] ∧
      (Recurrence.historyMatrix (Real.sqrt (u * v)) D)⁻¹ 0 0 =
        (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 := by
  have hs : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 h
  have hss : Real.sqrt (u * v) * Real.sqrt (u * v) = u * v := Real.mul_self_sqrt h.le
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact lt_irrefl 0 h
  have hl : u / Real.sqrt (u * v) ≠ 0 := div_ne_zero hu hs.ne'
  have hul : u / (u / Real.sqrt (u * v)) = Real.sqrt (u * v) := by
    rw [div_div_eq_mul_div]
    calc u * Real.sqrt (u * v) / u = u / u * Real.sqrt (u * v) := by ring
      _ = Real.sqrt (u * v) := by rw [div_self hu, one_mul]
  have hlv : u / Real.sqrt (u * v) * v = Real.sqrt (u * v) := by
    calc u / Real.sqrt (u * v) * v
        = Real.sqrt (u * v) * Real.sqrt (u * v) / Real.sqrt (u * v) := by rw [hss]; ring
      _ = Real.sqrt (u * v) := by rw [mul_div_assoc, div_self hs.ne', mul_one]
  have hmat : Recurrence.historyMatrix (Real.sqrt (u * v)) D =
      !![1, u / (u / Real.sqrt (u * v)); u / Real.sqrt (u * v) * v, D] := by
    rw [hul, hlv]
    rfl
  refine ⟨u / Real.sqrt (u * v), hl, hul, hlv, hmat.trans (rescaling u v D _ hl), ?_⟩
  rw [hmat, rescaling_entry u v D _ hl]

/-- **No symmetric coordinate for a negative product.** For `u v < 0` no real `b` has `b² = u v`, no
rescaling makes the two couplings equal, and the entry is still `D/(D - u v)`. -/
theorem no_symmetric_coordinate (u v D : ℝ) (h : u * v < 0) :
    (∀ b : ℝ, b ^ 2 ≠ u * v) ∧ (∀ l : ℝ, l ≠ 0 → u / l ≠ l * v) ∧
      (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = D / (D - u * v) := by
  refine ⟨fun b hb => ?_, fun l hl hlv => ?_, inv_entry u v D⟩
  · have := sq_nonneg b
    linarith
  · have h1 : u = l * v * l := (div_eq_iff hl).1 hlv
    have h2 : u * v = (l * v) ^ 2 := by rw [h1]; ring
    have := sq_nonneg (l * v)
    linarith

/-- **One coupling alone.** For `u ≠ 0`, `v = 0` no rescaling makes the two couplings equal; the entry is still
`D/(D - u v)`. -/
theorem no_rescaling_of_one_coupling (u v D : ℝ) (hu : u ≠ 0) (hv : v = 0) :
    (∀ l : ℝ, l ≠ 0 → u / l ≠ l * v) ∧
      (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = D / (D - u * v) := by
  refine ⟨fun l hl h => ?_, inv_entry u v D⟩
  rw [hv, mul_zero] at h
  exact div_ne_zero hu hl h

/-- A rescaling with equal couplings exists exactly when `u v > 0` or `u = v = 0`. -/
theorem exists_equal_couplings_iff (u v : ℝ) :
    (∃ l : ℝ, l ≠ 0 ∧ u / l = l * v) ↔ 0 < u * v ∨ (u = 0 ∧ v = 0) := by
  constructor
  · rintro ⟨l, hl, h⟩
    have h1 : u = l * v * l := (div_eq_iff hl).1 h
    by_cases hv : v = 0
    · right
      refine ⟨?_, hv⟩
      rw [h1, hv]
      ring
    · left
      have h2 : u * v = (l * v) * (l * v) := by rw [h1]; ring
      rw [h2]
      exact mul_self_pos.2 (mul_ne_zero hl hv)
  · rintro (h | ⟨rfl, rfl⟩)
    · obtain ⟨l, hl, hul, hlv, -⟩ := symmetric_coordinate u v 0 h
      exact ⟨l, hl, hul.trans hlv.symm⟩
    · exact ⟨1, one_ne_zero, by ring⟩

/-! ### The sum over the round trips -/

/-- **The sum over the round trips.** For `D ≠ 0` and `|u v/D| < 1` the entry is `Σ_j (u v/D)^j`. -/
theorem hasSum_round_trips (u v D : ℝ) (hD : D ≠ 0) (h : |u * v / D| < 1) :
    HasSum (fun j : ℕ => (u * v / D) ^ j) ((!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0) := by
  rw [inv_entry, entry_eq_inv u v D hD]
  exact hasSum_geometric_of_abs_lt_one h

/-! ### The numbers of the library -/

/-- **The numbers of the library, in every coordinate of the history.** For every splitting `u v = ν H` the
entry at the detecting end is `1/(1 - δ)`, the sum of the recurrences, and `1/g₂ = (3700/27)/entry`. -/
theorem entry_of_library (e : ZMod 2) (u v : ℝ)
    (h : u * v = (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap) :
    (!![1, u; v, Recurrence.historyLength e] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 =
        1 / (1 - Recurrence.recurrenceWeight e) ∧
      HasSum (fun j : ℕ => Recurrence.recurrenceWeight e ^ j)
        ((!![1, u; v, Recurrence.historyLength e] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0) ∧
      (Strengths.strengthTwo e)⁻¹ =
        3700 / 27 / (!![1, u; v, Recurrence.historyLength e] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 := by
  have h1 : (!![1, u; v, Recurrence.historyLength e] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 =
      1 / (1 - Recurrence.recurrenceWeight e) := by
    rw [inv_entry, h, Recurrence.recurrenceFactor_eq]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    exact Recurrence.hasSum_recurrence e
  · rw [h1, Recurrence.inverse_strengthTwo, div_div_eq_mul_div, div_one]

/-! ## The exponents of the overlap -/

/-- **A root that moves at the rate `-ν`, taken many times at a fixed total insertion.** If `zf 0 = 1` and
`zf'(0) = -ν`, then `zf (a/(m + 1))^(m + 1) → e^{-ν a}`. -/
theorem tendsto_root_pow (zf : ℝ → ℝ) (ν : ℝ) (h0 : zf 0 = 1) (hz : HasDerivAt zf (-ν) 0) (a : ℝ) :
    Filter.Tendsto (fun m : ℕ => zf (a / (m + 1)) ^ (m + 1)) Filter.atTop
      (nhds (Real.exp (-(ν * a)))) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_div, h0, one_pow, mul_zero, neg_zero, Real.exp_zero]
    exact tendsto_const_nhds
  have hpt : Filter.Tendsto (fun m : ℕ => a / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a
    rw [mul_zero] at h
    refine h.congr (fun m => ?_)
    rw [mul_one_div]
  have hpt' : Filter.Tendsto (fun m : ℕ => a / ((m : ℝ) + 1)) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨hpt, Filter.Eventually.of_forall fun m => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero ha (by positivity)⟩
  have hlog : HasDerivAt (fun x => Real.log (zf x)) (-ν) 0 := by
    have h := hz.log (by rw [h0]; exact one_ne_zero)
    rwa [h0, div_one] at h
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hlog).comp hpt'
  have hlim : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1) * Real.log (zf (a / ((m : ℝ) + 1))))
      Filter.atTop (nhds (-(ν * a))) := by
    have h := hslope.const_mul a
    have e : a * -ν = -(ν * a) := by ring
    rw [e] at h
    refine h.congr (fun m => ?_)
    simp only [Function.comp_apply, slope_def_field, h0, Real.log_one, sub_zero]
    generalize Real.log (zf (a / ((m : ℝ) + 1))) = L
    rw [div_div_eq_mul_div]
    calc a * (L * ((m : ℝ) + 1) / a) = a / a * ((m : ℝ) + 1) * L := by ring
      _ = ((m : ℝ) + 1) * L := by rw [div_self ha, one_mul]
  have hpos : ∀ᶠ m : ℕ in Filter.atTop, 0 < zf (a / ((m : ℝ) + 1)) := by
    have hc : Filter.Tendsto (fun m : ℕ => zf (a / ((m : ℝ) + 1))) Filter.atTop (nhds 1) := by
      have h := hz.continuousAt.tendsto.comp hpt
      rwa [h0] at h
    exact hc.eventually (lt_mem_nhds one_pos)
  have hexp := (Real.continuous_exp.tendsto _).comp hlim
  refine hexp.congr' ?_
  filter_upwards [hpos] with m hm
  show Real.exp (((m : ℝ) + 1) * Real.log (zf (a / ((m : ℝ) + 1)))) = zf (a / ((m : ℝ) + 1)) ^ (m + 1)
  generalize zf (a / ((m : ℝ) + 1)) = z at hm ⊢
  rw [← (Nat.cast_succ m : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1), Real.exp_nat_mul, Real.exp_log hm]

/-- The weight held over `τ` quarter turns, one orientation: `e^{-ν (τ/4)}`. -/
theorem heldRight_eq (τ : ℕ) :
    Recurrence.heldRight τ = Real.exp (-((RepeatedReturns.stepWeight : ℝ) * ((τ : ℝ) / 4))) := by
  rw [Recurrence.heldRight, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  ring

/-- The weight held over `τ` quarter turns, the other orientation: `e^{-ν (-τ/4)}`. -/
theorem heldLeft_eq (τ : ℕ) :
    Recurrence.heldLeft τ = Real.exp (-((RepeatedReturns.stepWeight : ℝ) * (-((τ : ℝ) / 4)))) := by
  rw [Recurrence.heldLeft, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  ring

/-- The two held weights in the form of the overlap's sums: `e^{∓ν t/4}`. -/
theorem heldRight_eq_exp (t : ℕ) :
    Recurrence.heldRight t = Real.exp (-((RepeatedReturns.stepWeight : ℝ) * t / 4)) := by
  rw [heldRight_eq, mul_div_assoc]

theorem heldLeft_eq_exp (t : ℕ) :
    Recurrence.heldLeft t = Real.exp ((RepeatedReturns.stepWeight : ℝ) * t / 4) := by
  rw [heldLeft_eq, mul_neg, neg_neg, mul_div_assoc]

/-- The two held weights multiply to one. -/
theorem held_product (τ : ℕ) : Recurrence.heldLeft τ * Recurrence.heldRight τ = 1 := by
  rw [Recurrence.heldLeft, Recurrence.heldRight, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **The two weights of a held outcome as limits.** Every root family of the rate of a detection on a step
(the hypotheses of `OneShift.rate_of_detection`), taken `m + 1` times at the insertion `±(τ/4)/(m + 1)`,
tends to `heldRight τ` and to `heldLeft τ`; the two multiply to one. -/
theorem held_limits (zf : ℝ → ℝ) (z' : ℝ) (h0 : zf 0 = 1) (hz : HasDerivAt zf z' 0)
    (hroot : ∀ᶠ j in nhds (0 : ℝ),
      (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j) *
        Problem.System.Fz (zf j) = 1) (τ : ℕ) :
    Filter.Tendsto (fun m : ℕ => zf ((τ : ℝ) / 4 / (m + 1)) ^ (m + 1)) Filter.atTop
        (nhds (Recurrence.heldRight τ)) ∧
      Filter.Tendsto (fun m : ℕ => zf (-((τ : ℝ) / 4) / (m + 1)) ^ (m + 1)) Filter.atTop
        (nhds (Recurrence.heldLeft τ)) ∧
      Recurrence.heldLeft τ * Recurrence.heldRight τ = 1 := by
  have hz' : HasDerivAt zf (-(RepeatedReturns.stepWeight : ℝ)) 0 := by
    rw [← OneShift.rate_of_detection zf z' h0 hz hroot]
    exact hz
  refine ⟨?_, ?_, held_product τ⟩
  · rw [heldRight_eq]
    exact tendsto_root_pow zf _ h0 hz' _
  · rw [heldLeft_eq]
    exact tendsto_root_pow zf _ h0 hz' _

/-- **Such a family exists** (`OneShift.rate_hypotheses_met`), with the two limits for every `τ`. -/
theorem exists_held_family :
    ∃ zf : ℝ → ℝ, zf 0 = 1 ∧ HasDerivAt zf (-(RepeatedReturns.stepWeight : ℝ)) 0 ∧
      (∀ᶠ j in nhds (0 : ℝ),
        (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j) *
          Problem.System.Fz (zf j) = 1) ∧
      ∀ τ : ℕ,
        Filter.Tendsto (fun m : ℕ => zf ((τ : ℝ) / 4 / (m + 1)) ^ (m + 1)) Filter.atTop
            (nhds (Recurrence.heldRight τ)) ∧
          Filter.Tendsto (fun m : ℕ => zf (-((τ : ℝ) / 4) / (m + 1)) ^ (m + 1)) Filter.atTop
            (nhds (Recurrence.heldLeft τ)) := by
  obtain ⟨zf, h0, hz, hroot⟩ := OneShift.rate_hypotheses_met
  exact ⟨zf, h0, hz, hroot, fun τ =>
    ⟨(held_limits zf _ h0 hz hroot τ).1, (held_limits zf _ h0 hz hroot τ).2.1⟩⟩

/-- **The overlap as a limit.** For every root family of the rate of a detection, with the powers
`r m t = zf (t/4/(m + 1))^(m + 1)` and `l m t = zf (-(t/4)/(m + 1))^(m + 1)` on the spans `t`:
`(10/√(Σ_t r m t · Σ_t l m t))³ → H`. -/
theorem overlap_limit (zf : ℝ → ℝ) (z' : ℝ) (h0 : zf 0 = 1) (hz : HasDerivAt zf z' 0)
    (hroot : ∀ᶠ j in nhds (0 : ℝ),
      (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j) *
        Problem.System.Fz (zf j) = 1) :
    Filter.Tendsto (fun m : ℕ => (10 / Real.sqrt
        ((RepeatedReturns.spans.map (fun t : ℕ => zf ((t : ℝ) / 4 / (m + 1)) ^ (m + 1))).sum *
          (RepeatedReturns.spans.map (fun t : ℕ => zf (-((t : ℝ) / 4) / (m + 1)) ^ (m + 1))).sum)) ^ 3)
      Filter.atTop (nhds RepeatedReturns.overlap) := by
  have hR : ∀ t ∈ RepeatedReturns.spans,
      Filter.Tendsto (fun m : ℕ => zf ((t : ℝ) / 4 / (m + 1)) ^ (m + 1)) Filter.atTop
        (nhds (Real.exp (-((RepeatedReturns.stepWeight : ℝ) * t / 4)))) := by
    intro t _
    have h := (held_limits zf z' h0 hz hroot t).1
    rwa [heldRight_eq_exp] at h
  have hL : ∀ t ∈ RepeatedReturns.spans,
      Filter.Tendsto (fun m : ℕ => zf (-((t : ℝ) / 4) / (m + 1)) ^ (m + 1)) Filter.atTop
        (nhds (Real.exp ((RepeatedReturns.stepWeight : ℝ) * t / 4))) := by
    intro t _
    have h := (held_limits zf z' h0 hz hroot t).2.1
    rwa [heldLeft_eq_exp] at h
  have hA := tendsto_list_sum (f := fun (t m : ℕ) => zf ((t : ℝ) / 4 / (m + 1)) ^ (m + 1))
    (a := fun t : ℕ => Real.exp (-((RepeatedReturns.stepWeight : ℝ) * t / 4))) RepeatedReturns.spans hR
  have hB := tendsto_list_sum (f := fun (t m : ℕ) => zf (-((t : ℝ) / 4) / (m + 1)) ^ (m + 1))
    (a := fun t : ℕ => Real.exp ((RepeatedReturns.stepWeight : ℝ) * t / 4)) RepeatedReturns.spans hL
  have hApos : (0 : ℝ) < (RepeatedReturns.spans.map
      fun t : ℕ => Real.exp (-((RepeatedReturns.stepWeight : ℝ) * t / 4))).sum := by
    rw [← Recurrence.Zplus_eq]
    exact Recurrence.Zplus_pos
  have hBpos : (0 : ℝ) < (RepeatedReturns.spans.map
      fun t : ℕ => Real.exp ((RepeatedReturns.stepWeight : ℝ) * t / 4)).sum := by
    rw [← Recurrence.Zminus_eq]
    exact Recurrence.Zminus_pos
  have hs : Real.sqrt ((RepeatedReturns.spans.map
      fun t : ℕ => Real.exp (-((RepeatedReturns.stepWeight : ℝ) * t / 4))).sum *
      (RepeatedReturns.spans.map
        fun t : ℕ => Real.exp ((RepeatedReturns.stepWeight : ℝ) * t / 4)).sum) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos hApos hBpos)).ne'
  have h10 : Filter.Tendsto (fun _ : ℕ => (10 : ℝ)) Filter.atTop (nhds 10) := tendsto_const_nhds
  have h := (h10.div (hA.mul hB).sqrt hs).pow 3
  rw [RepeatedReturns.overlap]
  exact h

/-! ## One statement -/

/-- **The history as a realization.** The entry at the detecting end depends on the product of the two
couplings alone, and for a positive product the library's symmetric matrix is one of the coordinates; in every
coordinate with the product `ν H` the entry is `1/(1 - δ)`, the sum of the recurrences, and fixes the second
strength; and the overlap `H` is the limit of its own formula in the powers of every root of the rate of a
detection on a step. -/
theorem history_realization :
    (∀ u v u' v' D : ℝ, u * v = u' * v' →
        (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 =
          (!![1, u'; v', D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0) ∧
      (∀ u v D : ℝ, 0 < u * v →
        ∃ l : ℝ, l ≠ 0 ∧ u / l = Real.sqrt (u * v) ∧ l * v = Real.sqrt (u * v) ∧
          Recurrence.historyMatrix (Real.sqrt (u * v)) D =
            Matrix.diagonal ![1, l] * !![1, u; v, D] * Matrix.diagonal ![1, l⁻¹] ∧
          (Recurrence.historyMatrix (Real.sqrt (u * v)) D)⁻¹ 0 0 =
            (!![1, u; v, D] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0) ∧
      (∀ (e : ZMod 2) (u v : ℝ), u * v = (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap →
        (!![1, u; v, Recurrence.historyLength e] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 =
            1 / (1 - Recurrence.recurrenceWeight e) ∧
          HasSum (fun j : ℕ => Recurrence.recurrenceWeight e ^ j)
            ((!![1, u; v, Recurrence.historyLength e] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0) ∧
          (Strengths.strengthTwo e)⁻¹ =
            3700 / 27 / (!![1, u; v, Recurrence.historyLength e] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0) ∧
      (∀ (zf : ℝ → ℝ) (z' : ℝ), zf 0 = 1 → HasDerivAt zf z' 0 →
        (∀ᶠ j in nhds (0 : ℝ),
          (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j) *
            Problem.System.Fz (zf j) = 1) →
        Filter.Tendsto (fun m : ℕ => (10 / Real.sqrt
            ((RepeatedReturns.spans.map (fun t : ℕ => zf ((t : ℝ) / 4 / (m + 1)) ^ (m + 1))).sum *
              (RepeatedReturns.spans.map (fun t : ℕ => zf (-((t : ℝ) / 4) / (m + 1)) ^ (m + 1))).sum)) ^ 3)
          Filter.atTop (nhds RepeatedReturns.overlap)) :=
  ⟨entry_of_product, symmetric_coordinate, entry_of_library, overlap_limit⟩

end ClosedDescription.HistoryRealization
