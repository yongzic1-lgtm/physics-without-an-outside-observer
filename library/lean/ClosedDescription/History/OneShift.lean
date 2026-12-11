import Mathlib
import Problem.System
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Recurrence
import ClosedDescription.Turns.WalkNumbers
import ClosedDescription.Ends.Detection

/-!
# One law of what the system itself finds: the shift of the root of the equation of a cycle

A cycle of the history of a system (a return to a joint outcome; a recurrence of a transition) has a
series `G` with `G 1 = 1`; its norm is the derivative `D` of `G` at `1`. The cycle carries a mark with the
probability `p`: under the weight `e^j` on the mark the equation of the cycle is `m j * G z = 1`, with
`m 0 = 1` and the derivative `p` of `m` at `0` (for a mark carried with the probability `p`,
`m j = 1 - p + p e^j`). Its root `z j` near `1` moves at the rate `-z'(0)/z(0) = p/D`: what the cycle
carries, over its norm. The library meets this law three times, each time in a form of its own; here it is
stated once, and the three are its cases.

* **The law.** `z'(0) = -p/D` and `-z'(0)/z(0) = p/D` (`shift_of_mark`): the equation is the constant `1`
  near `0`, so its derivative `p + D z'(0)` vanishes. `D ≠ 0` is needed: for `D = 0` the equation forces
  `p = 0` and leaves `z'(0)` free (`shift_needs_norm`). The mark `1 - p + p e^j` (`hasDerivAt_mark`,
  `shift_of_mark_exp`). At `j = 0` the equation reads `m 0 * G 1 = 1` (`value_of_root`). The hypotheses
  are met for every norm `D ≠ 0` and every `p`, by the series `1 + D (z - 1)` (`exists_root_family`).
* **The cycle with both ends.** `z ↦ z R z` has the value `1` and the derivative `1 + R'(1)` at `1`
  (`both_ends`): one occurrence more, the departure at the detection, adds one to the norm.
* **The rate.** For the series `F` of the first returns (`F 1 = 1`, `F'(1) = 16`) and the probability
  `f = 9/250` that two arrivals give the same outcome, every root family moves at `-ν`, `ν = f/16` the
  weight of a detection on one step (`rate_of_detection`); the renewal pole marked once is the case
  `m j = 1 + j` (`pole_shift_of_mark`). The hypotheses are met: the local inverse of `F` at `1`, where
  `F` has the strict derivative `16`, gives a root family (`rate_hypotheses_met`).
* **The weight of one recurrence.** For every cycle with the norm `D = 1 + 296 + 𝒩` (the source's own
  history) that carries the mark with the probability `ν H` (`H` the overlap), the root moves at `-δ`,
  `δ` the weight of one recurrence (`recurrence_shift`, `recurrence_shift_exp`; the hypotheses are met:
  `recurrence_hypotheses_met`). The sum of the recurrences `Σ δ^j` and the entry at the detecting end of
  the inverse of `[[1, b], [b, D]]`, `b² = ν H`, are both `1/(1 - δ)`: the matrix is the elimination of
  the history written out (`recurrence_sum_eq_inverse`, `weight_of_recurrence`).
* **The norm of a recurrence.** `D = 1 + M + 𝒩`: one for the departure at the detection, where the
  recorded word is entered (the factor `z` of the cycle with both ends), the mean interval `M` to the next
  detecting transition, and the repeated returns
  `𝒩`, the sum over the first returns that are paths of the walk, with its closed form
  (`historyLength_three_terms`). Closed by that departure and carrying the mark, such a cycle moves
  at `-δ` (`recurrence_of_both_ends`).
* **The share of a set of transitions.** The zero of the law of the walk weighted by `e^j` on a set `T`
  of transitions moves at `|T|/320`, the share of `T` for every share that the exchanges keep; the entries
  of the weighted walk add up to the norm `320` at `j = 0` and carry `|T|` there, the derivative of their
  sum (`share_of_set`).
* **One law.** The three rates in one theorem, each what the cycle carries over its norm: `f/16`,
  `ν H / D`, `|T|/320` (`one_law`).

Thing: a cycle of the history of a system, and a mark that it carries.
Unknown: what the system itself finds of the mark.
Uses: `Problem.System` (`Fz`, `F_one`, `F_hasDerivAt_one`, `F_deriv_one`, `PhiC`); `Recurrence` (`sameOutcome`, `stepWeight_eq_rate`, `historyLength`, `historyLength_gt`, `roundTrip`, `roundTrip_sq`, `recurrenceWeight`, `recurrenceWeight_eq`, `one_sub_recurrenceWeight`, `recurrenceWeight_bounds`, `hasSum_recurrence`, `historyMatrix`, `historyMatrix_inv`, `retainedTurns`); `RepeatedReturns` (`stepWeight`, `overlap`, `overlap_le_one`, `repeatedReturns`, `weight`, `Traversal`, `traversalTerm`, `weight_eq`, `FneC`, `PhineC`); `RestEnergy` (`Turn`, `turnWalk`); `WalkNumbers.historyLength_eq_meanInterval`; `Detection` (`weighted`, `KeptByExchanges`, `zero_rate`, `shift_eq_share`, `sum_weighted`); Mathlib (derivatives, the inverse function theorem, the inverse of a matrix, sums).
Gives: `shift_of_mark`, `shift_of_mark_exp`, `exists_root_family`; `both_ends`; `rate_of_detection`, `pole_shift_of_mark`, `rate_hypotheses_met`; `recurrence_shift`, `weight_of_recurrence`; `historyLength_three_terms`, `recurrence_of_both_ends`; `share_of_set`; `one_law`.
-/

namespace ClosedDescription.OneShift

open scoped Matrix

/-! ## The law -/

/-- **The law.** A cycle with the series `G` (`G 1 = 1`, the norm `D = G'(1) ≠ 0`) that carries a mark with
the probability `p` (the weight `m`, `m 0 = 1`, `m'(0) = p`): every root family `zf` of `m j * G z = 1`
with `zf 0 = 1` moves at `zf'(0) = -p/D`, the rate `-zf'(0)/zf(0) = p/D`. -/
theorem shift_of_mark (G m zf : ℝ → ℝ) (D p z' : ℝ) (hG1 : G 1 = 1) (hG : HasDerivAt G D 1)
    (hD : D ≠ 0) (hm0 : m 0 = 1) (hm : HasDerivAt m p 0) (h0 : zf 0 = 1) (hz : HasDerivAt zf z' 0)
    (hroot : ∀ᶠ j in nhds (0 : ℝ), m j * G (zf j) = 1) :
    z' = -(p / D) ∧ -(deriv zf 0) / zf 0 = p / D := by
  have hG' : HasDerivAt G D (zf 0) := by
    rw [h0]
    exact hG
  have hcomp : HasDerivAt (fun j => G (zf j)) (D * z') 0 := hG'.comp 0 hz
  have hprod : HasDerivAt (fun j => m j * G (zf j)) (p * G (zf 0) + m 0 * (D * z')) 0 :=
    hm.mul hcomp
  have hconst : HasDerivAt (fun j => m j * G (zf j)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hroot
  have h := hprod.unique hconst
  rw [h0, hG1, hm0] at h
  have h1 : z' * D = -p := by linear_combination h
  have hz' : z' = -(p / D) := by
    rw [← neg_div, eq_div_iff hD]
    exact h1
  refine ⟨hz', ?_⟩
  rw [hz.deriv, h0, hz']
  ring

/-- **The norm must not vanish.** Without `D ≠ 0` the law fails: the constant series `G = 1` and the
constant weight `m = 1` (no mark, `p = 0`) have the root family `zf j = 1 + j`, which moves at `1`. -/
theorem shift_needs_norm :
    ¬ ∀ (G m zf : ℝ → ℝ) (D p z' : ℝ), G 1 = 1 → HasDerivAt G D 1 → m 0 = 1 → HasDerivAt m p 0 →
      zf 0 = 1 → HasDerivAt zf z' 0 → (∀ᶠ j in nhds (0 : ℝ), m j * G (zf j) = 1) → z' = -(p / D) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun j => 1 + j) 0 0 1 rfl
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)) rfl (hasDerivAt_const (0 : ℝ) (1 : ℝ)) (by norm_num)
    ((hasDerivAt_id' (0 : ℝ)).const_add 1) (by filter_upwards with j; norm_num)
  norm_num at h1

/-- At `j = 0` the equation of the cycle reads `m 0 * G 1 = 1`: the value `1` of the series at `1` and the
value `1` of the weight at `0` imply each other. -/
theorem value_of_root (G m zf : ℝ → ℝ) (h0 : zf 0 = 1)
    (hroot : ∀ᶠ j in nhds (0 : ℝ), m j * G (zf j) = 1) : G 1 = 1 ↔ m 0 = 1 := by
  have h := hroot.self_of_nhds
  rw [h0] at h
  constructor
  · intro hG1
    rw [hG1, mul_one] at h
    exact h
  · intro hm0
    rw [hm0, one_mul] at h
    exact h

/-- The weight `e^j` on a mark carried with the probability `p` is `1` at `0`. -/
theorem mark_zero (p : ℝ) : (1 - p + p * Real.exp 0 : ℝ) = 1 := by
  rw [Real.exp_zero]
  ring

/-- The weight `e^j` on a mark carried with the probability `p`, `m j = 1 - p + p e^j`, has the derivative
`p` at `0`. -/
theorem hasDerivAt_mark (p : ℝ) : HasDerivAt (fun j : ℝ => 1 - p + p * Real.exp j) p 0 := by
  have h := ((Real.hasDerivAt_exp 0).const_mul p).const_add (1 - p)
  exact h.congr_deriv (by rw [Real.exp_zero, mul_one])

/-- **The law for a mark carried with the probability `p`**: `(1 - p + p e^j) G (zf j) = 1`. -/
theorem shift_of_mark_exp (G zf : ℝ → ℝ) (D p z' : ℝ) (hG1 : G 1 = 1) (hG : HasDerivAt G D 1)
    (hD : D ≠ 0) (h0 : zf 0 = 1) (hz : HasDerivAt zf z' 0)
    (hroot : ∀ᶠ j in nhds (0 : ℝ), (1 - p + p * Real.exp j) * G (zf j) = 1) :
    z' = -(p / D) ∧ -(deriv zf 0) / zf 0 = p / D :=
  shift_of_mark G (fun j => 1 - p + p * Real.exp j) zf D p z' hG1 hG hD (mark_zero p)
    (hasDerivAt_mark p) h0 hz hroot

/-- **The hypotheses of the law are met** for every norm `D ≠ 0` and every probability `p`: the series
`G z = 1 + D (z - 1)` and the root family `zf j = 1 + ((1 - p + p e^j)⁻¹ - 1)/D`. -/
theorem exists_root_family (D p : ℝ) (hD : D ≠ 0) :
    ∃ G zf : ℝ → ℝ, G 1 = 1 ∧ HasDerivAt G D 1 ∧ zf 0 = 1 ∧ HasDerivAt zf (-(p / D)) 0 ∧
      ∀ᶠ j in nhds (0 : ℝ), (1 - p + p * Real.exp j) * G (zf j) = 1 := by
  have hm0 : (1 - p + p * Real.exp 0 : ℝ) ≠ 0 := by
    rw [mark_zero]
    exact one_ne_zero
  have hinv : HasDerivAt (fun j => (1 - p + p * Real.exp j)⁻¹)
      (-p / (1 - p + p * Real.exp 0) ^ 2) 0 :=
    (hasDerivAt_mark p).inv hm0
  refine ⟨fun z => 1 + D * (z - 1), fun j => 1 + ((1 - p + p * Real.exp j)⁻¹ - 1) / D,
    ?_, ?_, ?_, ?_, ?_⟩
  · show (1 : ℝ) + D * (1 - 1) = 1
    ring
  · have h := (((hasDerivAt_id' (1 : ℝ)).sub (hasDerivAt_const (1 : ℝ) (1 : ℝ))).const_mul D).const_add
      (1 : ℝ)
    exact h.congr_deriv (by ring)
  · show (1 : ℝ) + ((1 - p + p * Real.exp 0)⁻¹ - 1) / D = 1
    rw [mark_zero, inv_one, sub_self, zero_div, add_zero]
  · have h := ((hinv.sub (hasDerivAt_const (0 : ℝ) (1 : ℝ))).div_const D).const_add 1
    exact h.congr_deriv (by rw [mark_zero]; ring)
  · have hc : ∀ᶠ j in nhds (0 : ℝ), (1 - p + p * Real.exp j) ≠ 0 :=
      (hasDerivAt_mark p).continuousAt.eventually_ne hm0
    filter_upwards [hc] with j hj
    show (1 - p + p * Real.exp j) * (1 + D * (1 + ((1 - p + p * Real.exp j)⁻¹ - 1) / D - 1)) = 1
    calc (1 - p + p * Real.exp j) * (1 + D * (1 + ((1 - p + p * Real.exp j)⁻¹ - 1) / D - 1))
        = (1 - p + p * Real.exp j) * (1 + ((1 - p + p * Real.exp j)⁻¹ - 1) / D * D) := by ring
      _ = (1 - p + p * Real.exp j) * (1 - p + p * Real.exp j)⁻¹ := by
          rw [div_mul_cancel₀ _ hD]
          ring
      _ = 1 := mul_inv_cancel₀ hj

/-! ## The cycle with both ends -/

/-- **The cycle with both ends.** If `R 1 = 1` and `R'(1) = D₀`, the cycle `z ↦ z R z` has the value `1`
and the derivative `1 + D₀` at `1`: one occurrence more, the departure at the detection, adds one to the
norm. -/
theorem both_ends (R : ℝ → ℝ) (D₀ : ℝ) (hR1 : R 1 = 1) (hR : HasDerivAt R D₀ 1) :
    (fun z : ℝ => z * R z) 1 = 1 ∧ HasDerivAt (fun z : ℝ => z * R z) (1 + D₀) 1 := by
  refine ⟨?_, ?_⟩
  · show (1 : ℝ) * R 1 = 1
    rw [hR1, one_mul]
  · have h : HasDerivAt (fun z : ℝ => z * R z) (1 * R 1 + 1 * D₀) 1 :=
      (hasDerivAt_id' (1 : ℝ)).mul hR
    rw [hR1] at h
    exact h.congr_deriv (by ring)

/-! ## The rate of a detection on one step of a return -/

/-- **The rate.** The first returns to the joint outcome of equal readings (`F 1 = 1`, `F'(1) = 16`)
carry the mark with the probability `f` that two arrivals give the same outcome: every root family of
`(1 - f + f e^j) F (zf j) = 1` with `zf 0 = 1` moves at `-ν`, the weight of a detection on one step. -/
theorem rate_of_detection (zf : ℝ → ℝ) (z' : ℝ) (h0 : zf 0 = 1) (hz : HasDerivAt zf z' 0)
    (hroot : ∀ᶠ j in nhds (0 : ℝ),
      (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j) *
        Problem.System.Fz (zf j) = 1) :
    z' = -(RepeatedReturns.stepWeight : ℝ) := by
  rw [(shift_of_mark_exp Problem.System.Fz zf 16 (Recurrence.sameOutcome : ℝ) z' Problem.System.F_one
    Problem.System.F_hasDerivAt_one (by norm_num) h0 hz hroot).1, Recurrence.stepWeight_eq_rate]

/-- **The renewal pole, marked once**, as the case `m j = 1 + j` of the law: the same hypotheses and the
same conclusion as `Recurrence.pole_shift`. -/
theorem pole_shift_of_mark (zf : ℝ → ℝ) (z' : ℝ) (hz : HasDerivAt zf z' 0) (h0 : zf 0 = 1)
    (hroot : ∀ᶠ j in nhds (0 : ℝ), (1 + j) * Problem.System.Fz (zf j) = 1) : z' = -(1 / 16) :=
  (shift_of_mark Problem.System.Fz (fun j => 1 + j) zf 16 1 z' Problem.System.F_one
    Problem.System.F_hasDerivAt_one (by norm_num) (by norm_num)
    ((hasDerivAt_id' (0 : ℝ)).const_add 1) h0 hz hroot).1

/-- `F` is continuously differentiable at `1`: its denominator is `2` there. -/
theorem F_contDiffAt_one : ContDiffAt ℝ 1 Problem.System.Fz 1 := by
  have e : Problem.System.Fz =
      fun z : ℝ => z ^ 4 * (1 + z) / (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) := rfl
  rw [e]
  fun_prop (disch := norm_num)

/-- `F` has the strict derivative `16` at `1`. -/
theorem F_hasStrictDerivAt_one : HasStrictDerivAt Problem.System.Fz 16 1 := by
  have h := F_contDiffAt_one.hasStrictDerivAt one_ne_zero
  rwa [Problem.System.F_deriv_one] at h

/-- **The hypotheses of the rate are met**: the local inverse of `F` at `1`, taken at `1/m(j)` with
`m j = 1 - f + f e^j`, is a root family of `m j * F (zf j) = 1` with `zf 0 = 1`; it moves at `-ν`. -/
theorem rate_hypotheses_met :
    ∃ zf : ℝ → ℝ, zf 0 = 1 ∧ HasDerivAt zf (-(RepeatedReturns.stepWeight : ℝ)) 0 ∧
      ∀ᶠ j in nhds (0 : ℝ), (1 - (Recurrence.sameOutcome : ℝ) +
        (Recurrence.sameOutcome : ℝ) * Real.exp j) * Problem.System.Fz (zf j) = 1 := by
  have hF := F_hasStrictDerivAt_one
  have h16 : (16 : ℝ) ≠ 0 := by norm_num
  have hm0 : (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp 0) ≠ 0 := by
    rw [mark_zero]
    exact one_ne_zero
  have hinv : HasDerivAt
      (fun j => (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j)⁻¹)
      (-(Recurrence.sameOutcome : ℝ) /
        (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp 0) ^ 2) 0 :=
    (hasDerivAt_mark _).inv hm0
  have hg' : HasStrictDerivAt (HasStrictDerivAt.localInverse Problem.System.Fz 16 1 hF h16) 16⁻¹
      (Problem.System.Fz 1) := hF.to_localInverse h16
  rw [Problem.System.F_one] at hg'
  have hright : ∀ᶠ y in nhds (Problem.System.Fz 1),
      Problem.System.Fz (HasStrictDerivAt.localInverse Problem.System.Fz 16 1 hF h16 y) = y :=
    hF.eventually_right_inverse h16
  rw [Problem.System.F_one] at hright
  have hleft :
      HasStrictDerivAt.localInverse Problem.System.Fz 16 1 hF h16 (Problem.System.Fz 1) = 1 :=
    (hF.eventually_left_inverse h16).self_of_nhds
  rw [Problem.System.F_one] at hleft
  refine ⟨fun j => HasStrictDerivAt.localInverse Problem.System.Fz 16 1 hF h16
    (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j)⁻¹, ?_, ?_, ?_⟩
  · show HasStrictDerivAt.localInverse Problem.System.Fz 16 1 hF h16
      (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp 0)⁻¹ = 1
    rw [mark_zero, inv_one, hleft]
  · have h1 : HasDerivAt (HasStrictDerivAt.localInverse Problem.System.Fz 16 1 hF h16) 16⁻¹
        ((fun j => (1 - (Recurrence.sameOutcome : ℝ) +
          (Recurrence.sameOutcome : ℝ) * Real.exp j)⁻¹) 0) := by
      show HasDerivAt (HasStrictDerivAt.localInverse Problem.System.Fz 16 1 hF h16) 16⁻¹
        (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp 0)⁻¹
      rw [mark_zero, inv_one]
      exact hg'.hasDerivAt
    refine (h1.comp 0 hinv).congr_deriv ?_
    rw [mark_zero, Recurrence.stepWeight_eq_rate]
    ring
  · have hc : ∀ᶠ j in nhds (0 : ℝ),
        (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j) ≠ 0 :=
      (hasDerivAt_mark _).continuousAt.eventually_ne hm0
    have ht : Filter.Tendsto
        (fun j => (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j)⁻¹)
        (nhds 0) (nhds 1) := by
      have h := hinv.continuousAt.tendsto
      simp only [Real.exp_zero, mul_one, sub_add_cancel, inv_one] at h
      exact h
    filter_upwards [hc, ht.eventually hright] with j hj hj2
    have hj3 : Problem.System.Fz (HasStrictDerivAt.localInverse Problem.System.Fz 16 1 hF h16
        (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j)⁻¹) =
        (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j)⁻¹ := hj2
    show (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j) *
      Problem.System.Fz (HasStrictDerivAt.localInverse Problem.System.Fz 16 1 hF h16
        (1 - (Recurrence.sameOutcome : ℝ) + (Recurrence.sameOutcome : ℝ) * Real.exp j)⁻¹) = 1
    rw [hj3]
    exact mul_inv_cancel₀ hj

/-! ## The weight of one recurrence -/

/-- The norm of a recurrence is positive. -/
theorem historyLength_pos (e : ZMod 2) : 0 < Recurrence.historyLength e := by
  have h := Recurrence.historyLength_gt e
  linarith

/-- **The weight of one recurrence.** For every cycle with the norm `D = 1 + 296 + 𝒩` and every mark
carried with the probability `ν H`, every root family moves at `-δ`. -/
theorem recurrence_shift (e : ZMod 2) (G m zf : ℝ → ℝ) (z' : ℝ) (hG1 : G 1 = 1)
    (hG : HasDerivAt G (Recurrence.historyLength e) 1) (hm0 : m 0 = 1)
    (hm : HasDerivAt m ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap) 0)
    (h0 : zf 0 = 1) (hz : HasDerivAt zf z' 0) (hroot : ∀ᶠ j in nhds (0 : ℝ), m j * G (zf j) = 1) :
    z' = -(Recurrence.recurrenceWeight e) := by
  rw [(shift_of_mark G m zf _ _ z' hG1 hG (historyLength_pos e).ne' hm0 hm h0 hz hroot).1,
    Recurrence.recurrenceWeight_eq]

/-- The weight of one recurrence for the mark `1 - ν H + ν H e^j`. -/
theorem recurrence_shift_exp (e : ZMod 2) (G zf : ℝ → ℝ) (z' : ℝ) (hG1 : G 1 = 1)
    (hG : HasDerivAt G (Recurrence.historyLength e) 1) (h0 : zf 0 = 1) (hz : HasDerivAt zf z' 0)
    (hroot : ∀ᶠ j in nhds (0 : ℝ),
      (1 - (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap +
        (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap * Real.exp j) * G (zf j) = 1) :
    z' = -(Recurrence.recurrenceWeight e) :=
  recurrence_shift e G
    (fun j => 1 - (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap +
      (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap * Real.exp j) zf z' hG1 hG
    (mark_zero ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap))
    (hasDerivAt_mark ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap)) h0 hz hroot

/-- The hypotheses of the weight of one recurrence are met: a cycle with the norm `D` and a root family of
the mark `1 - ν H + ν H e^j`, moving at `-δ`. -/
theorem recurrence_hypotheses_met (e : ZMod 2) :
    ∃ G zf : ℝ → ℝ, G 1 = 1 ∧ HasDerivAt G (Recurrence.historyLength e) 1 ∧ zf 0 = 1 ∧
      HasDerivAt zf (-(Recurrence.recurrenceWeight e)) 0 ∧
      ∀ᶠ j in nhds (0 : ℝ), (1 - (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap +
        (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap * Real.exp j) * G (zf j) = 1 := by
  obtain ⟨G, zf, h1, h2, h3, h4, h5⟩ := exists_root_family (Recurrence.historyLength e)
    ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap) (historyLength_pos e).ne'
  refine ⟨G, zf, h1, h2, h3, ?_, h5⟩
  rw [Recurrence.recurrenceWeight_eq]
  exact h4

/-- **The sum of the recurrences and the elimination of the history.** `Σ δ^j = 1/(1 - δ)`, and the entry
at the detecting end of the inverse of `[[1, b], [b, D]]` is the same `1/(1 - δ)`. -/
theorem recurrence_sum_eq_inverse (e : ZMod 2) :
    HasSum (fun j : ℕ => Recurrence.recurrenceWeight e ^ j)
        (1 / (1 - Recurrence.recurrenceWeight e)) ∧
      (Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e))⁻¹ 0 0 =
        1 / (1 - Recurrence.recurrenceWeight e) := by
  refine ⟨Recurrence.hasSum_recurrence e, ?_⟩
  have hD := historyLength_pos e
  have hδ := Recurrence.recurrenceWeight_bounds e
  have h1δ : 0 < 1 - Recurrence.recurrenceWeight e := by linarith [hδ.2.1, hδ.2.2]
  have hS : Recurrence.historyLength e - Recurrence.roundTrip ^ 2 ≠ 0 := by
    rw [Recurrence.roundTrip_sq, ← Recurrence.one_sub_recurrenceWeight]
    exact (mul_pos h1δ hD).ne'
  obtain ⟨h1, h2⟩ :=
    Recurrence.historyMatrix_inv Recurrence.roundTrip (Recurrence.historyLength e) hD.ne' hS
  rw [h1, h2, one_div]
  congr 1
  rw [Recurrence.recurrenceWeight]
  ring

/-- **The weight of one recurrence, joined.** Every root family of a cycle with the norm `D` that carries
the mark with the probability `ν H` moves at `-δ`; the sum of the recurrences and the entry at the
detecting end of the inverse of `[[1, b], [b, D]]` are `1/(1 - δ)`. -/
theorem weight_of_recurrence (e : ZMod 2) (G m zf : ℝ → ℝ) (z' : ℝ) (hG1 : G 1 = 1)
    (hG : HasDerivAt G (Recurrence.historyLength e) 1) (hm0 : m 0 = 1)
    (hm : HasDerivAt m ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap) 0)
    (h0 : zf 0 = 1) (hz : HasDerivAt zf z' 0) (hroot : ∀ᶠ j in nhds (0 : ℝ), m j * G (zf j) = 1) :
    z' = -(Recurrence.recurrenceWeight e) ∧
      HasSum (fun j : ℕ => Recurrence.recurrenceWeight e ^ j)
        (1 / (1 - Recurrence.recurrenceWeight e)) ∧
      (Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e))⁻¹ 0 0 =
        1 / (1 - Recurrence.recurrenceWeight e) :=
  ⟨recurrence_shift e G m zf z' hG1 hG hm0 hm h0 hz hroot, recurrence_sum_eq_inverse e⟩

/-! ## The norm of a recurrence -/

/-- **The norm of a recurrence, three terms.** Under the first-passage equations of the mean visits `v`
between two occurrences of a transition `α`: `D = 1 + M + 𝒩`. The term `1` is the departure at the
detection, where the recorded word is entered (the probabilities of the first returns add up to one): every
cycle `R` without it (`R 1 = 1`, the norm `M + 𝒩`) becomes the cycle with both ends `z ↦ z R z`, of the norm
`D`. The term `M` is the mean interval to the next detecting transition (the retained transitions, each met
once on average). The term `𝒩` is the repeated returns: the real part of the sum over the traversals of the
first returns that are paths of the walk, at the weight `√H/4` of a step; that sum in closed form: all
first returns with their signs once, and the first returns whose last line differs from their first two or
more times. -/
theorem historyLength_three_terms (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ) (e : ZMod 2) :
    Recurrence.historyLength e =
        1 + ((∑ τ ∈ Recurrence.retainedTurns h, (if τ = α then 1 else v τ) : ℚ) : ℝ) +
          RepeatedReturns.repeatedReturns e ∧
      (∀ R : ℝ → ℝ, R 1 = 1 →
        HasDerivAt R (((∑ τ ∈ Recurrence.retainedTurns h, (if τ = α then 1 else v τ) : ℚ) : ℝ) +
          RepeatedReturns.repeatedReturns e) 1 →
        (fun z : ℝ => z * R z) 1 = 1 ∧
          HasDerivAt (fun z : ℝ => z * R z) (Recurrence.historyLength e) 1) ∧
      RepeatedReturns.repeatedReturns e =
        (∑' x : RepeatedReturns.Traversal,
          RepeatedReturns.traversalTerm e (Real.sqrt RepeatedReturns.overlap / 4) x).re ∧
      (∑' x : RepeatedReturns.Traversal,
          RepeatedReturns.traversalTerm e (Real.sqrt RepeatedReturns.overlap / 4) x).re =
        (-Problem.System.PhiC (4 * (Complex.I * ((Real.sqrt RepeatedReturns.overlap / 4 : ℝ) : ℂ))) +
          ∑' j : ℕ, (if Even j then
              RepeatedReturns.FneC
                (4 * (Complex.I * ((Real.sqrt RepeatedReturns.overlap / 4 : ℝ) : ℂ)) ^ (j + 2))
            else -RepeatedReturns.PhineC
              (4 * (Complex.I * ((Real.sqrt RepeatedReturns.overlap / 4 : ℝ) : ℂ)) ^ (j + 2)))).re := by
  have hq0 : 0 ≤ Real.sqrt RepeatedReturns.overlap / 4 := by positivity
  have hq1 : Real.sqrt RepeatedReturns.overlap / 4 ≤ 1 / 4 := by
    have : Real.sqrt RepeatedReturns.overlap ≤ 1 := Real.sqrt_le_one.2 RepeatedReturns.overlap_le_one
    linarith
  refine ⟨WalkNumbers.historyLength_eq_meanInterval h α v hv e, fun R hR1 hR => ?_, rfl,
    congrArg Complex.re (RepeatedReturns.weight_eq e hq0 hq1)⟩
  obtain ⟨h1, h2⟩ := both_ends R _ hR1 hR
  refine ⟨h1, h2.congr_deriv ?_⟩
  rw [WalkNumbers.historyLength_eq_meanInterval h α v hv e]
  ring

/-- **The recurrence with both ends.** A cycle `R` without the departure at the detection (`R 1 = 1`, the
norm `M + 𝒩` of the mean interval and the repeated returns), closed by that departure (`z ↦ z R z`) and
carrying the mark with the probability `ν H`: every root family moves at `-δ`. -/
theorem recurrence_of_both_ends (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ) (e : ZMod 2) (R m zf : ℝ → ℝ)
    (z' : ℝ) (hR1 : R 1 = 1)
    (hR : HasDerivAt R (((∑ τ ∈ Recurrence.retainedTurns h, (if τ = α then 1 else v τ) : ℚ) : ℝ) +
      RepeatedReturns.repeatedReturns e) 1)
    (hm0 : m 0 = 1) (hm : HasDerivAt m ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap) 0)
    (h0 : zf 0 = 1) (hz : HasDerivAt zf z' 0)
    (hroot : ∀ᶠ j in nhds (0 : ℝ), m j * (zf j * R (zf j)) = 1) :
    z' = -(Recurrence.recurrenceWeight e) := by
  obtain ⟨-, hb, -⟩ := historyLength_three_terms h α v hv e
  obtain ⟨h1, h2⟩ := hb R hR1 hR
  exact recurrence_shift e (fun z => z * R z) m zf z' h1 h2 hm0 hm h0 hz hroot

/-! ## The share of a set of transitions -/

/-- **The share of a set of transitions: the law in the form of a matrix.** If an eigenvalue `λ(j)` of the
walk weighted by `e^j` on `T` and its eigenvector are differentiable at `0`, with `λ(0) = 4` and the vector
of ones, the zero `1/λ` moves at the rate `|T|/320`, which is the share of `T` for every share that the
exchanges keep; the entries of the weighted walk add up to the norm `320` at `j = 0`, and the derivative of
their sum there is `|T|`, what the walk carries. -/
theorem share_of_set (T : Finset RestEnergy.Turn) (lam : ℝ → ℝ) (v : ℝ → Problem.Graph.Flag → ℝ)
    (hlam : DifferentiableAt ℝ lam 0) (hv : DifferentiableAt ℝ v 0)
    (hlam0 : lam 0 = 4) (hv0 : v 0 = fun _ => 1)
    (heig : ∀ᶠ j in nhds (0 : ℝ), Detection.weighted T (Real.exp j) *ᵥ v j = lam j • v j) :
    -(deriv (fun j => 1 / lam j) 0) / (1 / lam 0) = (T.card : ℝ) / 320 ∧
      (∀ f : RestEnergy.Turn → ℝ, Detection.KeptByExchanges f → ∑ τ, f τ = 1 →
        -(deriv (fun j => 1 / lam j) 0) / (1 / lam 0) = ∑ τ ∈ T, f τ) ∧
      HasDerivAt (fun j => ∑ x, ∑ y, Detection.weighted T (Real.exp j) x y) (T.card : ℝ) 0 ∧
      ∑ x, ∑ y, Detection.weighted T (Real.exp 0) x y = 320 := by
  refine ⟨Detection.zero_rate T lam v hlam hv hlam0 hv0 heig,
    fun f hf hsum => Detection.shift_eq_share T hf hsum lam v hlam hv hlam0 hv0 heig, ?_, ?_⟩
  · have e : (fun j => ∑ x, ∑ y, Detection.weighted T (Real.exp j) x y) =
        fun j => 320 + (Real.exp j - 1) * (T.card : ℝ) :=
      funext fun j => Detection.sum_weighted T (Real.exp j)
    rw [e]
    have h1 : HasDerivAt (fun j => Real.exp j - 1) (Real.exp 0 - 0) 0 :=
      (Real.hasDerivAt_exp 0).sub (hasDerivAt_const 0 1)
    exact ((h1.mul_const (T.card : ℝ)).const_add 320).congr_deriv (by rw [Real.exp_zero]; ring)
  · rw [Detection.sum_weighted, Real.exp_zero]
    ring

/-! ## One law -/

/-- **One law.** The rate of a detection on one step of a return, the weight of one recurrence of a
detection and the share of a set of transitions, each what the cycle carries over its norm: `f/16`,
`ν H / D`, `|T|/320`. The marks are any weights with the value `1` and the derivative `f`, `ν H` at `0`
(for example `1 - p + p e^j`, `hasDerivAt_mark`). -/
theorem one_law (e : ZMod 2) (T : Finset RestEnergy.Turn)
    (m₁ zf₁ : ℝ → ℝ) (z₁ : ℝ) (hm₁0 : m₁ 0 = 1) (hm₁ : HasDerivAt m₁ (Recurrence.sameOutcome : ℝ) 0)
    (h₁0 : zf₁ 0 = 1) (h₁ : HasDerivAt zf₁ z₁ 0)
    (hroot₁ : ∀ᶠ j in nhds (0 : ℝ), m₁ j * Problem.System.Fz (zf₁ j) = 1)
    (G m₂ zf₂ : ℝ → ℝ) (z₂ : ℝ) (hG1 : G 1 = 1) (hG : HasDerivAt G (Recurrence.historyLength e) 1)
    (hm₂0 : m₂ 0 = 1)
    (hm₂ : HasDerivAt m₂ ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap) 0)
    (h₂0 : zf₂ 0 = 1) (h₂ : HasDerivAt zf₂ z₂ 0)
    (hroot₂ : ∀ᶠ j in nhds (0 : ℝ), m₂ j * G (zf₂ j) = 1)
    (lam : ℝ → ℝ) (v : ℝ → Problem.Graph.Flag → ℝ) (hlam : DifferentiableAt ℝ lam 0)
    (hv : DifferentiableAt ℝ v 0) (hlam0 : lam 0 = 4) (hv0 : v 0 = fun _ => 1)
    (heig : ∀ᶠ j in nhds (0 : ℝ), Detection.weighted T (Real.exp j) *ᵥ v j = lam j • v j) :
    -(deriv zf₁ 0) / zf₁ 0 = (Recurrence.sameOutcome : ℝ) / 16 ∧
      -(deriv zf₂ 0) / zf₂ 0 =
        (RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap / Recurrence.historyLength e ∧
      -(deriv (fun j => 1 / lam j) 0) / (1 / lam 0) = (T.card : ℝ) / 320 :=
  ⟨(shift_of_mark Problem.System.Fz m₁ zf₁ 16 (Recurrence.sameOutcome : ℝ) z₁ Problem.System.F_one
      Problem.System.F_hasDerivAt_one (by norm_num) hm₁0 hm₁ h₁0 h₁ hroot₁).2,
    (shift_of_mark G m₂ zf₂ (Recurrence.historyLength e)
      ((RepeatedReturns.stepWeight : ℝ) * RepeatedReturns.overlap) z₂ hG1 hG
      (historyLength_pos e).ne' hm₂0 hm₂ h₂0 h₂ hroot₂).2,
    Detection.zero_rate T lam v hlam hv hlam0 hv0 heig⟩

end ClosedDescription.OneShift
