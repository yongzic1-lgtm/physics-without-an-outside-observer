import Mathlib
import Problem.Graph
import Problem.Returns
import ClosedDescription.Return.RestEnergy
import ClosedDescription.History.RepeatedReturns

/-!
# The complete return: three readings on one clock

A complete return runs from just after the reference turn `e` (arrival at the origin on `k`, departure
on `h`) to its next occurrence. Three records are read on it, and all three advance the one phase `v`
of the reference turn: the detections `N_e`; the closed returns on the three complementary lines at the
recorded endpoint, with the share `1/6` of the endpoint; and the signed readings of the turn coupled to
its own field at the level `s`. A return `w` carries `exp (-i v Y(w))`, `Y = N_e + X/6 + Z_s`, and over
`j` returns at a fixed total phase only the mean of `Y` remains (`tendsto_charFun_pow`): the rest energy
in units of the energy of the turn is that mean. This module proves the statements from which each of
the three means is computed.

* **First returns at the origin by their lines.** The walk that left along `p` first returns along `q`
  with the probability `21/121` (`q = p`) or `25/121` (`returnProb_eq`); with the signs of the words
  the weight is `-1/95` for every pair of lines (`signedReturn_eq`). Hence a prescribed sequence of `m`
  arrival labels has the signed weight `(-1/95)^m`, whatever the departures (`departure_mul_signedKernel`).
* **The endpoint.** On the three complementary lines the normalized signed kernel is `1/5` in every
  entry; its closed returns sum to `-ln det (1 - B_C) = ln (5/2)` (`det_one_sub_complementKernel`,
  `hasSum_closed_returns`), and four of the twenty-four turns that start in the source arrivals lead
  into them (`card_turns_within_source`): `transmissionLog_eq_closed_returns`.
* **The two couplings.** The alternating product of distinct labels is their product, and with a
  repeated label it vanishes (`alternating_product`, `alternating_product_repeated`); distinct labels
  lead from the origin back to it only if they are all five, and to the other endpoint of the turn only
  if they are the three complementary ones (`reached_eq_empty_iff`, `reached_eq_pair_iff`). In units of
  the transmission per line a label weighs `-a`, `a = 5/38` (`label_weight`), so that the direct return
  and the passage to the other endpoint have the amplitudes `(-a)^5` and `(-a)^3`: the coefficients of
  the level equation (`levelEquation_eq`), which is the eigenvalue condition of the turn coupled to its
  field (`coupled_eigen_iff`).
* **The clock.** `charFun_pow_sub_le`: `|(E e^{-ivY/j})^j - e^{-iv E Y}| ≤ v² Var(Y) / (2j)`.

The two series of first returns are summed exactly by their fixed points. For a start vector `σ` of a
walk `K` the weights `∑ₙ Kⁿ σ / 4ⁿ⁺¹` solve `4 x = σ + K x`; the solutions are given as tables of
integers with a common denominator, `484` on the eighty arrivals and `5700` on the three hundred and
twenty pairs of a word and a line, and the kernel checks the equations; a positive vector that `K`
contracts by `15/4 < 4` bounds `Kᴺ x / 4ᴺ` by `(15/16)ᴺ` (`hasSum_of_fixed_point`).

Thing: two systems at rest; a complete return (a first return to a turn with its three records).
Unknown: the strength of each of the four laws; the rest energy of the complete return.
Uses: `RepeatedReturns`, `RestEnergy`, `CommonPhase` (no statement of `CommonPhase` is used in this module, which does not import it).
Gives: `CompleteReturn.returnProb_eq`, `CompleteReturn.signedReturn_eq` (`21/121`, `25/121`, `-1/95`); `CompleteReturn.coupled_eigen_iff`; `CompleteReturn.charFun_pow_sub_le`; `CompleteReturn.restEnergyRatio_eq_means`.
-/

namespace ClosedDescription.CompleteReturn

open Problem.Graph Problem.Words Problem.Returns Finset
open ClosedDescription.RepeatedReturns ClosedDescription.RestEnergy

/-! ## A series summed by its fixed point -/

/-- A positive linear map `T` on the weights of a finite walk and a positive vector `y` that `T`
contracts by `c < 4`: the series `∑ₙ ℓ (Tⁿ σ) / 4ⁿ⁺¹` of a positive linear reading `ℓ` sums to `ℓ x`,
where `4 x = σ + T x`. The partial sums are `ℓ x - ℓ (Tᴺ x) / 4ᴺ`, and `|ℓ (Tᴺ x)| ≤ M cᴺ ℓ y`. -/
theorem hasSum_of_fixed_point {ι : Type*} (T : (ι → ℝ) → ι → ℝ)
    (hadd : ∀ u w i, T (u + w) i = T u i + T w i) (hsmul : ∀ (a : ℝ) u i, T (a • u) i = a * T u i)
    (hmono : ∀ u w, (∀ i, u i ≤ w i) → ∀ i, T u i ≤ T w i)
    (ℓ : (ι → ℝ) → ℝ) (ladd : ∀ u w, ℓ (u + w) = ℓ u + ℓ w) (lsmul : ∀ (a : ℝ) u, ℓ (a • u) = a * ℓ u)
    (lmono : ∀ u w, (∀ i, u i ≤ w i) → ℓ u ≤ ℓ w)
    (σ x y : ι → ℝ) (c M : ℝ) (hc0 : 0 ≤ c) (hc : c < 4) (hM : 0 ≤ M)
    (hx : ∀ i, 4 * x i = σ i + T x i) (hy : ∀ i, T y i ≤ c * y i)
    (hxM : ∀ i, |x i| ≤ M * y i) (hσM : ∀ i, |σ i| ≤ M * y i) :
    HasSum (fun n : ℕ => ℓ (T^[n] σ) / 4 ^ (n + 1)) (ℓ x) := by
  -- the iterates are additive, homogeneous and monotone
  have iadd : ∀ n u w i, T^[n] (u + w) i = T^[n] u i + T^[n] w i := by
    intro n
    induction n with
    | zero => intro u w i; rfl
    | succ n ih =>
      intro u w i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', show T^[n] (u + w) = T^[n] u + T^[n] w from funext (ih u w),
        hadd]
  have ismul : ∀ n (a : ℝ) u i, T^[n] (a • u) i = a * T^[n] u i := by
    intro n
    induction n with
    | zero => intro a u i; simp
    | succ n ih =>
      intro a u i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show T^[n] (a • u) = a • T^[n] u from funext (ih a u), hsmul]
  have imono : ∀ n u w, (∀ i, u i ≤ w i) → ∀ i, T^[n] u i ≤ T^[n] w i := by
    intro n
    induction n with
    | zero => intro u w h i; exact h i
    | succ n ih =>
      intro u w h i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono _ _ (ih u w h) i
  have iabs : ∀ n v i, |T^[n] v i| ≤ T^[n] (fun j => |v j|) i := by
    intro n v i
    have h1 : T^[n] v i ≤ T^[n] (fun j => |v j|) i := imono n _ _ (fun j => le_abs_self (v j)) i
    have h2 : T^[n] ((-1 : ℝ) • fun j => |v j|) i ≤ T^[n] v i :=
      imono n _ _ (fun j => by simpa using neg_abs_le (v j)) i
    rw [ismul] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  have idecay : ∀ n i, T^[n] y i ≤ c ^ n * y i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      calc T (T^[n] y) i ≤ T ((c ^ n) • y) i := hmono _ _ (fun j => by simpa using ih j) i
        _ = c ^ n * T y i := hsmul _ _ _
        _ ≤ c ^ n * (c * y i) := mul_le_mul_of_nonneg_left (hy i) (pow_nonneg hc0 n)
        _ = c ^ (n + 1) * y i := by ring
  have ibound : ∀ v : ι → ℝ, (∀ i, |v i| ≤ M * y i) → ∀ n i, |T^[n] v i| ≤ M * c ^ n * y i := by
    intro v hv n i
    calc |T^[n] v i| ≤ T^[n] (fun j => |v j|) i := iabs n v i
      _ ≤ T^[n] (M • y) i := imono n _ _ (fun j => by simpa using hv j) i
      _ = M * T^[n] y i := ismul n M y i
      _ ≤ M * (c ^ n * y i) := mul_le_mul_of_nonneg_left (idecay n i) hM
      _ = M * c ^ n * y i := by ring
  -- the reading is bounded by the reading of a bound
  have labs : ∀ v w : ι → ℝ, (∀ i, |v i| ≤ w i) → |ℓ v| ≤ ℓ w := by
    intro v w hvw
    have h1 : ℓ v ≤ ℓ w := lmono _ _ (fun i => (le_abs_self _).trans (hvw i))
    have h2 : ℓ ((-1 : ℝ) • w) ≤ ℓ v := lmono _ _ (fun i => by
      have e1 := hvw i
      have e2 := neg_abs_le (v i)
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith)
    rw [lsmul] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hbd : ∀ v : ι → ℝ, (∀ i, |v i| ≤ M * y i) → ∀ n, |ℓ (T^[n] v)| ≤ M * c ^ n * ℓ y := by
    intro v hv n
    calc |ℓ (T^[n] v)| ≤ ℓ ((M * c ^ n) • y) :=
          labs _ _ (fun i => by simpa [mul_assoc] using ibound v hv n i)
      _ = M * c ^ n * ℓ y := lsmul _ _
  -- the terms telescope
  have hσ : ∀ k, ℓ (T^[k] σ) = 4 * ℓ (T^[k] x) - ℓ (T^[k + 1] x) := by
    intro k
    have hs : σ = (4 : ℝ) • x + (-1 : ℝ) • T x := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hx i]
    have e : T^[k] σ = (4 : ℝ) • T^[k] x + (-1 : ℝ) • T^[k + 1] x := by
      funext i
      rw [hs, iadd, ismul, ismul, Function.iterate_succ_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e, ladd, lsmul, lsmul]
    ring
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, ℓ (T^[k] σ) / 4 ^ (k + 1) =
      ℓ x - ℓ (T^[N] x) / 4 ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hσ, pow_succ]
      ring
  have hq0 : 0 ≤ c / 4 := div_nonneg hc0 (by norm_num)
  have hq1 : c / 4 < 1 := by linarith
  have hlim : Filter.Tendsto (fun N : ℕ => ℓ (T^[N] x) / 4 ^ N) Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun N : ℕ => M * ℓ y * (c / 4) ^ N) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (M * ℓ y)
      rw [mul_zero] at h0
      exact h0
    refine squeeze_zero_norm (fun N => ?_) hg
    calc ‖ℓ (T^[N] x) / 4 ^ N‖ = |ℓ (T^[N] x)| / 4 ^ N := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ N)]
      _ ≤ M * c ^ N * ℓ y / 4 ^ N := by
          gcongr
          exact hbd x hxM N
      _ = M * ℓ y * (c / 4) ^ N := by
          rw [div_pow]
          ring
  have hsum : Summable (fun n : ℕ => ℓ (T^[n] σ) / 4 ^ (n + 1)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (M * ℓ y / 4)) (fun n => ?_)
    calc ‖ℓ (T^[n] σ) / 4 ^ (n + 1)‖ = |ℓ (T^[n] σ)| / 4 ^ (n + 1) := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
      _ ≤ M * c ^ n * ℓ y / 4 ^ (n + 1) := by
          gcongr
          exact hbd σ hσM n
      _ = M * ℓ y / 4 * (c / 4) ^ n := by
          rw [div_pow, pow_succ]
          ring
  rw [hsum.hasSum_iff_tendsto_nat]
  have h := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => ℓ x) Filter.atTop (nhds (ℓ x))).sub hlim
  rw [sub_zero] at h
  exact h.congr (fun N => (hpartial N).symm)

/-! ## The walk on the arrivals, on real weights -/

/-- One step of the walk of `B` on real weights: the paths at the arrival `(S, s)` come from the
arrivals `(S △ g_s, t)` with `t ≠ s`. -/
noncomputable def walkR (v : Flag → ℝ) (x : Flag) : ℝ :=
  ∑ t : Fin 5, if t = x.2 then 0 else v (step x.1 x.2, t)

/-- The same with the paths that arrive at the origin removed. -/
noncomputable def killR (v : Flag → ℝ) (x : Flag) : ℝ :=
  if x.1 = vEmpty then 0 else walkR v x

/-- The step on integer weights in the same form. -/
def walkF (v : Flag → ℤ) (x : Flag) : ℤ :=
  ∑ t : Fin 5, if t = x.2 then 0 else v (step x.1 x.2, t)

/-- The step on integer weights with the paths at the origin removed, in the same form. -/
def killF (v : Flag → ℤ) (x : Flag) : ℤ :=
  if x.1 = vEmpty then 0 else walkF v x

/-- The entry of `B` between two arrivals is `1` exactly when the second precedes the first: it is
reached from it backwards along the line of the first, and its own line is another one. -/
theorem B_int (x y : Flag) :
    (B x y : ℤ) = if y.1 = step x.1 x.2 ∧ y.2 ≠ x.2 then 1 else 0 := by
  have key : (x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2)) ↔ (y.1 = step x.1 x.2 ∧ y.2 ≠ x.2) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Subtype.ext ?_, Ne.symm h1⟩
      show y.1.1 = symmDiff x.1.1 (g x.2)
      rw [h2, symmDiff_symmDiff_cancel_right]
    · rintro ⟨h1, h2⟩
      refine ⟨Ne.symm h2, ?_⟩
      rw [h1]
      show x.1.1 = symmDiff (symmDiff x.1.1 (g x.2)) (g x.2)
      rw [symmDiff_symmDiff_cancel_right]
  show ((if x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2) then 1 else 0 : ℕ) : ℤ) = _
  by_cases hc : x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2)
  · rw [ite_eq_left hc, ite_eq_left (key.1 hc)]
    simp
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (key.2 h))]
    simp

/-- The walk of `B` by the predecessors of an arrival. -/
theorem walkB_eq (v : Flag → ℤ) (x : Flag) : walkB v x = walkF v x := by
  unfold walkB walkF
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (step x.1 x.2)]
  · rw [B_int]
    by_cases ht : t = x.2
    · simp [ht]
    · simp [ht]
  · intro S _ hS
    rw [B_int]
    simp [hS]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem killB_eq_killF (v : Flag → ℤ) : killB v = killF v := by
  funext x
  unfold killB killF
  rw [walkB_eq]

theorem cast_walkF (v : Flag → ℤ) (x : Flag) :
    ((walkF v x : ℤ) : ℝ) = walkR (fun y => (v y : ℝ)) x := by
  unfold walkF walkR
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem cast_killF (v : Flag → ℤ) (x : Flag) :
    ((killF v x : ℤ) : ℝ) = killR (fun y => (v y : ℝ)) x := by
  unfold killF killR
  split_ifs
  · simp
  · exact cast_walkF v x

theorem cast_iterate_killB (n : ℕ) (v : Flag → ℤ) :
    (fun y => ((killB^[n] v y : ℤ) : ℝ)) = killR^[n] (fun y => (v y : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext x
    rw [killB_eq_killF]
    exact cast_killF _ x

theorem walkR_add (u w : Flag → ℝ) (x : Flag) : walkR (u + w) x = walkR u x + walkR w x := by
  unfold walkR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem walkR_smul (a : ℝ) (u : Flag → ℝ) (x : Flag) : walkR (a • u) x = a * walkR u x := by
  unfold walkR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem walkR_mono (u w : Flag → ℝ) (h : ∀ y, u y ≤ w y) (x : Flag) : walkR u x ≤ walkR w x := by
  unfold walkR
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs
  · exact le_refl 0
  · exact h _

theorem walkR_div (v : Flag → ℝ) (d : ℝ) (x : Flag) :
    walkR (fun y => v y / d) x = walkR v x / d := by
  unfold walkR
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem killR_add (u w : Flag → ℝ) (x : Flag) : killR (u + w) x = killR u x + killR w x := by
  unfold killR
  split_ifs
  · simp
  · exact walkR_add u w x

theorem killR_smul (a : ℝ) (u : Flag → ℝ) (x : Flag) : killR (a • u) x = a * killR u x := by
  unfold killR
  split_ifs
  · simp
  · exact walkR_smul a u x

theorem killR_mono (u w : Flag → ℝ) (h : ∀ y, u y ≤ w y) (x : Flag) : killR u x ≤ killR w x := by
  unfold killR
  split_ifs
  · exact le_refl 0
  · exact walkR_mono u w h x

theorem killR_div (v : Flag → ℝ) (d : ℝ) (x : Flag) :
    killR (fun y => v y / d) x = killR v x / d := by
  unfold killR
  split_ifs
  · simp
  · exact walkR_div v d x

/-! ## The walk on the words, on real weights -/

/-- One step of the walk on the words on real weights, in the explicit form of `Problem.Returns.walkC`:
the paths at `(x, s)` come from `(g_s⁻¹ x, t)`, `t ≠ s`. -/
noncomputable def walkCR (v : U 5 × Fin 5 → ℝ) (p : U 5 × Fin 5) : ℝ :=
  ∑ t : Fin 5, if t = p.2 then 0 else v (lmul p.2 p.1, t)

/-- The same with the paths that arrive at the four words of the origin removed. -/
noncomputable def killCR (v : U 5 × Fin 5 → ℝ) (p : U 5 × Fin 5) : ℝ :=
  if omC p.1 then 0 else walkCR v p

theorem cast_walkC (v : U 5 × Fin 5 → ℤ) (p : U 5 × Fin 5) :
    ((walkC v p : ℤ) : ℝ) = walkCR (fun y => (v y : ℝ)) p := by
  simp only [walkC, walkCR, sum5, Fin.sum_univ_five, Int.cast_add, Int.cast_ite, Int.cast_zero]

theorem cast_killC (v : U 5 × Fin 5 → ℤ) (p : U 5 × Fin 5) :
    ((killC v p : ℤ) : ℝ) = killCR (fun y => (v y : ℝ)) p := by
  unfold killC killCR
  split_ifs
  · simp
  · exact cast_walkC v p

theorem cast_iterate_killC (n : ℕ) (v : U 5 × Fin 5 → ℤ) :
    (fun y => ((killC^[n] v y : ℤ) : ℝ)) = killCR^[n] (fun y => (v y : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext x
    exact cast_killC _ x

theorem walkCR_add (u w : U 5 × Fin 5 → ℝ) (p : U 5 × Fin 5) :
    walkCR (u + w) p = walkCR u p + walkCR w p := by
  unfold walkCR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem walkCR_smul (a : ℝ) (u : U 5 × Fin 5 → ℝ) (p : U 5 × Fin 5) :
    walkCR (a • u) p = a * walkCR u p := by
  unfold walkCR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem walkCR_mono (u w : U 5 × Fin 5 → ℝ) (h : ∀ y, u y ≤ w y) (p : U 5 × Fin 5) :
    walkCR u p ≤ walkCR w p := by
  unfold walkCR
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs
  · exact le_refl 0
  · exact h _

theorem walkCR_div (v : U 5 × Fin 5 → ℝ) (d : ℝ) (p : U 5 × Fin 5) :
    walkCR (fun y => v y / d) p = walkCR v p / d := by
  unfold walkCR
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem killCR_add (u w : U 5 × Fin 5 → ℝ) (p : U 5 × Fin 5) :
    killCR (u + w) p = killCR u p + killCR w p := by
  unfold killCR
  split_ifs
  · simp
  · exact walkCR_add u w p

theorem killCR_smul (a : ℝ) (u : U 5 × Fin 5 → ℝ) (p : U 5 × Fin 5) :
    killCR (a • u) p = a * killCR u p := by
  unfold killCR
  split_ifs
  · simp
  · exact walkCR_smul a u p

theorem killCR_mono (u w : U 5 × Fin 5 → ℝ) (h : ∀ y, u y ≤ w y) (p : U 5 × Fin 5) :
    killCR u p ≤ killCR w p := by
  unfold killCR
  split_ifs
  · exact le_refl 0
  · exact walkCR_mono u w h p

/-- The signed first returns by lines are read off the walk started from the signed combination of
the four words of the start: `sretLines e p q n = walkC (killCⁿ (P_e δ_(g_p, p))) (1, q)`. -/
theorem sretLines_eq (e : ZMod 2) (p q : Fin 5) (n : ℕ) :
    sretLines e p q n = walkC (killC^[n] (PzC e (startLineW p))) (1, q) := by
  have h1 : sretLines e p q n = Pz e (walkW ((killW e)^[n] (startLineW p))) (1, q) := by
    have h2 := sum_Omega e (fun x => walkW ((killW e)^[n] (startLineW p)) (x, q))
    rw [sretLines, h2]
    simp only [Pz, mul_one]
  rw [h1, Pz_eq, walkW_eq, killW_eq, PzC_walk, PzC_iter]

/-! ## The two series by their fixed points

The position of an arrival `(S, s)` in a table is `(∑_{i ∈ S} 2^i) · 5 + s`; that of a pair of a word
and a line is `Problem.Returns.enc`. The table `flagSeries p` is `484 x` for the solution `x` of
`4 x = δ_(g_p, p) + K x` on the arrivals, and `wordSeries e p` is `5700 x'` for the solution of
`4 x' = P_e δ_(g_p, p) + K x'` on the words; `flagBound` and `wordBound` are contracted by `15/4`. -/

/-- The position of an arrival in a table of the arrivals. -/
def flagCode (x : Flag) : ℕ :=
  ((if (0 : Fin 5) ∈ x.1.1 then 1 else 0) + (if (1 : Fin 5) ∈ x.1.1 then 2 else 0) +
    (if (2 : Fin 5) ∈ x.1.1 then 4 else 0) + (if (3 : Fin 5) ∈ x.1.1 then 8 else 0) +
    (if (4 : Fin 5) ∈ x.1.1 then 16 else 0)) * 5 + x.2.val

/-- The weights of a table at the arrivals. -/
def flagVec (T : List ℤ) (x : Flag) : ℤ := T.getD (flagCode x) 0

/-- `484 x` on the arrivals, `4 x = δ_(g_p, p) + K x`, for the start `p = 0`. -/
def flagSeries0 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 46, 22, 22, 22, 0, 0, 0, 0, 0, 18, 22, 46, 22, 22, 23, 19, 19, 27, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 22, 22, 46, 22, 23, 19, 27, 19, 27, 0, 0, 0, 0, 0, 23, 27, 19, 19, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 24, 24, 24, 0, 0, 0, 0, 0, 0, 18, 22, 22, 22, 46, 23, 19, 27, 27, 19, 0, 0, 0, 0, 0, 23, 27, 19, 27, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 24, 24, 0, 24, 23, 27, 27, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 24, 0, 24, 24, 0, 0, 0, 0, 0, 28, 0, 24, 24, 24, 121, 21, 21, 21, 21, 0, 0, 0, 0, 0]

/-- `484 x` on the arrivals, `4 x = δ_(g_p, p) + K x`, for the start `p = 1`. -/
def flagSeries1 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 18, 22, 22, 22, 0, 0, 0, 0, 0, 19, 23, 19, 27, 27, 22, 18, 46, 22, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 23, 27, 19, 27, 22, 18, 22, 46, 22, 0, 0, 0, 0, 0, 27, 23, 19, 19, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 28, 24, 24, 0, 0, 0, 0, 0, 0, 19, 23, 27, 27, 19, 22, 18, 22, 22, 46, 0, 0, 0, 0, 0, 27, 23, 19, 27, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 28, 24, 0, 24, 27, 23, 27, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 28, 0, 24, 24, 0, 0, 0, 0, 0, 21, 121, 21, 21, 21, 0, 28, 24, 24, 24, 0, 0, 0, 0, 0]

/-- `484 x` on the arrivals, `4 x = δ_(g_p, p) + K x`, for the start `p = 2`. -/
def flagSeries2 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 19, 23, 27, 27, 0, 0, 0, 0, 0, 46, 22, 18, 22, 22, 22, 46, 18, 22, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 27, 23, 19, 27, 27, 19, 23, 19, 27, 0, 0, 0, 0, 0, 22, 22, 18, 46, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 28, 24, 0, 0, 0, 0, 0, 0, 19, 27, 23, 27, 19, 27, 19, 23, 27, 19, 0, 0, 0, 0, 0, 22, 22, 18, 22, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 28, 0, 24, 27, 27, 23, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 21, 121, 21, 21, 0, 0, 0, 0, 0, 24, 0, 28, 24, 24, 0, 24, 28, 24, 24, 0, 0, 0, 0, 0]

/-- `484 x` on the arrivals, `4 x = δ_(g_p, p) + K x`, for the start `p = 3`. -/
def flagSeries3 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 19, 27, 23, 27, 0, 0, 0, 0, 0, 19, 27, 19, 23, 27, 27, 19, 19, 23, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 22, 22, 18, 22, 22, 46, 22, 18, 22, 0, 0, 0, 0, 0, 22, 22, 46, 18, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 24, 28, 0, 0, 0, 0, 0, 0, 19, 27, 27, 23, 19, 27, 19, 27, 23, 19, 0, 0, 0, 0, 0, 27, 27, 19, 23, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 21, 21, 121, 21, 22, 22, 22, 18, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 0, 28, 24, 0, 0, 0, 0, 0, 24, 0, 24, 28, 24, 0, 24, 24, 28, 24, 0, 0, 0, 0, 0]

/-- `484 x` on the arrivals, `4 x = δ_(g_p, p) + K x`, for the start `p = 4`. -/
def flagSeries4 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 19, 27, 27, 23, 0, 0, 0, 0, 0, 19, 27, 19, 27, 23, 27, 19, 19, 27, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 27, 27, 19, 23, 27, 19, 27, 19, 23, 0, 0, 0, 0, 0, 27, 27, 19, 19, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 21, 21, 21, 121, 0, 0, 0, 0, 0, 46, 22, 22, 22, 18, 22, 46, 22, 22, 18, 0, 0, 0, 0, 0, 22, 22, 46, 22, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 24, 0, 28, 22, 22, 22, 46, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 0, 24, 28, 0, 0, 0, 0, 0, 24, 0, 24, 24, 28, 0, 24, 24, 24, 28, 0, 0, 0, 0, 0]

/-- A positive vector on the arrivals that the killed walk contracts by `15/4`. -/
def flagBound : List ℤ :=
  [27, 27, 27, 27, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1798, 1798, 2111, 2111, 2111, 0, 0, 0, 0, 0, 1798, 2111, 1798, 2111, 2111, 2111, 1798, 1798, 2111, 2111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1798, 2111, 2111, 1798, 2111, 2111, 1798, 2111, 1798, 2111, 0, 0, 0, 0, 0, 2111, 2111, 1798, 1798, 2111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2195, 2195, 2195, 2195, 56, 0, 0, 0, 0, 0, 1798, 2111, 2111, 2111, 1798, 2111, 1798, 2111, 2111, 1798, 0, 0, 0, 0, 0, 2111, 2111, 1798, 2111, 1798, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2195, 2195, 2195, 56, 2195, 2111, 2111, 2111, 1798, 1798, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2195, 2195, 56, 2195, 2195, 0, 0, 0, 0, 0, 2195, 56, 2195, 2195, 2195, 56, 2195, 2195, 2195, 2195, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 0`, `p = 0`. -/
def wordSeries00 : List ℤ :=
  [0, 0, 0, 0, 0, 1425, -15, -15, -15, -15, -72, 0, 4, 4, 4, 3, -345, 19, 19, 19, -72, 4, 0, 4, 4, 3, 19, -345, 19, 19, 0, -16, 16, -76, 76, 0, 76, -76, 16, -16, -72, 4, 4, 0, 4, 3, 19, 19, -345, 19, 0, -16, 76, 16, -76, 0, 76, -16, -76, 16, 0, -76, -16, 16, 76, 0, 16, 76, -76, -16, 3, 19, 19, 19, -345, -72, 4, 4, 4, 0, -72, 4, 4, 4, 0, 3, 19, 19, 19, -345, 0, -16, -76, 76, 16, 0, 76, 16, -16, -76, 0, 76, -16, -76, 16, 0, -16, 76, 16, -76, -3, -19, -19, 345, -19, 72, -4, -4, 0, -4, 0, -76, 76, -16, 16, 0, 16, -16, 76, -76, 3, 19, -345, 19, 19, -72, 4, 0, 4, 4, -3, 345, -19, -19, -19, 72, 0, -4, -4, -4, 1425, -15, -15, -15, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1425, 15, 15, 15, 15, 72, 0, -4, -4, -4, -3, 345, -19, -19, -19, 72, -4, 0, -4, -4, -3, -19, 345, -19, -19, 0, 16, -16, 76, -76, 0, -76, 76, -16, 16, 72, -4, -4, 0, -4, -3, -19, -19, 345, -19, 0, 16, -76, -16, 76, 0, -76, 16, 76, -16, 0, 76, 16, -16, -76, 0, -16, -76, 76, 16, -3, -19, -19, -19, 345, 72, -4, -4, -4, 0, 72, -4, -4, -4, 0, -3, -19, -19, -19, 345, 0, 16, 76, -76, -16, 0, -76, -16, 16, 76, 0, -76, 16, 76, -16, 0, 16, -76, -16, 76, 3, 19, 19, -345, 19, -72, 4, 4, 0, 4, 0, 76, -76, 16, -16, 0, -16, 16, -76, 76, -3, -19, 345, -19, -19, 72, -4, 0, -4, -4, 3, -345, 19, 19, 19, -72, 0, 4, 4, 4, -1425, 15, 15, 15, 15, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 0`, `p = 1`. -/
def wordSeries01 : List ℤ :=
  [0, 0, 0, 0, 0, 0, -72, 4, 4, 4, -15, 1425, -15, -15, -15, 345, -3, -19, -19, -19, 4, -72, 0, 4, 4, -16, 0, 16, 76, -76, 19, 3, -345, 19, 19, -76, 0, 76, 16, -16, 4, -72, 4, 0, 4, -16, 0, -76, 16, 76, 19, 3, 19, -345, 19, -76, 0, -16, 76, 16, 76, 0, -16, 16, -76, -19, -3, -19, -19, 345, -16, 0, 76, -76, 16, 4, -72, 4, 4, 0, 4, -72, 4, 4, 0, -16, 0, 76, -76, 16, 19, 3, 19, 19, -345, -76, 0, 16, -16, 76, -76, 0, -16, 76, 16, 19, 3, 19, -345, 19, 16, 0, 76, -16, -76, -4, 72, -4, 0, -4, 76, 0, -76, -16, 16, -19, -3, 345, -19, -19, -16, 0, 16, 76, -76, 4, -72, 0, 4, 4, -345, 3, 19, 19, 19, 15, -1425, 15, 15, 15, 0, -72, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, -4, -4, -4, 15, -1425, 15, 15, 15, -345, 3, 19, 19, 19, -4, 72, 0, -4, -4, 16, 0, -16, -76, 76, -19, -3, 345, -19, -19, 76, 0, -76, -16, 16, -4, 72, -4, 0, -4, 16, 0, 76, -16, -76, -19, -3, -19, 345, -19, 76, 0, 16, -76, -16, -76, 0, 16, -16, 76, 19, 3, 19, 19, -345, 16, 0, -76, 76, -16, -4, 72, -4, -4, 0, -4, 72, -4, -4, 0, 16, 0, -76, 76, -16, -19, -3, -19, -19, 345, 76, 0, -16, 16, -76, 76, 0, 16, -76, -16, -19, -3, -19, 345, -19, -16, 0, -76, 16, 76, 4, -72, 4, 0, 4, -76, 0, 76, 16, -16, 19, 3, -345, 19, 19, 16, 0, -16, -76, 76, -4, 72, 0, -4, -4, 345, -3, -19, -19, -19, -15, 1425, -15, -15, -15, 0, 72, -4, -4, -4, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 0`, `p = 2`. -/
def wordSeries02 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 4, -72, 4, 4, 4, 0, -72, 4, 4, -16, 16, 0, -76, 76, -15, -15, 1425, -15, -15, 345, -19, -3, -19, -19, -19, 345, -3, -19, -19, 76, -76, 0, 16, -16, 4, 4, -72, 0, 4, -16, 76, 0, 16, -76, -76, -16, 0, 16, 76, 19, 19, 3, 19, -345, 19, 19, 3, -345, 19, -76, 16, 0, 76, -16, -16, -76, 0, 76, 16, 4, 4, -72, 4, 0, 4, 4, -72, 4, 0, -16, -76, 0, 76, 16, 76, -16, 0, -76, 16, -19, -19, -3, 345, -19, 19, 19, 3, 19, -345, -76, -16, 0, 16, 76, 16, -76, 0, -16, 76, -4, -4, 72, 0, -4, -76, 76, 0, -16, 16, 19, -345, 3, 19, 19, 345, -19, -3, -19, -19, -15, -15, 1425, -15, -15, 16, -16, 0, 76, -76, -4, 0, 72, -4, -4, 0, 4, -72, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 72, -4, -4, -4, 0, 72, -4, -4, 16, -16, 0, 76, -76, 15, 15, -1425, 15, 15, -345, 19, 3, 19, 19, 19, -345, 3, 19, 19, -76, 76, 0, -16, 16, -4, -4, 72, 0, -4, 16, -76, 0, -16, 76, 76, 16, 0, -16, -76, -19, -19, -3, -19, 345, -19, -19, -3, 345, -19, 76, -16, 0, -76, 16, 16, 76, 0, -76, -16, -4, -4, 72, -4, 0, -4, -4, 72, -4, 0, 16, 76, 0, -76, -16, -76, 16, 0, 76, -16, 19, 19, 3, -345, 19, -19, -19, -3, -19, 345, 76, 16, 0, -16, -76, -16, 76, 0, 16, -76, 4, 4, -72, 0, 4, 76, -76, 0, 16, -16, -19, 345, -3, -19, -19, -345, 19, 3, 19, 19, 15, 15, -1425, 15, 15, -16, 16, 0, -76, 76, 4, 0, -72, 4, 4, 0, -4, 72, -4, -4, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 0`, `p = 3`. -/
def wordSeries03 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 4, 4, -72, 4, 4, 0, 4, -72, 4, -16, 16, 76, 0, -76, 4, 4, 0, -72, 4, -16, -76, 16, 0, 76, 76, -16, 16, 0, -76, -19, -19, -19, -3, 345, -15, -15, -15, 1425, -15, 345, -19, -19, -3, -19, -19, 345, -19, -3, -19, 76, -76, -16, 0, 16, -19, -19, 345, -3, -19, 76, 16, -76, 0, -16, -16, 76, -76, 0, 16, 4, 4, 4, -72, 0, 4, 4, 4, -72, 0, -16, 76, -76, 0, 16, -76, -16, 76, 0, 16, 19, 19, -345, 3, 19, 76, -76, -16, 0, 16, -19, 345, -19, -3, -19, -345, 19, 19, 3, 19, 15, 15, 15, -1425, 15, 19, 19, 19, 3, -345, -76, 16, -16, 0, 76, -16, -76, 16, 0, 76, 4, 4, 0, -72, 4, 16, -16, -76, 0, 76, -4, 0, -4, 72, -4, 0, 4, 4, -72, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 72, -4, -4, 0, -4, 72, -4, 16, -16, -76, 0, 76, -4, -4, 0, 72, -4, 16, 76, -16, 0, -76, -76, 16, -16, 0, 76, 19, 19, 19, 3, -345, 15, 15, 15, -1425, 15, -345, 19, 19, 3, 19, 19, -345, 19, 3, 19, -76, 76, 16, 0, -16, 19, 19, -345, 3, 19, -76, -16, 76, 0, 16, 16, -76, 76, 0, -16, -4, -4, -4, 72, 0, -4, -4, -4, 72, 0, 16, -76, 76, 0, -16, 76, 16, -76, 0, -16, -19, -19, 345, -3, -19, -76, 76, 16, 0, -16, 19, -345, 19, 3, 19, 345, -19, -19, -3, -19, -15, -15, -15, 1425, -15, -19, -19, -19, -3, 345, 76, -16, 16, 0, -76, 16, 76, -16, 0, -76, -4, -4, 0, 72, -4, -16, 16, 76, 0, -76, 4, 0, 4, -72, 4, 0, -4, -4, 72, -4, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 0`, `p = 4`. -/
def wordSeries04 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 4, 4, 4, -72, 4, 0, 4, 4, -72, -16, 16, -76, 76, 0, 4, 4, 0, 4, -72, -16, 76, 16, -76, 0, -76, -16, 16, 76, 0, 19, 19, 19, -345, 3, 4, 4, 4, 0, -72, -16, -76, 76, 16, 0, 76, -16, -76, 16, 0, -19, -19, 345, -19, -3, -76, 76, -16, 16, 0, 19, -345, 19, 19, 3, 345, -19, -19, -19, -3, -15, -15, -15, -15, 1425, -15, -15, -15, -15, 1425, 345, -19, -19, -19, -3, -19, 345, -19, -19, -3, 76, -76, 16, -16, 0, -19, -19, 345, -19, -3, 76, -16, -76, 16, 0, 16, 76, -76, -16, 0, -4, -4, -4, 0, 72, -19, -19, -19, 345, -3, 76, 16, -16, -76, 0, -16, 76, 16, -76, 0, 4, 4, 0, 4, -72, 16, -16, 76, -76, 0, -4, 0, -4, -4, 72, 0, 4, 4, 4, -72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -4, 72, -4, 0, -4, -4, 72, 16, -16, 76, -76, 0, -4, -4, 0, -4, 72, 16, -76, -16, 76, 0, 76, 16, -16, -76, 0, -19, -19, -19, 345, -3, -4, -4, -4, 0, 72, 16, 76, -76, -16, 0, -76, 16, 76, -16, 0, 19, 19, -345, 19, 3, 76, -76, 16, -16, 0, -19, 345, -19, -19, -3, -345, 19, 19, 19, 3, 15, 15, 15, 15, -1425, 15, 15, 15, 15, -1425, -345, 19, 19, 19, 3, 19, -345, 19, 19, 3, -76, 76, -16, 16, 0, 19, 19, -345, 19, 3, -76, 16, 76, -16, 0, -16, -76, 76, 16, 0, 4, 4, 4, 0, -72, 19, 19, 19, -345, 3, -76, -16, 16, 76, 0, 16, -76, -16, 76, 0, -4, -4, 0, -4, 72, -16, 16, -76, 76, 0, 4, 0, 4, 4, -72, 0, -4, -4, -4, 72, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 1`, `p = 0`. -/
def wordSeries10 : List ℤ :=
  [0, 0, 0, 0, 0, 1425, -15, -15, -15, -15, -72, 0, 4, 4, 4, 3, -345, 19, 19, 19, -72, 4, 0, 4, 4, 3, 19, -345, 19, 19, 0, -16, 16, 76, -76, 0, 76, -76, -16, 16, -72, 4, 4, 0, 4, 3, 19, 19, -345, 19, 0, -16, -76, 16, 76, 0, 76, 16, -76, -16, 0, 76, -16, 16, -76, 0, -16, 76, -76, 16, -3, -19, -19, -19, 345, 72, -4, -4, -4, 0, -72, 4, 4, 4, 0, 3, 19, 19, 19, -345, 0, -16, 76, -76, 16, 0, 76, -16, 16, -76, 0, -76, -16, 76, 16, 0, 16, 76, -16, -76, 3, 19, 19, -345, 19, -72, 4, 4, 0, 4, 0, 76, -76, -16, 16, 0, -16, 16, 76, -76, -3, -19, 345, -19, -19, 72, -4, 0, -4, -4, 3, -345, 19, 19, 19, -72, 0, 4, 4, 4, -1425, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1425, 15, 15, 15, 15, 72, 0, -4, -4, -4, -3, 345, -19, -19, -19, 72, -4, 0, -4, -4, -3, -19, 345, -19, -19, 0, 16, -16, -76, 76, 0, -76, 76, 16, -16, 72, -4, -4, 0, -4, -3, -19, -19, 345, -19, 0, 16, 76, -16, -76, 0, -76, -16, 76, 16, 0, -76, 16, -16, 76, 0, 16, -76, 76, -16, 3, 19, 19, 19, -345, -72, 4, 4, 4, 0, 72, -4, -4, -4, 0, -3, -19, -19, -19, 345, 0, 16, -76, 76, -16, 0, -76, 16, -16, 76, 0, 76, 16, -76, -16, 0, -16, -76, 16, 76, -3, -19, -19, 345, -19, 72, -4, -4, 0, -4, 0, -76, 76, 16, -16, 0, 16, -16, -76, 76, 3, 19, -345, 19, 19, -72, 4, 0, 4, 4, -3, 345, -19, -19, -19, 72, 0, -4, -4, -4, 1425, -15, -15, -15, -15, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 1`, `p = 1`. -/
def wordSeries11 : List ℤ :=
  [0, 0, 0, 0, 0, 0, -72, 4, 4, 4, -15, 1425, -15, -15, -15, 345, -3, -19, -19, -19, 4, -72, 0, 4, 4, -16, 0, 16, -76, 76, 19, 3, -345, 19, 19, -76, 0, 76, -16, 16, 4, -72, 4, 0, 4, -16, 0, 76, 16, -76, 19, 3, 19, -345, 19, -76, 0, 16, 76, -16, -76, 0, -16, 16, 76, 19, 3, 19, 19, -345, 16, 0, 76, -76, -16, -4, 72, -4, -4, 0, 4, -72, 4, 4, 0, -16, 0, -76, 76, 16, 19, 3, 19, 19, -345, -76, 0, -16, 16, 76, 76, 0, -16, -76, 16, -19, -3, -19, 345, -19, -16, 0, 76, 16, -76, 4, -72, 4, 0, 4, -76, 0, 76, -16, 16, 19, 3, -345, 19, 19, 16, 0, -16, 76, -76, -4, 72, 0, -4, -4, 345, -3, -19, -19, -19, -15, 1425, -15, -15, -15, 0, 72, -4, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, -4, -4, -4, 15, -1425, 15, 15, 15, -345, 3, 19, 19, 19, -4, 72, 0, -4, -4, 16, 0, -16, 76, -76, -19, -3, 345, -19, -19, 76, 0, -76, 16, -16, -4, 72, -4, 0, -4, 16, 0, -76, -16, 76, -19, -3, -19, 345, -19, 76, 0, -16, -76, 16, 76, 0, 16, -16, -76, -19, -3, -19, -19, 345, -16, 0, -76, 76, 16, 4, -72, 4, 4, 0, -4, 72, -4, -4, 0, 16, 0, 76, -76, -16, -19, -3, -19, -19, 345, 76, 0, 16, -16, -76, -76, 0, 16, 76, -16, 19, 3, 19, -345, 19, 16, 0, -76, -16, 76, -4, 72, -4, 0, -4, 76, 0, -76, 16, -16, -19, -3, 345, -19, -19, -16, 0, 16, -76, 76, 4, -72, 0, 4, 4, -345, 3, 19, 19, 19, 15, -1425, 15, 15, 15, 0, -72, 4, 4, 4, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 1`, `p = 2`. -/
def wordSeries12 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 4, -72, 4, 4, 4, 0, -72, 4, 4, -16, 16, 0, 76, -76, -15, -15, 1425, -15, -15, 345, -19, -3, -19, -19, -19, 345, -3, -19, -19, 76, -76, 0, -16, 16, 4, 4, -72, 0, 4, -16, -76, 0, 16, 76, 76, -16, 0, 16, -76, -19, -19, -3, -19, 345, 19, 19, 3, -345, 19, -76, -16, 0, 76, 16, 16, -76, 0, 76, -16, -4, -4, 72, -4, 0, 4, 4, -72, 4, 0, -16, 76, 0, -76, 16, -76, -16, 0, 76, 16, 19, 19, 3, -345, 19, 19, 19, 3, 19, -345, -76, 16, 0, -16, 76, -16, -76, 0, 16, 76, 4, 4, -72, 0, 4, 76, -76, 0, -16, 16, -19, 345, -3, -19, -19, -345, 19, 3, 19, 19, 15, 15, -1425, 15, 15, -16, 16, 0, 76, -76, 4, 0, -72, 4, 4, 0, -4, 72, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 72, -4, -4, -4, 0, 72, -4, -4, 16, -16, 0, -76, 76, 15, 15, -1425, 15, 15, -345, 19, 3, 19, 19, 19, -345, 3, 19, 19, -76, 76, 0, 16, -16, -4, -4, 72, 0, -4, 16, 76, 0, -16, -76, -76, 16, 0, -16, 76, 19, 19, 3, 19, -345, -19, -19, -3, 345, -19, 76, 16, 0, -76, -16, -16, 76, 0, -76, 16, 4, 4, -72, 4, 0, -4, -4, 72, -4, 0, 16, -76, 0, 76, -16, 76, 16, 0, -76, -16, -19, -19, -3, 345, -19, -19, -19, -3, -19, 345, 76, -16, 0, 16, -76, 16, 76, 0, -16, -76, -4, -4, 72, 0, -4, -76, 76, 0, 16, -16, 19, -345, 3, 19, 19, 345, -19, -3, -19, -19, -15, -15, 1425, -15, -15, 16, -16, 0, -76, 76, -4, 0, 72, -4, -4, 0, 4, -72, 4, 4, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 1`, `p = 3`. -/
def wordSeries13 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 4, 4, -72, 4, 4, 0, 4, -72, 4, -16, 16, -76, 0, 76, 4, 4, 0, -72, 4, -16, 76, 16, 0, -76, -76, -16, 16, 0, 76, 19, 19, 19, 3, -345, -15, -15, -15, 1425, -15, 345, -19, -19, -3, -19, -19, 345, -19, -3, -19, 76, -76, 16, 0, -16, -19, -19, 345, -3, -19, 76, -16, -76, 0, 16, 16, 76, -76, 0, -16, -4, -4, -4, 72, 0, 4, 4, 4, -72, 0, -16, -76, 76, 0, 16, 76, -16, -76, 0, 16, -19, -19, 345, -3, -19, -76, 76, -16, 0, 16, 19, -345, 19, 3, 19, 345, -19, -19, -3, -19, -15, -15, -15, 1425, -15, 19, 19, 19, 3, -345, -76, -16, 16, 0, 76, 16, -76, -16, 0, 76, -4, -4, 0, 72, -4, -16, 16, -76, 0, 76, 4, 0, 4, -72, 4, 0, -4, -4, 72, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 72, -4, -4, 0, -4, 72, -4, 16, -16, 76, 0, -76, -4, -4, 0, 72, -4, 16, -76, -16, 0, 76, 76, 16, -16, 0, -76, -19, -19, -19, -3, 345, 15, 15, 15, -1425, 15, -345, 19, 19, 3, 19, 19, -345, 19, 3, 19, -76, 76, -16, 0, 16, 19, 19, -345, 3, 19, -76, 16, 76, 0, -16, -16, -76, 76, 0, 16, 4, 4, 4, -72, 0, -4, -4, -4, 72, 0, 16, 76, -76, 0, -16, -76, 16, 76, 0, -16, 19, 19, -345, 3, 19, 76, -76, 16, 0, -16, -19, 345, -19, -3, -19, -345, 19, 19, 3, 19, 15, 15, 15, -1425, 15, -19, -19, -19, -3, 345, 76, 16, -16, 0, -76, -16, 76, 16, 0, -76, 4, 4, 0, -72, 4, 16, -16, 76, 0, -76, -4, 0, -4, 72, -4, 0, 4, 4, -72, 4, 0, 0, 0, 0, 0]

/-- `5700 x'` on the words, `4 x' = P_e δ_(g_p, p) + K x'`, for `e = 1`, `p = 4`. -/
def wordSeries14 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 4, 4, 4, -72, 4, 0, 4, 4, -72, -16, 16, 76, -76, 0, 4, 4, 0, 4, -72, -16, -76, 16, 76, 0, 76, -16, 16, -76, 0, -19, -19, -19, 345, -3, 4, 4, 4, 0, -72, -16, 76, -76, 16, 0, -76, -16, 76, 16, 0, 19, 19, -345, 19, 3, 76, -76, -16, 16, 0, -19, 345, -19, -19, -3, -345, 19, 19, 19, 3, 15, 15, 15, 15, -1425, -15, -15, -15, -15, 1425, 345, -19, -19, -19, -3, -19, 345, -19, -19, -3, 76, -76, -16, 16, 0, -19, -19, 345, -19, -3, 76, 16, -76, -16, 0, -16, 76, -76, 16, 0, 4, 4, 4, 0, -72, -19, -19, -19, 345, -3, 76, -16, 16, -76, 0, 16, 76, -16, -76, 0, -4, -4, 0, -4, 72, -16, 16, 76, -76, 0, 4, 0, 4, 4, -72, 0, -4, -4, -4, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -4, 72, -4, 0, -4, -4, 72, 16, -16, -76, 76, 0, -4, -4, 0, -4, 72, 16, 76, -16, -76, 0, -76, 16, -16, 76, 0, 19, 19, 19, -345, 3, -4, -4, -4, 0, 72, 16, -76, 76, -16, 0, 76, 16, -76, -16, 0, -19, -19, 345, -19, -3, -76, 76, 16, -16, 0, 19, -345, 19, 19, 3, 345, -19, -19, -19, -3, -15, -15, -15, -15, 1425, 15, 15, 15, 15, -1425, -345, 19, 19, 19, 3, 19, -345, 19, 19, 3, -76, 76, 16, -16, 0, 19, 19, -345, 19, 3, -76, -16, 76, 16, 0, 16, -76, 76, -16, 0, -4, -4, -4, 0, 72, 19, 19, 19, -345, 3, -76, 16, -16, 76, 0, -16, -76, 16, 76, 0, 4, 4, 0, 4, -72, 16, -16, -76, 76, 0, -4, 0, -4, -4, 72, 0, 4, 4, 4, -72, 0, 0, 0, 0, 0]

/-- A positive vector on the words that the killed walk contracts by `15/4`. -/
def wordBound : List ℤ :=
  [27, 27, 27, 27, 27, 56, 2195, 2195, 2195, 2195, 2195, 56, 2195, 2195, 2195, 1798, 1798, 2111, 2111, 2111, 2195, 2195, 56, 2195, 2195, 1798, 2111, 1798, 2111, 2111, 2111, 1798, 1798, 2111, 2111, 2111, 2111, 2111, 1798, 1798, 2195, 2195, 2195, 56, 2195, 1798, 2111, 2111, 1798, 2111, 2111, 1798, 2111, 1798, 2111, 2111, 2111, 1798, 2111, 1798, 2111, 2111, 1798, 1798, 2111, 2111, 1798, 2111, 2111, 1798, 1798, 2111, 2111, 2111, 1798, 2195, 2195, 2195, 2195, 56, 2195, 2195, 2195, 2195, 56, 1798, 2111, 2111, 2111, 1798, 2111, 1798, 2111, 2111, 1798, 2111, 2111, 1798, 1798, 2111, 2111, 2111, 1798, 2111, 1798, 2111, 1798, 2111, 1798, 2111, 1798, 2111, 2111, 1798, 2111, 2195, 2195, 2195, 56, 2195, 2111, 2111, 2111, 1798, 1798, 2111, 1798, 1798, 2111, 2111, 1798, 2111, 1798, 2111, 2111, 2195, 2195, 56, 2195, 2195, 1798, 1798, 2111, 2111, 2111, 2195, 56, 2195, 2195, 2195, 56, 2195, 2195, 2195, 2195, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 56, 2195, 2195, 2195, 2195, 2195, 56, 2195, 2195, 2195, 1798, 1798, 2111, 2111, 2111, 2195, 2195, 56, 2195, 2195, 1798, 2111, 1798, 2111, 2111, 2111, 1798, 1798, 2111, 2111, 2111, 2111, 2111, 1798, 1798, 2195, 2195, 2195, 56, 2195, 1798, 2111, 2111, 1798, 2111, 2111, 1798, 2111, 1798, 2111, 2111, 2111, 1798, 2111, 1798, 2111, 2111, 1798, 1798, 2111, 2111, 1798, 2111, 2111, 1798, 1798, 2111, 2111, 2111, 1798, 2195, 2195, 2195, 2195, 56, 2195, 2195, 2195, 2195, 56, 1798, 2111, 2111, 2111, 1798, 2111, 1798, 2111, 2111, 1798, 2111, 2111, 1798, 1798, 2111, 2111, 2111, 1798, 2111, 1798, 2111, 1798, 2111, 1798, 2111, 1798, 2111, 2111, 1798, 2111, 2195, 2195, 2195, 56, 2195, 2111, 2111, 2111, 1798, 1798, 2111, 1798, 1798, 2111, 2111, 1798, 2111, 1798, 2111, 2111, 2195, 2195, 56, 2195, 2195, 1798, 1798, 2111, 2111, 2111, 2195, 56, 2195, 2195, 2195, 56, 2195, 2195, 2195, 2195, 27, 27, 27, 27, 27]

/-- The weights of the walk from the start `p` on the arrivals, times `484`. -/
def flagSeries : Fin 5 → List ℤ :=
  ![flagSeries0, flagSeries1, flagSeries2, flagSeries3, flagSeries4]

/-- The signed weights of the walk on the words from the start `p`, times `5700`. -/
def wordSeries (e : ZMod 2) : Fin 5 → List ℤ :=
  if e = 0 then ![wordSeries00, wordSeries01, wordSeries02, wordSeries03, wordSeries04]
  else ![wordSeries10, wordSeries11, wordSeries12, wordSeries13, wordSeries14]

theorem flagSeries_fixed : ∀ (p : Fin 5) (x : Flag),
    4 * flagVec (flagSeries p) x = 484 * startLine p x + killF (flagVec (flagSeries p)) x := by
  decide +kernel

theorem flagBound_contracts : ∀ x : Flag,
    4 * killF (flagVec flagBound) x ≤ 15 * flagVec flagBound x := by
  decide +kernel

theorem flagSeries_le : ∀ (p : Fin 5) (x : Flag),
    0 ≤ flagVec (flagSeries p) x ∧ flagVec (flagSeries p) x ≤ 18 * flagVec flagBound x ∧
      0 ≤ startLine p x ∧ 484 * startLine p x ≤ 18 * flagVec flagBound x := by
  decide +kernel

theorem flagSeries_return : ∀ p q : Fin 5,
    121 * walkF (flagVec (flagSeries p)) (vEmpty, q) = (if p = q then 21 else 25) * 484 := by
  decide +kernel

theorem wordSeries_fixed : ∀ (e : ZMod 2) (p : Fin 5) (st : U 5 × Fin 5),
    4 * vecOf (wordSeries e p) st =
      5700 * PzC e (startLineW p) st + killC (vecOf (wordSeries e p)) st := by
  decide +kernel

theorem wordBound_contracts : ∀ st : U 5 × Fin 5,
    4 * killC (vecOf wordBound) st ≤ 15 * vecOf wordBound st := by
  decide +kernel

theorem wordSeries_le : ∀ (e : ZMod 2) (p : Fin 5) (st : U 5 × Fin 5),
    |vecOf (wordSeries e p) st| ≤ 212 * vecOf wordBound st ∧
      5700 * |PzC e (startLineW p) st| ≤ 212 * vecOf wordBound st := by
  decide +kernel

theorem wordSeries_return : ∀ (e : ZMod 2) (p q : Fin 5),
    95 * walkC (vecOf (wordSeries e p)) (1, q) = -5700 := by
  decide +kernel

/-- The first returns along `q` of the walk that left along `p`, with the weight `1/4` per step after
the first: the series and its sum. -/
theorem hasSum_returnProb (p q : Fin 5) :
    HasSum (fun n : ℕ => (retLines p q n : ℝ) / 4 ^ (n + 1))
      ((walkF (flagVec (flagSeries p)) (vEmpty, q) : ℝ) / 484) := by
  have hx : ∀ i, 4 * ((flagVec (flagSeries p) i : ℝ) / 484) =
      (startLine p i : ℝ) + killR (fun y => (flagVec (flagSeries p) y : ℝ) / 484) i := by
    intro i
    have h2 : ((4 * flagVec (flagSeries p) i : ℤ) : ℝ) =
        ((484 * startLine p i + killF (flagVec (flagSeries p)) i : ℤ) : ℝ) := by
      rw [flagSeries_fixed p i]
    push_cast at h2
    rw [killR_div, ← cast_killF]
    linarith
  have hy : ∀ i, killR (fun y => (flagVec flagBound y : ℝ)) i ≤ 15 / 4 * (flagVec flagBound i : ℝ) := by
    intro i
    rw [← cast_killF]
    have h2 : ((4 * killF (flagVec flagBound) i : ℤ) : ℝ) ≤ ((15 * flagVec flagBound i : ℤ) : ℝ) := by
      exact_mod_cast flagBound_contracts i
    push_cast at h2
    linarith
  have hxM : ∀ i, |(flagVec (flagSeries p) i : ℝ) / 484| ≤ 18 / 484 * (flagVec flagBound i : ℝ) := by
    intro i
    obtain ⟨h0, h1, -, -⟩ := flagSeries_le p i
    have h0' : (0 : ℝ) ≤ flagVec (flagSeries p) i := by exact_mod_cast h0
    have h1' : (flagVec (flagSeries p) i : ℝ) ≤ 18 * flagVec flagBound i := by exact_mod_cast h1
    rw [abs_of_nonneg (div_nonneg h0' (by norm_num))]
    linarith
  have hσM : ∀ i, |(startLine p i : ℝ)| ≤ 18 / 484 * (flagVec flagBound i : ℝ) := by
    intro i
    obtain ⟨-, -, h0, h2⟩ := flagSeries_le p i
    have h0' : (0 : ℝ) ≤ startLine p i := by exact_mod_cast h0
    have h2' : (484 : ℝ) * startLine p i ≤ 18 * flagVec flagBound i := by exact_mod_cast h2
    rw [abs_of_nonneg h0']
    linarith
  have h := hasSum_of_fixed_point killR killR_add killR_smul killR_mono
    (fun v => walkR v (vEmpty, q)) (fun u w => walkR_add u w _) (fun a u => walkR_smul a u _)
    (fun u w huw => walkR_mono u w huw _)
    (fun y => (startLine p y : ℝ)) (fun y => (flagVec (flagSeries p) y : ℝ) / 484)
    (fun y => (flagVec flagBound y : ℝ)) (15 / 4) (18 / 484) (by norm_num) (by norm_num)
    (by norm_num) hx hy hxM hσM
  have hval : walkR (fun y => (flagVec (flagSeries p) y : ℝ) / 484) (vEmpty, q) =
      (walkF (flagVec (flagSeries p)) (vEmpty, q) : ℝ) / 484 := by
    rw [walkR_div, cast_walkF]
  rw [hval] at h
  convert h using 1
  funext n
  rw [retLines, walkB_eq, cast_walkF]
  congr 2
  rw [← cast_iterate_killB]

/-- The signed first returns along `q` of the walk that left along `p`: the series and its sum. -/
theorem hasSum_signedReturn (e : ZMod 2) (p q : Fin 5) :
    HasSum (fun n : ℕ => (sretLines e p q n : ℝ) / 4 ^ (n + 1))
      ((walkC (vecOf (wordSeries e p)) (1, q) : ℝ) / 5700) := by
  have hx : ∀ i, 4 * ((vecOf (wordSeries e p) i : ℝ) / 5700) =
      (PzC e (startLineW p) i : ℝ) + killCR (fun y => (vecOf (wordSeries e p) y : ℝ) / 5700) i := by
    intro i
    have h2 : ((4 * vecOf (wordSeries e p) i : ℤ) : ℝ) =
        ((5700 * PzC e (startLineW p) i + killC (vecOf (wordSeries e p)) i : ℤ) : ℝ) := by
      rw [wordSeries_fixed e p i]
    push_cast at h2
    have hd : killCR (fun y => (vecOf (wordSeries e p) y : ℝ) / 5700) i =
        killCR (fun y => (vecOf (wordSeries e p) y : ℝ)) i / 5700 := by
      unfold killCR
      split_ifs
      · simp
      · exact walkCR_div _ _ _
    rw [hd, ← cast_killC]
    linarith
  have hy : ∀ i, killCR (fun y => (vecOf wordBound y : ℝ)) i ≤ 15 / 4 * (vecOf wordBound i : ℝ) := by
    intro i
    rw [← cast_killC]
    have h2 : ((4 * killC (vecOf wordBound) i : ℤ) : ℝ) ≤ ((15 * vecOf wordBound i : ℤ) : ℝ) := by
      exact_mod_cast wordBound_contracts i
    push_cast at h2
    linarith
  have hxM : ∀ i, |(vecOf (wordSeries e p) i : ℝ) / 5700| ≤ 212 / 5700 * (vecOf wordBound i : ℝ) := by
    intro i
    obtain ⟨h1, -⟩ := wordSeries_le e p i
    have h1' : |(vecOf (wordSeries e p) i : ℝ)| ≤ 212 * vecOf wordBound i := by exact_mod_cast h1
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5700)]
    linarith
  have hσM : ∀ i, |(PzC e (startLineW p) i : ℝ)| ≤ 212 / 5700 * (vecOf wordBound i : ℝ) := by
    intro i
    obtain ⟨-, h2⟩ := wordSeries_le e p i
    have h2' : (5700 : ℝ) * |(PzC e (startLineW p) i : ℝ)| ≤ 212 * vecOf wordBound i := by
      exact_mod_cast h2
    linarith
  have h := hasSum_of_fixed_point killCR killCR_add killCR_smul killCR_mono
    (fun v => walkCR v (1, q)) (fun u w => walkCR_add u w _) (fun a u => walkCR_smul a u _)
    (fun u w huw => walkCR_mono u w huw _)
    (fun y => (PzC e (startLineW p) y : ℝ)) (fun y => (vecOf (wordSeries e p) y : ℝ) / 5700)
    (fun y => (vecOf wordBound y : ℝ)) (15 / 4) (212 / 5700) (by norm_num) (by norm_num)
    (by norm_num) hx hy hxM hσM
  have hval : walkCR (fun y => (vecOf (wordSeries e p) y : ℝ) / 5700) (1, q) =
      (walkC (vecOf (wordSeries e p)) (1, q) : ℝ) / 5700 := by
    rw [walkCR_div, cast_walkC]
  rw [hval] at h
  convert h using 1
  funext n
  rw [sretLines_eq, cast_walkC]
  congr 2
  rw [← cast_iterate_killC]

/-! ## First returns at the origin by their first and last line -/

/-- The probability that the walk, having left the origin along `p`, first returns to it along `q`:
every step after the first has the probability `1/4`. -/
noncomputable def returnProb (p q : Fin 5) : ℝ :=
  ∑' n : ℕ, (retLines p q n : ℝ) / 4 ^ (n + 1)

theorem summable_returnProb (p q : Fin 5) :
    Summable fun n : ℕ => (retLines p q n : ℝ) / 4 ^ (n + 1) := by
  exact (hasSum_returnProb p q).summable

theorem returnProb_eq (p q : Fin 5) : returnProb p q = if p = q then 21 / 121 else 25 / 121 := by
  rw [returnProb, (hasSum_returnProb p q).tsum_eq]
  have hv := flagSeries_return p q
  by_cases hpq : p = q
  · rw [ite_eq_left hpq] at hv ⊢
    have h84 : walkF (flagVec (flagSeries p)) (vEmpty, q) = 84 := by omega
    rw [h84]
    norm_num
  · rw [ite_eq_right hpq] at hv ⊢
    have h100 : walkF (flagVec (flagSeries p)) (vEmpty, q) = 100 := by omega
    rw [h100]
    norm_num

/-- The return is certain. -/
theorem sum_returnProb (p : Fin 5) : ∑ q : Fin 5, returnProb p q = 1 := by
  simp only [returnProb_eq]
  fin_cases p <;> norm_num [Fin.sum_univ_five]

/-- The same with the sign of each word. -/
noncomputable def signedReturn (e : ZMod 2) (p q : Fin 5) : ℝ :=
  ∑' n : ℕ, (sretLines e p q n : ℝ) / 4 ^ (n + 1)

theorem summable_signedReturn (e : ZMod 2) (p q : Fin 5) :
    Summable fun n : ℕ => (sretLines e p q n : ℝ) / 4 ^ (n + 1) := by
  exact (hasSum_signedReturn e p q).summable

/-- **The signed first return has the weight `-1/95` for every pair of lines.** -/
theorem signedReturn_eq (e : ZMod 2) (p q : Fin 5) : signedReturn e p q = -1 / 95 := by
  rw [signedReturn, (hasSum_signedReturn e p q).tsum_eq]
  have hv := wordSeries_return e p q
  have h60 : walkC (vecOf (wordSeries e p)) (1, q) = -60 := by omega
  rw [h60]
  norm_num

/-! ## Successive returns -/

/-- The departure after an arrival: each of the four other lines with the probability `1/4`. -/
def departure : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun c d => if c = d then 0 else 1 / 4

/-- The first returns by departure and arrival line. -/
def returnKernel : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun p q => if p = q then 21 / 121 else 25 / 121

/-- The same with the signs. -/
def signedKernel : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun _ _ => -1 / 95

theorem returnKernel_eq (p q : Fin 5) : ((returnKernel p q : ℚ) : ℝ) = returnProb p q := by
  rw [returnProb_eq]
  simp only [returnKernel, Matrix.of_apply]
  split_ifs <;> norm_num

theorem signedKernel_eq (e : ZMod 2) (p q : Fin 5) :
    ((signedKernel p q : ℚ) : ℝ) = signedReturn e p q := by
  rw [signedReturn_eq]
  simp only [signedKernel, Matrix.of_apply]
  norm_num

theorem departure_mul_returnKernel :
    departure * returnKernel = Matrix.of fun c j => if c = j then (25 / 121 : ℚ) else 24 / 121 := by
  ext c j
  fin_cases c <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_five, departure, returnKernel]

/-- With the signs the next return does not depend on the line of arrival: a prescribed sequence of `m`
arrival labels has the signed weight `(-1/95)^m`. -/
theorem departure_mul_signedKernel : departure * signedKernel = signedKernel := by
  ext c j
  fin_cases c <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_five, departure, signedKernel]

/-- The three lines other than two given ones. -/
theorem card_compl_pair : ∀ h k : Fin 5, h ≠ k → (univ \ {h, k} : Finset (Fin 5)).card = 3 := by
  decide +kernel

/-- The walk that left on `h` first arrives on one of the three complementary lines with `75/121`. -/
theorem sum_returnKernel_complement (h k : Fin 5) (hk : h ≠ k) :
    ∑ j ∈ (univ \ {h, k} : Finset (Fin 5)), returnKernel h j = 75 / 121 := by
  have hc : ∀ j ∈ (univ \ {h, k} : Finset (Fin 5)), returnKernel h j = 25 / 121 := by
    intro j hj
    have hj' : h ≠ j := by
      intro e
      subst e
      simp at hj
    simp only [returnKernel, Matrix.of_apply]
    rw [ite_eq_right hj']
  rw [Finset.sum_congr rfl hc, Finset.sum_const, card_compl_pair h k hk]
  norm_num

/-- After an arrival on a complementary line the next arrival is on a complementary line with
`73/121`. -/
theorem sum_departure_returnKernel_complement (h k c : Fin 5) (hk : h ≠ k)
    (hc : c ∈ (univ \ {h, k} : Finset (Fin 5))) :
    ∑ j ∈ (univ \ {h, k} : Finset (Fin 5)), (departure * returnKernel) c j = 73 / 121 := by
  rw [departure_mul_returnKernel, ← Finset.add_sum_erase _ _ hc]
  simp only [Matrix.of_apply]
  rw [ite_eq_left trivial, Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm),
    Finset.sum_const, Finset.card_erase_of_mem hc, card_compl_pair h k hk]
  norm_num

/-- With the signs: `-3/95`, whatever the line before. -/
theorem sum_signedKernel_complement (h k c : Fin 5) (hk : h ≠ k) :
    ∑ j ∈ (univ \ {h, k} : Finset (Fin 5)), signedKernel c j = -3 / 95 := by
  simp only [signedKernel, Matrix.of_apply]
  rw [Finset.sum_const, card_compl_pair h k hk]
  norm_num

/-- `m` arrivals in succession on complementary lines: in units of the signed first return `Φ(1) = -1/19`
for each, the signed mean is `(3/5)^m`; and the count `c_m` with `c_m Pr = (3/5)^m`. -/
theorem prefix_sign_normalized (m : ℕ) : ((-3 / 95 : ℚ)) ^ m / (-1 / 19) ^ m = (3 / 5) ^ m := by
  rw [← div_pow]
  norm_num

theorem prefix_count (m : ℕ) :
    (121 / 125 : ℚ) * (363 / 365) ^ m * (75 / 121 * (73 / 121) ^ m) = (3 / 5) ^ (m + 1) := by
  have h1 : (363 / 365 : ℚ) * (73 / 121) = 3 / 5 := by norm_num
  calc (121 / 125 : ℚ) * (363 / 365) ^ m * (75 / 121 * (73 / 121) ^ m)
      = (121 / 125 * (75 / 121)) * ((363 / 365) * (73 / 121)) ^ m := by
        rw [mul_pow]
        ring
    _ = (3 / 5) ^ (m + 1) := by
        rw [h1, pow_succ]
        ring

/-! ## The endpoint: closed returns on the three complementary lines -/

/-- The normalized signed kernel on the three complementary lines: `1/5` in every entry. -/
def complementKernel : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun _ _ => 1 / 5

/-- `B_C^(n+1) = (3^n / 5^(n+1)) J₃`. -/
theorem complementKernel_pow (n : ℕ) :
    complementKernel ^ (n + 1) = Matrix.of fun _ _ => (3 : ℚ) ^ n / 5 ^ (n + 1) := by
  induction n with
  | zero =>
    ext i j
    simp [complementKernel]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, complementKernel, Matrix.of_apply, Fin.sum_univ_three]
    ring

theorem trace_complementKernel_pow (m : ℕ) (hm : 1 ≤ m) :
    (complementKernel ^ m).trace = (3 / 5) ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [complementKernel_pow, div_pow]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three]
  ring

theorem det_one_sub_complementKernel : (1 - complementKernel).det = 2 / 5 := by
  norm_num [Matrix.det_fin_three, complementKernel, Matrix.one_apply]

/-- The closed returns of every length, each traversal counted once: `∑ (3/5)^m / m = ln (5/2)`. -/
theorem hasSum_closed_returns :
    HasSum (fun m : ℕ => (3 / 5 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) (Real.log (5 / 2)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |(3 / 5 : ℝ)| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)
  have e : -Real.log (1 - 3 / 5) = Real.log (5 / 2) := by
    rw [show (1 : ℝ) - 3 / 5 = (5 / 2)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [e] at h
  exact h

/-- The source arrivals read off a turn. -/
theorem card_turns_from_source_aux : ∀ h : Fin 5,
    ((univ : Finset Turn).filter fun τ =>
      τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = g h ∧ τ.1.1.2 = h)).card = 24 := by
  decide +kernel

/-- Twenty-four turns start in the six source arrivals. -/
theorem card_turns_from_source (h : Fin 5) :
    ((univ : Finset Turn).filter fun τ => τ.1.1 ∈ sourceArrivals h).card = 24 := by
  have e : ((univ : Finset Turn).filter fun τ => τ.1.1 ∈ sourceArrivals h) =
      (univ : Finset Turn).filter fun τ => τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = g h ∧ τ.1.1.2 = h) :=
    Finset.filter_congr fun τ _ => by simp [sourceArrivals]
  rw [e]
  exact card_turns_from_source_aux h

theorem card_turns_within_source_aux : ∀ h : Fin 5,
    ((univ : Finset Turn).filter fun τ =>
      (τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = g h ∧ τ.1.1.2 = h)) ∧
        ((step τ.1.1.1 τ.1.2).1 = ∅ ∨ ((step τ.1.1.1 τ.1.2).1 = g h ∧ τ.1.2 = h))).card = 4 := by
  decide +kernel

/-- Four of them lead into the source arrivals: they arrive at the origin off `h` and leave on `h`. -/
theorem card_turns_within_source (h : Fin 5) :
    ((univ : Finset Turn).filter fun τ =>
      τ.1.1 ∈ sourceArrivals h ∧ τ.target ∈ sourceArrivals h).card = 4 := by
  have e : ((univ : Finset Turn).filter fun τ =>
      τ.1.1 ∈ sourceArrivals h ∧ τ.target ∈ sourceArrivals h) =
      (univ : Finset Turn).filter fun τ =>
        (τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = g h ∧ τ.1.1.2 = h)) ∧
          ((step τ.1.1.1 τ.1.2).1 = ∅ ∨ ((step τ.1.1.1 τ.1.2).1 = g h ∧ τ.1.2 = h)) :=
    Finset.filter_congr fun τ _ => by simp [sourceArrivals, Turn.target]
  rw [e]
  exact card_turns_within_source_aux h

/-- The logarithm of the transmission at the recorded endpoint is the share `4/24` of the endpoint times
the closed returns on the three complementary lines. -/
theorem transmissionLog_eq_closed_returns :
    transmissionLog = (4 / 24 : ℝ) * ∑' m : ℕ, (3 / 5 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) := by
  rw [hasSum_closed_returns.tsum_eq, transmissionLog]
  norm_num

/-! ## Distinct labels: the alternating product and where it leads -/

/-- Exchanging a letter of a word for a letter in front of the word, when all the letters anticommute:
`g_j · (g with a at j) = -(a · g)`. -/
theorem exchange_prod {R : Type*} [Ring R] : ∀ {m : ℕ} (g : Fin m → R) (a : R) (j : Fin m),
    (∀ i, a * g i = -(g i * a)) → (∀ i, i ≠ j → g j * g i = -(g i * g j)) →
    g j * (List.ofFn (Function.update g j a)).prod = -(a * (List.ofFn g).prod)
  | 0, _, _, j, _, _ => j.elim0
  | m + 1, g, a, j, ha, hg => by
    have h0 : g 0 * a = -(a * g 0) := by rw [ha 0, neg_neg]
    cases j using Fin.cases with
    | zero =>
      have hu : (fun i : Fin m => Function.update g 0 a i.succ) = fun i => g i.succ :=
        funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) a g
      rw [List.ofFn_succ (f := Function.update g 0 a), List.ofFn_succ (f := g), List.prod_cons,
        List.prod_cons, Function.update_self, hu, ← mul_assoc, h0, neg_mul, mul_assoc]
    | succ j =>
      have hu : (fun i : Fin m => Function.update g j.succ a i.succ) =
          Function.update (fun i => g i.succ) j a := by
        funext i
        by_cases hi : i = j
        · subst hi
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h))]
      have ih : g j.succ * (List.ofFn (Function.update (fun i => g i.succ) j a)).prod =
          -(a * (List.ofFn fun i => g i.succ).prod) :=
        exchange_prod (fun i => g i.succ) a j (fun i => ha i.succ)
          (fun i hi => hg i.succ (fun h => hi (Fin.succ_injective _ h)))
      have hg0 : g j.succ * g 0 = -(g 0 * g j.succ) := hg 0 (Fin.succ_ne_zero j).symm
      rw [List.ofFn_succ (f := Function.update g j.succ a), List.ofFn_succ (f := g), List.prod_cons,
        List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero j).symm a g, hu]
      calc g j.succ * (g 0 * (List.ofFn (Function.update (fun i => g i.succ) j a)).prod)
          = (g j.succ * g 0) * (List.ofFn (Function.update (fun i => g i.succ) j a)).prod :=
            (mul_assoc _ _ _).symm
        _ = -(g 0 * (g j.succ * (List.ofFn (Function.update (fun i => g i.succ) j a)).prod)) := by
            rw [hg0, neg_mul, mul_assoc]
        _ = -(g 0 * -(a * (List.ofFn fun i => g i.succ).prod)) := by rw [ih]
        _ = -(a * (g 0 * (List.ofFn fun i => g i.succ).prod)) := by
            rw [mul_neg, neg_neg, ← mul_assoc, h0, neg_mul, mul_assoc]

/-- For pairwise anticommuting letters a permutation of the word multiplies its product by the sign of
the permutation. -/
theorem ofFn_comp_perm_prod {R : Type*} [Ring R] : ∀ {m : ℕ} (f : Fin m → R),
    (∀ i j, i ≠ j → f i * f j = -(f j * f i)) → ∀ σ : Equiv.Perm (Fin m),
    (List.ofFn fun i => f (σ i)).prod = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (List.ofFn f).prod
  | 0, f, _, σ => by
    rw [show σ = 1 from Equiv.ext fun i => i.elim0]
    simp
  | m + 1, f, hf, σ => by
    obtain ⟨⟨p, τ⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    rw [List.ofFn_succ (f := fun i => f (Equiv.Perm.decomposeFin.symm (p, τ) i)), List.prod_cons,
      Equiv.Perm.decomposeFin_symm_apply_zero]
    simp only [Equiv.Perm.decomposeFin_symm_apply_succ]
    have ih : (List.ofFn fun i => f (Equiv.swap 0 p (τ i).succ)).prod =
        ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • (List.ofFn fun k : Fin m => f (Equiv.swap 0 p k.succ)).prod :=
      ofFn_comp_perm_prod (fun k : Fin m => f (Equiv.swap 0 p k.succ))
        (fun i j hij => hf _ _ (fun h => hij (Fin.succ_injective _ ((Equiv.swap 0 p).injective h)))) τ
    rw [ih, mul_smul_comm, Equiv.Perm.decomposeFin.symm_sign]
    have hx : f p * (List.ofFn fun k : Fin m => f (Equiv.swap 0 p k.succ)).prod =
        ((if p = 0 then 1 else -1 : ℤˣ) : ℤ) • (List.ofFn f).prod := by
      by_cases hp : p = 0
      · subst hp
        rw [ite_eq_left rfl, Units.val_one, one_smul, List.ofFn_succ (f := f), List.prod_cons]
        simp only [Equiv.swap_self, Equiv.refl_apply]
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hp
        rw [ite_eq_right hp, Units.val_neg, Units.val_one, neg_smul, one_smul]
        have hu : (fun k : Fin m => f (Equiv.swap 0 j.succ k.succ)) =
            Function.update (fun i => f i.succ) j (f 0) := by
          funext k
          by_cases hk : k = j
          · subst hk
            rw [Equiv.swap_apply_right, Function.update_self]
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
              (fun h => hk (Fin.succ_injective _ h)), Function.update_of_ne hk]
        have hex : f j.succ * (List.ofFn (Function.update (fun i => f i.succ) j (f 0))).prod =
            -(f 0 * (List.ofFn fun i => f i.succ).prod) :=
          exchange_prod (fun i => f i.succ) (f 0) j
            (fun i => hf 0 i.succ (Fin.succ_ne_zero i).symm)
            (fun i hi => hf j.succ i.succ (fun h => hi (Fin.succ_injective _ h).symm))
        rw [hu, hex, List.ofFn_succ (f := f), List.prod_cons]
    rw [hx, smul_smul, Units.val_mul]
    congr 1
    ring

/-- For distinct labels the alternating sum of the products in all orders is `m!` times the product. -/
theorem alternating_product {m : ℕ} (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0)
    (q : Fin m → Fin 5) (hq : Function.Injective q) :
    ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (List.ofFn fun i => γ (q (σ i))).prod =
      (m.factorial : ℤ) • (List.ofFn fun i => γ (q i)).prod := by
  have hf : ∀ i j, i ≠ j → γ (q i) * γ (q j) = -(γ (q j) * γ (q i)) := by
    intro i j hij
    have h := hrel (q i) (q j)
    rw [ite_eq_right (fun h' => hij (hq h'))] at h
    exact eq_neg_of_add_eq_zero_left h
  have key : ∀ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
      (List.ofFn fun i => γ (q (σ i))).prod = (List.ofFn fun i => γ (q i)).prod := by
    intro σ
    rw [ofFn_comp_perm_prod (fun i => γ (q i)) hf σ, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
  rw [Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  exact (natCast_zsmul _ _).symm

/-- With a repeated label the alternating sum vanishes. -/
theorem alternating_product_repeated {m : ℕ} (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    (q : Fin m → Fin 5) (hq : ¬ Function.Injective q) :
    ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (List.ofFn fun i => γ (q (σ i))).prod = 0 := by
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hq
  have hqs : ∀ i, q (Equiv.swap a b i) = q i := by
    intro i
    rcases eq_or_ne i a with rfl | hia
    · rw [Equiv.swap_apply_left, hab]
    · rcases eq_or_ne i b with rfl | hib
      · rw [Equiv.swap_apply_right, hab]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  refine Finset.sum_ninvolution (fun σ => Equiv.swap a b * σ) (fun σ => ?_) (fun σ _ h => ?_)
    (fun σ => Finset.mem_univ _) (fun σ => Equiv.swap_mul_self_mul a b σ)
  · have hw : (List.ofFn fun i => γ (q ((Equiv.swap a b * σ) i))) =
        List.ofFn fun i => γ (q (σ i)) := by
      congr 1
      funext i
      rw [Equiv.Perm.mul_apply, hqs]
    rw [hw, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
    simp
  · have h1 : Equiv.swap a b = 1 := mul_right_cancel (h.trans (one_mul σ).symm)
    have h2 : Equiv.swap a b a = (1 : Equiv.Perm (Fin m)) a := by rw [h1]
    rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h2
    exact hne h2.symm

/-- The joint outcome reached from the origin when each label of `U` is taken once. -/
def reached (U : Finset (Fin 5)) : Finset (Fin 5) :=
  U.fold symmDiff ∅ g

/-- An even number of distinct labels leads to the set of the labels, an odd number to its complement. -/
theorem reached_eq : ∀ U : Finset (Fin 5), reached U = if Even U.card then U else Uᶜ := by
  decide +kernel

/-- Distinct labels lead back to the origin only if there are none or all five. -/
theorem reached_eq_empty_iff (U : Finset (Fin 5)) : reached U = ∅ ↔ U = ∅ ∨ U = univ := by
  revert U
  decide +kernel

/-- Distinct labels lead to the other endpoint `{h, k}` of the turn only if they are `h` and `k`
themselves or the three complementary ones. -/
theorem reached_eq_pair_iff (h k : Fin 5) (hk : h ≠ k) (U : Finset (Fin 5)) :
    reached U = {h, k} ↔ U = {h, k} ∨ U = univ \ {h, k} := by
  revert h k hk U
  decide +kernel

/-! ## The two couplings of the level equation -/

/-- The signed weight of an arrival label in units of the transmission per line, `t/5` with `t = 2/5`,
is `-a`, `a = 5/38`. -/
theorem label_weight : (-1 / 95 : ℚ) / ((2 / 5) / 5) = -(5 / 38) := by
  norm_num

/-- Five distinct labels with `k` last and the next departure on `h`: `4!/4` orders with the weight
`(-1/95)^5` each; over the six orders and in units of `t/5` for each label: `(-a)^5`. -/
theorem direct_return_weight :
    ((24 : ℚ) / 4) * (-1 / 95) ^ 5 / (6 * ((2 / 5) / 5) ^ 5) = (-(5 / 38)) ^ 5 := by
  norm_num

/-- Twice the three complementary labels: `(3!)^2` orders; normalized in the same way: `((-a)^3)^2`. -/
theorem field_passage_weight :
    (36 : ℚ) * (-1 / 95) ^ 6 / (36 * ((2 / 5) / 5) ^ 6) = ((-(5 / 38)) ^ 3) ^ 2 := by
  norm_num

/-- The level equation with its two couplings: the direct return `w_o = (-a)^5` and the passage to the
other endpoint `w_F = (-a)^3`. -/
theorem levelEquation_eq (s : ℝ) :
    levelEquation s = s - (-(5 / 38 : ℝ)) ^ 5 + ((-(5 / 38 : ℝ)) ^ 3) ^ 2 * response s := by
  unfold levelEquation
  ring

/-- **The level equation is the eigenvalue condition of the turn coupled to its field.** A turn with the
amplitude `η` returns directly with `w_o`, emits and receives its field `ζ` with `w_F` at the endpoint
difference `b`, and the field propagates by `L`. Where `L - s` is invertible, `s` is an eigenvalue of
the coupled pair exactly when `s - w_o + w_F² b · (L - s)⁻¹ b = 0`. -/
theorem coupled_eigen_iff {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜]
    (L : Matrix n n 𝕜) (b : n → 𝕜) (wo wF s : 𝕜) (hinv : IsUnit (L - s • (1 : Matrix n n 𝕜)).det) :
    (∃ η : 𝕜, ∃ ζ : n → 𝕜, (η ≠ 0 ∨ ζ ≠ 0) ∧ wo * η + wF * (b ⬝ᵥ ζ) = s * η ∧
        (wF * η) • b + L.mulVec ζ = s • ζ) ↔
      s - wo + wF ^ 2 * (b ⬝ᵥ ((L - s • (1 : Matrix n n 𝕜))⁻¹.mulVec b)) = 0 := by
  set A := L - s • (1 : Matrix n n 𝕜) with hA
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hinv
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hinv
  have hL : ∀ v : n → 𝕜, L.mulVec v = A.mulVec v + s • v := by
    intro v
    rw [hA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_add_cancel]
  constructor
  · rintro ⟨η, ζ, hne, h1, h2⟩
    have h2' : (wF * η) • b + (A.mulVec ζ + s • ζ) = s • ζ := by
      rw [← hL]
      exact h2
    have hAz : A.mulVec ζ = -(wF * η) • b := by
      funext i
      have hi := congrFun h2' i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    have hz : ζ = -(wF * η) • A⁻¹.mulVec b := by
      calc ζ = A⁻¹.mulVec (A.mulVec ζ) := by
            rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
        _ = -(wF * η) • A⁻¹.mulVec b := by rw [hAz, Matrix.mulVec_smul]
    have hη : η ≠ 0 := by
      rintro rfl
      rcases hne with h | h
      · exact h rfl
      · apply h
        rw [hz]
        simp
    rw [hz, dotProduct_smul, smul_eq_mul] at h1
    have hkey : η * (s - wo + wF ^ 2 * (b ⬝ᵥ A⁻¹.mulVec b)) = 0 := by
      linear_combination -h1
    exact (mul_eq_zero.mp hkey).resolve_left hη
  · intro h
    refine ⟨1, -wF • A⁻¹.mulVec b, Or.inl one_ne_zero, ?_, ?_⟩
    · rw [dotProduct_smul, smul_eq_mul]
      linear_combination -h
    · rw [hL, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, mul_one,
        neg_smul]
      abel

/-! ## The clock: over many returns only the mean reading remains -/

section Clock

open MeasureTheory ProbabilityTheory

/-- `|e^{ix} - 1 - ix| ≤ x²/2` for real `x`: the derivative `i (e^{ix} - 1)` of the left side has the
modulus `|e^{ix} - 1| ≤ |x|`. -/
theorem norm_exp_mul_I_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 / 2 := by
  have key : ∀ c : ℝ, |c| = 1 → ∀ t : ℝ, 0 ≤ t →
      ‖Complex.exp (((t * c : ℝ) : ℂ) * Complex.I) - 1 - ((t * c : ℝ) : ℂ) * Complex.I‖ ≤
        t ^ 2 / 2 := by
    intro c hc t ht
    let f : ℝ → ℂ := fun s =>
      Complex.exp (((s * c : ℝ) : ℂ) * Complex.I) - 1 - ((s * c : ℝ) : ℂ) * Complex.I
    let f' : ℝ → ℂ := fun s =>
      Complex.exp (((s * c : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I) - (c : ℂ) * Complex.I
    have hd : ∀ s, HasDerivAt f (f' s) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => ((s * c : ℝ) : ℂ) * Complex.I) ((c : ℂ) * Complex.I) s := by
        have h0 := (((hasDerivAt_id s).mul_const c).ofReal_comp).mul_const Complex.I
        simpa using h0
      exact (h1.cexp.sub_const 1).sub h1
    have hb : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖f' s‖ ≤ s := by
      intro s hs
      have e : f' s = (c : ℂ) * Complex.I * (Complex.exp (Complex.I * ((s * c : ℝ) : ℂ)) - 1) := by
        simp only [f']
        rw [mul_comm Complex.I ((s * c : ℝ) : ℂ)]
        ring
      rw [e, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hc, one_mul,
        one_mul]
      have hle : ‖Complex.exp (Complex.I * ((s * c : ℝ) : ℂ)) - 1‖ ≤ ‖s * c‖ :=
        Real.norm_exp_I_mul_ofReal_sub_one_le
      rw [Real.norm_eq_abs, abs_mul, hc, mul_one, abs_of_nonneg hs.1] at hle
      exact hle
    have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
      intro s
      convert (hasDerivAt_pow 2 s).div_const 2 using 1
      norm_num
    have h0 : ‖f 0‖ ≤ (fun s : ℝ => s ^ 2 / 2) 0 := by
      simp [f]
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
      h0 hB hb (Set.right_mem_Icc.mpr ht)
    simpa [f] using this
  rcases le_total 0 x with hx | hx
  · have h := key 1 (by norm_num) x hx
    rw [mul_one] at h
    exact h
  · have h := key (-1) (by norm_num) (-x) (by linarith)
    rw [show (-x) * (-1 : ℝ) = x by ring, neg_sq] at h
    exact h

/-- For a reading `Y` of finite variance on the returns, `j` independent returns at the total phase `v`
carry `(E e^{-ivY/j})^j`, and `|(E e^{-ivY/j})^j - e^{-iv E Y}| ≤ v² Var(Y) / (2j)`. -/
theorem charFun_pow_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : MemLp Y 2 μ) (v : ℝ) (j : ℕ) (hj : 0 < j) :
    ‖(∫ ω, Complex.exp (-(Complex.I * ((v / j : ℝ) : ℂ) * (Y ω : ℂ))) ∂μ) ^ j -
        Complex.exp (-(Complex.I * (v : ℂ) * ((∫ ω, Y ω ∂μ : ℝ) : ℂ)))‖ ≤
      v ^ 2 * variance Y μ / (2 * j) := by
  have hjR : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hjC : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hYi : Integrable Y μ := hY.integrable one_le_two
  -- the mean `m`, the phase per return `a = v/j` and the centered phase `-a (Y - m)`
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ ω, Y ω ∂μ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = v / j := ⟨_, rfl⟩
  rw [← hm, ← ha]
  let ψ : ℂ := ∫ ω, Complex.exp (((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I) ∂μ
  have hsplit : ∀ ω, Complex.exp (-(Complex.I * (a : ℂ) * (Y ω : ℂ))) =
      Complex.exp (-(Complex.I * (a : ℂ) * (m : ℂ))) *
        Complex.exp (((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I) := by
    intro ω
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hE : ∫ ω, Complex.exp (-(Complex.I * (a : ℂ) * (Y ω : ℂ))) ∂μ =
      Complex.exp (-(Complex.I * (a : ℂ) * (m : ℂ))) * ψ := by
    simp_rw [hsplit]
    rw [integral_const_mul]
  have hja : (j : ℂ) * (a : ℂ) = v := by
    rw [ha]
    push_cast
    field_simp
  have hpow : Complex.exp (-(Complex.I * (a : ℂ) * (m : ℂ))) ^ j =
      Complex.exp (-(Complex.I * (v : ℂ) * (m : ℂ))) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    calc (j : ℂ) * -(Complex.I * (a : ℂ) * (m : ℂ)) = -(Complex.I * ((j : ℂ) * (a : ℂ)) * (m : ℂ)) := by
          ring
      _ = -(Complex.I * (v : ℂ) * (m : ℂ)) := by rw [hja]
  have hcont : Continuous fun y : ℝ => Complex.exp (((-(a * (y - m)) : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun ω => Complex.exp (((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I)) μ :=
    hcont.comp_aestronglyMeasurable hY.aestronglyMeasurable
  have hint_exp : Integrable (fun ω => Complex.exp (((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas (ae_of_all _ fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hint_x : Integrable (fun ω => ((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I) μ := by
    have h0 : Integrable (fun ω => -(a * (Y ω - m))) μ :=
      ((hYi.sub (integrable_const m)).const_mul a).neg
    exact h0.ofReal.mul_const _
  have hxint : ∫ ω, ((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I ∂μ = 0 := by
    rw [integral_mul_const, integral_complex_ofReal]
    have h0 : ∫ ω, -(a * (Y ω - m)) ∂μ = 0 := by
      rw [integral_neg, integral_const_mul, integral_sub hYi (integrable_const m), integral_const,
        probReal_univ, smul_eq_mul, one_mul, ← hm, sub_self, mul_zero, neg_zero]
    rw [h0]
    simp
  have hi1 : Integrable (fun ω => Complex.exp (((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I) - 1) μ :=
    hint_exp.sub (integrable_const 1)
  have hψ1 : ψ - 1 = ∫ ω, (Complex.exp (((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I) - 1 -
      ((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [integral_sub hi1 hint_x, integral_sub hint_exp (integrable_const 1), hxint, integral_const,
      probReal_univ, one_smul, sub_zero]
  have hsq_int : Integrable (fun ω => (Y ω - m) ^ 2) μ := (hY.sub (memLp_const m)).integrable_sq
  have hψ1_le : ‖ψ - 1‖ ≤ a ^ 2 / 2 * variance Y μ := by
    rw [hψ1]
    calc ‖∫ ω, (Complex.exp (((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I) - 1 -
          ((-(a * (Y ω - m)) : ℝ) : ℂ) * Complex.I) ∂μ‖
        ≤ ∫ ω, a ^ 2 / 2 * (Y ω - m) ^ 2 ∂μ := by
          refine norm_integral_le_of_norm_le (hsq_int.const_mul _) (ae_of_all _ fun ω => ?_)
          have h0 := norm_exp_mul_I_sub_one_sub_le (-(a * (Y ω - m)))
          calc _ ≤ (-(a * (Y ω - m))) ^ 2 / 2 := h0
            _ = a ^ 2 / 2 * (Y ω - m) ^ 2 := by ring
      _ = a ^ 2 / 2 * variance Y μ := by
          rw [integral_const_mul, variance_eq_integral hY.aestronglyMeasurable.aemeasurable, ← hm]
  have hψ_le : ‖ψ‖ ≤ 1 := by
    calc ‖ψ‖ ≤ ∫ ω, (1 : ℝ) ∂μ :=
          norm_integral_le_of_norm_le (integrable_const 1)
            (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
      _ = 1 := by simp
  have hpow_le : ∀ n : ℕ, ‖ψ ^ n - 1‖ ≤ n * ‖ψ - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ψ ^ (n + 1) - 1 = ψ * (ψ ^ n - 1) + (ψ - 1) := by ring
      rw [e]
      calc ‖ψ * (ψ ^ n - 1) + (ψ - 1)‖ ≤ ‖ψ * (ψ ^ n - 1)‖ + ‖ψ - 1‖ := norm_add_le _ _
        _ = ‖ψ‖ * ‖ψ ^ n - 1‖ + ‖ψ - 1‖ := by rw [norm_mul]
        _ ≤ 1 * (n * ‖ψ - 1‖) + ‖ψ - 1‖ :=
            add_le_add (mul_le_mul hψ_le ih (norm_nonneg _) zero_le_one) le_rfl
        _ = ((n + 1 : ℕ) : ℝ) * ‖ψ - 1‖ := by push_cast; ring
  have hn1 : ‖Complex.exp (-(Complex.I * (v : ℂ) * (m : ℂ)))‖ = 1 := by
    rw [show -(Complex.I * (v : ℂ) * (m : ℂ)) = ((-(v * m) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hE, mul_pow, hpow]
  have e2 : Complex.exp (-(Complex.I * (v : ℂ) * (m : ℂ))) * ψ ^ j -
      Complex.exp (-(Complex.I * (v : ℂ) * (m : ℂ))) =
      Complex.exp (-(Complex.I * (v : ℂ) * (m : ℂ))) * (ψ ^ j - 1) := by ring
  rw [e2, norm_mul, hn1, one_mul]
  calc ‖ψ ^ j - 1‖ ≤ j * ‖ψ - 1‖ := hpow_le j
    _ ≤ j * (a ^ 2 / 2 * variance Y μ) := mul_le_mul_of_nonneg_left hψ1_le hjR.le
    _ = v ^ 2 * variance Y μ / (2 * j) := by
        rw [ha]
        field_simp

/-- Over many returns at a fixed total phase the amplitude is the phase of the mean reading. -/
theorem tendsto_charFun_pow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : MemLp Y 2 μ) (v : ℝ) :
    Filter.Tendsto
      (fun j : ℕ =>
        (∫ ω, Complex.exp (-(Complex.I * ((v / ((j : ℝ) + 1) : ℝ) : ℂ) * (Y ω : ℂ))) ∂μ) ^ (j + 1))
      Filter.atTop (nhds (Complex.exp (-(Complex.I * (v : ℂ) * ((∫ ω, Y ω ∂μ : ℝ) : ℂ))))) := by
  have hb : ∀ j : ℕ,
      ‖(∫ ω, Complex.exp (-(Complex.I * ((v / ((j : ℝ) + 1) : ℝ) : ℂ) * (Y ω : ℂ))) ∂μ) ^ (j + 1) -
        Complex.exp (-(Complex.I * (v : ℂ) * ((∫ ω, Y ω ∂μ : ℝ) : ℂ)))‖ ≤
        v ^ 2 * variance Y μ / 2 * (1 / ((j : ℝ) + 1)) := by
    intro j
    have h := charFun_pow_sub_le μ Y hY v (j + 1) (Nat.succ_pos j)
    rw [Nat.cast_succ] at h
    calc _ ≤ v ^ 2 * variance Y μ / (2 * ((j : ℝ) + 1)) := h
      _ = v ^ 2 * variance Y μ / 2 * (1 / ((j : ℝ) + 1)) := by
          rw [← div_div, div_eq_mul_one_div (v ^ 2 * variance Y μ / 2) ((j : ℝ) + 1)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) hb ?_
  have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (v ^ 2 * variance Y μ / 2)
  rw [mul_zero] at h0
  exact h0

end Clock

/-! ## The rest energy as the mean reading of a return -/

/-- The rest energy of the complete return is the sum of the three mean readings: the detections, the
closed returns at the endpoint with its share, and the level. -/
theorem restEnergyRatio_eq_means :
    restEnergyRatio =
      1836 + (4 / 24 : ℝ) * (∑' m : ℕ, (3 / 5 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) + level := by
  rw [restEnergyRatio, transmissionLog_eq_closed_returns]

end ClosedDescription.CompleteReturn
