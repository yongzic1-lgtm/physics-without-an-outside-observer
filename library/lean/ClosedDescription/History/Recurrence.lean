import Mathlib
import Problem.Graph
import Problem.Fixed
import Problem.Returns
import Problem.System
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Strengths
import Problem.PairDefs
import Problem.Charges
import ClosedDescription.Return.RestEnergy
import Problem.Tables

/-!
# The recurrence of a detection, and the pieces of the four strengths

The four strengths (`Strengths.sectorStrength`, `Strengths.strengthZero` to `Strengths.strengthThree`)
take four pieces as definitions: what is found on the transitions of a source at rest, what stays or
passes of each system at the meeting, the two among `n` alike, and the source's own history. Here each
piece is derived on the walk of the sixteen joint outcomes or on the pair, and each of the four
strengths is the value of the one form at the derived pieces (`strengths_one_form`; one theorem for each
sector, `strengthZero_derived` to `strengthThree_derived`). All the counts use the same walk.

* **The walk and its first returns.** Started uniformly on the five arcs into the origin, a word of `n`
  lines without a line twice in succession has the probability `(4/5) 4^(-n)` (`wordProb_eq`); the first
  returns add up to the coefficients of `F` (`coeff_F_eq_sum`), decay as `(19/20)^n`
  (`firstReturn_bound`), and their series converges beyond the unit circle to
  `F(z) = z⁴(1 + z)/(16 - 8z - 3z² - 3z³)` (`hasSum_firstReturn`): `Σ f_n = 1`, the mean length of a
  first return `N = Σ n f_n = 16`, `Σ n² f_n = 412`, `Σ n³ f_n = 15493` (`hasSum_steps_one`,
  `hasSum_moments_two_three`); the renewal series has the residue `1/N` at `z = 1` (`renewal_eq`). The
  stationary arc and turn weights are `1/80` and `1/320` (`stationary_arcs`, `stationary_turns`).
* **The norm of one step.** `N W = √H F'(√H) = Σ n f_n H^{n/2}` (`hasSum_stepNorm`), and
  `0 < W ≤ H² < 1` (`stepNorm_bounds'`).
* **The rate of a detection.** A mark carried once per excursion moves the renewal pole by
  `-∂_j log z = 1/N` (`pole_shift`), so `ν = f/N = 9/4000` (`stepWeight_eq_rate`). The marks
  `0, 1, 2, 3, 3 + N` and their ten separations are the spans `1, 1, 1, 2, 2, 3, 16, 17, 18, 19`
  (`separations_eq_spans`); `Σ_y τ_y = 5N` has exactly the solutions `19` and `-16`.
* **The overlap.** The held amplitudes; every pair has the same cross weight `𝓑/10`
  (`crossWeight_eq_amp`, `crossWeight_sum`); `H = det K = 𝓑³` with the overlap matrix of the three lines
  computed on the joint outcomes of the pair (`overlap_eq_det`); `H < 1` strictly (`overlap_lt_one`),
  `H ≥ e^{-243/16000} > 0.98` (`overlap_ge`).
* **The recorded powers of a first return.** The factor of a step `u₁ = i/4`, `c² = -1` on each copy,
  `𝒩₁ = H²/(16 - 3H)`, the second copy `F_≠(-1/4) = 100/616839` at `H = 1`, the tail
  `0 < 𝒩 - Σ_{j≤J} 𝒩_j < (256/2805) 256^{-J}` (`repeatedReturns_tail`), and the absolute word sum
  `Σ_{j≥1} F(ζ_j) < ∞` (`summable_F_zeta`).
* **The source's own history.** The interval to the next detecting turn is `M = 296` on average
  (`mean_retained_return`, from `RestEnergy.mean_visits_eq_one`); eliminating the history from the
  matrix of the two roles gives `c₂ = Σ δ^j = 1/(1 - δ) = D/(D - ν H)` with `0 < δ < 10⁻⁵`
  (`historyMatrix_inv`, `recurrenceFactor_eq`, `recurrenceWeight_bounds`).
* **The whole frame.** The occupation before return is `1/5` on every arc and `1/20` on every turn
  (`occupation_eq`), `Υ = 295/296` (`upsilon`), and `e^ℓ = (2/5)^48 (295/296)^9`
  (`exp_meanLogTransmission`); a mark on turns gives `Π P D_T Π = (|T|/m) Π` (`cesaro_mark_walk`).
* **The meeting.** At a junction of `m` lines `|1 - 2/m|` stays and `2/m` passes (`junction_moduli`);
  the endpoint trace is `Tr[Π (T ⊗ T)] = a² Tr Π/n²` (`endpointTrace_eq`), with `Tr Π₊ = n`,
  `Tr Π₋ = n² - n`.
* **Propagation, endpoint factors, contact.** The finite steps of the propagation between distinct
  records: the relative endpoints, the phase of a path, the step directions, the transfer `B_p` on
  vectors constant in the sign set, the branch through four with `dλ/d|Z| = 4/3`, `|u_d| = 1/4` so
  `μ = 0`; the displacement spectrum `1/2, 1/2, 4/5` with the images `ε_k, iε_k, 4iε_h`, and zero off
  `R₁`; the charge `Q = -q_t` of a line state; the colour contraction `K = (1/6) 1 - (3/2) P₁`; the radial
  finite-range kernel; and the contact bound `(15493/40) ε²|p|²` summed over the first returns.

Thing: two systems at rest; the walk's first returns from the origin, their recorded powers, the source's own history, the frame of the system at rest.
Unknown: the pieces of the four strengths: what is found on the transitions, what stays or passes at the meeting, the two among `n` alike, the source's own history.
Uses: `Problem.Graph`, `Problem.Fixed` (`reach_all`, `B_succ`), `Problem.Returns` (`F`), `Problem.System` (`Fz`, `F_hasDerivAt_one`, `P12b_first`, `P13_marks`), `Problem.Tables.P6a_reflection`, `Problem.Charges` (`unitPhase`, `num`), `Problem.PairDefs`; `RestEnergy` (`Turn`, `turnWalk`, `turnWalk_fixed_const`, `mean_visits_eq_one`); `RepeatedReturns` (`FRset`, `retB_eq_sum_retLines`, `gTrav`, `repeatedReturns`, `overlap`, `stepWeight`, `spans`); `Strengths` (`sectorStrength`, `framePassage`, `stepNorm`, `strengthZero` to `strengthThree`).
Gives: `Recurrence.strengths_one_form` (each strength is the one form at derived pieces); `Recurrence.hasSum_stepNorm`; `Recurrence.overlap_eq_det`, `Recurrence.overlap_lt_one`; `Recurrence.recurrenceFactor_eq`; `Recurrence.exp_meanLogTransmission`; `Recurrence.hasSum_steps_one`.
-/

namespace ClosedDescription.Recurrence

section

open Problem.Graph Problem.Returns PowerSeries
open ClosedDescription.RepeatedReturns

/-! ## A word of lines on the walk

The walk `B/4` on the eighty arrivals; started uniformly on the five arrivals at the origin, a word of
lines without a line twice in succession has the probability `(4/5) 4^(-n)`. -/

/-- The entry of `B` for the step along the line `s` from the arrival `x`: one exactly when `s` is not
the line of arrival. -/
theorem B_step (x : Flag) (s : Fin 5) : B (step x.1 s, s) x = if s = x.2 then 0 else 1 := by
  by_cases h : s = x.2
  · rw [ite_eq_left h]
    simp [B, h]
  · rw [ite_eq_right h]
    simp [B, h, step]

/-- The probability of following the lines of a word from an arrival: each step `B/4`. -/
def pathProb : Flag → List (Fin 5) → ℚ
  | _, [] => 1
  | x, s :: w => (B (step x.1 s, s) x : ℚ) / 4 * pathProb (step x.1 s, s) w

/-- The probability of a word of lines, the walk started uniformly on the five arrivals at the
origin. -/
def wordProb (w : List (Fin 5)) : ℚ := ∑ t : Fin 5, (1 / 5 : ℚ) * pathProb (vEmpty, t) w

theorem pathProb_eq (w : List (Fin 5)) : ∀ (x : Flag), NoRepeat w → (∀ s ∈ w.head?, s ≠ x.2) →
    pathProb x w = (1 / 4) ^ w.length := by
  induction w with
  | nil => intro x _ _; simp [pathProb]
  | cons s w ih =>
    intro x hw hx
    have hs : s ≠ x.2 := hx s rfl
    have htail : NoRepeat w ∧ ∀ t ∈ w.head?, t ≠ (step x.1 s, s).2 := by
      cases w with
      | nil => exact ⟨trivial, fun t ht => absurd ht (by simp)⟩
      | cons t w' =>
        have hw' : s ≠ t ∧ NoRepeat (t :: w') := hw
        refine ⟨hw'.2, fun t' ht' => ?_⟩
        have e : some t = some t' := ht'
        rw [← Option.some.inj e]
        exact Ne.symm hw'.1
    rw [pathProb, B_step, ite_eq_right hs, ih _ htail.1 htail.2, List.length_cons]
    push_cast
    ring

theorem sum_one_fifth (s : Fin 5) (c : ℚ) :
    ∑ t : Fin 5, (1 / 5 : ℚ) * (if s = t then 0 else c) = 4 / 5 * c := by
  rw [Fin.sum_univ_five]
  fin_cases s <;> simp <;> ring

/-- **The probability of a word.** Started uniformly on the five arrivals at the origin, four of them
allow the first line of a word, and each step has `1/4`: a word of `n` lines without a line twice in
succession has `p(w) = (4/5) 4^(-n)`. -/
theorem wordProb_eq (w : List (Fin 5)) (hne : w ≠ []) (hw : NoRepeat w) :
    wordProb w = 4 / 5 * (1 / 4) ^ w.length := by
  obtain ⟨s, v, rfl⟩ := List.exists_cons_of_ne_nil hne
  have key : ∀ t : Fin 5, pathProb (vEmpty, t) (s :: v) =
      if s = t then 0 else (1 / 4) ^ (s :: v).length := by
    intro t
    by_cases h : s = t
    · subst h
      rw [pathProb, B_step]
      simp
    · rw [ite_eq_right h]
      exact pathProb_eq (s :: v) (vEmpty, t) hw (fun s' hs' => by
        have e : some s = some s' := hs'
        rw [← Option.some.inj e]
        exact h)
  unfold wordProb
  simp only [key]
  exact sum_one_fifth s _

/-- The same for a first return. -/
theorem wordProb_firstReturn {w : List (Fin 5)} (hw : IsFirstReturn w) :
    wordProb w = 4 / 5 * (1 / 4) ^ w.length :=
  wordProb_eq w hw.1 hw.2.1

/-! ## The first returns and their series -/

/-- **`F` is the series of the first-return words**: `f_n = Σ_{|w| = n} p(w)`, the sum over the first
returns of `n` steps of their probabilities. -/
theorem coeff_F_eq_sum (n : ℕ) : coeff n F = ∑ w ∈ FRset n, wordProb w := by
  have hsum : ∑ w ∈ FRset n, wordProb w = ∑ w ∈ FRset n, (4 / 5 * (1 / 4 : ℚ) ^ n) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨hl, hfr⟩ := mem_FRset.1 hw
    rw [wordProb_firstReturn hfr, hl]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  rcases n with _ | _ | m
  · simp [FRset_zero, F]
  · simp [FRset_one, F, D_ret0]
  · rw [show m + 1 + 1 = m + 2 from rfl]
    have h1 : ((FRset (m + 2)).card : ℤ) * 4 = retB (m + 1) := by
      rw [card_FRset m, retB_eq_sum_retLines m]
      ring
    have h2 : ((FRset (m + 2)).card : ℚ) * 4 = (retB (m + 1) : ℚ) := by exact_mod_cast h1
    rw [F, coeff_mk, ite_eq_right (show m + 2 ≠ 0 by omega), show m + 2 - 1 = m + 1 by omega, ← h2,
      one_div_pow]
    ring

/-- `n f_n = Σ_{|w| = n} p(w) |w|`: inserting on any one step of a first return. -/
theorem coeff_F_mul_length (n : ℕ) :
    (n : ℚ) * coeff n F = ∑ w ∈ FRset n, wordProb w * w.length := by
  rw [coeff_F_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(mem_FRset.1 hw).1]
  ring

theorem coeff_F_low : coeff 0 F = 0 ∧ coeff 1 F = 0 ∧ coeff 2 F = 0 ∧ coeff 3 F = 0 ∧
    coeff 4 F = 1 / 16 ∧ coeff 5 F = 3 / 32 := by
  have r1 : retB 1 = 0 := by rw [retB_succ, D_bv.1]; norm_num
  have r2 : retB 2 = 0 := by rw [retB_succ, D_bv.2.1]; norm_num
  have r3 : retB 3 = 80 := by rw [retB_succ, D_bv.2.2.1]; norm_num
  have r4 : retB 4 = 480 := by rw [retB_succ, D_bv.2.2.2]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [F, coeff_mk, D_ret0, r1, r2, r3, r4]

theorem coeff_F_rec (n : ℕ) :
    16 * coeff (n + 6) F = 8 * coeff (n + 5) F + 3 * coeff (n + 4) F + 3 * coeff (n + 3) F := by
  have h := congrArg (coeff (n + 6)) F_identity
  rw [coeff_F_mul, show (X : PowerSeries ℚ) ^ 4 * (1 + X) = X ^ 4 + X ^ 5 by ring, map_add,
    coeff_X_pow, coeff_X_pow] at h
  rw [ite_eq_left (show 1 ≤ n + 6 by omega), ite_eq_left (show 2 ≤ n + 6 by omega),
    ite_eq_left (show 3 ≤ n + 6 by omega), ite_eq_right (show n + 6 ≠ 4 by omega),
    ite_eq_right (show n + 6 ≠ 5 by omega), show n + 6 - 1 = n + 5 by omega,
    show n + 6 - 2 = n + 4 by omega, show n + 6 - 3 = n + 3 by omega] at h
  linarith

/-- The probability `f_n` of a first return to the origin after `n` steps. -/
noncomputable def firstReturn (n : ℕ) : ℝ := ((coeff n F : ℚ) : ℝ)

theorem firstReturn_rec (n : ℕ) :
    16 * firstReturn (n + 6) =
      8 * firstReturn (n + 5) + 3 * firstReturn (n + 4) + 3 * firstReturn (n + 3) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (coeff_F_rec n)
  simp only [firstReturn]
  push_cast at h
  linarith

theorem firstReturn_low : firstReturn 0 = 0 ∧ firstReturn 1 = 0 ∧ firstReturn 2 = 0 ∧
    firstReturn 3 = 0 ∧ firstReturn 4 = 1 / 16 ∧ firstReturn 5 = 3 / 32 := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := coeff_F_low
  simp only [firstReturn, c0, c1, c2, c3, c4, c5]
  norm_num

/-- The recurrence of the coefficients, for every index. -/
theorem firstReturn_rec_all (k : ℕ) :
    16 * firstReturn k - 8 * (if 1 ≤ k then firstReturn (k - 1) else 0) -
      3 * (if 2 ≤ k then firstReturn (k - 2) else 0) -
      3 * (if 3 ≤ k then firstReturn (k - 3) else 0) =
    (if k = 4 then 1 else 0) + (if k = 5 then 1 else 0) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := firstReturn_low
  rcases (show k < 6 ∨ 6 ≤ k by omega) with hk | hk
  · interval_cases k <;> simp [c0, c1, c2, c3, c4, c5] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
    rw [ite_eq_left (show 1 ≤ m + 6 by omega), ite_eq_left (show 2 ≤ m + 6 by omega),
      ite_eq_left (show 3 ≤ m + 6 by omega), ite_eq_right (show m + 6 ≠ 4 by omega),
      ite_eq_right (show m + 6 ≠ 5 by omega), show m + 6 - 1 = m + 5 by omega,
      show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
    linarith [firstReturn_rec m]

theorem firstReturn_bound_aux (n : ℕ) :
    (0 ≤ firstReturn (n + 3) ∧ firstReturn (n + 3) ≤ 1 / 8 * (19 / 20) ^ (n + 3)) ∧
    (0 ≤ firstReturn (n + 4) ∧ firstReturn (n + 4) ≤ 1 / 8 * (19 / 20) ^ (n + 4)) ∧
    (0 ≤ firstReturn (n + 5) ∧ firstReturn (n + 5) ≤ 1 / 8 * (19 / 20) ^ (n + 5)) := by
  induction n with
  | zero =>
    obtain ⟨-, -, -, c3, c4, c5⟩ := firstReturn_low
    simp only [Nat.zero_add, c3, c4, c5]
    norm_num
  | succ m ih =>
    obtain ⟨h3, h4, h5⟩ := ih
    have hr := firstReturn_rec m
    have hX : (0 : ℝ) ≤ (19 / 20) ^ (m + 3) := by positivity
    have e6 : (19 / 20 : ℝ) ^ (m + 6) = (19 / 20) ^ (m + 3) * (6859 / 8000) := by ring
    have e5 : (19 / 20 : ℝ) ^ (m + 5) = (19 / 20) ^ (m + 3) * (361 / 400) := by ring
    have e4 : (19 / 20 : ℝ) ^ (m + 4) = (19 / 20) ^ (m + 3) * (19 / 20) := by ring
    have h6 : 0 ≤ firstReturn (m + 6) ∧ firstReturn (m + 6) ≤ 1 / 8 * (19 / 20) ^ (m + 6) := by
      rw [e6]
      rw [e5] at h5
      rw [e4] at h4
      constructor
      · linarith [h5.1, h4.1, h3.1]
      · linarith [h5.2, h4.2, h3.2, hX]
    exact ⟨h4, h5, h6⟩

/-- **The first returns decay geometrically**: `0 ≤ f_n ≤ (1/8)(19/20)^n`, from the recurrence of the
coefficients (`16 r³ - 8 r² - 3 r - 3 ≥ 0` at `r = 19/20`). -/
theorem firstReturn_bound (n : ℕ) : 0 ≤ firstReturn n ∧ firstReturn n ≤ 1 / 8 * (19 / 20) ^ n := by
  rcases (show n < 3 ∨ 3 ≤ n by omega) with hn | hn
  · obtain ⟨c0, c1, c2, -, -, -⟩ := firstReturn_low
    interval_cases n <;> simp only [c0, c1, c2] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact (firstReturn_bound_aux m).1

theorem firstReturn_nonneg (n : ℕ) : 0 ≤ firstReturn n := (firstReturn_bound n).1

/-- A pure shift of the index of a convergent series. -/
theorem hasSum_shift {c : ℕ → ℝ} {A : ℝ} (h : HasSum c A) (i : ℕ) :
    HasSum (fun k => if i ≤ k then c (k - i) else 0) A := by
  have hinj : Function.Injective (fun n : ℕ => n + i) := fun x y hxy => by simpa using hxy
  have hzero : ∀ k ∉ Set.range (fun n : ℕ => n + i),
      (fun k => if i ≤ k then c (k - i) else 0) k = 0 := by
    intro k hk
    have hik : ¬ i ≤ k := fun hik => hk ⟨k - i, Nat.sub_add_cancel hik⟩
    show (if i ≤ k then c (k - i) else 0) = 0
    rw [ite_eq_right hik]
  rw [← hinj.hasSum_iff hzero]
  convert h using 1
  funext n
  show (if i ≤ n + i then c (n + i - i) else 0) = c n
  rw [ite_eq_left (Nat.le_add_left i n), Nat.add_sub_cancel]

theorem shift_term (w : ℕ → ℝ) (i k : ℕ) :
    (if i ≤ k then w (k - i + i) * firstReturn (k - i) else 0) =
      w k * (if i ≤ k then firstReturn (k - i) else 0) := by
  by_cases h : i ≤ k
  · rw [ite_eq_left h, ite_eq_left h, Nat.sub_add_cancel h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- **The recurrence read against a weight.** For a weight `w` with the four sums
`A_i = Σ_n w_{n+i} f_n`: `16 A₀ - 8 A₁ - 3 A₂ - 3 A₃ = w₄ + w₅`. -/
theorem weighted_rec (w : ℕ → ℝ) {A0 A1 A2 A3 : ℝ}
    (h0 : HasSum (fun n => w n * firstReturn n) A0)
    (h1 : HasSum (fun n => w (n + 1) * firstReturn n) A1)
    (h2 : HasSum (fun n => w (n + 2) * firstReturn n) A2)
    (h3 : HasSum (fun n => w (n + 3) * firstReturn n) A3) :
    16 * A0 - 8 * A1 - 3 * A2 - 3 * A3 = w 4 + w 5 := by
  have s1 := hasSum_shift h1 1
  have s2 := hasSum_shift h2 2
  have s3 := hasSum_shift h3 3
  have hb := (((h0.mul_left 16).sub (s1.mul_left 8)).sub (s2.mul_left 3)).sub (s3.mul_left 3)
  have hfin : HasSum (fun k => 16 * (w k * firstReturn k) -
      8 * (if 1 ≤ k then w (k - 1 + 1) * firstReturn (k - 1) else 0) -
      3 * (if 2 ≤ k then w (k - 2 + 2) * firstReturn (k - 2) else 0) -
      3 * (if 3 ≤ k then w (k - 3 + 3) * firstReturn (k - 3) else 0)) (w 4 + w 5) := by
    have hf : HasSum (fun k => (if k = 4 then w 4 else 0) + (if k = 5 then w 5 else 0)) (w 4 + w 5) :=
      (hasSum_ite_eq 4 (w 4)).add (hasSum_ite_eq 5 (w 5))
    convert hf using 1
    funext k
    rw [shift_term w 1 k, shift_term w 2 k, shift_term w 3 k]
    have hr := firstReturn_rec_all k
    have e : 16 * (w k * firstReturn k) - 8 * (w k * (if 1 ≤ k then firstReturn (k - 1) else 0)) -
        3 * (w k * (if 2 ≤ k then firstReturn (k - 2) else 0)) -
        3 * (w k * (if 3 ≤ k then firstReturn (k - 3) else 0)) =
        w k * ((if k = 4 then 1 else 0) + (if k = 5 then 1 else 0)) := by
      rw [← hr]
      ring
    rw [e]
    by_cases e4 : k = 4
    · subst e4
      simp
    · by_cases e5 : k = 5
      · subst e5
        simp
      · simp [e4, e5]
  exact hb.unique hfin

/-- `16 - 8z - 3z² - 3z³ > 0` on `|z| ≤ 21/20`. -/
theorem den_pos {z : ℝ} (hz : |z| ≤ 21 / 20) : 0 < 16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3 := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have h2 : z ^ 2 ≤ (21 / 20) ^ 2 := by nlinarith
  have h3 : z ^ 3 ≤ (21 / 20) ^ 3 := by
    have ha : |z| ^ 3 ≤ (21 / 20) ^ 3 := pow_le_pow_left₀ (abs_nonneg z) hz 3
    have hb : z ^ 3 ≤ |z| ^ 3 := by
      rw [← abs_pow]
      exact le_abs_self _
    linarith
  nlinarith

/-- The moments of the first returns converge on `|z| ≤ 21/20`. -/
theorem summable_moment (k : ℕ) {z : ℝ} (hz : |z| ≤ 21 / 20) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * firstReturn n * z ^ n) := by
  have hgeo0 : Summable (fun n : ℕ => (n : ℝ) ^ k * (399 / 400 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  have hgeo : Summable (fun n : ℕ => 1 / 8 * ((n : ℝ) ^ k * (399 / 400 : ℝ) ^ n)) :=
    hgeo0.mul_left (1 / 8)
  have habs : Summable (fun n : ℕ => |(n : ℝ) ^ k * firstReturn n * z ^ n|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hgeo
    have hf := firstReturn_bound n
    have hzn : |z| ^ n ≤ (21 / 20) ^ n := pow_le_pow_left₀ (abs_nonneg z) hz n
    have hn : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hf.1, abs_pow]
    have h1 : firstReturn n * |z| ^ n ≤ (1 / 8 * (19 / 20) ^ n) * (21 / 20) ^ n :=
      mul_le_mul hf.2 hzn (by positivity) (by positivity)
    have h2 : (1 / 8 * (19 / 20 : ℝ) ^ n) * (21 / 20) ^ n = 1 / 8 * (399 / 400) ^ n := by
      rw [show (399 / 400 : ℝ) = 19 / 20 * (21 / 20) by norm_num, mul_pow]
      ring
    calc (n : ℝ) ^ k * firstReturn n * |z| ^ n = (n : ℝ) ^ k * (firstReturn n * |z| ^ n) := by ring
      _ ≤ (n : ℝ) ^ k * (1 / 8 * (399 / 400) ^ n) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 hn
      _ = 1 / 8 * ((n : ℝ) ^ k * (399 / 400) ^ n) := by ring
  exact habs.of_abs

/-- **`F` on a disc of radius greater than one.** For `|z| ≤ 21/20` the series of the first returns
converges to `F(z) = z⁴(1 + z)/(16 - 8z - 3z² - 3z³)`. -/
theorem hasSum_firstReturn {z : ℝ} (hz : |z| ≤ 21 / 20) :
    HasSum (fun n => firstReturn n * z ^ n) (Problem.System.Fz z) := by
  obtain ⟨S0, H0⟩ : ∃ S0, HasSum (fun n : ℕ => (n : ℝ) ^ 0 * firstReturn n * z ^ n) S0 :=
    ⟨_, (summable_moment 0 hz).hasSum⟩
  have h0 : HasSum (fun n => z ^ n * firstReturn n) S0 := by
    convert H0 using 1
    funext n
    ring
  have h1 : HasSum (fun n => z ^ (n + 1) * firstReturn n) (z * S0) := by
    convert H0.mul_left z using 1
    funext n
    ring
  have h2 : HasSum (fun n => z ^ (n + 2) * firstReturn n) (z ^ 2 * S0) := by
    convert H0.mul_left (z ^ 2) using 1
    funext n
    ring
  have h3 : HasSum (fun n => z ^ (n + 3) * firstReturn n) (z ^ 3 * S0) := by
    convert H0.mul_left (z ^ 3) using 1
    funext n
    ring
  have hrec := weighted_rec (fun n => z ^ n) h0 h1 h2 h3
  try dsimp only at hrec
  have hD := den_pos hz
  have hS : S0 = Problem.System.Fz z := by
    rw [Problem.System.Fz, eq_div_iff hD.ne']
    linear_combination hrec
  rw [← hS]
  convert H0 using 1
  funext n
  ring

/-- The walk returns to the origin with probability one: `Σ f_n = F(1) = 1`. -/
theorem hasSum_firstReturn_one : HasSum firstReturn 1 := by
  have h := hasSum_firstReturn (z := 1) (by norm_num)
  rw [Problem.System.F_one] at h
  convert h using 1
  funext n
  rw [one_pow, mul_one]

/-- **The insertion on one step**: `Σ_n n f_n z^n = z F'(z)` for `|z| ≤ 21/20`. -/
theorem hasSum_steps {z : ℝ} (hz : |z| ≤ 21 / 20) :
    HasSum (fun n : ℕ => (n : ℝ) * firstReturn n * z ^ n) (z * deriv Problem.System.Fz z) := by
  obtain ⟨S0, H0⟩ : ∃ S0, HasSum (fun n : ℕ => (n : ℝ) ^ 0 * firstReturn n * z ^ n) S0 :=
    ⟨_, (summable_moment 0 hz).hasSum⟩
  obtain ⟨S1, H1⟩ : ∃ S1, HasSum (fun n : ℕ => (n : ℝ) ^ 1 * firstReturn n * z ^ n) S1 :=
    ⟨_, (summable_moment 1 hz).hasSum⟩
  have hS0 : S0 = Problem.System.Fz z := by
    refine H0.unique ?_
    convert hasSum_firstReturn hz using 1
    funext n
    ring
  have h0 : HasSum (fun n : ℕ => ((n : ℝ) * z ^ n) * firstReturn n) S1 := by
    convert H1 using 1
    funext n
    ring
  have h1 : HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * z ^ (n + 1)) * firstReturn n) (z * (S1 + S0)) := by
    convert (H1.add H0).mul_left z using 1
    funext n
    push_cast
    ring
  have h2 : HasSum (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * z ^ (n + 2)) * firstReturn n)
      (z ^ 2 * (S1 + 2 * S0)) := by
    convert (H1.add (H0.mul_left 2)).mul_left (z ^ 2) using 1
    funext n
    push_cast
    ring
  have h3 : HasSum (fun n : ℕ => (((n + 3 : ℕ) : ℝ) * z ^ (n + 3)) * firstReturn n)
      (z ^ 3 * (S1 + 3 * S0)) := by
    convert (H1.add (H0.mul_left 3)).mul_left (z ^ 3) using 1
    funext n
    push_cast
    ring
  have hrec := weighted_rec (fun n : ℕ => (n : ℝ) * z ^ n) h0 h1 h2 h3
  try dsimp only at hrec
  push_cast at hrec
  have hD := den_pos hz
  have hD2 : (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 hD.ne'
  have hderiv : deriv Problem.System.Fz z =
      ((4 * z ^ 3 + 5 * z ^ 4) * (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) -
        (z ^ 4 + z ^ 5) * (-8 - 6 * z - 9 * z ^ 2)) / (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) ^ 2 :=
    (Strengths.Fz_hasDerivAt z hD.ne').deriv
  have hS0' : S0 * (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) = z ^ 4 * (1 + z) := by
    rw [hS0, Problem.System.Fz, div_mul_cancel₀ _ hD.ne']
  have key : S1 * (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) ^ 2 =
      z * ((4 * z ^ 3 + 5 * z ^ 4) * (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) -
        (z ^ 4 + z ^ 5) * (-8 - 6 * z - 9 * z ^ 2)) := by
    linear_combination (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) * hrec +
      (8 * z + 6 * z ^ 2 + 9 * z ^ 3) * hS0'
  have hS1 : S1 = z * deriv Problem.System.Fz z := by
    rw [hderiv, ← mul_div_assoc]
    exact eq_div_of_mul_eq hD2 key
  rw [← hS1]
  convert H1 using 1
  funext n
  ring

/-- **The mean length of a first return**: `N = Σ n f_n = F'(1) = 16`. -/
theorem hasSum_steps_one : HasSum (fun n : ℕ => (n : ℝ) * firstReturn n) 16 := by
  have h := hasSum_steps (z := 1) (by norm_num)
  rw [Problem.System.F_deriv_one, one_mul] at h
  convert h using 1
  funext n
  rw [one_pow, mul_one]

/-- The second and third moments of the length of a first return: `Σ n² f_n = 412`,
`Σ n³ f_n = [(z d/dz)³ F]_{z=1} = 15493`. -/
theorem hasSum_moments_two_three :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * firstReturn n) 412 ∧
      HasSum (fun n : ℕ => (n : ℝ) ^ 3 * firstReturn n) 15493 := by
  have hz : |(1 : ℝ)| ≤ 21 / 20 := by norm_num
  obtain ⟨S2, H2⟩ : ∃ S2, HasSum (fun n : ℕ => (n : ℝ) ^ 2 * firstReturn n * 1 ^ n) S2 :=
    ⟨_, (summable_moment 2 hz).hasSum⟩
  obtain ⟨S3, H3⟩ : ∃ S3, HasSum (fun n : ℕ => (n : ℝ) ^ 3 * firstReturn n * 1 ^ n) S3 :=
    ⟨_, (summable_moment 3 hz).hasSum⟩
  have G0 := hasSum_firstReturn_one
  have G1 := hasSum_steps_one
  have G2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * firstReturn n) S2 := by
    convert H2 using 1
    funext n
    ring
  have G3 : HasSum (fun n : ℕ => (n : ℝ) ^ 3 * firstReturn n) S3 := by
    convert H3 using 1
    funext n
    ring
  -- the weight `n²`
  have a0 : HasSum (fun n : ℕ => ((n : ℕ) : ℝ) ^ 2 * firstReturn n) S2 := G2
  have a1 : HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ 2 * firstReturn n) (S2 + 2 * 16 + 1) := by
    convert (G2.add (G1.mul_left 2)).add G0 using 1
    funext n
    push_cast
    ring
  have a2 : HasSum (fun n : ℕ => (((n + 2 : ℕ) : ℝ)) ^ 2 * firstReturn n) (S2 + 4 * 16 + 4 * 1) := by
    convert (G2.add (G1.mul_left 4)).add (G0.mul_left 4) using 1
    funext n
    push_cast
    ring
  have a3 : HasSum (fun n : ℕ => (((n + 3 : ℕ) : ℝ)) ^ 2 * firstReturn n) (S2 + 6 * 16 + 9 * 1) := by
    convert (G2.add (G1.mul_left 6)).add (G0.mul_left 9) using 1
    funext n
    push_cast
    ring
  have r2 := weighted_rec (fun n : ℕ => (n : ℝ) ^ 2) a0 a1 a2 a3
  try dsimp only at r2
  push_cast at r2
  norm_num at r2
  have hS2 : S2 = 412 := by linarith
  -- the weight `n³`
  have b0 : HasSum (fun n : ℕ => ((n : ℕ) : ℝ) ^ 3 * firstReturn n) S3 := G3
  have b1 : HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ 3 * firstReturn n)
      (S3 + 3 * S2 + 3 * 16 + 1) := by
    convert ((G3.add (G2.mul_left 3)).add (G1.mul_left 3)).add G0 using 1
    funext n
    push_cast
    ring
  have b2 : HasSum (fun n : ℕ => (((n + 2 : ℕ) : ℝ)) ^ 3 * firstReturn n)
      (S3 + 6 * S2 + 12 * 16 + 8 * 1) := by
    convert ((G3.add (G2.mul_left 6)).add (G1.mul_left 12)).add (G0.mul_left 8) using 1
    funext n
    push_cast
    ring
  have b3 : HasSum (fun n : ℕ => (((n + 3 : ℕ) : ℝ)) ^ 3 * firstReturn n)
      (S3 + 9 * S2 + 27 * 16 + 27 * 1) := by
    convert ((G3.add (G2.mul_left 9)).add (G1.mul_left 27)).add (G0.mul_left 27) using 1
    funext n
    push_cast
    ring
  have r3 := weighted_rec (fun n : ℕ => (n : ℝ) ^ 3) b0 b1 b2 b3
  try dsimp only at r3
  push_cast at r3
  rw [hS2] at r3
  norm_num at r3
  have hS3 : S3 = 15493 := by linarith
  rw [← hS2, ← hS3]
  exact ⟨G2, G3⟩

/-- **The norm of one step on the walk.** `N W = √H F'(√H) = Σ_n n f_n H^{n/2}`: the library's
`stepNorm` is the mean of `H^{n/2}` over the first returns, each weighted by its length `n f_n / N`. -/
theorem hasSum_stepNorm :
    HasSum (fun n : ℕ => (n : ℝ) * firstReturn n / 16 * Real.sqrt overlap ^ n) Strengths.stepNorm := by
  have hz : |Real.sqrt overlap| ≤ 21 / 20 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have : Real.sqrt overlap ≤ 1 := Real.sqrt_le_one.2 overlap_le_one
    linarith
  have h := (hasSum_steps hz).div_const 16
  rw [Strengths.stepNorm]
  convert h using 1
  funext n
  ring

/-- The weights `n f_n / N` of the step norm add up to one. -/
theorem hasSum_lengthWeights : HasSum (fun n : ℕ => (n : ℝ) * firstReturn n / 16) 1 := by
  have h := hasSum_steps_one.div_const 16
  convert h using 1
  norm_num

/-- **The renewal series.** `1 - F(z) = (1 - z) Q(z)/D(z)` with `Q(1) = 32`, `D(1) = 2`, so that
`1/(1 - F(z)) = 1/(N (1 - z)) + (240 + 104 z + 51 z² + z³)/(16 Q(z))`: the pole at `z = 1` has the
residue `1/N = 1/16`, the rest is regular there. -/
theorem renewal_eq (z : ℝ) (hz1 : z ≠ 1) (hD : 16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3 ≠ 0)
    (hQ : 16 + 8 * z + 5 * z ^ 2 + 2 * z ^ 3 + z ^ 4 ≠ 0) :
    1 / (1 - Problem.System.Fz z) =
      1 / (16 * (1 - z)) + (240 + 104 * z + 51 * z ^ 2 + z ^ 3) /
        (16 * (16 + 8 * z + 5 * z ^ 2 + 2 * z ^ 3 + z ^ 4)) := by
  have h1z : (1 : ℝ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hF : 1 - Problem.System.Fz z =
      (1 - z) * (16 + 8 * z + 5 * z ^ 2 + 2 * z ^ 3 + z ^ 4) /
        (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3) := by
    rw [Problem.System.Fz, one_sub_div hD]
    congr 1
    ring
  have h16z : (16 : ℝ) * (1 - z) ≠ 0 := mul_ne_zero (by norm_num) h1z
  have h16Q : (16 : ℝ) * (16 + 8 * z + 5 * z ^ 2 + 2 * z ^ 3 + z ^ 4) ≠ 0 := mul_ne_zero (by norm_num) hQ
  have hzQ : (1 - z) * (16 + 8 * z + 5 * z ^ 2 + 2 * z ^ 3 + z ^ 4) ≠ 0 := mul_ne_zero h1z hQ
  rw [hF, one_div_div, div_add_div _ _ h16z h16Q, div_eq_div_iff hzQ (mul_ne_zero h16z h16Q)]
  ring

/-- The two series of the first returns converge beyond the unit circle: their denominators have no zero on the
closed disc of radius `21/20` of the complex plane. -/
theorem den_ne_zero_disc {z : ℂ} (hz : ‖z‖ ≤ 21 / 20) :
    (16 - 8 * z - 3 * z ^ 2 - 3 * z ^ 3 : ℂ) ≠ 0 ∧ (16 + 3 * z ^ 2 : ℂ) ≠ 0 := by
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h2 : ‖z‖ ^ 2 ≤ (21 / 20) ^ 2 := pow_le_pow_left₀ h0 hz 2
  have h3 : ‖z‖ ^ 3 ≤ (21 / 20) ^ 3 := pow_le_pow_left₀ h0 hz 3
  constructor
  · intro hzero
    have hb : ‖8 * z + 3 * z ^ 2 + 3 * z ^ 3‖ ≤ 8 * ‖z‖ + 3 * ‖z‖ ^ 2 + 3 * ‖z‖ ^ 3 := by
      calc ‖8 * z + 3 * z ^ 2 + 3 * z ^ 3‖ ≤ ‖8 * z‖ + ‖3 * z ^ 2‖ + ‖3 * z ^ 3‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = 8 * ‖z‖ + 3 * ‖z‖ ^ 2 + 3 * ‖z‖ ^ 3 := by simp [norm_mul, norm_pow]
    have he : (8 * z + 3 * z ^ 2 + 3 * z ^ 3 : ℂ) = 16 := by linear_combination -hzero
    rw [he] at hb
    have h16 : ‖(16 : ℂ)‖ = 16 := by simp
    rw [h16] at hb
    nlinarith
  · intro hzero
    have he : (3 * z ^ 2 : ℂ) = -16 := by linear_combination hzero
    have hn := congrArg norm he
    rw [norm_mul, norm_pow, norm_neg] at hn
    have h3' : ‖(3 : ℂ)‖ = 3 := by simp
    have h16 : ‖(16 : ℂ)‖ = 16 := by simp
    rw [h3', h16] at hn
    nlinarith

end

section

open Problem.Graph Problem.Returns PowerSeries
open ClosedDescription.RepeatedReturns
open scoped Matrix Kronecker

/-! ## The rate of a detection -/

/-- The probability that two independent stationary arrivals in the layer of the ten two-line outcomes
give the same outcome after their next changed step: `f = Σ_y p_y²`. -/
def sameOutcome : ℚ :=
  ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
    (∑ s : Fin 5, ∑ x ∈ Problem.System.over2, (1 / 4 : ℚ) * (B (y, s) x : ℚ) * (1 / 50)) ^ 2

theorem sameOutcome_eq : sameOutcome = 9 / 250 := Problem.System.P12b_first.1

/-- **The renewal pole, marked once.** If `z(j)` solves `(1 + j) F(z(j)) = 1` near `j = 0`, with
`z(0) = 1` and a derivative `z'` at `0`, then `z' = -F(1)/F'(1) = -1/16`: a mark carried once per
excursion moves the pole by `-∂_j log z = 1/N`. -/
theorem pole_shift (zf : ℝ → ℝ) (z' : ℝ) (hz : HasDerivAt zf z' 0) (h0 : zf 0 = 1)
    (hroot : ∀ᶠ j in nhds (0 : ℝ), (1 + j) * Problem.System.Fz (zf j) = 1) : z' = -(1 / 16) := by
  have hF : HasDerivAt Problem.System.Fz 16 (zf 0) := by
    rw [h0]
    exact Problem.System.F_hasDerivAt_one
  have hcomp : HasDerivAt (fun j => Problem.System.Fz (zf j)) (16 * z') 0 := hF.comp 0 hz
  have hprod : HasDerivAt (fun j => (1 + j) * Problem.System.Fz (zf j))
      (1 * Problem.System.Fz (zf 0) + (1 + 0) * (16 * z')) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add 1).mul hcomp
  have hconst : HasDerivAt (fun j => (1 + j) * Problem.System.Fz (zf j)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hroot
  have h := hprod.unique hconst
  rw [h0, Problem.System.F_one] at h
  linarith

/-- **The rate.** For the marked probability `f = 9/250` and the mean length `N = 16`, the weight of a
detection on one step is `ν = f/N = 9/4000`: the library's `stepWeight`. -/
theorem stepWeight_eq_rate : (stepWeight : ℝ) = (sameOutcome : ℝ) / 16 := by
  rw [sameOutcome_eq, stepWeight]
  norm_num

/-! ## The marks and the separations -/

/-- In the increasing orientation the fifth mark follows the fourth by one first return, `x - 3 = N`;
reversal sends `x ↦ 3 - x`. -/
theorem mark_orientations : (3 : ℝ) + 16 = 19 ∧ (3 : ℝ) - (3 + 16) = -16 := by norm_num

/-- The first four marks give the total separation `10`; the distances to the fifth add up to
`4N + 6` in either orientation. -/
theorem mark_distances :
    |(0 : ℝ) - 1| + |(0 : ℝ) - 2| + |(0 : ℝ) - 3| + |(1 : ℝ) - 2| + |(1 : ℝ) - 3| + |(2 : ℝ) - 3| = 10 ∧
    |(19 : ℝ) - 0| + |(19 : ℝ) - 1| + |(19 : ℝ) - 2| + |(19 : ℝ) - 3| = 4 * 16 + 6 ∧
    |(-16 : ℝ) - 0| + |(-16 : ℝ) - 1| + |(-16 : ℝ) - 2| + |(-16 : ℝ) - 3| = 4 * 16 + 6 := by
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-- **The orientation-independent equation of the marks**: `Σ_y τ_y = 16 + 4N = 5N` has exactly the
two solutions `x = 19` and `x = -16`. -/
theorem separations_sum (x : ℝ) : (Problem.System.dists x).sum = 5 * 16 ↔ x = 19 ∨ x = -16 := by
  rw [← Problem.System.P13_marks x]
  constructor <;> intro h <;> linarith

/-- The marks in the increasing orientation, as natural numbers: `0, 1, 2, 3, 3 + 16`. -/
def markN : Fin 5 → ℕ := ![0, 1, 2, 3, 19]

/-- The separation recorded by the two-line outcome `{a, b}`: `τ_y = |p_a - p_b|`. -/
def separation (p : Fin 5 × Fin 5) : ℕ := Int.natAbs ((markN p.1 : ℤ) - markN p.2)

/-- The ten two-line outcomes `{a, b}`, `a < b`. -/
def pairsLT : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p => p.1 < p.2

theorem card_pairsLT : pairsLT.card = 10 := by decide +kernel

/-- **The separations are the spans of the library**: `1, 1, 1, 2, 2, 3, 16, 17, 18, 19`. -/
theorem separations_eq_spans : pairsLT.val.map separation = (spans : Multiset ℕ) := by
  decide +kernel

theorem separation_bounds : ∀ p ∈ pairsLT, 1 ≤ separation p ∧ separation p ≤ 19 := by
  decide +kernel

/-- The separations as real distances between the marks `0, 1, 2, 3, 19`. -/
theorem separation_eq_abs : ∀ p ∈ pairsLT,
    ((separation p : ℕ) : ℤ) = |(markN p.1 : ℤ) - markN p.2| := by
  intro p _
  exact Int.natCast_natAbs _

theorem sum_pairs_eq_spans {M : Type*} [AddCommMonoid M] (φ : ℕ → M) :
    ∑ p ∈ pairsLT, φ (separation p) = (spans.map φ).sum := by
  rw [Finset.sum_eq_multiset_sum]
  have h : pairsLT.val.map (fun p => φ (separation p)) = (pairsLT.val.map separation).map φ := by
    rw [Multiset.map_map]
    rfl
  rw [h, separations_eq_spans, Multiset.map_coe, Multiset.sum_coe]

/-! ## The overlap `H`

For the outcome `y` held over its `τ_y` quarter turns, the held reading has the weight `ν/4` for each
quarter turn, with opposite signs in the two orientations. -/

/-- The step insertion on a marked continuation `T`: `-∂_j [1 - (B + (e^j - 1) B_T)/4]` at `j = 0`
is `B_T/4`, entry by entry. -/
theorem step_insertion (b bT : ℝ) :
    HasDerivAt (fun j : ℝ => -(1 - (b + (Real.exp j - 1) * bT) / 4)) (bT / 4) 0 := by
  have h := ((((Real.hasDerivAt_exp 0).sub_const 1).mul_const bT).const_add b).div_const 4
  have h2 := (h.const_sub 1).neg
  convert h2 using 1
  rw [Real.exp_zero]
  ring

/-- The amplitudes held over `τ` quarter turns: `r² = exp(-Σ_{j=1}^{τ} ν/4)`, `l² = exp(Σ ν/4)`. -/
noncomputable def heldRight (τ : ℕ) : ℝ := Real.exp (-∑ _j ∈ Finset.range τ, (stepWeight : ℝ) / 4)
noncomputable def heldLeft (τ : ℕ) : ℝ := Real.exp (∑ _j ∈ Finset.range τ, (stepWeight : ℝ) / 4)

theorem held_amplitudes (τ : ℕ) :
    Real.log (heldRight τ) = -((stepWeight : ℝ) * τ / 4) ∧
      Real.log (heldLeft τ) = (stepWeight : ℝ) * τ / 4 ∧
      Real.sqrt (heldLeft τ) * Real.sqrt (heldRight τ) = 1 := by
  have hs : ∑ _j ∈ Finset.range τ, (stepWeight : ℝ) / 4 = (stepWeight : ℝ) * τ / 4 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [heldRight, Real.log_exp, hs]
  · rw [heldLeft, Real.log_exp, hs]
  · rw [heldLeft, heldRight, ← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Real.sqrt_one]

/-- `Z₊ = Σ_y e^{-ν τ_y/4}` and `Z₋ = Σ_y e^{ν τ_y/4}` over the ten two-line outcomes. -/
noncomputable def Zplus : ℝ := ∑ p ∈ pairsLT, Real.exp (-((stepWeight : ℝ) * separation p / 4))
noncomputable def Zminus : ℝ := ∑ p ∈ pairsLT, Real.exp ((stepWeight : ℝ) * separation p / 4)

/-- The normalized weights `p_±(y) = e^{∓ν τ_y/4}/Z_±`. -/
noncomputable def pPlus (p : Fin 5 × Fin 5) : ℝ :=
  Real.exp (-((stepWeight : ℝ) * separation p / 4)) / Zplus
noncomputable def pMinus (p : Fin 5 × Fin 5) : ℝ :=
  Real.exp ((stepWeight : ℝ) * separation p / 4) / Zminus

theorem mem_pairsLT_01 : ((0 : Fin 5), (1 : Fin 5)) ∈ pairsLT := by decide +kernel

theorem Zplus_pos : 0 < Zplus :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨_, mem_pairsLT_01⟩

theorem Zminus_pos : 0 < Zminus :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨_, mem_pairsLT_01⟩

/-- **Every pair has the same cross weight**: `√(p₊(y) p₋(y)) = 1/√(Z₊ Z₋)`. -/
theorem crossWeight_eq (p : Fin 5 × Fin 5) :
    Real.sqrt (pPlus p * pMinus p) = 1 / Real.sqrt (Zplus * Zminus) := by
  have h : pPlus p * pMinus p = 1 / (Zplus * Zminus) := by
    rw [pPlus, pMinus, div_mul_div_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- The overlap amplitude `𝓑 = Σ_y √(p₊(y) p₋(y))`. -/
noncomputable def overlapAmp : ℝ := ∑ p ∈ pairsLT, Real.sqrt (pPlus p * pMinus p)

theorem overlapAmp_eq : overlapAmp = 10 / Real.sqrt (Zplus * Zminus) := by
  rw [overlapAmp, Finset.sum_congr rfl (fun p _ => crossWeight_eq p), Finset.sum_const, card_pairsLT,
    nsmul_eq_mul]
  push_cast
  ring

theorem crossWeight_eq_amp (p : Fin 5 × Fin 5) :
    Real.sqrt (pPlus p * pMinus p) = overlapAmp / 10 := by
  rw [crossWeight_eq, overlapAmp_eq]
  ring

/-- The overlap of a two-line outcome with itself under `γ_i γ_j ⊗ 1`, from the explicit joint
outcomes (`|y⟩ = u_y/2`), unnormalized: `⟨u_y|(γ_i ⊗ 1)(γ_j ⊗ 1)|u_y⟩ = 4 δ_ij`. -/
theorem pairOverlap_Z : ∀ a b : Fin 5, a < b → ∀ i j : Fin 5,
    star (Problem.Pair.u {a, b}) ⬝ᵥ
      (Problem.Pair.L i *ᵥ (Problem.Pair.L j *ᵥ Problem.Pair.u {a, b})) =
      if i = j then 4 else 0 := by
  decide +kernel

/-- `⟨y|(γ_i γ_j ⊗ 1)|y⟩`, with `|y⟩ = u_y/2`. -/
noncomputable def lineOverlap (y : Finset (Fin 5)) (i j : Fin 5) : ℂ :=
  GaussianInt.toComplex (star (Problem.Pair.u y) ⬝ᵥ
    (Problem.Pair.L i *ᵥ (Problem.Pair.L j *ᵥ Problem.Pair.u y))) / 4

theorem toComplex_four : GaussianInt.toComplex 4 = 4 := by
  have h5 : (4 : GaussianInt) = 1 + 1 + 1 + 1 := by decide +kernel
  rw [h5]
  simp only [map_add, map_one]
  norm_num

/-- **`γ_i γ_j ⊗ 1` changes `y` by `{i, j}` for `i ≠ j` and is the identity for `i = j`**: the
overlap is `δ_ij` on each of the ten two-line outcomes. -/
theorem lineOverlap_eq (a b : Fin 5) (hab : a < b) (i j : Fin 5) :
    lineOverlap {a, b} i j = if i = j then 1 else 0 := by
  rw [lineOverlap, pairOverlap_Z a b hab i j]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, toComplex_four]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h, map_zero, zero_div]

/-- The three lines of the retained volume: those other than `h` and `k`. -/
abbrev Lines3 (h k : Fin 5) : Type := {j : Fin 5 // j ≠ h ∧ j ≠ k}

theorem card_Lines3 : ∀ h k : Fin 5, h ≠ k → Fintype.card (Lines3 h k) = 3 := by
  decide +kernel

/-- **The overlap matrix of the three lines**: `K_ij = Σ_y √(p₊(y) p₋(y)) ⟨y|(γ_i γ_j ⊗ 1)|y⟩`. -/
noncomputable def overlapMatrix (h k : Fin 5) : Matrix (Lines3 h k) (Lines3 h k) ℂ := fun i j =>
  ∑ p ∈ pairsLT, ((Real.sqrt (pPlus p * pMinus p) : ℝ) : ℂ) * lineOverlap {p.1, p.2} i.1 j.1

theorem overlapMatrix_eq (h k : Fin 5) :
    overlapMatrix h k = ((overlapAmp : ℝ) : ℂ) • (1 : Matrix (Lines3 h k) (Lines3 h k) ℂ) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  show (∑ p ∈ pairsLT, ((Real.sqrt (pPlus p * pMinus p) : ℝ) : ℂ) * lineOverlap {p.1, p.2} i.1 j.1) =
    ((overlapAmp : ℝ) : ℂ) * (if i = j then 1 else 0)
  by_cases hij : i = j
  · have hterm : ∀ p ∈ pairsLT,
        ((Real.sqrt (pPlus p * pMinus p) : ℝ) : ℂ) * lineOverlap {p.1, p.2} i.1 j.1 =
          ((Real.sqrt (pPlus p * pMinus p) : ℝ) : ℂ) := by
      intro p hp
      rw [lineOverlap_eq p.1 p.2 (Finset.mem_filter.1 hp).2, ite_eq_left (congrArg Subtype.val hij),
        mul_one]
    rw [Finset.sum_congr rfl hterm, ite_eq_left hij, mul_one, overlapAmp, Complex.ofReal_sum]
  · have hterm : ∀ p ∈ pairsLT,
        ((Real.sqrt (pPlus p * pMinus p) : ℝ) : ℂ) * lineOverlap {p.1, p.2} i.1 j.1 = 0 := by
      intro p hp
      rw [lineOverlap_eq p.1 p.2 (Finset.mem_filter.1 hp).2,
        ite_eq_right (fun h' => hij (Subtype.ext h')), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero, ite_eq_right hij, mul_zero]

/-- **`H = det K = 𝓑³`.** -/
theorem det_overlapMatrix (h k : Fin 5) (hk : h ≠ k) :
    (overlapMatrix h k).det = ((overlapAmp ^ 3 : ℝ) : ℂ) := by
  rw [overlapMatrix_eq, Matrix.det_smul, Matrix.det_one, card_Lines3 h k hk, mul_one,
    Complex.ofReal_pow]

/-- `Z₊` and `Z₋` are the two sums of the library's overlap. -/
theorem Zplus_eq : Zplus = (spans.map fun t : ℕ => Real.exp (-((stepWeight : ℝ) * t / 4))).sum :=
  sum_pairs_eq_spans (fun t : ℕ => Real.exp (-((stepWeight : ℝ) * t / 4)))

theorem Zminus_eq : Zminus = (spans.map fun t : ℕ => Real.exp ((stepWeight : ℝ) * t / 4)).sum :=
  sum_pairs_eq_spans (fun t : ℕ => Real.exp ((stepWeight : ℝ) * t / 4))

/-- **The overlap of the library is derived**: `H = [10/√(Z₊ Z₋)]³ = 𝓑³ = det K`. -/
theorem overlap_eq_amp : overlap = overlapAmp ^ 3 := by
  rw [overlapAmp_eq, overlap, ← Zplus_eq, ← Zminus_eq]

theorem overlap_eq_det (h k : Fin 5) (hk : h ≠ k) : ((overlap : ℝ) : ℂ) = (overlapMatrix h k).det := by
  rw [det_overlapMatrix h k hk, overlap_eq_amp]

/-! ### `H < 1` strictly, and `H ≥ e^{-27ν/4}` -/

theorem two_le_exp_add_exp_neg (t : ℝ) : 2 ≤ Real.exp t + Real.exp (-t) := by
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  linarith

theorem two_lt_exp_add_exp_neg {t : ℝ} (ht : t ≠ 0) : 2 < Real.exp t + Real.exp (-t) := by
  have h1 := Real.add_one_lt_exp ht
  have h2 := Real.add_one_le_exp (-t)
  linarith

theorem mem_pairsLT_04 : ((0 : Fin 5), (4 : Fin 5)) ∈ pairsLT := by decide +kernel

theorem separation_01 : separation ((0 : Fin 5), (1 : Fin 5)) = 1 := by decide +kernel
theorem separation_04 : separation ((0 : Fin 5), (4 : Fin 5)) = 19 := by decide +kernel

/-- **Strict Cauchy–Schwarz**: the separations differ, so `Z₊ Z₋ > 100`. -/
theorem hundred_lt_Z : 100 < Zplus * Zminus := by
  set a : Fin 5 × Fin 5 → ℝ := fun p => (stepWeight : ℝ) * separation p / 4 with ha
  have hprod : Zplus * Zminus = ∑ p ∈ pairsLT, ∑ q ∈ pairsLT, Real.exp (a q - a p) := by
    rw [Zplus, Zminus, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← Real.exp_add]
    congr 1
    simp only [ha]
    ring
  have h2 : ∑ p ∈ pairsLT, ∑ q ∈ pairsLT, (Real.exp (a q - a p) + Real.exp (-(a q - a p))) =
      2 * (Zplus * Zminus) := by
    have e : ∀ p q : Fin 5 × Fin 5, Real.exp (-(a q - a p)) = Real.exp (a p - a q) := fun p q => by
      rw [neg_sub]
    simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun p q => Real.exp (a p - a q)), hprod]
    ring
  have hle : ∀ p ∈ pairsLT, ∑ q ∈ pairsLT, (2 : ℝ) ≤
      ∑ q ∈ pairsLT, (Real.exp (a q - a p) + Real.exp (-(a q - a p))) :=
    fun p _ => Finset.sum_le_sum fun q _ => two_le_exp_add_exp_neg _
  have hne : a ((0 : Fin 5), (4 : Fin 5)) - a ((0 : Fin 5), (1 : Fin 5)) ≠ 0 := by
    simp only [ha, separation_01, separation_04, stepWeight]
    norm_num
  have hlt : ∃ p ∈ pairsLT, ∑ q ∈ pairsLT, (2 : ℝ) <
      ∑ q ∈ pairsLT, (Real.exp (a q - a p) + Real.exp (-(a q - a p))) :=
    ⟨_, mem_pairsLT_01, Finset.sum_lt_sum (fun q _ => two_le_exp_add_exp_neg _)
      ⟨_, mem_pairsLT_04, two_lt_exp_add_exp_neg hne⟩⟩
  have hsum := Finset.sum_lt_sum hle hlt
  rw [h2] at hsum
  simp only [Finset.sum_const, card_pairsLT, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

/-- **`H < 1`, strictly.** -/
theorem overlap_lt_one : overlap < 1 := by
  rw [overlap_eq_amp, overlapAmp_eq]
  have hZ := hundred_lt_Z
  have hs : (10 : ℝ) < Real.sqrt (Zplus * Zminus) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hpos : (0 : ℝ) < Real.sqrt (Zplus * Zminus) := by linarith
  have h1 : 10 / Real.sqrt (Zplus * Zminus) < 1 := (div_lt_one hpos).2 hs
  have h0 : 0 ≤ 10 / Real.sqrt (Zplus * Zminus) := by positivity
  exact pow_lt_one₀ h0 h1 (by norm_num)

theorem overlap_pos : 0 < overlap := by
  rw [overlap_eq_amp, overlapAmp_eq]
  have : 0 < Real.sqrt (Zplus * Zminus) := Real.sqrt_pos.2 (mul_pos Zplus_pos Zminus_pos)
  positivity

/-- **The lower end**: `√(Z₊ Z₋) ≤ 10 e^{9ν/4}` (the extreme separations `1` and `19`), so
`H ≥ e^{-27ν/4} = e^{-243/16000} > 0.98`. -/
theorem overlap_ge : Real.exp (-(243 / 16000)) ≤ overlap ∧ (0.98 : ℝ) < Real.exp (-(243 / 16000)) := by
  have hν : (stepWeight : ℝ) = 9 / 4000 := by rw [stepWeight]; norm_num
  have hp : Zplus ≤ 10 * Real.exp (-(9 / 16000)) := by
    have hb : ∀ p ∈ pairsLT, Real.exp (-((stepWeight : ℝ) * separation p / 4)) ≤
        Real.exp (-(9 / 16000)) := by
      intro p hp
      rw [Real.exp_le_exp, hν]
      have h1 : (1 : ℝ) ≤ separation p := by exact_mod_cast (separation_bounds p hp).1
      linarith
    calc Zplus ≤ ∑ _p ∈ pairsLT, Real.exp (-(9 / 16000)) := Finset.sum_le_sum hb
      _ = 10 * Real.exp (-(9 / 16000)) := by
          rw [Finset.sum_const, card_pairsLT, nsmul_eq_mul]; norm_num
  have hm : Zminus ≤ 10 * Real.exp (171 / 16000) := by
    have hb : ∀ p ∈ pairsLT, Real.exp ((stepWeight : ℝ) * separation p / 4) ≤
        Real.exp (171 / 16000) := by
      intro p hp
      rw [Real.exp_le_exp, hν]
      have h1 : (separation p : ℝ) ≤ 19 := by exact_mod_cast (separation_bounds p hp).2
      linarith
    calc Zminus ≤ ∑ _p ∈ pairsLT, Real.exp (171 / 16000) := Finset.sum_le_sum hb
      _ = 10 * Real.exp (171 / 16000) := by
          rw [Finset.sum_const, card_pairsLT, nsmul_eq_mul]; norm_num
  have hZ : Zplus * Zminus ≤ (10 * Real.exp (81 / 16000)) ^ 2 := by
    have e : (10 * Real.exp (81 / 16000)) ^ 2 =
        (10 * Real.exp (-(9 / 16000))) * (10 * Real.exp (171 / 16000)) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add]
      norm_num
    rw [e]
    exact mul_le_mul hp hm Zminus_pos.le (by positivity)
  have hs : Real.sqrt (Zplus * Zminus) ≤ 10 * Real.exp (81 / 16000) := by
    calc Real.sqrt (Zplus * Zminus) ≤ Real.sqrt ((10 * Real.exp (81 / 16000)) ^ 2) :=
          Real.sqrt_le_sqrt hZ
      _ = 10 * Real.exp (81 / 16000) := Real.sqrt_sq (by positivity)
  have hspos : 0 < Real.sqrt (Zplus * Zminus) := Real.sqrt_pos.2 (mul_pos Zplus_pos Zminus_pos)
  have hfrac : Real.exp (-(81 / 16000)) ≤ 10 / Real.sqrt (Zplus * Zminus) := by
    rw [le_div_iff₀ hspos]
    calc Real.exp (-(81 / 16000)) * Real.sqrt (Zplus * Zminus) ≤
          Real.exp (-(81 / 16000)) * (10 * Real.exp (81 / 16000)) :=
          mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = 10 := by
          rw [mul_left_comm, ← Real.exp_add]
          norm_num
  refine ⟨?_, ?_⟩
  · rw [overlap_eq_amp, overlapAmp_eq]
    calc Real.exp (-(243 / 16000)) = Real.exp (-(81 / 16000)) ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (10 / Real.sqrt (Zplus * Zminus)) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hfrac 3
  · have h := Real.add_one_le_exp (-(243 / 16000))
    exact lt_of_lt_of_le (by norm_num) h

/-- `27 ν/4 = 243/16000`. -/
theorem exponent_eq : 27 / 4 * (stepWeight : ℝ) = 243 / 16000 := by
  rw [stepWeight]
  norm_num

end

section

open Problem.Graph Problem.Returns PowerSeries
open ClosedDescription.RepeatedReturns

/-! ## The norm of one step: `0 < W ≤ H² < 1` -/

/-- **`0 < W < 1`**: the weights `n f_n/N` add up to one, the support has `n ≥ 4`, and `0 < H < 1`;
so `0 < W ≤ H² < 1`. -/
theorem stepNorm_bounds' :
    0 < Strengths.stepNorm ∧ Strengths.stepNorm ≤ overlap ^ 2 ∧ overlap ^ 2 < 1 := by
  have hW := hasSum_stepNorm
  have hL := hasSum_lengthWeights
  have hH0 := overlap_pos
  have hH1 := overlap_lt_one
  set q := Real.sqrt overlap with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hH0
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos, one_pow]
    exact hH1
  have hq4 : q ^ 4 = overlap ^ 2 := by
    rw [hq, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hH0.le]
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := firstReturn_low
  have hterm : ∀ n : ℕ, (n : ℝ) * firstReturn n / 16 * q ^ n ≤
      (n : ℝ) * firstReturn n / 16 * q ^ 4 := by
    intro n
    rcases (show n < 4 ∨ 4 ≤ n by omega) with hn | hn
    · interval_cases n <;> simp [c0, c1, c2, c3]
    · have hw : 0 ≤ (n : ℝ) * firstReturn n / 16 := by
        have := firstReturn_nonneg n
        positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hn) hw
  have hle : Strengths.stepNorm ≤ 1 * q ^ 4 :=
    hasSum_le hterm hW (hL.mul_right (q ^ 4))
  have hpos : (4 : ℝ) * firstReturn 4 / 16 * q ^ 4 ≤ Strengths.stepNorm := by
    refine le_hasSum hW 4 (fun j _ => ?_)
    have := firstReturn_nonneg j
    positivity
  refine ⟨?_, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hpos
    rw [c4]
    exact mul_pos (by norm_num) (pow_pos hq0 4)
  · rw [one_mul, hq4] at hle
    exact hle
  · exact pow_lt_one₀ hH0.le hH1 (by norm_num)

/-! ## Powers of a recorded first return -/

/-- **The factor of a step in a marked frame.** A stationary pattern of a marking of `d` lines with the
phase `c`: if `ψ ≥ 0`, `ψ ≠ 0` and `ψ = u c^d B ψ`, then `u c^d = 1/4`. -/
theorem sector_factor (ψ : Flag → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (hne : ψ ≠ 0) (u c : ℂ) (d : ℕ)
    (h : ∀ x, (ψ x : ℂ) = u * c ^ d * ∑ y, (B x y : ℂ) * (ψ y : ℂ)) : u * c ^ d = 1 / 4 := by
  have hcol : ∀ y : Flag, ∑ x, (B x y : ℂ) = 4 := fun y => by exact_mod_cast column_sums y
  have hS : (∑ x, (ψ x : ℂ)) = 4 * (u * c ^ d) * ∑ x, (ψ x : ℂ) := by
    calc ∑ x, (ψ x : ℂ) = ∑ x, u * c ^ d * ∑ y, (B x y : ℂ) * (ψ y : ℂ) :=
          Finset.sum_congr rfl fun x _ => h x
      _ = u * c ^ d * ∑ x, ∑ y, (B x y : ℂ) * (ψ y : ℂ) := by rw [Finset.mul_sum]
      _ = u * c ^ d * ∑ y, ∑ x, (B x y : ℂ) * (ψ y : ℂ) := by rw [Finset.sum_comm]
      _ = u * c ^ d * ∑ y, (∑ x, (B x y : ℂ)) * (ψ y : ℂ) := by simp only [Finset.sum_mul]
      _ = 4 * (u * c ^ d) * ∑ x, (ψ x : ℂ) := by
          simp only [hcol]
          rw [← Finset.mul_sum]
          ring
  have hpos : (0 : ℝ) < ∑ x, ψ x := by
    obtain ⟨x0, hx0⟩ : ∃ x, ψ x ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hne (funext hc)
    exact Finset.sum_pos' (fun x _ => hψ x)
      ⟨x0, Finset.mem_univ _, lt_of_le_of_ne (hψ x0) (Ne.symm hx0)⟩
  have hne' : (∑ x, (ψ x : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum]
    exact_mod_cast hpos.ne'
  have h1 : (1 - 4 * (u * c ^ d)) * ∑ x, (ψ x : ℂ) = 0 := by linear_combination hS
  have h2 := (mul_eq_zero.1 h1).resolve_right hne'
  linear_combination -h2 / 4

/-- In the rest frame retaining `h`, the marking phase `c = -i` gives the factor `u₁ = (1/4)/c = i/4`. -/
theorem sectorFactor_one : (1 / 4 : ℂ) / (-Complex.I) ^ 1 = Complex.I / 4 := by
  rw [pow_one, div_neg, div_eq_mul_inv, Complex.inv_I]
  ring

/-- The phase of a marking of the line `h`, `|c| = 1`, `c²` real and not one, has `c² = -1`
(`Problem.Charges.unitPhase`: `c = ±i`). -/
theorem markingPhase_sq (c : ℂ) (hreal : ∃ r : ℝ, c ^ 2 = (r : ℂ)) (hunit : ‖c‖ = 1)
    (hne : c ^ 2 ≠ 1) : c ^ 2 = -1 := by
  rcases Problem.Charges.unitPhase c hreal hunit hne with rfl | rfl
  · exact Complex.I_sq
  · rw [neg_sq, Complex.I_sq]

/-- **The amplitude of a recorded first return**: `η(w) = σ(w) (u₁ √H)^{|w|}`, `u₁ = i/4`, is the
library's `amplitude` at the weight `√H/4` of a step. -/
theorem amplitude_eq (e : ZMod 2) (H : ℝ) (w : List (Fin 5)) :
    amplitude e (Real.sqrt H / 4) w =
      (sgnW e (spell w) : ℂ) * (Complex.I / 4 * (Real.sqrt H : ℂ)) ^ w.length := by
  rw [amplitude]
  congr 2
  push_cast
  ring

/-- **Each copy carries `c² = -1`**: the library's term of `j` traversals of `w` is
`(4/5) (c² η(w))^j` for the phase `c = ±i` of a marking. -/
theorem traversalTerm_eq (e : ZMod 2) (q : ℝ) (x : Traversal) (c : ℂ)
    (hc : c = Complex.I ∨ c = -Complex.I) :
    traversalTerm e q x = 4 / 5 * (c ^ 2 * amplitude e q x.1.1) ^ x.1.2 := by
  have hc2 : c ^ 2 = -1 := by
    rcases hc with rfl | rfl
    · exact Complex.I_sq
    · rw [neg_sq, Complex.I_sq]
  rw [traversalTerm, hc2, neg_one_mul]

/-- `p(w) z_j^{|w|} = (4/5) (i q)^{j |w|}` with `z_j = 4 (i q)^j`: the series of the first returns at
`z_j` sums the `j`-th powers of the recorded first returns. -/
theorem wordProb_zj {w : List (Fin 5)} (hw : IsFirstReturn w) (q : ℝ) (j : ℕ) :
    (wordProb w : ℂ) * (4 * (Complex.I * (q : ℂ)) ^ j) ^ w.length =
      4 / 5 * (Complex.I * (q : ℂ)) ^ (j * w.length) := by
  rw [wordProb_firstReturn hw, mul_pow, ← pow_mul]
  push_cast
  have h4 : ((1 : ℂ) / 4) ^ w.length * (4 : ℂ) ^ w.length = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (4 / 5 * (Complex.I * (q : ℂ)) ^ (j * w.length)) * h4

/-- **One traversal**: `𝒩₁ = -Φ(z₁) = H²/(16 - 3H) > 0`. -/
theorem repeated_one {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    gTrav (Real.sqrt H / 4) 1 = ((H ^ 2 / (16 - 3 * H) : ℝ) : ℂ) ∧ 0 < H ^ 2 / (16 - 3 * H) := by
  have h16 : 16 * (Real.sqrt H / 4) ^ 2 = H := by
    rw [div_pow, Real.sq_sqrt hH0.le]
    ring
  refine ⟨?_, ?_⟩
  · rw [gTrav_one_eq, h16, R1form]
  · have : 0 < 16 - 3 * H := by linarith
    positivity

/-- `F≠(-1/4) = 100/616839`. -/
theorem Fne_at_quarter : FneC (-1 / 4) = 100 / 616839 := by
  rw [FneC]
  norm_num

/-- At `H = 1` (the weight `1/4` of a step) the second copy contributes `F≠(-1/4) = 100/616839`. -/
theorem second_copy_at_one : gTrav (1 / 4) 2 = 100 / 616839 := by
  rw [gTrav_two_eq, R2form]
  push_cast
  norm_num

/-! ### The tail of the repeated returns -/

/-- `F≠` at a real point, as a real number. -/
noncomputable def FneR (x : ℝ) : ℝ :=
  4 * x ^ 4 * (1 + x) * (4 + x) ^ 2 /
    ((16 - 8 * x - 3 * x ^ 2 - 3 * x ^ 3) * (64 + 32 * x + 16 * x ^ 2 + 6 * x ^ 3 + 3 * x ^ 4))

/-- `-Φ≠` at the imaginary point `iζ`, as a real number. -/
noncomputable def PhineIR (ζ : ℝ) : ℝ :=
  4 * ζ ^ 4 * (ζ ^ 2 + 16) / ((16 - 3 * ζ ^ 2) * (64 - 8 * ζ ^ 2 + 3 * ζ ^ 4))

theorem FneC_ofReal (x : ℝ) : FneC (x : ℂ) = ((FneR x : ℝ) : ℂ) := by
  simp [FneC, FneR]

theorem neg_phine_form (ζ : ℝ) :
    -(4 * (-(ζ ^ 2)) ^ 2 * (-(ζ ^ 2) - 16) /
      ((16 + 3 * (-(ζ ^ 2))) * (64 + 8 * (-(ζ ^ 2)) + 3 * (-(ζ ^ 2)) ^ 2))) = PhineIR ζ := by
  rw [PhineIR]
  ring

/-- `F≠` at the real points `±ζ`, `0 < ζ ≤ 1/4`: positive and below `ζ⁴/11`. -/
theorem FneR_bounds {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 4) : 0 < FneR x ∧ FneR x < x ^ 4 / 11 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have hx4 : 0 < x ^ 4 := (show Even 4 by decide).pow_pos hx0
  have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith
  have hx3 : x ^ 3 ≤ 1 / 64 := by
    have ha : |x| ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
    have hb : x ^ 3 ≤ |x| ^ 3 := by
      rw [← abs_pow]
      exact le_abs_self _
    nlinarith
  have hD : 11 * (1 + x) < 16 - 8 * x - 3 * x ^ 2 - 3 * x ^ 3 := by nlinarith
  have hE : 4 * (4 + x) ^ 2 ≤ 64 + 32 * x + 16 * x ^ 2 + 6 * x ^ 3 + 3 * x ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg x) (add_nonneg (sq_nonneg (x + 1)) (by norm_num : (0 : ℝ) ≤ 3))]
  have hp1 : 0 < 1 + x := by linarith
  have hDpos : 0 < 16 - 8 * x - 3 * x ^ 2 - 3 * x ^ 3 := by linarith
  have h4x0 : 0 < 4 + x := by linarith
  have h4x : 0 < 4 * (4 + x) ^ 2 := mul_pos (by norm_num) (pow_pos h4x0 2)
  have hEpos : 0 < 64 + 32 * x + 16 * x ^ 2 + 6 * x ^ 3 + 3 * x ^ 4 := by linarith
  have hDE := mul_pos hDpos hEpos
  constructor
  · unfold FneR
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hx4) hp1) (pow_pos h4x0 2)) hDE
  · unfold FneR
    rw [div_lt_div_iff₀ hDE (by norm_num)]
    have key : 44 * ((1 + x) * (4 + x) ^ 2) <
        (16 - 8 * x - 3 * x ^ 2 - 3 * x ^ 3) * (64 + 32 * x + 16 * x ^ 2 + 6 * x ^ 3 + 3 * x ^ 4) := by
      calc 44 * ((1 + x) * (4 + x) ^ 2) = (11 * (1 + x)) * (4 * (4 + x) ^ 2) := by ring
        _ < (16 - 8 * x - 3 * x ^ 2 - 3 * x ^ 3) * (4 * (4 + x) ^ 2) :=
            mul_lt_mul_of_pos_right hD h4x
        _ ≤ (16 - 8 * x - 3 * x ^ 2 - 3 * x ^ 3) *
              (64 + 32 * x + 16 * x ^ 2 + 6 * x ^ 3 + 3 * x ^ 4) :=
            mul_le_mul_of_nonneg_left hE hDpos.le
    nlinarith [mul_lt_mul_of_pos_left key hx4]

/-- `-Φ≠` at the imaginary points `±iζ`, `0 < ζ ≤ 1/4`: positive and below `ζ⁴/11`. -/
theorem PhineIR_bounds {ζ : ℝ} (hζ0 : 0 < ζ) (hζ : ζ ≤ 1 / 4) :
    0 < PhineIR ζ ∧ PhineIR ζ < ζ ^ 4 / 11 := by
  have hs : ζ ^ 2 ≤ 1 / 16 := by nlinarith
  have hs0 : 0 ≤ ζ ^ 2 := sq_nonneg ζ
  have hA : 0 < 16 - 3 * ζ ^ 2 := by linarith
  have hs4 : 0 ≤ ζ ^ 4 := by positivity
  have hB : 0 < 64 - 8 * ζ ^ 2 + 3 * ζ ^ 4 := by nlinarith
  have hAB := mul_pos hA hB
  have hζ4 : 0 < ζ ^ 4 := pow_pos hζ0 4
  have h6 : ζ ^ 6 ≤ 1 / 4096 := by
    have h := pow_le_pow_left₀ hs0 hs 3
    have e : (ζ ^ 2) ^ 3 = ζ ^ 6 := by ring
    rw [e] at h
    linarith
  constructor
  · unfold PhineIR
    exact div_pos (mul_pos (mul_pos (by norm_num) hζ4) (by positivity)) hAB
  · unfold PhineIR
    rw [div_lt_div_iff₀ hAB (by norm_num)]
    have key : 44 * (ζ ^ 2 + 16) < (16 - 3 * ζ ^ 2) * (64 - 8 * ζ ^ 2 + 3 * ζ ^ 4) := by
      nlinarith [hs, h6, hs4]
    nlinarith [mul_lt_mul_of_pos_left key hζ4]

theorem gTrav_even_re (q : ℝ) (k : ℕ) :
    (gTrav q (2 * k + 2)).re = FneR (4 * (-(q ^ 2)) ^ (k + 1)) := by
  have hz : 4 * (Complex.I * (q : ℂ)) ^ (2 * k + 2) = ((4 * (-(q ^ 2)) ^ (k + 1) : ℝ) : ℂ) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, Iq_sq]
    push_cast
    try ring
  show (if Even (2 * k) then FneC (4 * (Complex.I * (q : ℂ)) ^ (2 * k + 2))
      else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (2 * k + 2))).re = _
  rw [ite_eq_left (even_two_mul k), hz, FneC_ofReal, Complex.ofReal_re]

theorem gTrav_odd_re (q : ℝ) (m : ℕ) (hm : ¬ Even m) :
    (gTrav q (m + 2)).re = PhineIR (4 * q ^ (m + 2)) := by
  have h2 : (4 * (Complex.I * (q : ℂ)) ^ (m + 2)) ^ 2 = ((16 * (-(q ^ 2)) ^ (m + 2) : ℝ) : ℂ) := by
    rw [mul_pow, ← pow_mul, mul_comm (m + 2) 2, pow_mul, Iq_sq]
    push_cast
    try ring
  have hodd : Odd (m + 2) := by
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hm
    exact ⟨k + 1, by omega⟩
  have hr : 16 * (-(q ^ 2)) ^ (m + 2) = -((4 * q ^ (m + 2)) ^ 2) := by
    rw [Odd.neg_pow hodd, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (m + 2)]
    ring
  show (if Even m then FneC (4 * (Complex.I * (q : ℂ)) ^ (m + 2))
      else -PhineC (4 * (Complex.I * (q : ℂ)) ^ (m + 2))).re = _
  rw [ite_eq_right hm, PhineC_eq_ofReal h2, hr, Complex.neg_re, Complex.ofReal_re, neg_phine_form]

/-- **The terms beyond one traversal**: for `j = m + 2 ≥ 2`, `0 < 𝒩_j < ζ_j⁴/11`, `ζ_j = 4 q^j = |z_j|`. -/
theorem gTrav_bounds {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 4) (m : ℕ) :
    0 < (gTrav q (m + 2)).re ∧ (gTrav q (m + 2)).re < (4 * q ^ (m + 2)) ^ 4 / 11 := by
  have hz0 : 0 < 4 * q ^ (m + 2) := by positivity
  have hzle : 4 * q ^ (m + 2) ≤ 1 / 4 := by
    have h1 : q ^ (m + 2) ≤ (1 / 4 : ℝ) ^ (m + 2) := pow_le_pow_left₀ hq0.le hq (m + 2)
    have h2 : (1 / 4 : ℝ) ^ (m + 2) ≤ (1 / 4) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  by_cases hm : Even m
  · obtain ⟨k, hk⟩ := hm
    have e : m + 2 = 2 * k + 2 := by omega
    rw [e, gTrav_even_re]
    rw [e] at hz0 hzle
    have habs : |4 * (-(q ^ 2)) ^ (k + 1)| = 4 * q ^ (2 * k + 2) := by
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg q), ← pow_mul,
        show 2 * (k + 1) = 2 * k + 2 by ring]
      norm_num
    have hx0 : 4 * (-(q ^ 2)) ^ (k + 1) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at habs
      linarith
    obtain ⟨b1, b2⟩ := FneR_bounds hx0 (by rw [habs]; exact hzle)
    refine ⟨b1, lt_of_lt_of_eq b2 ?_⟩
    rw [← (show Even 4 by decide).pow_abs, habs]
  · rw [gTrav_odd_re q m hm]
    exact PhineIR_bounds hz0 hzle

/-- **The tail of the repeated returns** (`J ≥ 1`):
`0 < 𝒩 - Σ_{j ≤ J} 𝒩_j < Σ_{j > J} 256^{1-j}/11 = (256/2805) 256^{-J}`. -/
theorem repeatedReturns_tail (e : ZMod 2) (J : ℕ) (hJ : 1 ≤ J) :
    0 < repeatedReturns e - ∑ j ∈ Finset.range (J + 1), (gTrav (Real.sqrt overlap / 4) j).re ∧
    repeatedReturns e - ∑ j ∈ Finset.range (J + 1), (gTrav (Real.sqrt overlap / 4) j).re <
      256 / 2805 * (1 / 256) ^ J := by
  set q := Real.sqrt overlap / 4 with hq
  have hq0 : 0 < q := by
    rw [hq]
    have := Real.sqrt_pos.2 overlap_pos
    positivity
  have hq1 : q ≤ 1 / 4 := by
    rw [hq]
    have : Real.sqrt overlap ≤ 1 := Real.sqrt_le_one.2 overlap_le_one
    linarith
  have hg : HasSum (fun j => (gTrav q j).re) (repeatedReturns e) := by
    rw [repeatedReturns, ← hq]
    exact Complex.hasSum_re (hasSum_gTrav e hq0.le hq1)
  have htail := (hasSum_nat_add_iff' (J + 1)).mpr hg
  have hb : ∀ n : ℕ, 0 < (gTrav q (n + (J + 1))).re ∧
      (gTrav q (n + (J + 1))).re < 1 / 11 * (1 / 256) ^ J * (1 / 256) ^ n := by
    intro n
    obtain ⟨m, hm⟩ : ∃ m, n + (J + 1) = m + 2 := ⟨n + J - 1, by omega⟩
    rw [hm]
    obtain ⟨b1, b2⟩ := gTrav_bounds hq0 hq1 m
    refine ⟨b1, lt_of_lt_of_le b2 ?_⟩
    have hqm : q ^ (m + 2) ≤ (1 / 4 : ℝ) ^ (m + 2) := pow_le_pow_left₀ hq0.le hq1 (m + 2)
    have h4 : (4 * q ^ (m + 2)) ^ 4 ≤ (4 * (1 / 4 : ℝ) ^ (m + 2)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hval : (4 * (1 / 4 : ℝ) ^ (m + 2)) ^ 4 / 11 = 1 / 11 * (1 / 256) ^ J * (1 / 256) ^ n := by
      have hmn : m + 2 = n + J + 1 := by omega
      have e1 : (1 / 256 : ℝ) = (1 / 4) ^ 4 := by norm_num
      rw [hmn, e1, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul]
      have e2 : (n + J + 1) * 4 = 4 * J + 4 * n + 4 := by ring
      rw [e2, pow_add, pow_add]
      ring
    rw [← hval]
    exact div_le_div_of_nonneg_right h4 (by norm_num)
  have hgeo : HasSum (fun n : ℕ => 1 / 11 * (1 / 256 : ℝ) ^ J * (1 / 256) ^ n)
      (1 / 11 * (1 / 256) ^ J * (1 - 1 / 256)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine ⟨?_, ?_⟩
  · exact hasSum_lt (f := fun _ => (0 : ℝ)) (fun n => (hb n).1.le) (hb 0).1 hasSum_zero htail
  · have h := hasSum_lt (fun n => (hb n).2.le) (hb 0).2 htail hgeo
    have hv : (1 / 11 : ℝ) * (1 / 256) ^ J * (1 - 1 / 256)⁻¹ = 256 / 2805 * (1 / 256) ^ J := by
      rw [show ((1 : ℝ) - 1 / 256)⁻¹ = 256 / 255 by norm_num]
      ring
    rw [hv] at h
    exact h

/-- At `J = 8` the error in `𝒩` is below `6 × 10⁻²¹`; in general `(256/2805) 256^{-J} < 256^{-J}/10`. -/
theorem tail_numbers (J : ℕ) :
    (256 / 2805 : ℝ) * (1 / 256) ^ J < (1 / 256) ^ J / 10 ∧
      (256 / 2805 : ℝ) * (1 / 256) ^ 8 < 6e-21 := by
  refine ⟨?_, by norm_num⟩
  have : (0 : ℝ) < (1 / 256) ^ J := by positivity
  nlinarith

/-! ## The source's own history -/

/-- The source arrivals of a turn along `h`: the five arrivals at the origin and the arrival
at the other end of the edge `{o, h̄}`. A *retained turn* starts at another arrival. -/
def Retained (h : Fin 5) (τ : RestEnergy.Turn) : Prop :=
  ¬ (τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = g h ∧ τ.1.1.2 = h))

instance (h : Fin 5) : DecidablePred (Retained h) := fun τ => by
  unfold Retained
  infer_instance

/-- The retained turns. -/
def retainedTurns (h : Fin 5) : Finset RestEnergy.Turn := Finset.univ.filter (Retained h)

/-- **The counts on the turns**: `M = 296` retained turns, `M_h = 60` of them along `h`,
`59` along each other line; `64` turns along each line on the full chain of `320`. -/
theorem retainedTurns_counts : ∀ h : Fin 5, (retainedTurns h).card = 296 ∧
    ((retainedTurns h).filter fun τ => τ.1.2 = h).card = 60 ∧
    ∀ s : Fin 5, s ≠ h → ((retainedTurns h).filter fun τ => τ.1.2 = s).card = 59 := by
  decide +kernel

theorem card_turns_along : ∀ s : Fin 5,
    (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.2 = s).card = 64 := by
  decide +kernel

theorem card_retainedTurns (h : Fin 5) : (retainedTurns h).card = 296 := (retainedTurns_counts h).1

/-- `M = 5 M_k + 1`. -/
theorem retained_relation : (296 : ℕ) = 5 * 59 + 1 := by norm_num

/-- **The interval to the next detecting turn (Kac).** Between two occurrences of a turn `α` the walk
meets every other turn once on average (`RestEnergy.mean_visits_eq_one`); counting the retained turns
met in the interval, the last occurrence of `α` included, gives `M = 296`: the mean return time of the
chain traced on the retained turns. -/
theorem mean_retained_return (h : Fin 5) (α : RestEnergy.Turn) (v : RestEnergy.Turn → ℚ)
    (hv : ∀ τ, τ ≠ α → v τ = RestEnergy.turnWalk τ α +
      ∑ σ ∈ Finset.univ.erase α, RestEnergy.turnWalk τ σ * v σ) :
    ∑ τ ∈ retainedTurns h, (if τ = α then 1 else v τ) = 296 := by
  have h1 := RestEnergy.mean_visits_eq_one α v hv
  have hall : ∀ τ ∈ retainedTurns h, (if τ = α then (1 : ℚ) else v τ) = 1 := by
    intro τ _
    by_cases hτ : τ = α
    · rw [ite_eq_left hτ]
    · rw [ite_eq_right hτ, h1 τ hτ]
  rw [Finset.sum_congr rfl hall]
  simp [card_retainedTurns]

/-- The source in its two roles, the detecting end and its own history, joined by the round trip `b`:
the matrix `[[1, b], [b, D]]`. -/
def historyMatrix (b D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, b; b, D]

/-- **Eliminating the history** gives the inverse response at the detecting turn:
`[M⁻¹]₁₁ = D/(D - b²) = 𝒮⁻¹`, `𝒮 = 1 - b²/D`. -/
theorem historyMatrix_inv (b D : ℝ) (hD : D ≠ 0) (hS : D - b ^ 2 ≠ 0) :
    (historyMatrix b D)⁻¹ 0 0 = D / (D - b ^ 2) ∧ D / (D - b ^ 2) = (1 - b ^ 2 / D)⁻¹ := by
  have hinv : (historyMatrix b D)⁻¹ = (1 / (D - b ^ 2)) • !![D, -b; -b, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [historyMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> (try field_simp) <;> ring
  refine ⟨?_, ?_⟩
  · rw [hinv, Matrix.smul_apply, smul_eq_mul]
    show 1 / (D - b ^ 2) * D = D / (D - b ^ 2)
    ring
  · rw [one_sub_div hD, inv_div]

/-- The source's own history: the departure at zero, the interval to the next detecting turn (`M = 296`
on average), and the powers of its recorded first return: `D = 1 + M + 𝒩`. -/
noncomputable def historyLength (e : ZMod 2) : ℝ := 1 + 296 + repeatedReturns e

/-- The round trip from the detecting end to its history, `b = √(ν H)`. -/
noncomputable def roundTrip : ℝ := Real.sqrt ((stepWeight : ℝ) * overlap)

/-- The recurrence weight `δ = 1 - 𝒮`, `𝒮 = 1 - b²/D`. -/
noncomputable def recurrenceWeight (e : ZMod 2) : ℝ := 1 - (1 - roundTrip ^ 2 / historyLength e)

theorem stepWeight_pos : (0 : ℝ) < stepWeight := by
  rw [stepWeight]
  norm_num

theorem roundTrip_sq : roundTrip ^ 2 = (stepWeight : ℝ) * overlap :=
  Real.sq_sqrt (mul_nonneg stepWeight_pos.le overlap_pos.le)

theorem historyLength_gt (e : ZMod 2) : 297 < historyLength e := by
  have := (repeatedReturns_enclosure e).1
  rw [historyLength]
  linarith

theorem recurrenceWeight_eq (e : ZMod 2) :
    recurrenceWeight e = (stepWeight : ℝ) * overlap / historyLength e := by
  rw [recurrenceWeight, roundTrip_sq]
  ring

/-- **The recurrence weight**: `(1 - δ)(1 + M + 𝒩) = 1 + M + 𝒩 - ν H`. -/
theorem one_sub_recurrenceWeight (e : ZMod 2) :
    (1 - recurrenceWeight e) * historyLength e = historyLength e - (stepWeight : ℝ) * overlap := by
  have hD : historyLength e ≠ 0 := (by linarith [historyLength_gt e] : (0 : ℝ) < historyLength e).ne'
  rw [recurrenceWeight_eq, sub_mul, one_mul, div_mul_cancel₀ _ hD]

/-- `0 < δ < 9/(4000 · 297) < 10⁻⁵`, since `𝒩 > 0` and `0 < H < 1`. -/
theorem recurrenceWeight_bounds (e : ZMod 2) :
    0 < recurrenceWeight e ∧ recurrenceWeight e < 9 / (4000 * 297) ∧
      (9 / (4000 * 297) : ℝ) < 1 / 100000 := by
  have hD := historyLength_gt e
  have hH0 := overlap_pos
  have hH1 := overlap_lt_one
  have hν : (stepWeight : ℝ) = 9 / 4000 := by rw [stepWeight]; norm_num
  rw [recurrenceWeight_eq, hν]
  refine ⟨div_pos (mul_pos (by norm_num) hH0) (by linarith), ?_, by norm_num⟩
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- **`c₂ = Σ_{j ≥ 0} δ^j = 1/(1 - δ)`.** -/
theorem hasSum_recurrence (e : ZMod 2) :
    HasSum (fun j : ℕ => recurrenceWeight e ^ j) (1 / (1 - recurrenceWeight e)) := by
  obtain ⟨h0, h1, h2⟩ := recurrenceWeight_bounds e
  rw [one_div]
  exact hasSum_geometric_of_lt_one h0.le (by linarith)

/-- `1/(1 - δ) = D/(D - ν H)`: the argument `c` of the library's `strengthTwo`. -/
theorem recurrenceFactor_eq (e : ZMod 2) :
    1 / (1 - recurrenceWeight e) =
      (1 + 296 + repeatedReturns e) / (1 + 296 + repeatedReturns e - (stepWeight : ℝ) * overlap) := by
  have hD := historyLength_gt e
  have hb := (recurrenceWeight_bounds e).2.1
  have h1 : 1 - recurrenceWeight e ≠ 0 := by
    have := (recurrenceWeight_bounds e).2.2
    intro h
    linarith
  have hDb : historyLength e - (stepWeight : ℝ) * overlap ≠ 0 := by
    rw [← one_sub_recurrenceWeight]
    exact mul_ne_zero h1 (by linarith)
  rw [← historyLength, div_eq_div_iff h1 hDb, one_mul]
  linarith [one_sub_recurrenceWeight e]

/-- `1.00000757363002 < 1/(1 - δ) < 1.00000757363003`. -/
theorem recurrenceFactor_enclosure (e : ZMod 2) :
    (1.00000757363002 : ℝ) < 1 / (1 - recurrenceWeight e) ∧
      1 / (1 - recurrenceWeight e) < 1.00000757363003 := by
  obtain ⟨hH1, hH2⟩ := overlap_enclosure
  obtain ⟨hN1, hN2⟩ := repeatedReturns_enclosure e
  have hν : (stepWeight : ℝ) = 9 / 4000 := by rw [stepWeight]; norm_num
  rw [recurrenceWeight_eq, historyLength, hν]
  have hD : (0 : ℝ) < 1 + 296 + repeatedReturns e := by linarith
  rw [show (0.99997104932 : ℝ) = 99997104932 / 100000000000 by norm_num] at hH1
  rw [show (0.99997104934 : ℝ) = 99997104934 / 100000000000 by norm_num] at hH2
  rw [show (0.07708116811 : ℝ) = 7708116811 / 100000000000 by norm_num] at hN1
  rw [show (0.07708116812 : ℝ) = 7708116812 / 100000000000 by norm_num] at hN2
  have hδ1 : 9 / 4000 * overlap / (1 + 296 + repeatedReturns e) <
      7573572663931 / 1000000000000000000 := by
    rw [div_lt_iff₀ hD]
    linarith
  have hδ2 : (7573572663778 / 1000000000000000000 : ℝ) <
      9 / 4000 * overlap / (1 + 296 + repeatedReturns e) := by
    rw [lt_div_iff₀ hD]
    linarith
  generalize 9 / 4000 * overlap / (1 + 296 + repeatedReturns e) = δ at hδ1 hδ2 ⊢
  have hpos : 0 < 1 - δ := by linarith
  rw [show (1.00000757363002 : ℝ) = 100000757363002 / 100000000000000 by norm_num,
    show (1.00000757363003 : ℝ) = 100000757363003 / 100000000000000 by norm_num]
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

/-- `1/g₂ = (3700/27)(1 - δ)`. -/
theorem inverse_strengthTwo (e : ZMod 2) :
    (Strengths.strengthTwo e)⁻¹ = 3700 / 27 * (1 - recurrenceWeight e) := by
  rw [Strengths.strengthTwo_eq, inv_inv, inverseStrength, recurrenceWeight_eq, historyLength]
  norm_num

end

section

open Problem.Graph
open ClosedDescription.RepeatedReturns

/-! ## The unmarked frame: the occupation before return -/

/-- **Maximum principle.** If `w = 0` on the five arrivals at the origin and `w x = (1/4) Σ_y B x y w y`
at every other arrival, then `w ≤ 0`: every arrival reaches every arrival (`Problem.Fixed.reach_all`). -/
theorem harmonic_le_zero (w : Flag → ℝ) (hY : ∀ x : Flag, x.1 = vEmpty → w x = 0)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → w x = (1 / 4) * ∑ y, (B x y : ℝ) * w y) : ∀ x, w x ≤ 0 := by
  obtain ⟨x0, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ w ⟨((vEmpty, 0) : Flag), Finset.mem_univ _⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨x1, hx1⟩ := hcon
  have hpos : 0 < w x0 := lt_of_lt_of_le hx1 (hmax x1 (Finset.mem_univ _))
  have hrow : ∀ x : Flag, ∑ y, (B x y : ℝ) = 4 := fun x => by exact_mod_cast row_sums x
  have hclosed : ∀ (x : Flag) (t : Fin 5), t ≠ x.2 → w x = w x0 → w (step x.1 x.2, t) = w x0 := by
    intro x t ht hx
    have hxE : x.1 ≠ vEmpty := by
      intro h0
      rw [hY x h0] at hx
      linarith
    have hx' := hE x hxE
    have e1 : ∑ y, (B x y : ℝ) * (w x0 - w y) =
        w x0 * ∑ y, (B x y : ℝ) - ∑ y, (B x y : ℝ) * w y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    have hterm : ∑ y, (B x y : ℝ) * (w x0 - w y) = 0 := by
      rw [e1, hrow x]
      linarith
    have hnn : ∀ y ∈ Finset.univ, 0 ≤ (B x y : ℝ) * (w x0 - w y) := fun y _ =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hmax y (Finset.mem_univ _)))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hterm (step x.1 x.2, t) (Finset.mem_univ _)
    rw [Problem.Fixed.B_succ x t ht, Nat.cast_one, one_mul] at hz
    linarith
  have hall := Problem.Fixed.reach_all (fun x => w x = w x0) hclosed x0 rfl
  have h0 := hall (vEmpty, 0)
  rw [hY (vEmpty, 0) rfl] at h0
  linarith

/-- **The occupation before return.** Started uniformly on the five arrivals at the origin, the mean
number of visits to each arrival before the next arrival at the origin obeys `m_Y = 1_Y/5` and
`(1 - P_EE) m_E = P_EY m_Y`, `P = B/4`; every arrival reaches the origin, so the solution is unique:
`m = 1/5` on every arrival. -/
theorem occupation_eq (m : Flag → ℝ) (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    ∀ x, m x = 1 / 5 := by
  have hrow : ∀ x : Flag, ∑ y, (B x y : ℝ) = 4 := fun x => by exact_mod_cast row_sums x
  have hw : ∀ x : Flag, x.1 ≠ vEmpty →
      m x - 1 / 5 = (1 / 4) * ∑ y, (B x y : ℝ) * (m y - 1 / 5) := by
    intro x hx
    have e : ∑ y, (B x y : ℝ) * (m y - 1 / 5) =
        ∑ y, (B x y : ℝ) * m y - (1 / 5) * ∑ y, (B x y : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [e, hrow x]
    have := hE x hx
    linarith
  have h1 := harmonic_le_zero (fun x => m x - 1 / 5) (fun x hx => by simp [hY x hx]) hw
  have h2 := harmonic_le_zero (fun x => -(m x - 1 / 5)) (fun x hx => by simp [hY x hx])
    (fun x hx => by
      show -(m x - 1 / 5) = 1 / 4 * ∑ y, (B x y : ℝ) * -(m y - 1 / 5)
      rw [hw x hx]
      simp only [mul_neg, Finset.sum_neg_distrib])
  intro x
  have a := h1 x
  have b := h2 x
  linarith

/-- The mean occupation of a turn before return: the occupation of its arrival times the step `1/4`. -/
noncomputable def turnOccupation (m : Flag → ℝ) (τ : RestEnergy.Turn) : ℝ := (1 / 4) * m τ.1.1

theorem turnOccupation_eq (m : Flag → ℝ) (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) (τ : RestEnergy.Turn) :
    turnOccupation m τ = 1 / 20 := by
  rw [turnOccupation, occupation_eq m hY hE]
  norm_num

/-- The marked turns `T_h`: the `M_h = 60` retained departures along `h`. -/
def markedTurns (h : Fin 5) : Finset RestEnergy.Turn := (retainedTurns h).filter fun τ => τ.1.2 = h

theorem card_markedTurns (h : Fin 5) : (markedTurns h).card = 60 := (retainedTurns_counts h).2.1

/-- **Steps per return (Kac).** The `320` turns give `320/20 = N = 16` steps per return, the `60`
marked turns `60/20 = 3` marked steps. -/
theorem occupation_sums (h : Fin 5) (m : Flag → ℝ) (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    ∑ τ, turnOccupation m τ = 16 ∧ ∑ τ ∈ markedTurns h, turnOccupation m τ = 3 := by
  simp only [turnOccupation_eq m hY hE]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, RestEnergy.card_turn, card_markedTurns]
  norm_num

/-- **The ratio of the fractions of a line on the two chains**: for `s ≠ h`, its share among the
retained turns (the traced chain, `M_s/M = 59/296`) over its share among all the turns (the full chain,
`64/320`): `Υ = 295/296 = 5 M_k/M`. -/
theorem upsilon (h s : Fin 5) (hs : s ≠ h) :
    (((retainedTurns h).filter fun τ => τ.1.2 = s).card : ℚ) / (retainedTurns h).card /
      (((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.2 = s).card : ℚ) /
        Fintype.card RestEnergy.Turn) = 295 / 296 := by
  rw [(retainedTurns_counts h).2.2 s hs, card_retainedTurns, card_turns_along, RestEnergy.card_turn]
  norm_num

/-- **A mark on a chain with a uniform Cesàro limit.** With `Π = 1 1ᵀ/m`, `Π D_T Π = (|T|/m) Π`,
entry by entry. -/
theorem cesaro_mark {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) (i j : ι) :
    ((Matrix.of fun _ _ : ι => (1 : ℚ) / Fintype.card ι) *
        Matrix.diagonal (fun k => if k ∈ T then (1 : ℚ) else 0) *
        (Matrix.of fun _ _ : ι => (1 : ℚ) / Fintype.card ι)) i j =
      (T.card : ℚ) / Fintype.card ι * (1 / Fintype.card ι) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.of_apply]
  have e : ∀ k, 1 / (Fintype.card ι : ℚ) * (if k ∈ T then 1 else 0) * (1 / Fintype.card ι) =
      if k ∈ T then 1 / (Fintype.card ι : ℚ) * (1 / Fintype.card ι) else 0 := by
    intro k
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## What passes of the whole frame: `ℓ` -/

/-- The transmission of a turn on each line of the retained volume: `2/5`, times `Υ = 295/296` on a
marked turn. -/
noncomputable def turnTransmission (h : Fin 5) (τ : RestEnergy.Turn) : ℝ :=
  2 / 5 * (if τ ∈ markedTurns h then 295 / 296 else 1)

/-- `A(a) = det_{V_C} ((2/5) Υ^{[a ∈ T_h]} 1₃)`: the transmission of the oriented volume of the three
lines. -/
noncomputable def turnVolume (h : Fin 5) (τ : RestEnergy.Turn) : ℝ :=
  (turnTransmission h τ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det

theorem turnVolume_eq (h : Fin 5) (τ : RestEnergy.Turn) : turnVolume h τ = turnTransmission h τ ^ 3 := by
  rw [turnVolume, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

set_option maxRecDepth 20000 in
theorem log_turnVolume (h : Fin 5) (τ : RestEnergy.Turn) :
    Real.log (turnVolume h τ) =
      3 * Real.log (2 / 5) + 3 * (if τ ∈ markedTurns h then Real.log (295 / 296) else 0) := by
  have e3 : Real.log (turnTransmission h τ ^ 3) = 3 * Real.log (turnTransmission h τ) := by
    rw [Real.log_pow]
    norm_num
  rw [turnVolume_eq, e3, turnTransmission]
  by_cases hτ : τ ∈ markedTurns h
  · rw [ite_eq_left hτ, ite_eq_left hτ,
      Real.log_mul (show (2 / 5 : ℝ) ≠ 0 by norm_num) (show (295 / 296 : ℝ) ≠ 0 by norm_num)]
    ring
  · rw [ite_eq_right hτ, ite_eq_right hτ, mul_one]
    ring

/-- **The mean log transmission per return**: `ℓ = E Σ_{a ∈ w} ln A(a) = Σ_a m_a ln A(a)`, the turns
weighted by their occupation before return. -/
noncomputable def meanLogTransmission (h : Fin 5) (m : Flag → ℝ) : ℝ :=
  ∑ τ : RestEnergy.Turn, turnOccupation m τ * Real.log (turnVolume h τ)

/-- **`ℓ = 3N [ln(2/5) + (M_h/320) ln(5 M_k/M)] = 48 ln(2/5) + 9 ln(295/296)`.** -/
theorem meanLogTransmission_eq (h : Fin 5) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    meanLogTransmission h m = 48 * Real.log (2 / 5) + 9 * Real.log (295 / 296) := by
  have hterm : ∀ τ : RestEnergy.Turn, turnOccupation m τ * Real.log (turnVolume h τ) =
      3 / 20 * Real.log (2 / 5) +
        (if τ ∈ markedTurns h then 3 / 20 * Real.log (295 / 296) else 0) := by
    intro τ
    rw [turnOccupation_eq m hY hE, log_turnVolume]
    split_ifs <;> ring
  unfold meanLogTransmission
  rw [Finset.sum_congr rfl (fun τ _ => hterm τ), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, RestEnergy.card_turn, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    card_markedTurns, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **What passes of the whole frame**: `a₀ = e^ℓ = (2/5)^48 (295/296)^9`, the library's
`framePassage`. -/
theorem exp_meanLogTransmission (h : Fin 5) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    Real.exp (meanLogTransmission h m) = Strengths.framePassage := by
  have e1 : (48 : ℝ) * Real.log (2 / 5) = Real.log ((2 / 5) ^ 48) := by
    rw [Real.log_pow]
    norm_num
  have e2 : (9 : ℝ) * Real.log (295 / 296) = Real.log ((295 / 296) ^ 9) := by
    rw [Real.log_pow]
    norm_num
  rw [meanLogTransmission_eq h m hY hE, e1, e2, Real.exp_add,
    Real.exp_log (show (0 : ℝ) < (2 / 5) ^ 48 by positivity),
    Real.exp_log (show (0 : ℝ) < (295 / 296) ^ 9 by positivity), Strengths.framePassage]

/-- The occupation `1/5` itself satisfies the equations: the scope is not empty. -/
theorem occupation_exists :
    (∀ x : Flag, x.1 = vEmpty → (fun _ : Flag => (1 / 5 : ℝ)) x = 1 / 5) ∧
      ∀ x : Flag, x.1 ≠ vEmpty →
        (fun _ : Flag => (1 / 5 : ℝ)) x = (1 / 4) * ∑ y, (B x y : ℝ) * (fun _ : Flag => (1 / 5 : ℝ)) y := by
  refine ⟨fun _ _ => rfl, fun x _ => ?_⟩
  have hrow : ∑ y, (B x y : ℝ) = 4 := by exact_mod_cast row_sums x
  simp only
  rw [← Finset.sum_mul, hrow]
  norm_num

/-! ## What stays and what passes at a junction -/

/-- **A junction of `m ≥ 2` lines.** Every scattering of the lines that commutes with their
permutations, is unitary, squares to a multiple of `1` and is not itself one, is a phase times `2J/m - 1`
(`Problem.Tables.P6a_reflection`): of each line `|1 - 2/m|` stays and `2/m` passes to each other line. -/
theorem junction_moduli {m : ℕ} (hm : 2 ≤ m) (Ξ : Matrix (Fin m) (Fin m) ℂ)
    (hc : Problem.Tables.CommutesPerm Ξ) (hu : Ξ.conjTranspose * Ξ = 1)
    (hs : Problem.Tables.IsScalar (Ξ * Ξ)) (hns : ¬ Problem.Tables.IsScalar Ξ) :
    (∀ t, ‖Ξ t t‖ = |1 - 2 / (m : ℝ)|) ∧ ∀ s t, s ≠ t → ‖Ξ s t‖ = 2 / m := by
  obtain ⟨φ, hΞ⟩ := Problem.Tables.P6a_reflection hm Ξ hc hu hs hns
  have hph : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · have hd : Ξ t t = Complex.exp ((φ : ℂ) * Complex.I) * (((2 / (m : ℝ) - 1 : ℝ)) : ℂ) := by
      rw [hΞ]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Problem.Tables.ones,
        smul_eq_mul]
      push_cast
      ring
    rw [hd, norm_mul, hph, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  · have ho : Ξ s t = Complex.exp ((φ : ℂ) * Complex.I) * (((2 / (m : ℝ) : ℝ)) : ℂ) := by
      rw [hΞ]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hst, Problem.Tables.ones,
        smul_eq_mul]
      push_cast
      ring
    rw [ho, norm_mul, hph, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by norm_num) hm0)]

/-- **A single line**: every unitary of order one has modulus one: `a(1) = 1`. -/
theorem single_line (Ξ : Matrix (Fin 1) (Fin 1) ℂ) (hu : Ξ.conjTranspose * Ξ = 1) : ‖Ξ 0 0‖ = 1 := by
  have h := congrFun (congrFun hu 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 : (Complex.normSq (Ξ 0 0) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]
    exact h
  have h3 : Complex.normSq (Ξ 0 0) = 1 := by exact_mod_cast h2
  rw [Complex.norm_def, h3, Real.sqrt_one]

/-- The return modulus at a junction, `a(m) = |m - 1 + e^{iδ}|/m`, at the phase `δ = π` of the reflection:
`|1 - 2/m|`. -/
theorem junction_at_pi (m : ℕ) (hm : 1 ≤ m) :
    ‖((m : ℂ) - 1 + Complex.exp (Real.pi * Complex.I)) / m‖ = |1 - 2 / (m : ℝ)| := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have e : ((m : ℂ) - 1 + Complex.exp (Real.pi * Complex.I)) / m = (((1 - 2 / (m : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.exp_pi_mul_I, div_eq_iff hm0]
    push_cast
    rw [sub_mul, div_mul_cancel₀ _ hm0, one_mul]
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]

/-- The values `a(1) = 1`, `a(5) = 3/5`, `a(3) = 1/3`, and the passage `2/5` to each other line of
five. -/
theorem junction_values : |1 - 2 / (1 : ℝ)| = 1 ∧ |1 - 2 / (5 : ℝ)| = 3 / 5 ∧
    |1 - 2 / (3 : ℝ)| = 1 / 3 ∧ (2 : ℝ) / 5 = 2 / 5 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · norm_num
  · rw [abs_of_pos (by norm_num)]
    norm_num
  · rw [abs_of_pos (by norm_num)]
    norm_num

end

section

open Problem.Graph
open ClosedDescription.RepeatedReturns
open scoped Kronecker

/-! ## The two among `n` alike: the endpoint trace -/

/-- The effect "the two recorded labels are equal", on `n` labels at each end: `Π₊ = Σ_p |pp⟩⟨pp|`. -/
def equalLabels (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.diagonal fun p => if p.1 = p.2 then 1 else 0

/-- The effect "the two recorded labels differ": `Π₋ = 1 - Π₊`. -/
def unequalLabels (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := 1 - equalLabels n

/-- An unresolved end with the return modulus `a` among `n` equivalent labels: `T = (a/n) 1`. -/
noncomputable def endState (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ := (a / n) • 1

/-- The endpoint trace `Tr[Π (T ⊗ T)]` of two independent ends. -/
noncomputable def endpointTrace (n : ℕ) (P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a : ℝ) : ℝ :=
  (P * (endState n a ⊗ₖ endState n a)).trace

theorem kron_endState (n : ℕ) (a : ℝ) :
    endState n a ⊗ₖ endState n a = (a / n) ^ 2 • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) := by
  rw [endState, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, ← sq]

/-- **`Tr[Π (T ⊗ T)] = a² Tr Π/n²`**: the endpoint weight is the squared return modulus times the
fraction of the joint labels that the effect accepts. -/
theorem endpointTrace_eq (n : ℕ) (P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a : ℝ) :
    endpointTrace n P a = a ^ 2 * (P.trace / (n : ℝ) ^ 2) := by
  rw [endpointTrace, kron_endState, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    div_pow]
  ring

theorem equalLabels_mul_self (n : ℕ) : equalLabels n * equalLabels n = equalLabels n := by
  rw [equalLabels, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  split_ifs <;> norm_num

/-- `Π₋` is a projector too. -/
theorem unequalLabels_mul_self (n : ℕ) : unequalLabels n * unequalLabels n = unequalLabels n := by
  have hP := equalLabels_mul_self n
  rw [unequalLabels, sub_mul, mul_sub, mul_sub, hP]
  simp

/-- `rank Π₊ = Tr Π₊ = n`: the equal labels among the `n²` ordered pairs. -/
theorem trace_equalLabels (n : ℕ) : (equalLabels n).trace = n := by
  have h : ∀ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) = 1 := fun i => by simp
  calc (equalLabels n).trace = ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) := by
        rw [equalLabels, Matrix.trace_diagonal, Fintype.sum_prod_type]
    _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl (fun i _ => h i)
    _ = n := by simp

/-- `rank Π₋ = Tr Π₋ = n² - n`. -/
theorem trace_unequalLabels (n : ℕ) : (unequalLabels n).trace = (n : ℝ) ^ 2 - n := by
  rw [unequalLabels, Matrix.trace_sub, trace_equalLabels, Matrix.trace_one, Fintype.card_prod,
    Fintype.card_fin]
  push_cast
  ring

/-- **The two among `n` alike**: `rank Π_d / n_d²` for the sole label (`d = 0`: `Π₀ = 1`, `n₀ = 1`),
different labels (`d = 1`: `Π₋`, `n₁ = 10`), the same label (`d = 2`: `Π₊`, `n₂ = 10`; `d = 3`: `Π₊`,
`n₃ = 8`): `1, 9/10, 1/10, 1/8`. -/
theorem labelFractions :
    (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ).trace / (1 : ℝ) ^ 2 = 1 ∧
    (unequalLabels 10).trace / (10 : ℝ) ^ 2 = 9 / 10 ∧
    (equalLabels 10).trace / (10 : ℝ) ^ 2 = 1 / 10 ∧
    (equalLabels 8).trace / (8 : ℝ) ^ 2 = 1 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_one]
    simp
  · rw [trace_unequalLabels]
    norm_num
  · rw [trace_equalLabels]
    norm_num
  · rw [trace_equalLabels]
    norm_num

/-- **The one form is the endpoint trace.** `sectorStrength t a (Tr Π/n²) c once k` is
`(s c Tr[Π (T ⊗ T)])^{1/k}`, `T = (a/n) 1`, with the share `s = t` of one record found once, or
`s = t²` of two independent records. -/
theorem sectorStrength_eq_endpointTrace (t a c : ℝ) (once : Bool) (k n : ℕ)
    (P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    Strengths.sectorStrength t a (P.trace / (n : ℝ) ^ 2) c once k =
      ((if once then t else t ^ 2) * c * endpointTrace n P a) ^ (1 / (k : ℝ)) := by
  rw [Strengths.sectorStrength, endpointTrace_eq]
  congr 1
  ring

/-- The two matchings of the endpoint and the path records in these terms: `a₂² · 1/10 = 9/250 = f` (the same destination at both
ends), `a₃² · 1/8 = 1/72 = g₃²`. -/
theorem matchings : (3 / 5 : ℝ) ^ 2 * (1 / 10) = (sameOutcome : ℝ) ∧
    (1 / 3 : ℝ) ^ 2 * (1 / 8) = 1 / 72 := by
  rw [sameOutcome_eq]
  norm_num

/-! ## The four strengths at derived arguments -/

/-- **No line set apart (`d = 0`).** What is found on the transitions: every transition can register,
`320/320`; what passes at the meeting: the whole frame, `e^ℓ` with `ℓ` the mean log transmission per
return; the sole label, `Tr 1/1²`; no recurrence factor; two independent ends (`t²`); the law holds the
fact. -/
theorem strengthZero_derived (h : Fin 5) (m : Flag → ℝ) (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    Strengths.strengthZero = Strengths.sectorStrength
      ((Fintype.card RestEnergy.Turn : ℝ) / Fintype.card RestEnergy.Turn)
      (Real.exp (meanLogTransmission h m))
      ((1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ).trace / (1 : ℝ) ^ 2) 1 false 1 := by
  have e1 : (Fintype.card RestEnergy.Turn : ℝ) / Fintype.card RestEnergy.Turn = 1 := by
    rw [RestEnergy.card_turn]
    norm_num
  rw [e1, exp_meanLogTransmission h m hY hE, labelFractions.1]
  rfl

/-- **The last line set apart (`d = 1`).** What is found on the transitions: each of the two independent
endpoint types has the share `1/M` of the retained transitions (`t² = 1/M²`); what stays at the meeting:
`a(1) = |1 - 2/1| = 1`, only `h` incident; different labels among ten, `Tr Π₋/10²`; the norm of one step
`W` (`hasSum_stepNorm`); the law holds the fact. -/
theorem strengthOne_derived (h : Fin 5) :
    Strengths.strengthOne = Strengths.sectorStrength (1 / ((retainedTurns h).card : ℝ))
      |1 - 2 / (1 : ℝ)| ((unequalLabels 10).trace / (10 : ℝ) ^ 2) Strengths.stepNorm false 1 := by
  have e1 : 1 / ((retainedTurns h).card : ℝ) = 1 / 296 := by
    rw [card_retainedTurns]
    norm_num
  rw [e1, junction_values.1, labelFractions.2.1]
  rfl

/-- **The last two lines set apart (`d = 2`).** What is found on the transitions: the `M_h` retained
transitions along `h` among the `M`, `60/296`; what stays at the meeting: `a(5) = |1 - 2/5| = 3/5`; the
same label among ten, `Tr Π₊/10²`; the source's own history, `[M⁻¹]₁₁` of the matrix of its two roles,
`D/(D - b²) = 1/(1 - δ)`; the law holds the fact. -/
theorem strengthTwo_derived (e : ZMod 2) (h : Fin 5) :
    Strengths.strengthTwo e = Strengths.sectorStrength
      ((((retainedTurns h).filter fun τ => τ.1.2 = h).card : ℝ) / (retainedTurns h).card)
      |1 - 2 / (5 : ℝ)| ((equalLabels 10).trace / (10 : ℝ) ^ 2)
      ((historyMatrix roundTrip (historyLength e))⁻¹ 0 0) true 1 := by
  have e1 : (((retainedTurns h).filter fun τ => τ.1.2 = h).card : ℝ) / (retainedTurns h).card =
      60 / 296 := by
    rw [(retainedTurns_counts h).2.1, card_retainedTurns]
    norm_num
  have hD := historyLength_gt e
  have hb : roundTrip ^ 2 < 1 := by
    rw [roundTrip_sq, show (stepWeight : ℝ) = 9 / 4000 by rw [stepWeight]; norm_num]
    nlinarith [overlap_lt_one, overlap_pos]
  have e4 : (historyMatrix roundTrip (historyLength e))⁻¹ 0 0 =
      (1 + 296 + repeatedReturns e) / (1 + 296 + repeatedReturns e - (stepWeight : ℝ) * overlap) := by
    rw [(historyMatrix_inv roundTrip (historyLength e) (ne_of_gt (by linarith))
      (ne_of_gt (by linarith))).1, roundTrip_sq, historyLength]
  rw [e1, junction_values.2.1, labelFractions.2.2.1, e4]
  rfl

/-- **The three other lines set apart (`d = 3`).** What is found on the transitions: the turn leaves
all `M` retained transitions unchanged, `M/M`; what stays at the meeting: `a(3) = |1 - 2/3| = 1/3`; the
same label among eight, `Tr Π₊/8²`; no recurrence factor; the law holds the amplitude (`k = 2`). -/
theorem strengthThree_derived (h : Fin 5) :
    Strengths.strengthThree = Strengths.sectorStrength
      (((retainedTurns h).card : ℝ) / (retainedTurns h).card) |1 - 2 / (3 : ℝ)|
      ((equalLabels 8).trace / (8 : ℝ) ^ 2) 1 true 2 := by
  have e1 : ((retainedTurns h).card : ℝ) / (retainedTurns h).card = 1 := by
    rw [card_retainedTurns]
    norm_num
  rw [e1, junction_values.2.2.1, labelFractions.2.2.2]
  rfl

/-- The pieces of one sector: what is found on the transitions, what stays or passes at the meeting,
the two among `n` alike, the source's own history; whether one record is found once; the exponent of
the law. -/
structure SectorPieces where
  found : ℝ
  stays : ℝ
  alike : ℝ
  history : ℝ
  once : Bool
  exponent : ℕ

/-- The strength of a sector from its pieces: the one form. -/
noncomputable def SectorPieces.strength (p : SectorPieces) : ℝ :=
  Strengths.sectorStrength p.found p.stays p.alike p.history p.once p.exponent

/-- **The derived pieces of the four sectors**, for the line `h` of the turn, the quotient `e` of the
words, and the occupation `m` before return. -/
noncomputable def derivedPieces (e : ZMod 2) (h : Fin 5) (m : Flag → ℝ) : Fin 4 → SectorPieces :=
  ![⟨(Fintype.card RestEnergy.Turn : ℝ) / Fintype.card RestEnergy.Turn,
      Real.exp (meanLogTransmission h m),
      (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ).trace / (1 : ℝ) ^ 2, 1, false, 1⟩,
    ⟨1 / ((retainedTurns h).card : ℝ), |1 - 2 / (1 : ℝ)|,
      (unequalLabels 10).trace / (10 : ℝ) ^ 2, Strengths.stepNorm, false, 1⟩,
    ⟨(((retainedTurns h).filter fun τ => τ.1.2 = h).card : ℝ) / (retainedTurns h).card,
      |1 - 2 / (5 : ℝ)|, (equalLabels 10).trace / (10 : ℝ) ^ 2,
      (historyMatrix roundTrip (historyLength e))⁻¹ 0 0, true, 1⟩,
    ⟨((retainedTurns h).card : ℝ) / (retainedTurns h).card, |1 - 2 / (3 : ℝ)|,
      (equalLabels 8).trace / (8 : ℝ) ^ 2, 1, true, 2⟩]

/-- **Each of the four strengths is the value of one form at derived arguments.** -/
theorem strengths_one_form (e : ZMod 2) (h : Fin 5) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    Strengths.strengthZero = (derivedPieces e h m 0).strength ∧
      Strengths.strengthOne = (derivedPieces e h m 1).strength ∧
      Strengths.strengthTwo e = (derivedPieces e h m 2).strength ∧
      Strengths.strengthThree = (derivedPieces e h m 3).strength :=
  ⟨strengthZero_derived h m hY hE, strengthOne_derived h, strengthTwo_derived e h,
    strengthThree_derived h⟩

end

section

open Problem.Graph
open scoped Matrix

/-! ## Propagation between distinct records: the finite steps -/

/-- **Opposite momentum transfers read the relative displacement**:
`e^{iQ·X_A} e^{-iQ·X_B} = e^{iQ·(X_A - X_B)}`. -/
theorem relative_endpoints {ι : Type*} [Fintype ι] (Q XA XB : ι → ℝ) :
    Complex.exp (Complex.I * ((Q ⬝ᵥ XA : ℝ) : ℂ)) * Complex.exp (-(Complex.I * ((Q ⬝ᵥ XB : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((Q ⬝ᵥ (XA - XB) : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, dotProduct_sub]
  congr 1
  push_cast
  ring

/-- **The phase of a path factors over its steps**:
`Π_{j < n} e^{-iQ·(x_{j+1} - x_j)} = e^{-iQ·(x_n - x_0)}`. -/
theorem path_phase {ι : Type*} [Fintype ι] (Q : ι → ℝ) (x : ℕ → ι → ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range n, Complex.exp (-(Complex.I * ((Q ⬝ᵥ (x (j + 1) - x j) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((Q ⬝ᵥ (x n - x 0) : ℝ) : ℂ))) := by
  rw [← Complex.exp_sum]
  congr 1
  have h : ∑ j ∈ Finset.range n, (Q ⬝ᵥ (x (j + 1) - x j)) = Q ⬝ᵥ (x n - x 0) := by
    simp only [dotProduct_sub]
    exact Finset.sum_range_sub (fun j => Q ⬝ᵥ x j) n
  rw [← h, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- The five step directions `v_t = e_t - (1/5) 1` in the plane `Σ x = 0` of `ℝ⁵` (a model of `ℝ⁴`). -/
noncomputable def stepDir (t : Fin 5) : Fin 5 → ℝ := fun k => (if k = t then 1 else 0) - 1 / 5

theorem dot_stepDir (t : Fin 5) (x : Fin 5 → ℝ) : stepDir t ⬝ᵥ x = x t - (1 / 5) * ∑ k, x k := by
  simp only [dotProduct, stepDir, Fin.sum_univ_five]
  fin_cases t <;> simp <;> ring

/-- **The step directions**: `v_s · v_t = δ_st - 1/5`, `Σ_t v_t = 0`. -/
theorem stepDir_gram (s t : Fin 5) : stepDir s ⬝ᵥ stepDir t = (if s = t then 1 else 0) - 1 / 5 := by
  rw [dot_stepDir]
  fin_cases s <;> fin_cases t <;> simp [stepDir, Fin.sum_univ_five] <;> norm_num

theorem stepDir_sum : ∑ t, stepDir t = 0 := by
  funext k
  simp only [Finset.sum_apply, Pi.zero_apply, stepDir, Fin.sum_univ_five]
  fin_cases k <;> simp <;> norm_num

/-- `Σ_t v_t v_tᵀ` is the identity on the plane of the directions. -/
theorem stepDir_complete (x : Fin 5 → ℝ) (hx : ∑ k, x k = 0) :
    ∑ t, (stepDir t ⬝ᵥ x) • stepDir t = x := by
  funext k
  simp only [dot_stepDir, hx, mul_zero, sub_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stepDir]
  rw [Fin.sum_univ_five] at hx
  simp only [Fin.sum_univ_five]
  fin_cases k <;> simp <;> linarith

/-- `Σ_{s,t} [p·(v_s - v_t)]² = 10 |p|²` on the plane of the directions. -/
theorem stepDir_spread (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) :
    ∑ s, ∑ t, (p ⬝ᵥ (stepDir s - stepDir t)) ^ 2 = 10 * (p ⬝ᵥ p) := by
  have e : ∀ s t, p ⬝ᵥ (stepDir s - stepDir t) = p s - p t := by
    intro s t
    rw [dotProduct_sub, dotProduct_comm, dot_stepDir, dotProduct_comm, dot_stepDir, hp]
    ring
  simp only [e]
  rw [Fin.sum_univ_five] at hp
  simp only [Fin.sum_univ_five, dotProduct]
  linear_combination (-2 * (p 0 + p 1 + p 2 + p 3 + p 4)) * hp

/-- The entries of `B` into an arrival `x` along the line `t`: one exactly when `t` is not the line of
`x` (the predecessor `(x △ g_x, t)`). -/
theorem B_sum_vtx : ∀ (x : Flag) (t : Fin 5), ∑ S : Vtx, B x (S, t) = if t = x.2 then 0 else 1 := by
  decide +kernel

/-- **On patterns constant in the sign set** the transfer acts on the lines alone:
`(B ψ)(S', s) = Σ_t φ(t) - φ(s)` for `ψ(S, t) = φ(t)`. -/
theorem B_lineConstant (φ : Fin 5 → ℂ) (x : Flag) :
    ∑ y : Flag, (B x y : ℂ) * φ y.2 = (∑ t, φ t) - φ x.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  have h : ∀ t : Fin 5, ∑ S : Vtx, (B x (S, t) : ℂ) * φ t = (if t = x.2 then 0 else 1) * φ t := by
    intro t
    rw [← Finset.sum_mul]
    congr 1
    have := B_sum_vtx x t
    rw [← Nat.cast_sum, this]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun t _ => h t)]
  have e : ∀ t : Fin 5, (if t = x.2 then (0 : ℂ) else 1) * φ t = φ t - (if t = x.2 then φ t else 0) := by
    intro t
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun t _ => e t), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

/-- **The two sheets on patterns constant in the sign set.** With `w_t` of modulus one,
`λ φ₀(t) = w_t (y₁ - φ₁(t))` and `λ φ₁(t) = w̄_t (y₀ - φ₀(t))`, `y_a = Σ_t φ_a(t)`, give
`(λ² - 1) φ₀(t) = λ w_t y₁ - y₀`, and summed `(λ² + 4) y₀ = λ Z y₁`, `(λ² + 4) y₁ = λ Z̄ y₀`,
`Z = Σ_t w_t`. -/
theorem twoSheet_eqs (lam : ℂ) (w φ0 φ1 : Fin 5 → ℂ) (hw : ∀ t, w t * star (w t) = 1)
    (h0 : ∀ t, lam * φ0 t = w t * (∑ s, φ1 s - φ1 t))
    (h1 : ∀ t, lam * φ1 t = star (w t) * (∑ s, φ0 s - φ0 t)) :
    (∀ t, (lam ^ 2 - 1) * φ0 t = lam * w t * ∑ s, φ1 s - ∑ s, φ0 s) ∧
      (lam ^ 2 + 4) * ∑ s, φ0 s = lam * (∑ t, w t) * ∑ s, φ1 s ∧
      (lam ^ 2 + 4) * ∑ s, φ1 s = lam * (∑ t, star (w t)) * ∑ s, φ0 s := by
  have p0 : ∀ t, (lam ^ 2 - 1) * φ0 t = lam * w t * ∑ s, φ1 s - ∑ s, φ0 s := by
    intro t
    linear_combination lam * h0 t - w t * h1 t - (∑ s, φ0 s - φ0 t) * hw t
  have hw' : ∀ t, star (w t) * w t = 1 := fun t => by rw [mul_comm]; exact hw t
  have p1 : ∀ t, (lam ^ 2 - 1) * φ1 t = lam * star (w t) * ∑ s, φ0 s - ∑ s, φ1 s := by
    intro t
    linear_combination lam * h1 t - star (w t) * h0 t - (∑ s, φ1 s - φ1 t) * hw' t
  refine ⟨p0, ?_, ?_⟩
  · have hs := Finset.sum_congr rfl (fun t (_ : t ∈ Finset.univ) => p0 t)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
    simp only [nsmul_eq_mul] at hs
    push_cast at hs
    linear_combination hs
  · have hs := Finset.sum_congr rfl (fun t (_ : t ∈ Finset.univ) => p1 t)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
    simp only [nsmul_eq_mul] at hs
    push_cast at hs
    linear_combination hs

/-- **The branch near four.** A nonzero solution of the two summed equations with a real `λ > 0`
satisfies `λ² - |Z| λ + 4 = 0`. -/
theorem twoSheet_branch (lam : ℝ) (hlam : 0 < lam) (Z y0 y1 : ℂ) (hy : y0 ≠ 0 ∨ y1 ≠ 0)
    (h0 : ((lam : ℂ) ^ 2 + 4) * y0 = lam * Z * y1) (h1 : ((lam : ℂ) ^ 2 + 4) * y1 = lam * star Z * y0) :
    lam ^ 2 - ‖Z‖ * lam + 4 = 0 := by
  have hZ : Z * star Z = (‖Z‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have key : (((lam ^ 2 + 4) ^ 2 : ℝ) : ℂ) = ((lam ^ 2 * ‖Z‖ ^ 2 : ℝ) : ℂ) := by
    rcases hy with hy | hy
    · have e2 : ((((lam ^ 2 + 4) ^ 2 : ℝ) : ℂ) - ((lam ^ 2 * ‖Z‖ ^ 2 : ℝ) : ℂ)) * y0 = 0 := by
        push_cast
        rw [← hZ]
        linear_combination ((lam : ℂ) ^ 2 + 4) * h0 + (lam : ℂ) * Z * h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right hy)
    · have e2 : ((((lam ^ 2 + 4) ^ 2 : ℝ) : ℂ) - ((lam ^ 2 * ‖Z‖ ^ 2 : ℝ) : ℂ)) * y1 = 0 := by
        push_cast
        rw [← hZ]
        linear_combination ((lam : ℂ) ^ 2 + 4) * h1 + (lam : ℂ) * star Z * h0
      exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right hy)
  have keyR : (lam ^ 2 + 4) ^ 2 = lam ^ 2 * ‖Z‖ ^ 2 := by exact_mod_cast key
  have hpos : 0 ≤ lam * ‖Z‖ := mul_nonneg hlam.le (norm_nonneg Z)
  have hpos2 : 0 < lam ^ 2 + 4 := by positivity
  nlinarith [keyR, hpos, hpos2]

/-- **The branch through `λ = 4`**: the larger root `ρ(z) = (z + √(z² - 16))/2` of `λ² - zλ + 4 = 0`
is `4` at `z = 5`, and `dρ/dz = λ/(2λ - z) = 4/3` there. -/
theorem branch_root : ((5 : ℝ) + Real.sqrt (5 ^ 2 - 16)) / 2 = 4 ∧
    HasDerivAt (fun z : ℝ => (z + Real.sqrt (z ^ 2 - 16)) / 2) (4 / 3) 5 := by
  have hs : Real.sqrt ((5 : ℝ) ^ 2 - 16) = 3 := by
    rw [show (5 : ℝ) ^ 2 - 16 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [hs]; norm_num, ?_⟩
  have hinner : HasDerivAt (fun z : ℝ => z ^ 2 - 16) (2 * 5) 5 := by
    have h := (hasDerivAt_pow 2 (5 : ℝ)).sub_const 16
    convert h using 1
    norm_num
  have hsqrt := hinner.sqrt (by norm_num : (5 : ℝ) ^ 2 - 16 ≠ 0)
  have hsum := ((hasDerivAt_id' (5 : ℝ)).add hsqrt).div_const 2
  convert hsum using 1
  rw [hs]
  norm_num

/-- At zero momentum the transfer on the two sheets, `[[0, B], [B, 0]]`. -/
def twoSheets : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℕ := fun p q => if p.1 ≠ q.1 then B p.2 q.2 else 0

/-- **At zero momentum** `1` is a right and a left eigenvector of the two-sheet transfer with eigenvalue
`4`: the projector on the branch is `1 1ᵀ/160`. -/
theorem twoSheets_sums (p : Fin 2 × Flag) : ∑ q, twoSheets p q = 4 ∧ ∑ q, twoSheets q p = 4 := by
  obtain ⟨i, x⟩ := p
  constructor
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> simp [twoSheets, row_sums]
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> simp [twoSheets, column_sums]

theorem card_twoSheets : Fintype.card (Fin 2 × Flag) = 160 := by
  simp [Fintype.card_prod, card_vertices]

/-! ## The contact at small momentum -/

/-- `Σ_{j ≤ n} j² ≤ n³`. -/
theorem sum_sq_le_cube (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
  have h : ∀ j ∈ Finset.Icc 1 n, (j : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro j hj
    have hj' := (Finset.mem_Icc.1 hj).2
    have : (j : ℝ) ≤ n := by exact_mod_cast hj'
    exact pow_le_pow_left₀ (Nat.cast_nonneg j) this 2
  calc ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ 2 ≤ ∑ _j ∈ Finset.Icc 1 n, (n : ℝ) ^ 2 := Finset.sum_le_sum h
    _ = (n : ℝ) ^ 3 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-- **The contact on one return.** If the displacement of the `j`-th step is bounded by `c j`
(`|p · X_j| ≤ c j`), then `Σ_{j ≤ n} (1 - cos(p · X_j)) ≤ (c²/2) n³`. -/
theorem contact_word (y : ℕ → ℝ) (c : ℝ) (hy : ∀ j, |y j| ≤ c * j) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 - Real.cos (y j)) ≤ c ^ 2 / 2 * (n : ℝ) ^ 3 := by
  have h : ∀ j ∈ Finset.Icc 1 n, 1 - Real.cos (y j) ≤ c ^ 2 / 2 * (j : ℝ) ^ 2 := by
    intro j _
    have h1 := Real.one_sub_sq_div_two_le_cos (x := y j)
    have h2 : y j ^ 2 ≤ (c * j) ^ 2 := by
      rw [← sq_abs (y j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
    nlinarith
  calc ∑ j ∈ Finset.Icc 1 n, (1 - Real.cos (y j)) ≤ ∑ j ∈ Finset.Icc 1 n, c ^ 2 / 2 * (j : ℝ) ^ 2 :=
        Finset.sum_le_sum h
    _ = c ^ 2 / 2 * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ c ^ 2 / 2 * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (sum_sq_le_cube n) (by positivity)

/-- The constant of the contact: with `|X_j| ≤ 2εj/√5`, `c² = 4ε²|p|²/5`, and averaged over the first
returns with `Σ n³ f_n = 15493`: `(1/N)(c²/2) Σ n³ f_n = (15493/40) ε² |p|²`. -/
theorem contact_constant (ε p : ℝ) :
    1 / 16 * ((4 * ε ^ 2 * p ^ 2 / 5) / 2 * 15493) = 15493 / 40 * ε ^ 2 * p ^ 2 := by
  ring

end

section

open scoped Matrix Kronecker

/-! ## Endpoint factors -/

/-- The matrix unit `E_st` on the five step coordinates. -/
def unitE (s t : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j => if i = s ∧ j = t then 1 else 0

/-- `Σ_{t ≠ h} E_tt = 1 - E_hh`. -/
theorem sum_unitE_erase (h : Fin 5) : ∑ t ∈ Finset.univ.erase h, unitE t t = 1 - unitE h h := by
  rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ h)]
  ext i j
  simp only [Matrix.sum_apply, unitE, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Finset.sum_eq_zero (fun t _ => ite_eq_right (fun h' => hij (h'.1.trans h'.2.symm))),
      ite_eq_right hij]

/-- The three orthogonal generators of `R₁`: `E_kh - E_hk`, `i(E_hk + E_kh)`, `i(4E_hh - Σ_{t≠h} E_tt)`. -/
noncomputable def genR1 (h k : Fin 5) : Fin 3 → Matrix (Fin 5) (Fin 5) ℂ :=
  ![unitE k h - unitE h k, Complex.I • (unitE h k + unitE k h),
    Complex.I • ((4 : ℂ) • unitE h h - ∑ t ∈ Finset.univ.erase h, unitE t t)]

/-- The squared length of the displacement `X ε_h` and the trace norm `Tr(X† X) = Σ |X_ij|²`. -/
noncomputable def dispSq (X : Matrix (Fin 5) (Fin 5) ℂ) (h : Fin 5) : ℝ := ∑ i, Complex.normSq (X i h)
noncomputable def traceSq (X : Matrix (Fin 5) (Fin 5) ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)

theorem genR1_two (h k : Fin 5) :
    genR1 h k 2 = Complex.I • ((5 : ℂ) • unitE h h - 1) := by
  show Complex.I • ((4 : ℂ) • unitE h h - ∑ t ∈ Finset.univ.erase h, unitE t t) = _
  rw [sum_unitE_erase]
  congr 1
  rw [show (5 : ℂ) = 4 + 1 by norm_num, add_smul, one_smul]
  abel

/-- **The displacement spectrum on `R₁`**: `‖X ε_h‖²/Tr(X†X) = 1/2, 1/2, 16/20 = 4/5` for the three
generators. -/
theorem displacement_spectrum : ∀ h k : Fin 5, h ≠ k →
    dispSq (genR1 h k 0) h / traceSq (genR1 h k 0) = 1 / 2 ∧
    dispSq (genR1 h k 1) h / traceSq (genR1 h k 1) = 1 / 2 ∧
    dispSq (genR1 h k 2) h / traceSq (genR1 h k 2) = 4 / 5 := by
  intro h k hk
  rw [genR1_two]
  simp only [genR1, dispSq, traceSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  fin_cases h <;> fin_cases k <;> simp at hk <;>
    simp [unitE, Fin.sum_univ_five, Complex.normSq_apply, Matrix.one_apply] <;> norm_num

/-! ### Colour -/

/-- The colour generators `t_a = λ_a/2` (Gell-Mann), `Tr(t_a t_b) = δ_ab/2`. -/
noncomputable def colourGen : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ := ![
  !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0],
  !![0, -Complex.I / 2, 0; Complex.I / 2, 0, 0; 0, 0, 0],
  !![1 / 2, 0, 0; 0, -1 / 2, 0; 0, 0, 0],
  !![0, 0, 1 / 2; 0, 0, 0; 1 / 2, 0, 0],
  !![0, 0, -Complex.I / 2; 0, 0, 0; Complex.I / 2, 0, 0],
  !![0, 0, 0; 0, 0, 1 / 2; 0, 1 / 2, 0],
  !![0, 0, 0; 0, 0, -Complex.I / 2; 0, Complex.I / 2, 0],
  (1 / (2 * (Real.sqrt 3 : ℂ))) • !![1, 0, 0; 0, 1, 0; 0, 0, -2]]

/-- The weights of the eighth generator, `diag(1, 1, -2)`. -/
def weight8 : Fin 3 → ℂ := ![1, 1, -2]

theorem sqrt3_sq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The eighth generator enters the completeness relation with rational weights:
`(t₈)_ij (t₈)_lm = (1/12) w_i w_l δ_ij δ_lm`. -/
theorem colourGen7_mul (i j l m : Fin 3) :
    colourGen 7 i j * colourGen 7 l m =
      1 / 12 * ((if i = j then weight8 i else 0) * (if l = m then weight8 l else 0)) := by
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have h7 : ∀ a b : Fin 3, colourGen 7 a b = 1 / (2 * (Real.sqrt 3 : ℂ)) * (if a = b then weight8 a else 0) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [colourGen, weight8]
  rw [h7, h7]
  have e : 1 / (2 * (Real.sqrt 3 : ℂ)) * (1 / (2 * (Real.sqrt 3 : ℂ))) = 1 / 12 := by
    rw [div_mul_div_comm, one_mul, show (2 * (Real.sqrt 3 : ℂ)) * (2 * (Real.sqrt 3 : ℂ)) =
      4 * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) by ring, sqrt3_sq]
    norm_num
  linear_combination ((if i = j then weight8 i else 0) * (if l = m then weight8 l else 0)) * e

/-- **Completeness of `{√2 t_a, 1/√3}`**: `Σ_a (t_a)_ij (t_a)_lm = (1/2)(δ_im δ_jl - (1/3) δ_ij δ_lm)`. -/
theorem colour_completeness (i j l m : Fin 3) :
    ∑ a, colourGen a i j * colourGen a l m =
      1 / 2 * ((if i = m ∧ j = l then 1 else 0) - 1 / 3 * (if i = j ∧ l = m then 1 else 0)) := by
  rw [Fin.sum_univ_eight, colourGen7_mul]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [colourGen, weight8, Complex.ext_iff] <;> norm_num

/-- The colour contraction of a triplet and a conjugate triplet, `K = Σ_a t_a ⊗ (-t_aᵀ)`. -/
noncomputable def colourContraction : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ a, colourGen a ⊗ₖ (-(colourGen a).transpose)

/-- The projector on the singlet `Σ_j |j j̄⟩/√3`. -/
noncomputable def singletProj : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 / 3 else 0

/-- **The spectral resolution of the colour contraction**: `K = (1/6) 1 - (3/2) P₁`. -/
theorem colourContraction_eq : colourContraction = (1 / 6 : ℂ) • 1 - (3 / 2 : ℂ) • singletProj := by
  ext p q
  obtain ⟨i, l⟩ := p
  obtain ⟨j, m⟩ := q
  have hK : colourContraction (i, l) (j, m) = -(∑ a, colourGen a i j * colourGen a m l) := by
    simp only [colourContraction, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply,
      Matrix.transpose_apply, mul_neg, Finset.sum_neg_distrib]
  rw [hK, colour_completeness]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, singletProj, Matrix.of_apply,
    smul_eq_mul, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> norm_num

/-- **On the singlet `K = -4/3`, on the octet `K = 1/6`**: `P₁` is a projector, so `K` has these two
eigenvalues. -/
theorem singletProj_idem : singletProj * singletProj = singletProj := by
  ext p q
  simp only [Matrix.mul_apply, singletProj, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq, Fin.sum_univ_three] <;> norm_num

theorem colour_eigenvalues :
    (1 / 6 : ℂ) - 3 / 2 = -(4 / 3) ∧ (1 / 6 : ℂ) - 3 / 2 * 0 = 1 / 6 := by
  constructor <;> norm_num

/-- `k = 1/√72`: `3k/2 = √2/8`, and `(4/3) k / C_F = k` with `C_F = 4/3`; `k² = a₃²/8 = 1/72`. -/
theorem colour_numbers : 3 / 2 * (1 / Real.sqrt 72) = Real.sqrt 2 / 8 ∧
    (1 / Real.sqrt 72) ^ 2 = 1 / 72 := by
  have h72 : Real.sqrt 72 = 6 * Real.sqrt 2 := by
    rw [show (72 : ℝ) = 6 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h72, show (3 : ℝ) / 2 * (1 / (6 * Real.sqrt 2)) = 3 / (12 * Real.sqrt 2) by ring,
      div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-12) * h22
  · rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-! ### The finite-range kernel, radially -/

/-- `G_μ(r) = e^{-μr}/(4πr)`. -/
noncomputable def kernelG (μ r : ℝ) : ℝ := Real.exp (-(μ * r)) / (4 * Real.pi * r)

/-- `r G_μ(r) = e^{-μr}/(4π)`, whose second derivative is `μ²` times itself: `∇² G_μ = (r G_μ)''/r =
μ² G_μ` for `r > 0`. -/
theorem kernel_radial (μ r : ℝ) (hr : r ≠ 0) :
    r * kernelG μ r = Real.exp (-(μ * r)) / (4 * Real.pi) ∧
      HasDerivAt (fun s => Real.exp (-(μ * s)) / (4 * Real.pi)) (-μ * Real.exp (-(μ * r)) / (4 * Real.pi)) r ∧
      HasDerivAt (fun s => -μ * Real.exp (-(μ * s)) / (4 * Real.pi))
        (μ ^ 2 * (Real.exp (-(μ * r)) / (4 * Real.pi))) r := by
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hd : HasDerivAt (fun s => Real.exp (-(μ * s))) (Real.exp (-(μ * r)) * -μ) r := by
    have e : (fun s : ℝ => Real.exp (-(μ * s))) = fun s => Real.exp (s * (-μ)) := by
      funext s
      ring_nf
    rw [e]
    have h := (hasDerivAt_mul_const (-μ) (x := r)).exp
    convert h using 2
    ring_nf
  refine ⟨?_, ?_, ?_⟩
  · rw [kernelG, mul_div_assoc', mul_comm r, mul_div_mul_right _ _ hr]
  · convert hd.div_const (4 * Real.pi) using 1
    ring
  · convert (hd.const_mul (-μ)).div_const (4 * Real.pi) using 1
    ring

/-- `-4π r² G_μ'(r) = e^{-μr}(1 + μr)`, which tends to `1` as `r → 0`: unit flux from the point source. -/
theorem kernel_flux (μ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (kernelG μ) (-(Real.exp (-(μ * r)) * (1 + μ * r)) / (4 * Real.pi * r ^ 2)) r := by
  have hpi : (4 * Real.pi * r) ≠ 0 := by positivity
  have hd : HasDerivAt (fun s => Real.exp (-(μ * s))) (Real.exp (-(μ * r)) * -μ) r := by
    have e : (fun s : ℝ => Real.exp (-(μ * s))) = fun s => Real.exp (s * (-μ)) := by
      funext s
      ring_nf
    rw [e]
    have h := (hasDerivAt_mul_const (-μ) (x := r)).exp
    convert h using 2
    ring_nf
  have hden : HasDerivAt (fun s => 4 * Real.pi * s) (4 * Real.pi) r := by
    simpa using (hasDerivAt_id' r).const_mul (4 * Real.pi)
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have h := hd.div hden hpi
  have hk : kernelG μ = fun s => Real.exp (-(μ * s)) / (4 * Real.pi * s) := rfl
  rw [hk]
  convert h using 1
  field_simp
  ring

theorem kernel_flux_limit (μ : ℝ) :
    Filter.Tendsto (fun r : ℝ => Real.exp (-(μ * r)) * (1 + μ * r)) (nhds 0) (nhds 1) := by
  have hc : Continuous (fun r : ℝ => Real.exp (-(μ * r)) * (1 + μ * r)) := by fun_prop
  have h := hc.tendsto 0
  simpa using h

end

section

open Problem.Graph
open ClosedDescription.RepeatedReturns

/-! ## The stationary walk -/

/-- **The stationary arc weight.** A distribution on the eighty arcs carried into itself by the walk
`B/4`, `ρ_y = (1/4) Σ_x B_xy ρ_x`, is `1/80` on every arc: the arcs of largest weight are closed under
predecessors, so the others are closed under successors, and every arc reaches every arc. -/
theorem stationary_arcs (ρ : Flag → ℝ) (hsum : ∑ x, ρ x = 1)
    (h : ∀ y, ρ y = (1 / 4) * ∑ x, (B x y : ℝ) * ρ x) : ∀ x, ρ x = 1 / 80 := by
  obtain ⟨x0, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ ρ ⟨((vEmpty, 0) : Flag), Finset.mem_univ _⟩
  have hcol : ∀ y : Flag, ∑ x, (B x y : ℝ) = 4 := fun y => by exact_mod_cast column_sums y
  have hpred : ∀ x y : Flag, B x y = 1 → ρ y = ρ x0 → ρ x = ρ x0 := by
    intro x y hxy hy
    have e1 : ∑ x', (B x' y : ℝ) * (ρ x0 - ρ x') =
        ρ x0 * ∑ x', (B x' y : ℝ) - ∑ x', (B x' y : ℝ) * ρ x' := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x' _ => ?_
      ring
    have hterm : ∑ x', (B x' y : ℝ) * (ρ x0 - ρ x') = 0 := by
      rw [e1, hcol y]
      have := h y
      linarith
    have hnn : ∀ x' ∈ Finset.univ, 0 ≤ (B x' y : ℝ) * (ρ x0 - ρ x') := fun x' _ =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hmax x' (Finset.mem_univ _)))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hterm x (Finset.mem_univ _)
    rw [hxy, Nat.cast_one, one_mul] at hz
    linarith
  have hconst : ∀ x, ρ x = ρ x0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x1, hx1⟩ := hcon
    have hall := Problem.Fixed.reach_all (fun x => ρ x ≠ ρ x0)
      (fun x t ht hx hy => hx (hpred x _ (Problem.Fixed.B_succ x t ht) hy)) x1 hx1
    exact hall x0 rfl
  have hs : ∑ x : Flag, ρ x = 80 * ρ x0 := by
    rw [Finset.sum_congr rfl (fun x _ => hconst x), Finset.sum_const, Finset.card_univ, card_flag]
    simp
  intro x
  rw [hconst x]
  linarith

theorem stationary_arcs_exist (y : Flag) : (1 / 80 : ℝ) = (1 / 4) * ∑ x, (B x y : ℝ) * (1 / 80) := by
  have hcol : ∑ x, (B x y : ℝ) = 4 := by exact_mod_cast column_sums y
  rw [← Finset.sum_mul, hcol]
  norm_num

set_option maxRecDepth 20000 in
/-- **The stationary turn weight.** A distribution on the `320` turns carried into itself by the walk
on the turns is `1/320` on every turn (`RestEnergy.turnWalk_fixed_const`). -/
theorem stationary_turns (w : RestEnergy.Turn → ℚ) (hw : RestEnergy.turnWalk.mulVec w = w)
    (hsum : ∑ τ, w τ = 1) : ∀ τ, w τ = 1 / 320 := by
  obtain ⟨c, hc⟩ := RestEnergy.turnWalk_fixed_const w hw
  have hs : ∑ τ, w τ = 320 * c := by
    rw [Finset.sum_congr rfl (fun τ _ => hc τ), Finset.sum_const, Finset.card_univ, RestEnergy.card_turn]
    simp
  intro τ
  rw [hc τ]
  linarith

/-- **A mark on a walk with a uniform Cesàro limit.** For a walk `P` whose columns add up to one,
`Π P = Π` with `Π = 1 1ᵀ/m`, so `Π P D_T Π = (|T|/m) Π`. -/
theorem cesaro_mark_walk {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℚ)
    (hP : ∀ k, ∑ i, P i k = 1) (T : Finset ι) (i j : ι) :
    ((Matrix.of fun _ _ : ι => (1 : ℚ) / Fintype.card ι) * P *
        Matrix.diagonal (fun k => if k ∈ T then (1 : ℚ) else 0) *
        (Matrix.of fun _ _ : ι => (1 : ℚ) / Fintype.card ι)) i j =
      (T.card : ℚ) / Fintype.card ι * (1 / Fintype.card ι) := by
  have hPiP : (Matrix.of fun _ _ : ι => (1 : ℚ) / Fintype.card ι) * P =
      Matrix.of fun _ _ : ι => (1 : ℚ) / Fintype.card ι := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [← Finset.mul_sum, hP b, mul_one]
  rw [hPiP]
  exact cesaro_mark T i j

set_option maxRecDepth 20000 in
/-- On the full chain of the `320` turns the marked turns `T_h` give `Π P D_{T_h} Π = (60/320) Π`. -/
theorem cesaro_marked_turns (h : Fin 5) (i j : RestEnergy.Turn) :
    ((Matrix.of fun _ _ : RestEnergy.Turn => (1 : ℚ) / Fintype.card RestEnergy.Turn) *
        RestEnergy.turnWalk *
        Matrix.diagonal (fun k => if k ∈ markedTurns h then (1 : ℚ) else 0) *
        (Matrix.of fun _ _ : RestEnergy.Turn => (1 : ℚ) / Fintype.card RestEnergy.Turn)) i j =
      3 / 16 * (1 / 320) := by
  rw [cesaro_mark_walk _ RestEnergy.turnWalk_col_sum, card_markedTurns, RestEnergy.card_turn]
  norm_num

/-! ## The overlap: the constant cross weight acting on the outcomes -/

/-- **Every pair has the same cross weight**: for any quantities `Y_y` on the ten outcomes (for
instance `P_y X P_y`, `P_y = |y⟩⟨y|`, `X` a continuation), `Σ_y √(p₊(y) p₋(y)) Y_y = (𝓑/10) Σ_y Y_y`. -/
theorem crossWeight_sum {M : Type*} [AddCommGroup M] [Module ℝ M] (Y : Fin 5 × Fin 5 → M) :
    ∑ p ∈ pairsLT, Real.sqrt (pPlus p * pMinus p) • Y p = (overlapAmp / 10) • ∑ p ∈ pairsLT, Y p := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun p _ => by rw [crossWeight_eq_amp])

/-! ## The repeated returns: the bound by `F` -/

/-- `0 < F(ζ) < ζ⁴/11` on `0 < ζ ≤ 1/4`. -/
theorem Fz_quarter {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ ≤ 1 / 4) :
    0 < Problem.System.Fz ζ ∧ Problem.System.Fz ζ < ζ ^ 4 / 11 := by
  have h2 : ζ ^ 2 ≤ 1 / 16 := by
    have := mul_le_mul h1 h1 h0.le (by norm_num)
    rw [sq]
    linarith
  have h3 : ζ ^ 3 ≤ 1 / 64 := by
    have := mul_le_mul h2 h1 h0.le (by norm_num)
    rw [pow_succ]
    linarith
  have hD : 11 * (1 + ζ) < 16 - 8 * ζ - 3 * ζ ^ 2 - 3 * ζ ^ 3 := by linarith
  have hDpos : 0 < 16 - 8 * ζ - 3 * ζ ^ 2 - 3 * ζ ^ 3 := by linarith
  have hz4 : 0 < ζ ^ 4 := pow_pos h0 4
  rw [Problem.System.Fz]
  constructor
  · exact div_pos (mul_pos hz4 (by linarith)) hDpos
  · rw [div_lt_div_iff₀ hDpos (by norm_num)]
    nlinarith [mul_lt_mul_of_pos_left hD hz4]

/-- `ζ_j = |z_j| = 4^{1-j} H^{j/2}`, the modulus of the variable of the `j`-th copy. -/
noncomputable def wordZeta (j : ℕ) : ℝ := 4 * (Real.sqrt overlap / 4) ^ j

/-- **The absolute word sum is finite**: `Σ_{j ≥ 1} F(ζ_j) < ∞`; for `j ≥ 2`, `ζ_j ≤ 1/4` and
`F(ζ_j) < ζ_j⁴/11 ≤ 256^{1-j}/11`. -/
theorem summable_F_zeta : Summable (fun j : ℕ => Problem.System.Fz (wordZeta (j + 1))) := by
  have hs0 : Real.sqrt overlap ≤ 1 := Real.sqrt_le_one.2 overlap_le_one
  have hq0 : 0 < Real.sqrt overlap / 4 := div_pos (Real.sqrt_pos.2 overlap_pos) (by norm_num)
  have hq1 : Real.sqrt overlap / 4 ≤ 1 / 4 := by linarith
  have hgeo : Summable (fun j : ℕ => (1 / 11 : ℝ) * (1 / 256) * (1 / 256) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hpow : ∀ j : ℕ, (Real.sqrt overlap / 4) ^ (j + 2) ≤ (1 / 4 : ℝ) ^ (j + 2) := fun j =>
    pow_le_pow_left₀ hq0.le hq1 (j + 2)
  have hquart : ∀ j : ℕ, (1 / 4 : ℝ) ^ (j + 2) ≤ 1 / 16 := fun j =>
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 2 ≤ j + 2 by omega)).trans (by norm_num)
  have hz : ∀ j : ℕ, 0 < wordZeta (j + 2) := fun j => mul_pos (by norm_num) (pow_pos hq0 _)
  have hzle : ∀ j : ℕ, wordZeta (j + 2) ≤ 1 / 4 := by
    intro j
    have := hpow j
    have := hquart j
    rw [wordZeta]
    linarith
  have h2 : Summable (fun j : ℕ => Problem.System.Fz (wordZeta (j + 2))) := by
    refine Summable.of_nonneg_of_le (fun j => (Fz_quarter (hz j) (hzle j)).1.le) (fun j => ?_) hgeo
    have hF := (Fz_quarter (hz j) (hzle j)).2
    have h4 : wordZeta (j + 2) ^ 4 ≤ (4 * (1 / 4 : ℝ) ^ (j + 2)) ^ 4 := by
      refine pow_le_pow_left₀ (hz j).le ?_ 4
      have := hpow j
      rw [wordZeta]
      linarith
    have hval : (4 * (1 / 4 : ℝ) ^ (j + 2)) ^ 4 / 11 = 1 / 11 * (1 / 256) * (1 / 256) ^ j := by
      have e1 : (1 / 256 : ℝ) = (1 / 4) ^ 4 := by norm_num
      rw [e1, ← pow_mul, mul_pow, ← pow_mul]
      have e2 : (j + 2) * 4 = 4 * j + 4 + 4 := by ring
      rw [e2, pow_add, pow_add]
      ring
    have h5 := div_le_div_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 11)
    linarith
  exact (summable_nat_add_iff 1).1 h2

/-! ## The two sheets at momentum `p` -/

/-- The transfer on the two sheets, `B_p = [[0, D_p B], [D̄_p B, 0]]`, with the phase `w_t` of the arc
`(S, t)` on its diagonal. -/
noncomputable def twoSheetsP (w : Fin 5 → ℂ) : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ := fun a b =>
  if a.1 = b.1 then 0 else (if a.1 = 0 then w a.2.2 else star (w a.2.2)) * (B a.2 b.2 : ℂ)

/-- **On vectors constant in the sign set** `B_p` gives the two equations of `twoSheet_eqs`:
`(B_p ψ)₀(S, s) = w_s (y₁ - φ₁(s))`, `(B_p ψ)₁(S, s) = w̄_s (y₀ - φ₀(s))`. -/
theorem twoSheetsP_lineConstant (w : Fin 5 → ℂ) (φ : Fin 2 → Fin 5 → ℂ) (x : Flag) :
    ∑ b, twoSheetsP w (0, x) b * φ b.1 b.2.2 = w x.2 * ((∑ t, φ 1 t) - φ 1 x.2) ∧
      ∑ b, twoSheetsP w (1, x) b * φ b.1 b.2.2 = star (w x.2) * ((∑ t, φ 0 t) - φ 0 x.2) := by
  constructor
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    dsimp only
    have h0 : ∑ y : Flag, twoSheetsP w (0, x) (0, y) * φ 0 y.2 = 0 := by
      simp [twoSheetsP]
    have h1 : ∑ y : Flag, twoSheetsP w (0, x) (1, y) * φ 1 y.2 =
        w x.2 * ∑ y : Flag, (B x y : ℂ) * φ 1 y.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [twoSheetsP, mul_assoc]
    rw [h0, h1, zero_add, B_lineConstant]
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    dsimp only
    have h0 : ∑ y : Flag, twoSheetsP w (1, x) (1, y) * φ 1 y.2 = 0 := by
      simp [twoSheetsP]
    have h1 : ∑ y : Flag, twoSheetsP w (1, x) (0, y) * φ 0 y.2 =
        star (w x.2) * ∑ y : Flag, (B x y : ℂ) * φ 0 y.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [twoSheetsP, mul_assoc]
    rw [h0, h1, add_zero, B_lineConstant]

/-- At zero momentum `(1, -1)` on the two sheets has the eigenvalue `-4`. -/
theorem twoSheets_neg (a : Fin 2) (x : Flag) :
    ∑ b : Fin 2 × Flag, (twoSheets (a, x) b : ℤ) * (if b.1 = 0 then 1 else -1) =
      -4 * (if a = 0 then 1 else -1) := by
  have hr : ∑ y, (B x y : ℤ) = 4 := by exact_mod_cast row_sums x
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> simp [twoSheets, hr]

/-- `λ_ε = 4 - (2/3) ε²|p|²` to second order (`dλ/d|Z| = 4/3` times `-(1/2) ε²|p|²`); with
`4|u| = 1 - ε²μ²/6`, `1 - |u| λ = ε²(μ² + |p|²)/6 - ε⁴μ²|p|²/36`. -/
theorem pole_expansion (ε μ p2 : ℝ) :
    (4 / 3 : ℝ) * (-(1 / 2) * ε ^ 2 * p2) = -(2 / 3) * ε ^ 2 * p2 ∧
      1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * (4 - 2 / 3 * ε ^ 2 * p2) =
        ε ^ 2 * (μ ^ 2 + p2) / 6 - ε ^ 4 * μ ^ 2 * p2 / 36 := by
  constructor <;> ring

/-! ## The factor of a step and the pole -/

/-- **`|u_d| = 1/4`**: with `u c^d = 1/4` and `|c| = 1` the step phase cancels in `u = |u| c^{-d}`. -/
theorem sector_factor_norm (u c : ℂ) (d : ℕ) (hc : ‖c‖ = 1) (h : u * c ^ d = 1 / 4) : ‖u‖ = 1 / 4 := by
  have h2 := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul, norm_pow, hc, one_pow, mul_one] at h2
  rw [h2, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

/-- With `4|u| = 1 - ε²μ²/6` and `|u| = 1/4`, `μ = 0`: the sectors `d = 0, 2, 3` propagate without a
finite range. -/
theorem mass_zero_of_quarter (ε μ : ℝ) (hε : ε ≠ 0) (h : 4 * (1 / 4 : ℝ) = 1 - ε ^ 2 * μ ^ 2 / 6) :
    μ = 0 := by
  have h0 : ε ^ 2 * μ ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h1) hε
  · exact (pow_eq_zero_iff two_ne_zero).1 h1

/-- At `μ = 0`: `G₀(r) = 1/(4πr)`. -/
theorem kernelG_zero (r : ℝ) : kernelG 0 r = 1 / (4 * Real.pi * r) := by
  simp [kernelG]

/-! ## The contact at small momentum, summed over the first returns -/

/-- **The momentum dependence of the contact.** If the returns of length `n` contribute at most
`(c²/2) n³ f_n` (`contact_word`), then `(1/N) Σ_n a_n ≤ (c²/32) Σ n³ f_n = 15493 c²/32`; with
`c² = 4ε²|p|²/5` this is `(15493/40) ε²|p|²` (`contact_constant`). -/
theorem contact_bound (a : ℕ → ℝ) (c : ℝ) (ha : ∀ n, 0 ≤ a n)
    (hle : ∀ n, a n ≤ c ^ 2 / 2 * ((n : ℝ) ^ 3 * firstReturn n)) :
    Summable a ∧ 1 / 16 * ∑' n, a n ≤ 15493 / 32 * c ^ 2 := by
  have hg := (hasSum_moments_two_three.2).mul_left (c ^ 2 / 2)
  have hs : Summable a := Summable.of_nonneg_of_le ha hle hg.summable
  refine ⟨hs, ?_⟩
  have := hasSum_le hle hs.hasSum hg
  linarith

/-! ## Endpoint factors: the images of the displacement -/

/-- The displacement `X ↦ X ε_h` on the generators of `R₁`: the images are `ε_k`, `i ε_k`, `4i ε_h`. -/
theorem genR1_columns : ∀ h k : Fin 5, h ≠ k → ∀ i : Fin 5,
    genR1 h k 0 i h = (if i = k then 1 else 0) ∧
      genR1 h k 1 i h = (if i = k then Complex.I else 0) ∧
      genR1 h k 2 i h = (if i = h then 4 * Complex.I else 0) := by
  intro h k hk i
  rw [genR1_two]
  simp only [genR1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  fin_cases h <;> fin_cases k <;> simp at hk <;> fin_cases i <;>
    simp [unitE, Matrix.one_apply] <;> ring

/-- `Tr(X† E_st) = conj X_st`. -/
theorem trace_conjTranspose_mul_unitE (X : Matrix (Fin 5) (Fin 5) ℂ) (s t : Fin 5) :
    (X.conjTranspose * unitE s t).trace = star (X s t) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, unitE,
    Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single t
      (fun i _ hi => Finset.sum_eq_zero (fun j _ => ite_eq_right (fun hc => hi hc.2))) (by simp),
    Finset.sum_eq_single s (fun j _ hj => ite_eq_right (fun hc => hj hc.1)) (by simp),
    ite_eq_left ⟨rfl, rfl⟩]

/-- **The displacement vanishes off `R₁`.** A traceless anti-Hermitian mixing that preserves `V_hk`
and `V_C` and is orthogonal, in the real trace norm, to the three generators of `R₁` has `X ε_h = 0`. -/
theorem displacement_off_R1 (h k : Fin 5) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hX : X.conjTranspose = -X) (htr : X.trace = 0) (hC : ∀ a, a ≠ h → a ≠ k → X a h = 0)
    (horth : ∀ m, ((X.conjTranspose * genR1 h k m).trace).re = 0) : ∀ i, X i h = 0 := by
  have hent : ∀ i j, star (X j i) = -X i j := by
    intro i j
    have := congrFun (congrFun hX i) j
    rwa [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
  have e_re : (X k h).re = -(X h k).re := by
    have := congrArg Complex.re (hent h k)
    simpa [Complex.star_def] using this
  have e_im : (X k h).im = (X h k).im := by
    have := congrArg Complex.im (hent h k)
    simp [Complex.star_def] at this
    linarith
  have hh_re : (X h h).re = 0 := by
    have := congrArg Complex.re (hent h h)
    simp [Complex.star_def] at this
    linarith
  have h0 := horth 0
  simp only [genR1, Matrix.cons_val_zero] at h0
  rw [Matrix.mul_sub, Matrix.trace_sub, trace_conjTranspose_mul_unitE,
    trace_conjTranspose_mul_unitE] at h0
  simp [Complex.star_def] at h0
  have h1 := horth 1
  simp only [genR1, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at h1
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
    trace_conjTranspose_mul_unitE, trace_conjTranspose_mul_unitE] at h1
  simp [Complex.star_def] at h1
  have h2 := horth 2
  rw [genR1_two, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.trace_smul, trace_conjTranspose_mul_unitE, Matrix.mul_one,
    Matrix.trace_conjTranspose, htr] at h2
  simp [Complex.star_def] at h2
  have hkh : X k h = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
  have hhh : X h h = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
  intro i
  by_cases hi : i = h
  · rw [hi]
    exact hhh
  by_cases hi' : i = k
  · rw [hi']
    exact hkh
  exact hC i hi hi'

/-! ## The charge of a line state -/

/-- The charges of the five lines at `d = 2`: `q_h = 0`, `q_k = 1`, `q_a = -1/3` on the three others. -/
noncomputable def lineCharge (h k : Fin 5) (s : Fin 5) : ℝ :=
  if s = h then 0 else if s = k then 1 else -1 / 3

/-- **On `(γ_t ⊗ 1) Ω`**, the sign set `t̄`, the occupations are `[s ≠ t]`, so
`Q = Σ_{s ≠ t} q_s = -q_t`. -/
theorem charge_line_state : ∀ h k t : Fin 5, h ≠ k →
    (∀ s, Problem.Charges.num s (g t) = if s ≠ t then 1 else 0) ∧
      ∑ s, (Problem.Charges.num s (g t) : ℝ) * lineCharge h k s = -lineCharge h k t := by
  intro h k t hk
  have hnum : ∀ s, Problem.Charges.num s (g t) = if s ≠ t then 1 else 0 := by
    intro s
    simp [Problem.Charges.num, g]
  refine ⟨hnum, ?_⟩
  simp only [hnum]
  fin_cases h <;> fin_cases k <;> simp at hk <;> fin_cases t <;>
    simp [Fin.sum_univ_five, lineCharge] <;> norm_num

end

end ClosedDescription.Recurrence
