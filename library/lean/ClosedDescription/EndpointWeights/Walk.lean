import Mathlib
import Problem.Graph
import Problem.System
import Problem.Returns

/-!
# Endpoint and first-return weights, VI: the path records

* **The two-line layer.** From the fifty arrivals of the layer of the ten two-line outcomes, after one
  step `(y, t)` is reached with `[t ∉ y]/50`, from the single predecessor `[5] ∖ (y ∪ {t})`
  (`layer_arrivals`, `layer_predecessor`, `layer_arrival_prob`); given `y` the next line has `1/4` on
  `y` and `1/6` off it (`next_line`); an allowed pair of arrivals weighs `(1/50)² = p_ret(5)/30²`
  (`pair_weight`).
* **The crossing-free first returns.** Counting the first returns to `o` that never step directly
  between two two-line outcomes (`cfCount`): from a two-line arrival along one of its lines one
  departure avoids a crossing and enters a four-line arrival; from there one step returns to `o` and three
  re-enter the first class (`classA_step`, `classB_step`, `start_step`). Hence there are `16 · 3^m` such
  returns of length `4 + 2m` and none of odd length (`cfCount_even`, `cfCount_odd`), and their
  probability is `s = 1/13` (`hasSum_crossingFree`), the solution of `s = ¼(¼ + ¾ s)`
  (`crossingFree_system`).
* **The signed returns.** The coefficients of `Φ(z) = -z⁴/(16 + 3z²)` (`Problem.Returns.Phi`) are
  `(-1)^{m+1} (1/16)(3/16)^m` at `z^{4+2m}` and zero otherwise (`coeff_Phi_even`, `coeff_Phi_odd`),
  equal in size to the crossing-free probabilities (`coeff_Phi_abs`): the crossed returns cancel; and
  `Φ(i) = -1/13 = -s` (`hasSum_Phi_at_I`).
* **The six marks and the stop.** `Σ_{m≥1} s^m = s/(1 - s) = 1/12`, `r₃ = 1/72`, `Pr(stop) = 12/13`,
  `Pr(a) = 1/78` (`hasSum_repeated`, `marks_values`); for all `z⁴ = 1`,
  `-Φ/(1 + Φ) = 1/(15 + 3z²)` and `-Φ/((5 - z²)(1 + Φ)) = 1/72` (`neg_Phi_div`, `r3_formula`).
* **The line kernels.** `N₀ = 1`, `N₁ = A`, `N₂ = A² - 4`, `N_k = A N_{k-1} - 3 N_{k-2}` (`Nline`), on
  `P = J/5` and `1 - P` (`Nline_split`); their row sums `4·3^{k-1}` give `C 1 = (1/13) 1`
  (`hasSum_C_row`), and `-𝚽(i) = P/13 - 2(1 - P)/59` from the kernel of the returns
  (`neg_lineKernel_I`).
-/

namespace ClosedDescription.EndpointWeights

open Problem.Graph Finset PowerSeries

/-! ## The two-line layer -/

/-- **Four of the fifty layer arrivals lead to `(y, t)` when `t ∉ y`, none otherwise.** -/
theorem layer_arrivals : ∀ y : Vtx, y.1.card = 2 → ∀ t : Fin 5,
    (∑ x ∈ Problem.System.over2, B (y, t) x) = if t ∉ y.1 then 4 else 0 := by
  decide +kernel

/-- **For `t ∉ y` the unique predecessor in the layer is `[5] ∖ (y ∪ {t})`.** -/
theorem layer_predecessor : ∀ y : Vtx, y.1.card = 2 → ∀ t : Fin 5, t ∉ y.1 →
    ∀ x ∈ Problem.System.over2, B (y, t) x = 1 → x.1.1 = univ \ (y.1 ∪ {t}) := by
  decide +kernel

/-- **`Pr(y, t) = [t ∉ y]/50`** after one step of `¼ B` from the uniform `1/50` on the layer. -/
theorem layer_arrival_prob (y : Vtx) (hy : y.1.card = 2) (t : Fin 5) :
    (∑ x ∈ Problem.System.over2, (1 / 4 : ℚ) * (B (y, t) x : ℚ) * (1 / 50)) =
      if t ∉ y.1 then 1 / 50 else 0 := by
  have h := layer_arrivals y hy t
  have e : (∑ x ∈ Problem.System.over2, (1 / 4 : ℚ) * (B (y, t) x : ℚ) * (1 / 50)) =
      (1 / 200) * ((∑ x ∈ Problem.System.over2, B (y, t) x : ℕ) : ℚ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e, h]
  split_ifs <;> norm_num

/-- **`Pr(y, subsequent event) = (p_y/3) Σ_{t∉y} f(y, t)`** with `p_y = 3/50`. -/
theorem subsequent_event (y : Finset (Fin 5)) (f : Fin 5 → ℚ) :
    ∑ t, (if t ∉ y then (1 / 50 : ℚ) else 0) * f t = (3 / 50) / 3 * ∑ t ∈ univ.filter (· ∉ y), f t := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- **Given `y`, the next line `j` has probability `1/4` on `y` and `1/6` off it.** -/
theorem next_line : ∀ y : Finset (Fin 5), y.card = 2 → ∀ j : Fin 5,
    (∑ t ∈ univ.filter (· ∉ y), (1 / 3 : ℚ) * (if j ≠ t then 1 / 4 else 0)) =
      if j ∈ y then 1 / 4 else 1 / 6 := by
  decide +kernel

/-- **An allowed pair of arrivals weighs `(1/50)² = p_ret(5)/30²`.** -/
theorem pair_weight : (1 / 50 : ℚ) ^ 2 = (9 / 25) / 30 ^ 2 := by norm_num

/-! ## The crossing-free first returns -/

/-- The crossing-free first returns to `o`: the number of ways of reaching `o` for the first time in
exactly `n` further steps from the arrival `x`, never stepping directly between two two-line outcomes. -/
def cfCount : ℕ → Flag → ℕ
  | 0, _ => 0
  | n + 1, x => ∑ s : Fin 5,
      if s = x.2 then 0
      else if x.1.1.card = 2 ∧ (step x.1 s).1.card = 2 then 0
      else if (step x.1 s).1 = ∅ then (if n = 0 then 1 else 0)
      else cfCount n (step x.1 s, s)

/-- First class: a two-line outcome reached along one of its two lines. -/
def InClassA (x : Flag) : Prop := x.1.1.card = 2 ∧ x.2 ∈ x.1.1

/-- Second class: a four-line outcome reached along one of its four lines. -/
def InClassB (x : Flag) : Prop := x.1.1.card = 4 ∧ x.2 ∈ x.1.1

instance : DecidablePred InClassA := fun x => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred InClassB := fun x => inferInstanceAs (Decidable (_ ∧ _))

/-- **From the first class one departure avoids a crossing, and it enters the second class.** -/
theorem classA_step : ∀ x : Flag, InClassA x →
    (univ.filter fun s : Fin 5 => s ≠ x.2 ∧ ¬ (x.1.1.card = 2 ∧ (step x.1 s).1.card = 2)).card = 1 ∧
      ∀ s : Fin 5, s ≠ x.2 → ¬ (x.1.1.card = 2 ∧ (step x.1 s).1.card = 2) →
        (step x.1 s).1 ≠ ∅ ∧ InClassB (step x.1 s, s) := by
  decide +kernel

/-- **From the second class one step returns to `o` and three re-enter the first class.** -/
theorem classB_step : ∀ x : Flag, InClassB x →
    (∀ s : Fin 5, ¬ (x.1.1.card = 2 ∧ (step x.1 s).1.card = 2)) ∧
      (univ.filter fun s : Fin 5 => s ≠ x.2 ∧ (step x.1 s).1 = ∅).card = 1 ∧
      (univ.filter fun s : Fin 5 => s ≠ x.2 ∧ (step x.1 s).1 ≠ ∅).card = 3 ∧
      ∀ s : Fin 5, s ≠ x.2 → (step x.1 s).1 ≠ ∅ → InClassA (step x.1 s, s) := by
  decide +kernel

/-- **After two steps the walk enters `{q, r}` from `q̄`**: from an arrival at `o` every first step
reaches a four-line outcome, and every second step a two-line outcome along one of its lines. -/
theorem start_step : ∀ x : Flag, x.1 = vEmpty →
    (∀ s : Fin 5, ¬ (x.1.1.card = 2 ∧ (step x.1 s).1.card = 2) ∧ (step x.1 s).1 ≠ ∅ ∧
      (∀ r : Fin 5, r ≠ s → ¬ ((step x.1 s).1.card = 2 ∧ (step (step x.1 s) r).1.card = 2) ∧
        (step (step x.1 s) r).1 ≠ ∅ ∧ InClassA (step (step x.1 s) r, r))) := by
  decide +kernel

/-- The counts from the two classes: `a (n + 1) = b n`, `b (n + 1) = [n = 0] + 3 a n`. -/
def classCount : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => ((classCount n).2, (if n = 0 then 1 else 0) + 3 * (classCount n).1)

theorem sum_if_const (p : Fin 5 → Prop) [DecidablePred p] (c : ℕ) :
    ∑ s, (if p s then c else 0) = (univ.filter p).card * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]

theorem sum_filter_count (p : Fin 5 → Prop) [DecidablePred p] (c : ℕ) (g : Fin 5 → ℕ)
    (hg : ∀ s, p s → g s = c) (hz : ∀ s, ¬ p s → g s = 0) :
    ∑ s, g s = (univ.filter p).card * c := by
  rw [← Finset.sum_filter_add_sum_filter_not univ p]
  rw [Finset.sum_congr rfl (fun s hs => hg s (Finset.mem_filter.1 hs).2),
    Finset.sum_congr rfl (fun s hs => hz s (Finset.mem_filter.1 hs).2)]
  simp

/-- **The crossing-free counts are constant on each class.** -/
theorem cfCount_class (n : ℕ) :
    (∀ x, InClassA x → cfCount n x = (classCount n).1) ∧
      (∀ x, InClassB x → cfCount n x = (classCount n).2) := by
  induction n with
  | zero => exact ⟨fun x _ => rfl, fun x _ => rfl⟩
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨hone, hstep⟩ := classA_step x hx
      rw [cfCount, sum_filter_count (fun s => s ≠ x.2 ∧ ¬ (x.1.1.card = 2 ∧
        (step x.1 s).1.card = 2)) (classCount n).2]
      · rw [hone, one_mul]; rfl
      · rintro s ⟨hs1, hs2⟩
        obtain ⟨hne, hB⟩ := hstep s hs1 hs2
        rw [if_neg hs1, if_neg hs2, if_neg hne]
        exact ihB _ hB
      · intro s hs
        by_cases hs1 : s = x.2
        · rw [if_pos hs1]
        · have hs2 : x.1.1.card = 2 ∧ (step x.1 s).1.card = 2 := by
            by_contra hc
            exact hs ⟨hs1, hc⟩
          rw [if_neg hs1, if_pos hs2]
    · obtain ⟨hnc, hone, h3, hstep⟩ := classB_step x hx
      have hsplit : ∀ s : Fin 5, (if s = x.2 then 0
          else if x.1.1.card = 2 ∧ (step x.1 s).1.card = 2 then 0
          else if (step x.1 s).1 = ∅ then (if n = 0 then 1 else 0)
          else cfCount n (step x.1 s, s)) =
          (if s ≠ x.2 ∧ (step x.1 s).1 = ∅ then (if n = 0 then 1 else 0) else 0) +
            (if s ≠ x.2 ∧ (step x.1 s).1 ≠ ∅ then (classCount n).1 else 0) := by
        intro s
        by_cases hs1 : s = x.2
        · simp [hs1]
        · rw [if_neg hs1, if_neg (hnc s)]
          by_cases hs2 : (step x.1 s).1 = ∅
          · simp [hs1, hs2]
          · simp only [hs2, if_false, ne_eq, hs1, not_false_eq_true, true_and, and_false,
              zero_add, if_true]
            exact ihA _ (hstep s hs1 hs2)
      rw [cfCount, Finset.sum_congr rfl (fun s _ => hsplit s), Finset.sum_add_distrib,
        sum_if_const (fun s => s ≠ x.2 ∧ (step x.1 s).1 = ∅) (if n = 0 then 1 else 0),
        sum_if_const (fun s => s ≠ x.2 ∧ (step x.1 s).1 ≠ ∅) (classCount n).1, hone, h3]
      simp [classCount]

theorem classCount_two_step (n : ℕ) :
    (classCount (n + 2)).1 = (if n = 0 then 1 else 0) + 3 * (classCount n).1 := rfl

theorem classCount_even (m : ℕ) : (classCount (2 * m + 2)).1 = 3 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring, classCount_two_step, ih,
      if_neg (by omega)]
    ring

theorem classCount_odd (m : ℕ) : (classCount (2 * m + 1)).1 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, classCount_two_step, ih]
    simp

theorem classCount_zero : (classCount 0).1 = 0 := rfl

/-- From an arrival at `o`: `cfCount (n + 2) = 16 a(n)`. -/
theorem cfCount_origin (x : Flag) (hx : x.1 = vEmpty) (n : ℕ) :
    cfCount (n + 2) x = 16 * (classCount n).1 := by
  have hs := start_step x hx
  have hfirst : ∀ s : Fin 5, cfCount (n + 1) (step x.1 s, s) = 4 * (classCount n).1 := by
    intro s
    obtain ⟨-, -, hr⟩ := hs s
    rw [cfCount, sum_filter_count (fun r => r ≠ s) (classCount n).1]
    · have : ∀ t : Fin 5, (univ.filter fun r : Fin 5 => r ≠ t).card = 4 := by decide +kernel
      rw [this s]
      try rfl
    · intro r hrs
      obtain ⟨h1, h2, h3⟩ := hr r hrs
      rw [if_neg hrs, if_neg h1, if_neg h2]
      exact (cfCount_class n).1 _ h3
    · intro r hr'
      have : r = s := by simpa using hr'
      rw [if_pos this]
  rw [cfCount, sum_filter_count (fun s => s ≠ x.2) (4 * (classCount n).1)]
  · have : ∀ t : Fin 5, (univ.filter fun r : Fin 5 => r ≠ t).card = 4 := by decide +kernel
    rw [this x.2]
    ring
  · intro s hsx
    obtain ⟨h1, h2, -⟩ := hs s
    rw [if_neg hsx, if_neg h1, if_neg h2]
    exact hfirst s
  · intro s hs'
    have : s = x.2 := by simpa using hs'
    rw [if_pos this]

/-- **`16 · 3^m` crossing-free first returns of length `4 + 2m`** from an arrival at `o`. -/
theorem cfCount_even (x : Flag) (hx : x.1 = vEmpty) (m : ℕ) : cfCount (4 + 2 * m) x = 16 * 3 ^ m := by
  rw [show 4 + 2 * m = (2 * m + 2) + 2 by ring, cfCount_origin x hx, classCount_even]

/-- **None of odd length.** -/
theorem cfCount_odd (x : Flag) (hx : x.1 = vEmpty) (m : ℕ) : cfCount (2 * m + 1) x = 0 := by
  rcases m with _ | m
  · simp only [cfCount]
    refine Finset.sum_eq_zero fun s _ => ?_
    obtain ⟨h1, h2, -⟩ := start_step x hx s
    split_ifs <;> simp_all
  · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, cfCount_origin x hx, classCount_odd]

theorem cfCount_two (x : Flag) (hx : x.1 = vEmpty) : cfCount 2 x = 0 := by
  rw [cfCount_origin x hx 0, classCount_zero]

theorem cfCount_zero (x : Flag) : cfCount 0 x = 0 := rfl

/-- **The probability of a crossing-free first return is `s = 1/13`**: summed over the lengths, with
`4^{-n}` for a path of `n` steps. -/
theorem hasSum_crossingFree (x : Flag) (hx : x.1 = vEmpty) :
    HasSum (fun n => (cfCount n x : ℝ) / 4 ^ n) (1 / 13) := by
  have hg : Function.Injective fun m : ℕ => 4 + 2 * m := fun a b h => by simpa using h
  have hoff : ∀ n, n ∉ Set.range (fun m : ℕ => 4 + 2 * m) → (cfCount n x : ℝ) / 4 ^ n = 0 := by
    intro n hn
    have : cfCount n x = 0 := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases k with _ | _ | k
        · exact cfCount_zero x
        · exact cfCount_two x hx
        · exact absurd ⟨k, by ring⟩ hn
      · exact cfCount_odd x hx k
    rw [this]; simp
  rw [← hg.hasSum_iff hoff]
  have hterm : ∀ m : ℕ, (fun n => (cfCount n x : ℝ) / 4 ^ n) (4 + 2 * m) =
      (1 / 16) * (3 / 16) ^ m := by
    intro m
    simp only [cfCount_even x hx m]
    push_cast
    rw [div_pow]
    have h16 : (4 : ℝ) ^ (4 + 2 * m) = 256 * 16 ^ m := by rw [pow_add, pow_mul]; norm_num
    rw [h16]
    field_simp
    ring
  have hgeo := (hasSum_geometric_of_lt_one (r := (3 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 16)
  convert hgeo using 1
  · funext m
    exact hterm m
  · norm_num

/-- **`s = ¼(¼ + ¾ s)`, `16 s = 1 + 3 s`**: the system of the two classes has the single solution
`s = 1/13` (with `4/13` from the second class). -/
theorem crossingFree_system (sA sB : ℚ) :
    (sA = (1 / 4) * sB ∧ sB = 1 / 4 + (3 / 4) * sA) ↔ (sA = 1 / 13 ∧ sB = 4 / 13) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem sixteen_s : (16 : ℚ) * (1 / 13) = 1 + 3 * (1 / 13) := by norm_num

/-! ## The signed returns -/

theorem coeff_Phi_rec (e : ZMod 2) (k : ℕ) :
    16 * coeff k (Problem.Returns.Phi e) +
        3 * (if 2 ≤ k then coeff (k - 2) (Problem.Returns.Phi e) else 0) =
      if k = 4 then -1 else 0 := by
  have h := congrArg (coeff k) (Problem.Returns.Phi_identity e)
  rw [Problem.Returns.coeff_mul_Q2, map_neg, coeff_X_pow] at h
  rw [h]
  split_ifs <;> simp

theorem coeff_Phi_small (e : ZMod 2) :
    coeff 0 (Problem.Returns.Phi e) = 0 ∧ coeff 1 (Problem.Returns.Phi e) = 0 ∧
      coeff 2 (Problem.Returns.Phi e) = 0 ∧ coeff 3 (Problem.Returns.Phi e) = 0 ∧
        coeff 4 (Problem.Returns.Phi e) = -1 / 16 := by
  have h0 := coeff_Phi_rec e 0
  rw [if_neg (by norm_num), if_neg (by norm_num)] at h0
  have h1 := coeff_Phi_rec e 1
  rw [if_neg (by norm_num), if_neg (by norm_num)] at h1
  have h2 := coeff_Phi_rec e 2
  rw [if_pos (by norm_num), if_neg (by norm_num), show (2 : ℕ) - 2 = 0 from rfl] at h2
  have h3 := coeff_Phi_rec e 3
  rw [if_pos (by norm_num), if_neg (by norm_num), show (3 : ℕ) - 2 = 1 from rfl] at h3
  have h4 := coeff_Phi_rec e 4
  rw [if_pos (by norm_num), if_pos rfl, show (4 : ℕ) - 2 = 2 from rfl] at h4
  have c0 : coeff 0 (Problem.Returns.Phi e) = 0 := by linarith
  have c1 : coeff 1 (Problem.Returns.Phi e) = 0 := by linarith
  have c2 : coeff 2 (Problem.Returns.Phi e) = 0 := by rw [c0] at h2; linarith
  have c3 : coeff 3 (Problem.Returns.Phi e) = 0 := by rw [c1] at h3; linarith
  refine ⟨c0, c1, c2, c3, ?_⟩
  rw [c2] at h4
  linarith

theorem coeff_Phi_step (e : ZMod 2) (k : ℕ) (hk : 5 ≤ k) :
    coeff k (Problem.Returns.Phi e) = -(3 / 16) * coeff (k - 2) (Problem.Returns.Phi e) := by
  have h := coeff_Phi_rec e k
  rw [if_pos (by omega : 2 ≤ k), if_neg (by omega : k ≠ 4)] at h
  linarith

/-- **`[z^{4+2m}] Φ = (-1)^{m+1} (1/16)(3/16)^m`.** -/
theorem coeff_Phi_even (e : ZMod 2) (m : ℕ) :
    coeff (4 + 2 * m) (Problem.Returns.Phi e) = (-1) ^ (m + 1) * (1 / 16) * (3 / 16) ^ m := by
  induction m with
  | zero => rw [(coeff_Phi_small e).2.2.2.2]; norm_num
  | succ m ih =>
    rw [coeff_Phi_step e _ (by omega), show 4 + 2 * (m + 1) - 2 = 4 + 2 * m by omega, ih]
    ring

/-- **The odd coefficients vanish.** -/
theorem coeff_Phi_odd (e : ZMod 2) (m : ℕ) : coeff (2 * m + 1) (Problem.Returns.Phi e) = 0 := by
  induction m with
  | zero => exact (coeff_Phi_small e).2.1
  | succ m ih =>
    rcases m with _ | m
    · exact (coeff_Phi_small e).2.2.2.1
    · rw [coeff_Phi_step e _ (by omega), show 2 * (m + 1 + 1) + 1 - 2 = 2 * (m + 1) + 1 by omega,
        ih, mul_zero]

/-- **The crossed returns cancel**: at each length the signed weight has the size of the
crossing-free probability. -/
theorem coeff_Phi_abs (e : ZMod 2) (x : Flag) (hx : x.1 = vEmpty) (m : ℕ) :
    |(coeff (4 + 2 * m) (Problem.Returns.Phi e) : ℚ)| =
      (cfCount (4 + 2 * m) x : ℚ) / 4 ^ (4 + 2 * m) := by
  rw [coeff_Phi_even, cfCount_even x hx]
  have e1 : |(-1 : ℚ) ^ (m + 1) * (1 / 16) * (3 / 16) ^ m| = (1 / 16) * (3 / 16) ^ m := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by norm_num : (0 : ℚ) < 1 / 16), abs_of_pos (by positivity : (0 : ℚ) < (3 / 16) ^ m)]
  have e2 : ((16 * 3 ^ m : ℕ) : ℚ) / 4 ^ (4 + 2 * m) = (1 / 16) * (3 / 16) ^ m := by
    push_cast
    rw [div_pow, show (4 : ℚ) ^ (4 + 2 * m) = 256 * 16 ^ m by rw [pow_add, pow_mul]; norm_num]
    field_simp
    ring
  rw [e1, e2]

/-- **`Φ(i) = -1/13`**: `-Φ(i) = Σ_m (1/16)(3/16)^m = s`. -/
theorem hasSum_Phi_at_I (e : ZMod 2) :
    HasSum (fun l => ((coeff l (Problem.Returns.Phi e) : ℚ) : ℂ) * Complex.I ^ l) (-1 / 13) := by
  have hg : Function.Injective fun m : ℕ => 4 + 2 * m := fun a b h => by simpa using h
  have hoff : ∀ l, l ∉ Set.range (fun m : ℕ => 4 + 2 * m) →
      ((coeff l (Problem.Returns.Phi e) : ℚ) : ℂ) * Complex.I ^ l = 0 := by
    intro l hl
    have : coeff l (Problem.Returns.Phi e) = 0 := by
      rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases k with _ | _ | k
        · exact (coeff_Phi_small e).1
        · exact (coeff_Phi_small e).2.2.1
        · exact absurd ⟨k, by ring⟩ hl
      · exact coeff_Phi_odd e k
    rw [this]; simp
  rw [← hg.hasSum_iff hoff]
  have hI : ∀ m : ℕ, Complex.I ^ (4 + 2 * m) = (-1) ^ m := by
    intro m
    rw [pow_add, pow_mul, Complex.I_sq, show Complex.I ^ 4 = 1 from Complex.I_pow_four, one_mul]
  have hterm : ∀ m : ℕ, (fun l => ((coeff l (Problem.Returns.Phi e) : ℚ) : ℂ) * Complex.I ^ l)
      (4 + 2 * m) = -(1 / 16) * (3 / 16 : ℂ) ^ m := by
    intro m
    simp only [coeff_Phi_even, hI]
    push_cast
    have hmm : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(1 / 16) * (3 / 16 : ℂ) ^ m) * hmm
  have hgeo := (hasSum_geometric_of_norm_lt_one (ξ := (3 / 16 : ℂ)) (by norm_num)).mul_left
    (-(1 / 16) : ℂ)
  convert hgeo using 1
  · funext m
    exact hterm m
  · norm_num

/-! ## The six marks and the stop -/

/-- **`Σ_{m≥1} s^m = s/(1 - s) = 1/12`.** -/
theorem hasSum_repeated : HasSum (fun m : ℕ => (1 / 13 : ℝ) ^ (m + 1)) (1 / 12) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 13 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 13)
  convert h using 1
  · funext m; ring
  · norm_num

/-- **The number of consecutive successes before a crossing**: `Pr(K ≥ m) = s^m` for the geometric
law `Pr(K = j) = s^j (1 - s)`. -/
theorem geometric_tail (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    HasSum (fun j : ℕ => s ^ (m + j) * (1 - s)) (s ^ m) := by
  have h := (hasSum_geometric_of_lt_one hs0 hs1).mul_left (s ^ m * (1 - s))
  have hs : 1 - s ≠ 0 := by linarith
  convert h using 1
  · funext j; rw [pow_add]; ring
  · field_simp

/-- **The marks and the stop**: `r₃ = (1/6) Σ s^m = 1/72`, `Pr(a) = s/6 = r₃/(1 + 6r₃) = 1/78`,
`Pr(stop) = 1 - s = 1/(1 + 6r₃) = 12/13`; with `x = P₃/8 = r₃`: `P₃ = 1/9`; the six marks and the stop
add up to one. -/
theorem marks_values :
    (1 / 6 : ℚ) * ((1 / 13) / (1 - 1 / 13)) = 1 / 72 ∧ (1 / 13 : ℚ) / 6 = 1 / 78 ∧
      (1 / 72 : ℚ) / (1 + 6 * (1 / 72)) = 1 / 78 ∧ 1 - (1 / 13 : ℚ) = 12 / 13 ∧
        1 / (1 + 6 * (1 / 72 : ℚ)) = 12 / 13 ∧ 8 * (1 / 72 : ℚ) = 1 / 9 ∧
          6 * (1 / 78 : ℚ) + 12 / 13 = 1 := by
  norm_num

theorem mark_stop_total (x : ℝ) (hx : 0 ≤ x) : 6 * (x / (1 + 6 * x)) + 1 / (1 + 6 * x) = 1 := by
  have : 1 + 6 * x ≠ 0 := by linarith
  field_simp
  ring

/-- **`-Φ/(1 + Φ) = 1/(15 + 3z²)` for `z⁴ = 1`.** -/
theorem neg_Phi_div (z : ℂ) (hz : z ^ 4 = 1) :
    -Problem.System.PhiC z / (1 + Problem.System.PhiC z) = 1 / (15 + 3 * z ^ 2) := by
  have h : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination hz
  unfold Problem.System.PhiC
  rcases mul_eq_zero.1 h with h1 | h1
  · have h2 : z ^ 2 = 1 := by linear_combination h1
    have h4 : z ^ 4 = 1 := hz
    rw [h4, h2]
    norm_num
  · have h2 : z ^ 2 = -1 := by linear_combination h1
    have h4 : z ^ 4 = 1 := hz
    rw [h4, h2]
    norm_num

/-- **`r₃ = -Φ(z)/((5 - z²)(1 + Φ(z))) = 1/72` for all `z⁴ = 1`.** -/
theorem r3_formula (z : ℂ) (hz : z ^ 4 = 1) :
    -Problem.System.PhiC z / ((5 - z ^ 2) * (1 + Problem.System.PhiC z)) = 1 / 72 := by
  have h3 := Problem.System.P12b_third z hz
  have hq : (15 + 3 * z ^ 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    norm_num at h3
  have h5 : (5 - z ^ 2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h3
    norm_num at h3
  have hd : (1 + Problem.System.PhiC z) ≠ 0 := by
    intro h0
    have := neg_Phi_div z hz
    rw [h0, div_zero] at this
    exact (one_div_ne_zero hq) this.symm
  rw [div_mul_eq_div_div_swap, neg_Phi_div z hz, div_div, mul_comm (15 + 3 * z ^ 2) (5 - z ^ 2), h3]

/-! ## The line kernels -/

/-- `A = J - 1` on the five labels. -/
def Aline : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun p q => if p = q then 0 else 1

/-- **The count matrices**: `N₀ = 1`, `N₁ = A`, `N₂ = A² - 4`, `N_k = A N_{k-1} - 3 N_{k-2}`. -/
def Nline : ℕ → Matrix (Fin 5) (Fin 5) ℚ
  | 0 => 1
  | 1 => Aline
  | 2 => Aline * Aline - (4 : ℚ) • 1
  | k + 3 => Aline * Nline (k + 2) - (3 : ℚ) • Nline (k + 1)

/-- `P = J/5`. -/
def Pline : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun _ _ => 1 / 5

/-- `1 - P`. -/
def Qline : Matrix (Fin 5) (Fin 5) ℚ := 1 - Pline

/-- The coefficient on `P`: `1`, then `4 · 3^{k-1}`. -/
def fLine : ℕ → ℚ
  | 0 => 1
  | k + 1 => 4 * 3 ^ k

/-- The coefficient on `1 - P`: `1, -1, -3`, then `g_k = -g_{k-1} - 3 g_{k-2}`. -/
def gLine : ℕ → ℚ
  | 0 => 1
  | 1 => -1
  | 2 => -3
  | k + 3 => -gLine (k + 2) - 3 * gLine (k + 1)

theorem Pline_mul_Pline : Pline * Pline = Pline := by
  ext p q
  simp [Pline, Matrix.mul_apply]
  try norm_num

theorem Pline_mul_Qline : Pline * Qline = 0 := by rw [Qline, Matrix.mul_sub, Matrix.mul_one, Pline_mul_Pline, sub_self]

theorem Qline_mul_Pline : Qline * Pline = 0 := by rw [Qline, Matrix.sub_mul, Matrix.one_mul, Pline_mul_Pline, sub_self]

theorem Qline_mul_Qline : Qline * Qline = Qline := by
  rw [Qline, Matrix.sub_mul, Matrix.one_mul, ← Qline, Pline_mul_Qline, sub_zero]

theorem one_eq_PQ : (1 : Matrix (Fin 5) (Fin 5) ℚ) = Pline + Qline := by
  rw [Qline]; abel

theorem A_eq : Aline = (4 : ℚ) • Pline - Qline := by
  ext p q
  by_cases h : p = q
  · subst h; simp [Aline, Pline, Qline, Matrix.one_apply]; norm_num
  · simp [Aline, Pline, Qline, Matrix.one_apply, h]; norm_num

theorem A_mul (a b : ℚ) : Aline * (a • Pline + b • Qline) = (4 * a) • Pline + (-b) • Qline := by
  rw [A_eq]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Pline_mul_Pline, Pline_mul_Qline,
    Qline_mul_Pline, Qline_mul_Qline, smul_zero, add_zero, zero_add]
  module

/-- **The count matrices on `P` and `1 - P`**: `N_k = f_k P + g_k (1 - P)`. -/
theorem Nline_split : ∀ k, Nline k = fLine k • Pline + gLine k • Qline
  | 0 => by rw [Nline, one_eq_PQ]; simp [fLine, gLine]
  | 1 => by rw [Nline, A_eq]; simp only [fLine, gLine]; module
  | 2 => by
      have h1 : Aline = (4 : ℚ) • Pline + (-1 : ℚ) • Qline := by rw [A_eq]; module
      rw [Nline]
      nth_rewrite 2 [h1]
      rw [A_mul, one_eq_PQ]
      simp only [fLine, gLine]
      module
  | k + 3 => by
      rw [Nline, Nline_split (k + 2), Nline_split (k + 1), A_mul]
      simp only [fLine, gLine]
      module

theorem row_sum_P (p : Fin 5) : ∑ q, Pline p q = 1 := by
  simp [Pline]
  try norm_num

theorem row_sum_Q (p : Fin 5) : ∑ q, Qline p q = 0 := by
  have h1 : ∑ q, (1 : Matrix (Fin 5) (Fin 5) ℚ) p q = 1 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Qline, Matrix.sub_apply, Finset.sum_sub_distrib, h1, row_sum_P, sub_self]

/-- The rows of `N_k`, `k ≥ 1`, add up to `4 · 3^{k-1}`: the strings without immediate reversal. -/
theorem row_sum_Nline (k : ℕ) (p : Fin 5) : ∑ q, Nline (k + 1) p q = 4 * 3 ^ k := by
  rw [Nline_split]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, row_sum_P, row_sum_Q, fLine]
  ring

/-- **`C 1 = s 1`**: the rows of `C = ¼ Σ_{k≥1} N_k/16^k` add up to `1/13`. -/
theorem hasSum_C_row (p : Fin 5) :
    HasSum (fun k : ℕ => (1 / 4 : ℝ) * ((∑ q, Nline (k + 1) p q : ℚ) : ℝ) / 16 ^ (k + 1)) (1 / 13) := by
  have hgeo := (hasSum_geometric_of_lt_one (r := (3 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 16)
  convert hgeo using 1
  · funext k
    rw [row_sum_Nline]
    push_cast
    rw [div_pow, pow_succ]
    field_simp
    try ring
  · norm_num

/-- The kernel of the signed returns by first and last line, taken from the returns of the charged
source: `𝚽(z) = -z⁴/(16 + 3z²) P + z⁴(1 - z²)/(64 + 8z² + 3z⁴) (1 - P)`. -/
noncomputable def lineKernel (z : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  (-z ^ 4 / (16 + 3 * z ^ 2)) • (Pline.map (fun q : ℚ => (q : ℂ))) +
    (z ^ 4 * (1 - z ^ 2) / (64 + 8 * z ^ 2 + 3 * z ^ 4)) • (Qline.map (fun q : ℚ => (q : ℂ)))

/-- **`-𝚽(i) = P/13 - 2(1 - P)/59`.** -/
theorem neg_lineKernel_I :
    -lineKernel Complex.I = (1 / 13 : ℂ) • (Pline.map (fun q : ℚ => (q : ℂ))) -
      (2 / 59 : ℂ) • (Qline.map (fun q : ℚ => (q : ℂ))) := by
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  rw [lineKernel, h2, h4]
  have e1 : (-1 / (16 + 3 * -1) : ℂ) = -(1 / 13) := by norm_num
  have e2 : ((1 : ℂ) * (1 - -1) / (64 + 8 * -1 + 3 * 1)) = 2 / 59 := by norm_num
  rw [e1, e2, neg_add, neg_smul, neg_neg]
  abel

end ClosedDescription.EndpointWeights
