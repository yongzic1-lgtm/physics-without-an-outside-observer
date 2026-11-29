import Mathlib

/-!
# Problem 11 (c), (d): the family with `m` labels, for every odd `m ≥ 3`

Seat LC5. All quantities are rational numbers. `r a = 1 - 2/a`, `choose2 x = x (x - 1)/2` (the
binomial coefficient `binom(x, 2)` on integers), `p = binom(m, 2)`; `b m` is `b_m` with the values the
problem states (`b₃ = 2`, `b₅ = 3`, `b_m = 0` for `m ≥ 7`; `b_count` checks them against the graph
`G_m` for `m = 3, 5, 7, 9`). `pair1 … pair6` are the six pairs; the third pair and the second entry
of the fifth are used only for `m ≥ 5`, as in the source. `denominators m` is
`{1, binom(m,2), (m-2)² - 1, binom(m-2,2), binom(m-1,2)} \ {0}` and `q a n = r_a² / n`.

The statements and most proofs follow the draft of CXL3 (`../CXL3/Problem/Family.lean`); repaired:
the rational evaluations (`decide` does not evaluate `ℚ`; `norm_num` does), the bounds for `m ≥ 7`,
and the finite case analysis of 11 (d).
-/

namespace Problem.Family

/-- `b_m`: `b₃ = 2`, `b₅ = 3`, `b_m = 0` otherwise (the values stated in the problem). -/
def b (m : ℕ) : ℕ := if m = 3 then 2 else if m = 5 then 3 else 0

/-- `binom(x, 2) = x (x - 1)/2`. -/
def choose2 (x : ℚ) : ℚ := x * (x - 1) / 2

/-- `r_a = 1 - 2/a`. -/
def r (a : ℚ) : ℚ := 1 - 2 / a

/-- `q(a, n) = r_a² / n`. -/
def q (a n : ℚ) : ℚ := r a ^ 2 / n

def pair1 (m : ℕ) : ℚ × ℚ := (((m : ℚ) - 1) / (2 * (m : ℚ)), 2 / (m : ℚ))

def pair2 (m : ℕ) : ℚ × ℚ := (((m : ℚ) - 2) / (m : ℚ), r m)

def pair3 (m : ℕ) : ℚ × ℚ := (((m : ℚ) - 4) / ((m : ℚ) - 2), r ((m : ℚ) - 2))

def pair4 (m : ℕ) : ℚ × ℚ :=
  (((b m : ℚ) ^ 2) / ((m : ℚ) ^ 2 * choose2 m), q m (choose2 m))

/-- The denominator `(m - 1)(m + 1)(m - 2)` of the first entry of the fifth pair. -/
def den5 (m : ℕ) : ℚ := ((m : ℚ) - 1) * ((m : ℚ) + 1) * ((m : ℚ) - 2)

def pair5 (m : ℕ) : ℚ × ℚ := (1 / den5 m, q ((m : ℚ) - 2) (((m : ℚ) - 2) ^ 2 - 1))

def pair6 (m : ℕ) : ℚ × ℚ := ((m : ℚ) ^ 2 - (m : ℚ) - 1, (m : ℚ) - 2 + (2 : ℚ) ^ (m - 1))

/-- A pair has equal entries. -/
def Eq2 (x : ℚ × ℚ) : Prop := x.1 = x.2

/-- `{1, binom(m,2), (m-2)² - 1, binom(m-2,2), binom(m-1,2)} \ {0}`. -/
def denominators (m : ℕ) : Finset ℚ :=
  ({1, choose2 m, ((m : ℚ) - 2) ^ 2 - 1, choose2 ((m : ℚ) - 2), choose2 ((m : ℚ) - 1)} :
    Finset ℚ).erase 0

/-- `b_m` against the graph `G_m` for `m = 3, 5, 7, 9`: the number of labels `t` for which the
neighbour `{0, 1} △ g_t` of the two-set `{0, 1}` has two elements. -/
theorem b_count :
    (Finset.univ.filter fun t : Fin 3 => (symmDiff {0, 1} (Finset.univ.erase t)).card = 2).card = 2 ∧
    (Finset.univ.filter fun t : Fin 5 => (symmDiff {0, 1} (Finset.univ.erase t)).card = 2).card = 3 ∧
    (Finset.univ.filter fun t : Fin 7 => (symmDiff {0, 1} (Finset.univ.erase t)).card = 2).card = 0 ∧
    (Finset.univ.filter fun t : Fin 9 => (symmDiff {0, 1} (Finset.univ.erase t)).card = 2).card = 0 := by
  decide +kernel

/-- In the first pair, clearing the nonzero denominators leaves `m (m - 5) = 0`. -/
theorem first_forces_five (m : ℕ) (hm : 3 ≤ m) (h : Eq2 (pair1 m)) : m = 5 := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  change ((m : ℚ) - 1) / (2 * (m : ℚ)) = 2 / (m : ℚ) at h
  have hc := (div_eq_div_iff (ne_of_gt (mul_pos (by norm_num : (0 : ℚ) < 2) hm0))
    (ne_of_gt hm0)).mp h
  have hz : (m : ℚ) * ((m : ℚ) - 5) = 0 := by nlinarith only [hc]
  have h5 : (m : ℚ) - 5 = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hm0)
  exact_mod_cast (show (m : ℚ) = 5 by linarith only [h5])

/-- **Problem 11 (c)**. "All six pairs have equal entries if and only if `m = 5`" (odd `m ≥ 3`; the
third pair and the fifth are defined for `m ≥ 5`). -/
theorem P11c_all_six_iff (m : ℕ) (hm : 3 ≤ m) (_hodd : Odd m) :
    (5 ≤ m ∧ Eq2 (pair1 m) ∧ Eq2 (pair2 m) ∧ Eq2 (pair3 m) ∧ Eq2 (pair4 m) ∧ Eq2 (pair5 m) ∧
      Eq2 (pair6 m)) ↔ m = 5 := by
  constructor
  · rintro ⟨_, hfirst, _⟩
    exact first_forces_five m hm hfirst
  · rintro rfl
    refine ⟨le_refl 5, ?_⟩
    norm_num [Eq2, pair1, pair2, pair3, pair4, pair5, pair6, den5, q, r, b, choose2]

/-- **Problem 11 (c)**, the values at `m = 5`: `2/5, 3/5, 1/3, 9/250, 1/72, 19`. -/
theorem P11c_values_at_five :
    pair1 5 = (2 / 5, 2 / 5) ∧ pair2 5 = (3 / 5, 3 / 5) ∧ pair3 5 = (1 / 3, 1 / 3) ∧
    pair4 5 = (9 / 250, 9 / 250) ∧ pair5 5 = (1 / 72, 1 / 72) ∧ pair6 5 = (19, 19) := by
  norm_num [pair1, pair2, pair3, pair4, pair5, pair6, den5, q, r, b, choose2]

/-- **Problem 11 (c)**, `m = 3`: "the first and the fourth differ"; the second and the sixth (the
other pairs defined at `m = 3`) have equal entries. -/
theorem P11c_at_three :
    ¬ Eq2 (pair1 3) ∧ Eq2 (pair2 3) ∧ ¬ Eq2 (pair4 3) ∧ Eq2 (pair6 3) := by
  norm_num [Eq2, pair1, pair2, pair4, pair6, q, r, b, choose2]

/-- The sixth pair differs from `m = 6` on (`(m - 1)² < 2^(m-1)`). -/
theorem sixth_growth (m : ℕ) (hm : 6 ≤ m) : (pair6 m).1 < (pair6 m).2 := by
  have grow (k : ℕ) : ((k : ℚ) + 5) ^ 2 < (2 : ℚ) ^ (k + 5) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k.succ + 5 = (k + 5) + 1 by omega, pow_succ (2 : ℚ) (k + 5), Nat.cast_succ]
      have hk : 0 ≤ (k : ℚ) := by positivity
      nlinarith only [ih, hk, sq_nonneg (k : ℚ)]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 6 := ⟨m - 6, by omega⟩
  simp only [pair6, show k + 6 - 1 = k + 5 by omega, Nat.cast_add, Nat.cast_ofNat]
  nlinarith only [grow k]

/-- For `m ≥ 7` every denominator `n` is positive and `9 n < (m-1)(m+1)(m-2)`. -/
theorem den_bounds (m : ℕ) (hm : 7 ≤ m) (n : ℚ) (hn : n ∈ denominators m) :
    0 < n ∧ 9 * n < den5 m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 7 := ⟨m - 7, by omega⟩
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have hk2 : (0 : ℚ) ≤ (k : ℚ) ^ 2 := sq_nonneg _
  have hk3 : (0 : ℚ) ≤ (k : ℚ) * (k : ℚ) ^ 2 := mul_nonneg hk hk2
  simp only [denominators, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hn
  obtain ⟨-, hn⟩ := hn
  simp only [den5, choose2, Nat.cast_add, Nat.cast_ofNat] at hn ⊢
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> constructor <;> nlinarith [hk, hk2, hk3]

/-- From `a ≥ 3`: `9 r_a² ≥ 1`, so every `q(a, n)` exceeds the first entry of the fifth pair. -/
theorem fifth_lt_q (m : ℕ) (hm : 7 ≤ m) (a n : ℚ) (ha : 3 ≤ a) (hn : n ∈ denominators m) :
    (pair5 m).1 < q a n := by
  obtain ⟨hn0, hbound⟩ := den_bounds m hm n hn
  have hD : 0 < den5 m := by linarith
  have ha0 : 0 < a := by linarith
  have hfrac : 2 / a ≤ (2 / 3 : ℚ) := (div_le_iff₀ ha0).2 (by linarith)
  have hr : (1 / 3 : ℚ) ≤ r a := by unfold r; linarith only [hfrac]
  have hs : 1 ≤ 9 * (r a) ^ 2 := by
    nlinarith only [hr, sq_nonneg (r a - 1 / 3)]
  change 1 / den5 m < (r a) ^ 2 / n
  apply (div_lt_div_iff₀ hD hn0).2
  nlinarith only [hbound, mul_le_mul_of_nonneg_right hs (le_of_lt hD)]

/-- **Problem 11 (c)**, odd `m ≥ 7`: "exactly the first, fourth, fifth and sixth differ". -/
theorem P11c_large_odd (m : ℕ) (hm : 7 ≤ m) (_hodd : Odd m) :
    ¬ Eq2 (pair1 m) ∧ Eq2 (pair2 m) ∧ Eq2 (pair3 m) ∧ ¬ Eq2 (pair4 m) ∧ ¬ Eq2 (pair5 m) ∧
      ¬ Eq2 (pair6 m) := by
  have hmQ : (7 : ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℚ) < m := by linarith
  have hx0 : 0 < (m : ℚ) - 2 := by linarith
  have ratio (x : ℚ) (hx : x ≠ 0) : (x - 2) / x = r x := by
    unfold r
    field_simp [hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := first_forces_five m (by omega) h
    omega
  · exact ratio m (ne_of_gt hm0)
  · change ((m : ℚ) - 4) / ((m : ℚ) - 2) = r ((m : ℚ) - 2)
    rw [← ratio ((m : ℚ) - 2) (ne_of_gt hx0)]
    ring
  · have hb : b m = 0 := by
      simp [b, show m ≠ 3 by omega, show m ≠ 5 by omega]
    have hp : 0 < choose2 m :=
      div_pos (mul_pos hm0 (by linarith : 0 < (m : ℚ) - 1)) (by norm_num)
    have hr : 0 < r m := by
      rw [← ratio m (ne_of_gt hm0)]
      exact div_pos hx0 hm0
    have hq : 0 < q m (choose2 m) := div_pos (pow_pos hr 2) hp
    intro h
    change ((b m : ℚ) ^ 2) / ((m : ℚ) ^ 2 * choose2 m) = q m (choose2 m) at h
    rw [hb] at h
    norm_num at h
    linarith
  · have hn0 : 0 < ((m : ℚ) - 2) ^ 2 - 1 := by
      nlinarith only [hmQ, sq_nonneg ((m : ℚ) - 7)]
    have hn : ((m : ℚ) - 2) ^ 2 - 1 ∈ denominators m := by
      simp [denominators, ne_of_gt hn0]
    exact ne_of_lt (fifth_lt_q m hm ((m : ℚ) - 2) _ (by linarith) hn)
  · exact ne_of_lt (sixth_growth m (by omega))

/-- **Problem 11 (c)**. "`(m−2)(m−3) = (m+1)(m−4)²` has the roots `5`, `(3 ± √17)/2`." -/
theorem P11c_cubic_real_roots (x : ℝ) :
    (x - 2) * (x - 3) = (x + 1) * (x - 4) ^ 2 ↔
      x = 5 ∨ x = (3 + Real.sqrt 17) / 2 ∨ x = (3 - Real.sqrt 17) / 2 := by
  have hs : (Real.sqrt 17) ^ 2 = (17 : ℝ) := Real.sq_sqrt (by norm_num)
  have hf : ((x - 2) * (x - 3) = (x + 1) * (x - 4) ^ 2) ↔
      (x - 5) * (x ^ 2 - 3 * x - 2) = 0 := by
    constructor <;> intro h <;> linear_combination -h
  rw [hf, mul_eq_zero]
  constructor
  · rintro (h5 | hq)
    · exact Or.inl (by linarith)
    · have hlin : (2 * x - 3 - Real.sqrt 17) * (2 * x - 3 + Real.sqrt 17) = 0 := by
        nlinarith only [hq, hs]
      rcases mul_eq_zero.mp hlin with hp | hm
      · exact Or.inr (Or.inl (by linarith only [hp]))
      · exact Or.inr (Or.inr (by linarith only [hm]))
  · rintro (rfl | rfl | rfl)
    · left
      norm_num
    · right
      nlinarith only [hs]
    · right
      nlinarith only [hs]

/-- The integer root of the cubic is `5` only. -/
theorem P11c_cubic_integer_roots (x : ℤ) :
    (x - 2) * (x - 3) = (x + 1) * (x - 4) ^ 2 ↔ x = 5 := by
  constructor
  · intro h
    have hf : (x - 5) * (x ^ 2 - 3 * x - 2) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hf with h5 | hq
    · omega
    · by_cases hlo : x ≤ -1
      · nlinarith only [hq, mul_nonneg (show 0 ≤ -x - 1 by omega) (show 0 ≤ 4 - x by omega)]
      by_cases hhi : 4 ≤ x
      · nlinarith only [hq, mul_nonneg (show 0 ≤ x + 1 by omega) (show 0 ≤ x - 4 by omega)]
      have hx₀ : 0 ≤ x := by omega
      have hx₃ : x ≤ 3 := by omega
      interval_cases x <;> norm_num at hq
  · rintro rfl
    norm_num

/-- **Problem 11 (d)**, with the first entry of the fifth pair: "the positive solutions of
`q(a,n) = 1/((m−1)(m+1)(m−2))` are `(a,n) = (3,8)` at `m = 5` and none for other odd `m`"
(`2 ≤ a ≤ m`, `n` in the denominators). -/
theorem P11d_fifth_solutions (m a : ℕ) (n : ℚ) (hm : 3 ≤ m) (hodd : Odd m) :
    (2 ≤ a ∧ a ≤ m ∧ n ∈ denominators m ∧ 0 < q a n ∧ q a n = (pair5 m).1) ↔
      m = 5 ∧ a = 3 ∧ n = 8 := by
  constructor
  · rintro ⟨ha2, ham, hn, hpos, heq⟩
    by_cases hlarge : 7 ≤ m
    · have ha3 : 3 ≤ a := by
        by_contra h
        have ha : a = 2 := by omega
        subst ha
        norm_num [q, r] at hpos
      have haQ : (3 : ℚ) ≤ a := by exact_mod_cast ha3
      exact absurd heq (ne_of_gt (fifth_lt_q m hlarge a n haQ hn))
    obtain ⟨k, hk⟩ := hodd
    have hsmall : m = 3 ∨ m = 5 := by omega
    simp only [denominators, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hsmall with rfl | rfl
    all_goals
      rcases hn.2 with rfl | rfl | rfl | rfl | rfl <;> interval_cases a <;>
        first
        | (exfalso; norm_num [q, r, pair5, den5, choose2] at heq; done)
        | (exfalso; norm_num [choose2] at hn; done)
        | (refine ⟨rfl, rfl, ?_⟩; norm_num [choose2])
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, ?_, by norm_num [q, r], by norm_num [q, r, pair5, den5]⟩
    norm_num [denominators, choose2]

/-- **Problem 11 (d)**, with the first entry of the fourth pair: "`(5,10)` at `m = 5` and none for
other odd `m`". -/
theorem P11d_fourth_solutions (m a : ℕ) (n : ℚ) (hm : 3 ≤ m) (hodd : Odd m) :
    (2 ≤ a ∧ a ≤ m ∧ n ∈ denominators m ∧ 0 < q a n ∧ q a n = (pair4 m).1) ↔
      m = 5 ∧ a = 5 ∧ n = 10 := by
  constructor
  · rintro ⟨ha2, ham, hn, hpos, heq⟩
    by_cases hlarge : 7 ≤ m
    · have hz : q a n = 0 := by
        rw [heq]
        simp [pair4, b, show m ≠ 3 by omega, show m ≠ 5 by omega]
      exact absurd hz (ne_of_gt hpos)
    obtain ⟨k, hk⟩ := hodd
    have hsmall : m = 3 ∨ m = 5 := by omega
    simp only [denominators, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hsmall with rfl | rfl
    all_goals
      rcases hn.2 with rfl | rfl | rfl | rfl | rfl <;> interval_cases a <;>
        first
        | (exfalso; norm_num [q, r, pair4, b, choose2] at heq; done)
        | (exfalso; norm_num [choose2] at hn; done)
        | (exfalso; norm_num [q, r] at hpos; done)
        | (refine ⟨rfl, rfl, ?_⟩; norm_num [choose2])
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, ?_, by norm_num [q, r], ?_⟩
    · norm_num [denominators, choose2]
    · norm_num [q, r, pair4, b, choose2]

end Problem.Family
