import Mathlib
import Problem.Tables
import Problem.Unit

/-!
# Endpoint and first-return weights, V: the return at a junction and the integer check

At a junction of `m ≥ 2` interchangeable lines a permutation-invariant unitary is, up to an overall
phase, `1 + (e^{iδ} - 1) J/m` (`Problem.Unit.theorem2_free_angle`). Its diagonal entry is the return
amplitude `(m - 1 + e^{iδ})/m` (`junction_diag`).

* `p_ret(m) = |m - 1 + e^{iδ}|²/m² = (1 - 2/m)² + 4(m-1)/m² cos²(δ/2)` (`retProb_formula`), so the
  modulus is at least `|1 - 2/m|` (`retAmp_norm_ge`), with equality exactly at `δ = π mod 2π`
  (`retProb_eq_iff`); `a(1) = 1`, and at `δ = π`: `a(5) = 3/5`, `a(3) = 1/3` (`retModulus_values`).
* With the two endpoint readings matched to the walk, `P₅ = 10 · 9/250 = 9/25`, `P₃ = 8 · 1/72 = 1/9`,
  both junction phases are `π` (`junction_phases`); the shared reflection gives the same diagonal
  probabilities (`reflection_diag`).
* **The integer check.** For the weight `9/250` the positive integer solutions of
  `(n' - 2)²/(n'² n) = 9/250` are `(5, 10)` alone (`reflectionWeight_first_iff`); for `1/72` they are
  `(1, 72)`, `(3, 8)`, `(4, 18)`, `(6, 32)`, `(12, 50)` (`reflectionWeight_second_iff`), every positive
  `n'` allowed. Distinguishing `n` records in dimension `16` bounds `n ≤ 16`, and of the five only
  `(3, 8)` obeys it (`selection_second`).
* With `t = sin²(δ/2)` the admissible values form finite sets `D(r)`; `9/250` admits `46` pairs and
  `1/72` admits `25`; `D(9/250) ∩ D(1/72) = {1}`, at `t = 1` the pairs `(5, 10)` and `(3, 8)`
  (`card_admissible_first`, `card_admissible_second`, `Dset_inter`, `pairs_at_one_first`,
  `pairs_at_one_second`); a common angle forces the reflection and both pairs (`joint_solution`).
-/

namespace ClosedDescription.EndpointWeights

open Real

/-! ## The return at a junction -/

/-- The return amplitude at a junction of `m` lines with the phase `δ` on the uniform line:
`(m - 1 + e^{iδ})/m`. -/
noncomputable def retAmp (m : ℕ) (δ : ℝ) : ℂ := ((m : ℂ) - 1 + Complex.exp (δ * Complex.I)) / m

/-- The return probability `p_ret(m) = |(m - 1 + e^{iδ})/m|²`. -/
noncomputable def retProb (m : ℕ) (δ : ℝ) : ℝ := Complex.normSq (retAmp m δ)

/-- The return modulus: `a(m) = √p_ret(m)` for `m ≥ 2`, and `a(1) = 1`. -/
noncomputable def retModulus (m : ℕ) (δ : ℝ) : ℝ := if m = 1 then 1 else ‖retAmp m δ‖

/-- **The diagonal entry of `e^{iθ}(1 + (e^{iδ} - 1) J/m)` is `e^{iθ}(m - 1 + e^{iδ})/m`.** -/
theorem junction_diag (m : ℕ) (hm : 1 ≤ m) (θ δ : ℝ) (t : Fin m) :
    Problem.Unit.freeXi m θ δ t t = Complex.exp (θ * Complex.I) * retAmp m δ := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simp only [Problem.Unit.freeXi, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
    Problem.Tables.ones, smul_eq_mul, retAmp]
  field_simp
  ring

/-- … whose modulus is that of the return amplitude. -/
theorem norm_junction_diag (m : ℕ) (hm : 1 ≤ m) (θ δ : ℝ) (t : Fin m) :
    ‖Problem.Unit.freeXi m θ δ t t‖ = ‖retAmp m δ‖ := by
  rw [junction_diag m hm, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **`p_ret(m) = (1 - 2/m)² + 4(m - 1)/m² cos²(δ/2)`.** -/
theorem retProb_formula (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) :
    retProb m δ = (1 - 2 / (m : ℝ)) ^ 2 + 4 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 * Real.cos (δ / 2) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hc : Real.cos (δ / 2) ^ 2 = 1 / 2 + Real.cos δ / 2 := by
    rw [Real.cos_sq (δ / 2)]
    ring_nf
  have hs : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := Real.sin_sq δ
  rw [retProb, retAmp, Complex.normSq_div, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hc]
  field_simp
  nlinarith [hs]

/-- In terms of `t = sin²(δ/2)`: `p_ret(m) = 1 - 4(m - 1) t/m²`. -/
theorem retProb_sin (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) :
    retProb m δ = 1 - 4 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 * Real.sin (δ / 2) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [retProb_formula m hm, Real.sin_sq]
  field_simp
  ring

/-- **The modulus is at least `|1 - 2/m|`.** -/
theorem retAmp_norm_ge (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) : |1 - 2 / (m : ℝ)| ≤ ‖retAmp m δ‖ := by
  rw [Complex.norm_def]
  apply Real.abs_le_sqrt
  have h := retProb_formula m hm δ
  rw [retProb] at h
  rw [h]
  have : 0 ≤ 4 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 * Real.cos (δ / 2) ^ 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  linarith

/-- **`p_ret(m) = (1 - 2/m)²` exactly at `δ = π mod 2π`** (`m ≥ 2`). -/
theorem retProb_eq_iff (m : ℕ) (hm : 2 ≤ m) (δ : ℝ) :
    retProb m δ = (1 - 2 / (m : ℝ)) ^ 2 ↔ ∃ k : ℤ, δ = Real.pi + 2 * Real.pi * k := by
  rw [retProb_formula m (by omega)]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < 4 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by
    apply div_pos <;> nlinarith
  constructor
  · intro h
    have h0 : Real.cos (δ / 2) ^ 2 = 0 := by
      have : 4 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 * Real.cos (δ / 2) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    have : Real.cos ((Real.pi + 2 * Real.pi * k) / 2) = 0 :=
      Real.cos_eq_zero_iff.2 ⟨k, by ring⟩
    rw [this]
    ring

/-- At `δ = π` the return amplitude is `1 - 2/m`. -/
theorem retAmp_pi (m : ℕ) (hm : 1 ≤ m) : retAmp m Real.pi = 1 - 2 / (m : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [retAmp, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
  field_simp
  push_cast
  ring

/-- **`a(1) = 1`, `a(5) = 3/5`, `a(3) = 1/3`** at `δ = π`. -/
theorem retModulus_values :
    retModulus 1 Real.pi = 1 ∧ retModulus 5 Real.pi = 3 / 5 ∧ retModulus 3 Real.pi = 1 / 3 := by
  refine ⟨by simp [retModulus], ?_, ?_⟩
  · rw [retModulus, if_neg (by norm_num), retAmp_pi 5 (by norm_num)]
    have : (1 - 2 / ((5 : ℕ) : ℂ)) = ((3 / 5 : ℝ) : ℂ) := by push_cast; norm_num
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  · rw [retModulus, if_neg (by norm_num), retAmp_pi 3 (by norm_num)]
    have : (1 - 2 / ((3 : ℕ) : ℂ)) = ((1 / 3 : ℝ) : ℂ) := by push_cast; norm_num
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- **The junction phases from the two endpoint readings**: if the weights at five lines among ten
labels and at three lines among eight labels are `9/250` and `1/72`, then `P₅ = 9/25`, `P₃ = 1/9`, and
`δ₅ = δ₃ = π mod 2π`. -/
theorem junction_phases (δ5 δ3 : ℝ) (h5 : retProb 5 δ5 / 10 = 9 / 250)
    (h3 : retProb 3 δ3 / 8 = 1 / 72) :
    retProb 5 δ5 = 9 / 25 ∧ retProb 3 δ3 = 1 / 9 ∧
      (∃ k : ℤ, δ5 = Real.pi + 2 * Real.pi * k) ∧ (∃ k : ℤ, δ3 = Real.pi + 2 * Real.pi * k) := by
  have e5 : retProb 5 δ5 = 9 / 25 := by linarith
  have e3 : retProb 3 δ3 = 1 / 9 := by linarith
  refine ⟨e5, e3, (retProb_eq_iff 5 (by norm_num) δ5).1 ?_, (retProb_eq_iff 3 (by norm_num) δ3).1 ?_⟩
  · rw [e5]; norm_num
  · rw [e3]; norm_num

/-- The shared reflection `e^{iφ}(2P - 1)` has the same diagonal probability `(1 - 2/m)²`. -/
theorem reflection_diag (m : ℕ) (hm : 1 ≤ m) (φ : ℝ) (t : Fin m) :
    ‖(Complex.exp (φ * Complex.I) • ((2 / (m : ℂ)) • Problem.Tables.ones m ℂ - 1)) t t‖ ^ 2 =
      (1 - 2 / (m : ℝ)) ^ 2 := by
  have hval : ((2 / (m : ℂ)) • Problem.Tables.ones m ℂ - 1) t t = (((2 / (m : ℝ)) - 1 : ℝ) : ℂ) := by
    simp [Problem.Tables.ones, Matrix.one_apply_eq]
  rw [Matrix.smul_apply, hval, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-! ## The integer check -/

/-- The equality weight at the reflection, `(1 - 2/n')²/n`. -/
def reflectionWeight (n' n : ℕ) : ℚ := (1 - 2 / (n' : ℚ)) ^ 2 / n

theorem reflectionWeight_eq_iff (n' n : ℕ) (hn' : 0 < n') (hn : 0 < n) (p q : ℕ) (hq : 0 < q) :
    reflectionWeight n' n = (p : ℚ) / q ↔ (q : ℤ) * ((n' : ℤ) - 2) ^ 2 = p * n * n' ^ 2 := by
  have h1 : (n' : ℚ) ≠ 0 := by exact_mod_cast hn'.ne'
  have h2 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h3 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [reflectionWeight, div_eq_div_iff h2 h3]
  rw [show (1 - 2 / (n' : ℚ)) ^ 2 = ((n' : ℚ) - 2) ^ 2 / (n' : ℚ) ^ 2 by field_simp]
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h1)]
  constructor
  · intro h
    have : ((q : ℤ) * ((n' : ℤ) - 2) ^ 2 : ℚ) = (p * n * n' ^ 2 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((q : ℤ) * ((n' : ℤ) - 2) ^ 2 : ℚ) = (p * n * n' ^ 2 : ℤ) := by exact_mod_cast h
    push_cast at this
    linarith

/-- The divisibility step: `n'² ∣ c (n' - 2)²` forces `n'² ∣ 4c`. -/
theorem sq_dvd_of_dvd (n' c : ℤ) (h : n' ^ 2 ∣ c * (n' - 2) ^ 2) : n' ^ 2 ∣ 4 * c := by
  have hcop : IsCoprime (n' ^ 2) (1 - n') := by
    apply IsCoprime.pow_left
    exact ⟨1, 1, by ring⟩
  have h1 : n' ^ 2 ∣ (4 * c) * (1 - n') := by
    have e : (4 * c) * (1 - n') = c * (n' - 2) ^ 2 - n' ^ 2 * c := by ring
    rw [e]
    exact dvd_sub h (dvd_mul_right _ _)
  exact hcop.dvd_of_dvd_mul_right h1

/-- **The weight `9/250`**: `250(n' - 2)² = 9 n n'²` in positive integers only at `(5, 10)`; the steps
of the proof: `n'²` divides `1000`, so `n' ∈ {1, 2, 5, 10}`; `n' = 2` gives nothing, and of
`n = 250/9, 10, 160/9` only `10` is an integer. -/
theorem int_first (n' n : ℕ) (hn' : 0 < n') (hn : 0 < n) :
    250 * ((n' : ℤ) - 2) ^ 2 = 9 * n * n' ^ 2 ↔ n' = 5 ∧ n = 10 := by
  constructor
  · intro h
    have hd : ((n' : ℤ)) ^ 2 ∣ 4 * 250 := by
      apply sq_dvd_of_dvd
      rw [h]
      exact Dvd.intro_left _ rfl
    have hle : (n' : ℤ) ^ 2 ≤ 1000 := Int.le_of_dvd (by norm_num) (by simpa using hd)
    have hn31 : n' ≤ 31 := by
      by_contra hc
      push_neg at hc
      have : (32 : ℤ) ≤ n' := by exact_mod_cast hc
      nlinarith
    interval_cases n' <;> omega
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem int_first_candidates :
    ((1 - 2 / (1 : ℚ)) ^ 2 / (250 / 9) = 9 / 250) ∧ ((1 - 2 / (5 : ℚ)) ^ 2 / 10 = 9 / 250) ∧
      ((1 - 2 / (10 : ℚ)) ^ 2 / (160 / 9) = 9 / 250) := by
  norm_num

theorem sq_dvd_thousand : ∀ n' : Fin 32, 0 < (n' : ℕ) →
    (((n' : ℕ) ^ 2 ∣ 1000) ↔ (n' : ℕ) = 1 ∨ (n' : ℕ) = 2 ∨ (n' : ℕ) = 5 ∨ (n' : ℕ) = 10) := by
  decide

/-- **The weight `9/250` at the reflection**: among all positive integers, `(n', n) = (5, 10)`. -/
theorem reflectionWeight_first_iff (n' n : ℕ) (hn' : 0 < n') (hn : 0 < n) :
    reflectionWeight n' n = 9 / 250 ↔ n' = 5 ∧ n = 10 := by
  have e : (9 / 250 : ℚ) = ((9 : ℕ) : ℚ) / ((250 : ℕ) : ℚ) := by norm_num
  rw [e, reflectionWeight_eq_iff n' n hn' hn 9 250 (by norm_num), ← int_first n' n hn' hn]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith

/-- **The weight `1/72`**: `72(n' - 2)² = n n'²` in positive integers exactly at `(1, 72)`, `(3, 8)`,
`(4, 18)`, `(6, 32)`, `(12, 50)`. -/
theorem int_second (n' n : ℕ) (hn' : 0 < n') (hn : 0 < n) :
    72 * ((n' : ℤ) - 2) ^ 2 = n * n' ^ 2 ↔
      (n' = 1 ∧ n = 72) ∨ (n' = 3 ∧ n = 8) ∨ (n' = 4 ∧ n = 18) ∨ (n' = 6 ∧ n = 32) ∨
        (n' = 12 ∧ n = 50) := by
  constructor
  · intro h
    have hd : ((n' : ℤ)) ^ 2 ∣ 4 * 72 := by
      apply sq_dvd_of_dvd
      rw [h]
      exact Dvd.intro_left _ rfl
    have hle : (n' : ℤ) ^ 2 ≤ 288 := Int.le_of_dvd (by norm_num) (by simpa using hd)
    have hn16 : n' ≤ 16 := by
      by_contra hc
      push_neg at hc
      have : (17 : ℤ) ≤ n' := by exact_mod_cast hc
      nlinarith
    interval_cases n' <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **The weight `1/72` at the reflection, every positive `n'` allowed**: five solutions. -/
theorem reflectionWeight_second_iff (n' n : ℕ) (hn' : 0 < n') (hn : 0 < n) :
    reflectionWeight n' n = 1 / 72 ↔
      (n' = 1 ∧ n = 72) ∨ (n' = 3 ∧ n = 8) ∨ (n' = 4 ∧ n = 18) ∨ (n' = 6 ∧ n = 32) ∨
        (n' = 12 ∧ n = 50) := by
  have e : (1 / 72 : ℚ) = ((1 : ℕ) : ℚ) / ((72 : ℕ) : ℚ) := by norm_num
  rw [e, reflectionWeight_eq_iff n' n hn' hn 1 72 (by norm_num), ← int_second n' n hn' hn]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith

/-- **The selection**: of the five solutions for `1/72` only `(3, 8)` obeys `n ≤ 16`, the
bound of distinguishing `n` records in dimension `16` (`records_le_dim`). -/
theorem selection_second (n' n : ℕ) (hn' : 0 < n') (hn : 0 < n) (h16 : n ≤ 16) :
    reflectionWeight n' n = 1 / 72 ↔ n' = 3 ∧ n = 8 := by
  rw [reflectionWeight_second_iff n' n hn' hn]
  omega

/-- The weight `9/250` within the same bound: `(5, 10)`. -/
theorem selection_first (n' n : ℕ) (hn' : 0 < n') (hn : 0 < n) :
    reflectionWeight n' n = 9 / 250 ↔ n' = 5 ∧ n = 10 :=
  reflectionWeight_first_iff n' n hn' hn

/-! ## The joint solution with a common angle -/

/-- `t = m²(1 - n r)/(4(m - 1))`. -/
def tval (r : ℚ) (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) ^ 2 * (1 - p.2 * r) / (4 * ((p.1 : ℚ) - 1))

/-- The pairs `2 ≤ m ≤ 5`, `1 ≤ n ≤ 16` whose `t` lies in `[0, 1]`. -/
def admissiblePairs (r : ℚ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 5 ×ˢ Finset.Icc 1 16).filter fun p => 0 ≤ tval r p ∧ tval r p ≤ 1

/-- `D(r)`: the admissible values of `t = sin²(δ/2)`. -/
def Dset (r : ℚ) : Finset ℚ := (admissiblePairs r).image (tval r)

/-- **The first weight admits `46` integer pairs.** -/
theorem card_admissible_first : (admissiblePairs (9 / 250)).card = 46 := by decide +kernel

/-- **The second weight admits `25`.** -/
theorem card_admissible_second : (admissiblePairs (1 / 72)).card = 25 := by decide +kernel

/-- **`D(9/250) ∩ D(1/72) = {1}`.** -/
theorem Dset_inter : Dset (9 / 250) ∩ Dset (1 / 72) = {1} := by decide +kernel

/-- **At `t = 1` the pairs `(5, 10)` …** -/
theorem pairs_at_one_first :
    (admissiblePairs (9 / 250)).filter (fun p => tval (9 / 250) p = 1) = {(5, 10)} := by
  decide +kernel

/-- **… and `(3, 8)`.** -/
theorem pairs_at_one_second :
    (admissiblePairs (1 / 72)).filter (fun p => tval (1 / 72) p = 1) = {(3, 8)} := by
  decide +kernel

/-- **The single-line case would need `n r = 1`, impossible for `n ≤ 16`.** -/
theorem single_line_impossible : ∀ n ∈ Finset.Icc (1 : ℕ) 16,
    (n : ℚ) * (9 / 250) ≠ 1 ∧ (n : ℚ) * (1 / 72) ≠ 1 := by
  decide +kernel

/-- The reading at a junction in terms of `t`: `p_ret(m)/n = r ⇔ t = m²(1 - n r)/(4(m - 1))`. -/
theorem retProb_div_eq_iff (m n : ℕ) (hm : 2 ≤ m) (hn : 0 < n) (δ : ℝ) (r : ℚ) :
    retProb m δ / n = (r : ℝ) ↔ Real.sin (δ / 2) ^ 2 = ((tval r (m, n) : ℚ) : ℝ) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (4 : ℝ) * ((m : ℝ) - 1) ≠ 0 := by
    have : (m : ℝ) - 1 > 0 := by linarith
    positivity
  rw [retProb_sin m (by omega), tval]
  push_cast
  generalize Real.sin (δ / 2) ^ 2 = t
  rw [div_eq_iff hn0, eq_div_iff hm1]
  constructor
  · intro h
    have hct : 4 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 * t = 1 - (r : ℝ) * n := by linarith
    calc t * (4 * ((m : ℝ) - 1)) = (4 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 * t) * (m : ℝ) ^ 2 := by
          field_simp
      _ = (m : ℝ) ^ 2 * (1 - n * r) := by rw [hct]; ring
  · intro h
    have : 4 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 * t = 1 - (n : ℝ) * r := by
      rw [div_mul_eq_mul_div, mul_comm (4 * ((m : ℝ) - 1)) t, h]
      field_simp
    linarith

/-- `sin²(δ/2) = 1` exactly at `δ = π mod 2π`. -/
theorem sin_sq_half_eq_one_iff (δ : ℝ) :
    Real.sin (δ / 2) ^ 2 = 1 ↔ ∃ k : ℤ, δ = Real.pi + 2 * Real.pi * k := by
  rw [Real.sin_sq, sub_eq_self, pow_eq_zero_iff (by norm_num), Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩

/-- **A common angle obtains the reflection and both multiplicities together**: if one `δ` gives the
weight `9/250` at `(m₂, n₂)` and `1/72` at `(m₃, n₃)` with `2 ≤ m ≤ 5`, `1 ≤ n ≤ 16`, then
`δ = π mod 2π`, `(m₂, n₂) = (5, 10)` and `(m₃, n₃) = (3, 8)`. -/
theorem joint_solution (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ)) (h3 : retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) :
    (∃ k : ℤ, δ = Real.pi + 2 * Real.pi * k) ∧ (m2, n2) = (5, 10) ∧ (m3, n3) = (3, 8) := by
  rw [Finset.mem_Icc] at hm2 hn2 hm3 hn3
  rw [retProb_div_eq_iff m2 n2 hm2.1 (by omega)] at h2
  rw [retProb_div_eq_iff m3 n3 hm3.1 (by omega)] at h3
  have hs0 : 0 ≤ Real.sin (δ / 2) ^ 2 := sq_nonneg _
  have hs1 : Real.sin (δ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have ht : tval (9 / 250) (m2, n2) = tval (1 / 72) (m3, n3) := by
    have : ((tval (9 / 250) (m2, n2) : ℚ) : ℝ) = ((tval (1 / 72) (m3, n3) : ℚ) : ℝ) := by
      rw [← h2, ← h3]
    exact_mod_cast this
  have hA2 : (m2, n2) ∈ admissiblePairs (9 / 250) := by
    rw [admissiblePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨hm2, hn2⟩, ?_, ?_⟩
    · have : (0 : ℝ) ≤ ((tval (9 / 250) (m2, n2) : ℚ) : ℝ) := h2 ▸ hs0
      exact_mod_cast this
    · have : ((tval (9 / 250) (m2, n2) : ℚ) : ℝ) ≤ 1 := h2 ▸ hs1
      exact_mod_cast this
  have hA3 : (m3, n3) ∈ admissiblePairs (1 / 72) := by
    rw [admissiblePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨hm3, hn3⟩, ?_, ?_⟩
    · have : (0 : ℝ) ≤ ((tval (1 / 72) (m3, n3) : ℚ) : ℝ) := h3 ▸ hs0
      exact_mod_cast this
    · have : ((tval (1 / 72) (m3, n3) : ℚ) : ℝ) ≤ 1 := h3 ▸ hs1
      exact_mod_cast this
  have hmem : tval (9 / 250) (m2, n2) ∈ Dset (9 / 250) ∩ Dset (1 / 72) := by
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image_of_mem _ hA2, ht ▸ Finset.mem_image_of_mem _ hA3⟩
  rw [Dset_inter, Finset.mem_singleton] at hmem
  have h1 : Real.sin (δ / 2) ^ 2 = 1 := by rw [h2, hmem]; norm_num
  refine ⟨(sin_sq_half_eq_one_iff δ).1 h1, ?_, ?_⟩
  · have : (m2, n2) ∈ (admissiblePairs (9 / 250)).filter (fun p => tval (9 / 250) p = 1) :=
      Finset.mem_filter.2 ⟨hA2, hmem⟩
    rw [pairs_at_one_first, Finset.mem_singleton] at this
    exact this
  · have : (m3, n3) ∈ (admissiblePairs (1 / 72)).filter (fun p => tval (1 / 72) p = 1) :=
      Finset.mem_filter.2 ⟨hA3, ht ▸ hmem⟩
    rw [pairs_at_one_second, Finset.mem_singleton] at this
    exact this

end ClosedDescription.EndpointWeights
