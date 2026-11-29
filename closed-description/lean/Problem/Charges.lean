import Mathlib

/-!
# Problem 14 (d) and Problem 9 (a), first half

Seat LC5.

* 14 (d): the basis `e_S` of the even part of the exterior algebra of `ℂ⁵` is indexed by the even
  `S ⊆ [5]`; the number operator `n_s` has the eigenvalue `num s S ∈ {0, 1}` on `e_S`, so `T_s` (which
  is `-1` exactly when `s ∈ S`, Problem 4 (b)) acts as `1 - 2 n_s` (`P14d_T_is_one_sub_two_n`). For
  two labels `h ≠ k`, `6 T₃ = 3(n_k − n_h)`, `6 Y = 3(n_h + n_k) − 2 ∑_{a ≠ h,k} n_a`,
  `6 Q = 6 T₃ + 6 Y` are integers (`sixT3`, `sixY`, `sixQ`); `P14d_multiplets` gives the multiset of
  `(6Y, n_h + n_k, ∑_{a≠h,k} n_a)` over the sixteen basis vectors, i.e. the quantum numbers of
  `(3,2)_{1/6} ⊕ (3̄,1)_{−2/3} ⊕ (3̄,1)_{1/3} ⊕ (1,2)_{−1/2} ⊕ (1,1)_1 ⊕ (1,1)_0`; `P14d_charges` the
  multiset of `3Q`: `±1` once, `±1/3`, `±2/3` three times, `0` twice.
* 9 (a), first half: `P9a_phase`.
-/

namespace Problem.Charges

open scoped Matrix

/-- The even subsets of `[5]`. -/
def evens : Finset (Finset (Fin 5)) := Finset.univ.filter fun S => Even S.card

/-- The eigenvalue of the number operator `n_s` on `e_S`. -/
def num (s : Fin 5) (S : Finset (Fin 5)) : ℤ := if s ∈ S then 1 else 0

/-- The eigenvalue of `T_s` on `e_S` (Problem 4 (b)): `-1` if `s ∈ S`, `1` otherwise. -/
def tEig (s : Fin 5) (S : Finset (Fin 5)) : ℤ := if s ∈ S then -1 else 1

/-- **Problem 14 (d)**: "`T_s` acts as `I − 2 n_s`". -/
theorem P14d_T_is_one_sub_two_n : ∀ (s : Fin 5) (S : Finset (Fin 5)), tEig s S = 1 - 2 * num s S := by
  decide +kernel

/-- `∑_{a ≠ h, k} n_a` on `e_S`: the number of the three other labels in `S`. -/
def others (h k : Fin 5) (S : Finset (Fin 5)) : ℤ :=
  ∑ a ∈ (Finset.univ.erase h).erase k, num a S

/-- `6 T₃ = 3 (n_k − n_h)`. -/
def sixT3 (h k : Fin 5) (S : Finset (Fin 5)) : ℤ := 3 * (num k S - num h S)

/-- `6 Y = 3 (n_h + n_k) − 2 ∑_{a ≠ h,k} n_a`. -/
def sixY (h k : Fin 5) (S : Finset (Fin 5)) : ℤ := 3 * (num h S + num k S) - 2 * others h k S

/-- `6 Q = 6 T₃ + 6 Y` (`Q = T₃ + Y`). -/
def sixQ (h k : Fin 5) (S : Finset (Fin 5)) : ℤ := sixT3 h k S + sixY h k S

/-- `Q = n_k − ⅓ ∑_{a ≠ h,k} n_a`: `6 Q = 6 n_k − 2 ∑_{a≠h,k} n_a`. -/
theorem sixQ_eq (h k : Fin 5) (S : Finset (Fin 5)) :
    sixQ h k S = 6 * num k S - 2 * others h k S := by
  unfold sixQ sixT3 sixY
  ring

/-- **Problem 14 (d)**, the multiplets: for every pair of labels `h ≠ k`, the sixteen basis vectors carry
the quantum numbers `(6Y, n_h + n_k, ∑_{a≠h,k} n_a)` of
`(3,2)_{1/6}` (six vectors), `(3̄,1)_{−2/3}` (three), `(3̄,1)_{1/3}` (three), `(1,2)_{−1/2}` (two),
`(1,1)_1`, `(1,1)_0` (one each): the colour content is the number `c` of occupied colour labels
(`c = 1`: `3`, `c = 2`: `3̄`, `c = 0, 3`: `1`), the weak content `n_h + n_k` (`1`: doublet, `0, 2`:
singlet). -/
theorem P14d_multiplets :
    ∀ h k : Fin 5, h ≠ k →
      evens.val.map (fun S => (sixY h k S, num h S + num k S, others h k S)) =
        Multiset.replicate 6 ((1, 1, 1) : ℤ × ℤ × ℤ) + Multiset.replicate 3 (-4, 0, 2) +
        Multiset.replicate 3 (2, 2, 2) + Multiset.replicate 2 (-3, 1, 3) +
        Multiset.replicate 1 (6, 2, 0) + Multiset.replicate 1 (0, 0, 0) := by
  decide +kernel

/-- **Problem 14 (d)**, the charges: "`Q` takes the values `±1` once, `±1/3`, `±2/3` three times,
`0` twice" (as `3Q`, with `6Q = 2 · 3Q`). -/
theorem P14d_charges :
    ∀ h k : Fin 5, h ≠ k →
      (∀ S ∈ evens, sixQ h k S % 2 = 0) ∧
      evens.val.map (fun S => sixQ h k S / 2) =
        Multiset.replicate 1 (3 : ℤ) + Multiset.replicate 1 (-3) + Multiset.replicate 3 1 +
        Multiset.replicate 3 (-1) + Multiset.replicate 3 2 + Multiset.replicate 3 (-2) +
        Multiset.replicate 2 0 := by
  decide +kernel

/-- `T₃ = ±1/2` on the weak doublets and `0` on the singlets; `Y = 1/6` etc. as rationals:
`Q = T₃ + Y` holds by definition. -/
theorem P14d_Q_eq_T3_add_Y (h k : Fin 5) (S : Finset (Fin 5)) :
    (sixQ h k S : ℚ) / 6 = (sixT3 h k S : ℚ) / 6 + (sixY h k S : ℚ) / 6 := by
  unfold sixQ
  push_cast
  ring

/-! ## Problem 9 (a), first half -/

/-- `P_D`: the projector on the coordinate axes in `D`. -/
noncomputable def PD (D : Finset (Fin 6)) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal fun i => if i ∈ D then 1 else 0

private lemma q_diag (D : Finset (Fin 6)) (c₁ : ℂ) :
    (1 - PD D + c₁ • PD D : Matrix (Fin 6) (Fin 6) ℂ) =
      Matrix.diagonal fun i => if i ∈ D then c₁ else 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ D <;> simp [PD, hi]
  · simp [PD, hij]

/-- The scalar part (from the draft of CXL4): `‖c₁‖ = 1`, `c₁² ∈ ℝ`, `c₁² ≠ 1` give `c₁ = ± i`. -/
theorem unitPhase (c₁ : ℂ) (hreal : ∃ r : ℝ, c₁ ^ 2 = (r : ℂ))
    (hunit : ‖c₁‖ = 1) (hne : c₁ ^ 2 ≠ 1) :
    c₁ = Complex.I ∨ c₁ = -Complex.I := by
  obtain ⟨r, hr⟩ := hreal
  have habs : |r| = 1 := calc
    |r| = ‖(r : ℂ)‖ := by simp [Real.norm_eq_abs]
    _ = ‖c₁ ^ 2‖ := by rw [hr]
    _ = 1 := by rw [norm_pow, hunit, one_pow]
  have hneg : r = -1 := by
    by_cases h : 0 ≤ r
    · rw [abs_of_nonneg h] at habs
      exact (hne (by simpa only [habs, Complex.ofReal_one] using hr)).elim
    · rw [abs_of_neg (lt_of_not_ge h)] at habs
      linarith only [habs]
  have hsq : c₁ ^ 2 = -1 := by
    simpa only [hneg, Complex.ofReal_neg, Complex.ofReal_one] using hr
  have hprod : (c₁ - Complex.I) * (c₁ + Complex.I) = 0 := calc
    (c₁ - Complex.I) * (c₁ + Complex.I) = c₁ ^ 2 - Complex.I ^ 2 := by ring
    _ = 0 := by rw [hsq, Complex.I_sq, sub_self]
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    calc
      c₁ = (c₁ + Complex.I) - Complex.I := by ring
      _ = -Complex.I := by rw [h, zero_sub]

/-- **Problem 9 (a)**, first half. "On `ℂ⁶` with `P_D` the projector on `d` coordinate axes,
`1 ≤ d ≤ 3`: if `q = I − P_D + c₁ P_D`, `q†q = I`, `c₁² ∈ ℝ`, `c₁² ≠ 1`, then `c₁ = ±i`." -/
theorem P9a_phase (D : Finset (Fin 6)) (hd : 1 ≤ D.card) (_hd3 : D.card ≤ 3) (c₁ : ℂ)
    (hq : (1 - PD D + c₁ • PD D)ᴴ * (1 - PD D + c₁ • PD D) = 1)
    (hreal : ∃ r : ℝ, c₁ ^ 2 = (r : ℂ)) (hne : c₁ ^ 2 ≠ 1) :
    c₁ = Complex.I ∨ c₁ = -Complex.I := by
  obtain ⟨i, hi⟩ : D.Nonempty := Finset.card_pos.1 (by omega)
  rw [q_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at hq
  have h1 := congrFun (congrFun hq i) i
  simp only [Matrix.diagonal_apply_eq, Pi.star_apply, hi, if_true, Matrix.one_apply_eq] at h1
  have hn : ‖c₁‖ = 1 := by
    have h2 : (Complex.normSq c₁ : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      exact h1
    have h3 : Complex.normSq c₁ = 1 := by exact_mod_cast h2
    rw [Complex.norm_def, h3, Real.sqrt_one]
  exact unitPhase c₁ hreal hn hne

end Problem.Charges
