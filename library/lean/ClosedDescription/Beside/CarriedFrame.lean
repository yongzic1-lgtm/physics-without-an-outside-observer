import ClosedDescription.Laws.Motion

/-!
# The ten generators of the carried frame

In a frame of five anticommuting Hermitian matrices `γ_s` of square one (`Motion.Frame`) take five
different lines: `h`, the line `k` of the turn, and the three lines of space `a, b, c`. The four matrices

  `hat 0 = i γ_k`,  `hat 1 = γ_a`,  `hat 2 = γ_b`,  `hat 3 = γ_c`

obey the relations of four dimensions with the metric `g = diag(-1, 1, 1, 1)`:
`hat_μ hat_ν + hat_ν hat_μ = 2 g_μν` (`hat_anticomm`). Each of them anticommutes with `γ_h`. So the six
products `hat_μ hat_ν / 2` commute with `γ_h` and the four products `γ_h hat_μ / 2` anticommute with it:
the conjugation by `γ_h` keeps the six and changes the sign of the four (`gamma_h_hat`).

* **Commutators.** `[γ_h hat_μ/2, γ_h hat_ν/2] = -hat_μ hat_ν/2` for `μ ≠ ν`: the commutator of two of the
  four is one of the six (`bracket_four`). `[hat_μ hat_ν/2, γ_h hat_λ/2] = (g_νλ γ_h hat_μ - g_μλ γ_h hat_ν)/2`:
  the six act on the four as on a vector (`bracket_six_four`).
* **Hermitian and anti-Hermitian.** `hat_0 hat_j` and `γ_h hat_0` are Hermitian, `hat_i hat_j` and
  `γ_h hat_j` (`i, j ≠ 0`) are anti-Hermitian: of the ten generators four are Hermitian and six are
  anti-Hermitian (`hermitian_parts`).
* **Traces.** The trace of three `hat`, and of `γ_h` with two `hat`, is zero (`trace_three`). The oriented
  trace `Tr(γ_h hat_μ hat_ν hat_λ hat_ρ)/4` is zero when two indices are equal, changes its sign when two
  neighbouring different indices are exchanged, and equals `i ω` at `0 1 2 3`, where
  `γ_h γ_k γ_a γ_b γ_c = ω` (`oriented_trace`); so it is `i ω` times the sign of the permutation
  (`orientedTrace_perm`). If `γ_h X γ_h = X` and `γ_h Y γ_h = -Y`, then `Tr(γ_h X Y) = 0` (`mixed_trace`).
* **The probability carried by `γ_k`.** For `U = ∑ u_s γ_s` and `V = ∑ v_s γ_s` with real coefficients,
  `Tr[(1 - V) γ_k (1 + U) γ_k]/8 = (1 + u·v - 2 u_k v_k)/2` (`transported_probability`).
* **The quarter turn.** `H = (1 + i γ_k)/√2` is unitary with `H² = i γ_k`; it carries `γ_h` to
  `-γ_h (i γ_k)`, keeps `γ_h γ_j` and carries `γ_j` to `(i γ_k) γ_j` for `j = a, b, c` (`quarter_turn`).

Thing: the line of the turn with the three lines of space, in a frame.
Unknown: the generators that keep the line `h` and those that move it.
Uses: `Motion` (`Frame`, `Frame.sq`, `Frame.anti`, `Frame.conj_ne`, `Frame.trace_eq_zero`, `Frame.trace_mul`, `Frame.trace_sum_mul_sum`); Mathlib.
Gives: `hat_anticomm`, `gamma_h_hat`, `bracket_four`, `bracket_six_four`, `hermitian_parts`, `trace_three`, `oriented_trace`, `transported_probability`, `quarter_turn`, `mixed_trace`, `carried_frame`.
-/

namespace ClosedDescription.CarriedFrame

open scoped Matrix

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} {h k a b c : Fin 5}

/-! ## The four matrices, the metric, the commutator -/

/-- The four matrices of the carried frame: `hat 0 = i γ_k` on the line of the turn, and
`hat 1, hat 2, hat 3 = γ_a, γ_b, γ_c` on the three lines of space. -/
noncomputable def hat (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (k a b c : Fin 5) (i : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  if i = 0 then Complex.I • γ k else γ (![k, a, b, c] i)

/-- The metric `g = diag(-1, 1, 1, 1)`. -/
noncomputable def metric (i j : Fin 4) : ℂ := if i = j then (if i = 0 then -1 else 1) else 0

/-- The commutator `[x, y] = x y - y x`. -/
noncomputable def commutator (x y : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  x * y - y * x

/-- The factor of `hat i` in front of its matrix of the frame: `i` on the line of the turn, `1` on the
lines of space. -/
noncomputable def coef (i : Fin 4) : ℂ := if i = 0 then Complex.I else 1

theorem hat_zero : hat γ k a b c 0 = Complex.I • γ k := by
  rw [hat, ite_eq_left rfl]

theorem hat_of_ne {i : Fin 4} (hi : i ≠ 0) : hat γ k a b c i = γ (![k, a, b, c] i) := by
  rw [hat, ite_eq_right hi]

theorem hat_one : hat γ k a b c 1 = γ a := by
  rw [hat_of_ne (i := 1) (by decide)]
  rfl

theorem hat_two : hat γ k a b c 2 = γ b := by
  rw [hat_of_ne (i := 2) (by decide)]
  rfl

theorem hat_three : hat γ k a b c 3 = γ c := by
  rw [hat_of_ne (i := 3) (by decide)]
  rfl

/-- Each `hat i` is a multiple of one matrix of the frame. -/
theorem hat_eq (i : Fin 4) : hat γ k a b c i = coef i • γ (![k, a, b, c] i) := by
  by_cases hi : i = 0
  · subst hi
    rw [hat_zero, coef, ite_eq_left rfl, Matrix.cons_val_zero]
  · rw [hat_of_ne hi, coef, ite_eq_right hi, one_smul]

theorem metric_self (i : Fin 4) : metric i i = if i = 0 then -1 else 1 := by
  rw [metric, ite_eq_left rfl]

theorem metric_of_ne {i j : Fin 4} (hij : i ≠ j) : metric i j = 0 := by
  rw [metric, ite_eq_right hij]

theorem metric_self_ne_zero (i : Fin 4) : metric i i ≠ 0 := by
  rw [metric_self]
  split_ifs <;> norm_num

/-! ## Five different lines -/

theorem line_ne (hl : Function.Injective ![h, k, a, b, c]) {i j : Fin 4} (hij : i ≠ j) :
    ![k, a, b, c] i ≠ ![k, a, b, c] j := by
  intro e
  apply hij
  apply Fin.succ_injective
  apply hl
  rw [Matrix.cons_val_succ, Matrix.cons_val_succ]
  exact e

theorem h_ne_line (hl : Function.Injective ![h, k, a, b, c]) (i : Fin 4) : h ≠ ![k, a, b, c] i := by
  intro e
  have e' : ![h, k, a, b, c] 0 = ![h, k, a, b, c] i.succ := by
    rw [Matrix.cons_val_zero, Matrix.cons_val_succ]
    exact e
  exact Fin.succ_ne_zero i (hl e').symm

/-- The five lines are pairwise different. -/
theorem distinct (hl : Function.Injective ![h, k, a, b, c]) :
    h ≠ k ∧ h ≠ a ∧ h ≠ b ∧ h ≠ c ∧ k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨h_ne_line hl 0, h_ne_line hl 1, h_ne_line hl 2, h_ne_line hl 3,
    line_ne hl (i := 0) (j := 1) (by decide), line_ne hl (i := 0) (j := 2) (by decide),
    line_ne hl (i := 0) (j := 3) (by decide), line_ne hl (i := 1) (j := 2) (by decide),
    line_ne hl (i := 1) (j := 3) (by decide), line_ne hl (i := 2) (j := 3) (by decide)⟩

theorem ne_of_mem_space (hl : Function.Injective ![h, k, a, b, c]) {j : Fin 5}
    (hj : j ∈ ({a, b, c} : Finset (Fin 5))) : j ≠ h ∧ j ≠ k := by
  obtain ⟨-, hha, hhb, hhc, hka, hkb, hkc, -, -, -⟩ := distinct hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with e | e | e <;> rw [e]
  · exact ⟨Ne.symm hha, Ne.symm hka⟩
  · exact ⟨Ne.symm hhb, Ne.symm hkb⟩
  · exact ⟨Ne.symm hhc, Ne.symm hkc⟩

/-! ## Commuting and anticommuting products -/

theorem commute_of_anti_anti {g x y : Matrix (Fin 4) (Fin 4) ℂ} (hx : g * x = -(x * g))
    (hy : g * y = -(y * g)) : g * (x * y) = x * y * g := by
  rw [← mul_assoc, hx, neg_mul, mul_assoc, hy, mul_neg, neg_neg, mul_assoc]

theorem anti_of_commute_anti {g x y : Matrix (Fin 4) (Fin 4) ℂ} (hx : g * x = x * g)
    (hy : g * y = -(y * g)) : g * (x * y) = -(x * y * g) := by
  rw [← mul_assoc, hx, mul_assoc, hy, mul_neg, mul_assoc]

theorem commute_of_commute_commute {g x y : Matrix (Fin 4) (Fin 4) ℂ} (hx : g * x = x * g)
    (hy : g * y = y * g) : g * (x * y) = x * y * g := by
  rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

/-- A matrix that anticommutes with a matrix whose square is a nonzero multiple of one has trace zero. -/
theorem trace_eq_zero_of_anticomm {g M : Matrix (Fin 4) (Fin 4) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hg : g * g = c • 1) (hgM : g * M = -(M * g)) : M.trace = 0 := by
  have h1 : (M * (g * g)).trace = c * M.trace := by
    rw [hg, mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul]
  have h2 : (M * (g * g)).trace = -(c * M.trace) := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, hgM, neg_mul, Matrix.trace_neg, mul_assoc, h1]
  have h3 : c * M.trace = 0 := by linear_combination (h1.symm.trans h2) / 2
  exact (mul_eq_zero.mp h3).resolve_left hc

/-! ## The relations of four dimensions -/

theorem hat_mul_self (hγ : Motion.Frame γ) (i : Fin 4) :
    hat γ k a b c i * hat γ k a b c i = metric i i • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [hat_eq, smul_mul_smul_comm, hγ.sq, metric_self, coef]
  split_ifs
  · rw [Complex.I_mul_I]
  · rw [one_mul]

theorem hat_anti (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) {i j : Fin 4}
    (hij : i ≠ j) : hat γ k a b c i * hat γ k a b c j = -(hat γ k a b c j * hat γ k a b c i) := by
  rw [hat_eq i, hat_eq j, smul_mul_smul_comm, smul_mul_smul_comm, hγ.anti (line_ne hl hij), smul_neg,
    mul_comm (coef i)]

/-- **The relations of four dimensions.** `hat_μ hat_ν + hat_ν hat_μ = 2 g_μν` with `g = diag(-1, 1, 1, 1)`. -/
theorem hat_anticomm (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (i j : Fin 4) :
    hat γ k a b c i * hat γ k a b c j + hat γ k a b c j * hat γ k a b c i =
      (2 * metric i j) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  by_cases hij : i = j
  · subst hij
    rw [hat_mul_self hγ, ← add_smul, two_mul]
  · rw [hat_anti hγ hl hij, neg_add_cancel, metric_of_ne hij, mul_zero, zero_smul]

/-! ## The line `h` -/

theorem gamma_h_anti (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (i : Fin 4) :
    γ h * hat γ k a b c i = -(hat γ k a b c i * γ h) := by
  rw [hat_eq i, mul_smul_comm, smul_mul_assoc, hγ.anti (h_ne_line hl i), smul_neg]

theorem conj_h_hat (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (i : Fin 4) :
    γ h * hat γ k a b c i * γ h = -hat γ k a b c i := by
  rw [gamma_h_anti hγ hl i, neg_mul, mul_assoc, hγ.sq, mul_one]

/-- **The line `h`.** `γ_h` anticommutes with each `hat`, commutes with each product of two, and
anticommutes with each `γ_h hat`; the conjugation by `γ_h` keeps `hat_μ hat_ν` and changes the sign of
`γ_h hat_μ`. -/
theorem gamma_h_hat (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (i j : Fin 4) :
    γ h * hat γ k a b c i = -(hat γ k a b c i * γ h) ∧
      γ h * (hat γ k a b c i * hat γ k a b c j) = hat γ k a b c i * hat γ k a b c j * γ h ∧
      γ h * (γ h * hat γ k a b c i) = -(γ h * hat γ k a b c i * γ h) ∧
      γ h * (hat γ k a b c i * hat γ k a b c j) * γ h = hat γ k a b c i * hat γ k a b c j ∧
      γ h * (γ h * hat γ k a b c i) * γ h = -(γ h * hat γ k a b c i) := by
  have hi := gamma_h_anti hγ hl i
  have hij : γ h * (hat γ k a b c i * hat γ k a b c j) = hat γ k a b c i * hat γ k a b c j * γ h :=
    commute_of_anti_anti hi (gamma_h_anti hγ hl j)
  have hhi : γ h * (γ h * hat γ k a b c i) = hat γ k a b c i := by
    rw [← mul_assoc, hγ.sq, one_mul]
  refine ⟨hi, hij, ?_, ?_, ?_⟩
  · rw [hhi, hi, neg_mul, mul_assoc, hγ.sq, mul_one, neg_neg]
  · rw [hij, mul_assoc, hγ.sq, mul_one]
  · rw [hhi, hi, neg_neg]

/-! ## The commutators -/

/-- **Two of the four.** The commutator of two of the four is one of the six. -/
theorem bracket_four (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) {i j : Fin 4}
    (hij : i ≠ j) :
    commutator ((1 / 2 : ℂ) • (γ h * hat γ k a b c i)) ((1 / 2 : ℂ) • (γ h * hat γ k a b c j)) =
      -((1 / 2 : ℂ) • (hat γ k a b c i * hat γ k a b c j)) := by
  have hp : ∀ x y : Fin 4, (γ h * hat γ k a b c x) * (γ h * hat γ k a b c y) =
      -(hat γ k a b c x * hat γ k a b c y) := by
    intro x y
    rw [← mul_assoc, conj_h_hat hγ hl x, neg_mul]
  rw [commutator, smul_mul_smul_comm, smul_mul_smul_comm, hp, hp, hat_anti hγ hl hij.symm]
  module

/-- `hat_μ hat_ν hat_λ - hat_λ hat_μ hat_ν = 2 g_νλ hat_μ - 2 g_μλ hat_ν`. -/
theorem hat_triple (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (i j l : Fin 4) :
    hat γ k a b c i * hat γ k a b c j * hat γ k a b c l - hat γ k a b c l * (hat γ k a b c i * hat γ k a b c j) =
      (2 * metric j l) • hat γ k a b c i - (2 * metric i l) • hat γ k a b c j := by
  have e1 : hat γ k a b c j * hat γ k a b c l =
      (2 * metric j l) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - hat γ k a b c l * hat γ k a b c j :=
    eq_sub_of_add_eq (hat_anticomm hγ hl j l)
  have e2 : hat γ k a b c i * hat γ k a b c l =
      (2 * metric i l) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - hat γ k a b c l * hat γ k a b c i :=
    eq_sub_of_add_eq (hat_anticomm hγ hl i l)
  calc hat γ k a b c i * hat γ k a b c j * hat γ k a b c l -
        hat γ k a b c l * (hat γ k a b c i * hat γ k a b c j)
      = hat γ k a b c i * (hat γ k a b c j * hat γ k a b c l) -
          hat γ k a b c l * (hat γ k a b c i * hat γ k a b c j) := by
        rw [mul_assoc (hat γ k a b c i) (hat γ k a b c j) (hat γ k a b c l)]
    _ = (2 * metric j l) • hat γ k a b c i - hat γ k a b c i * hat γ k a b c l * hat γ k a b c j -
          hat γ k a b c l * (hat γ k a b c i * hat γ k a b c j) := by
        rw [e1, mul_sub, mul_smul_comm, mul_one, ← mul_assoc (hat γ k a b c i) (hat γ k a b c l)]
    _ = (2 * metric j l) • hat γ k a b c i - (2 * metric i l) • hat γ k a b c j +
          hat γ k a b c l * hat γ k a b c i * hat γ k a b c j -
          hat γ k a b c l * (hat γ k a b c i * hat γ k a b c j) := by
        rw [e2, sub_mul, smul_mul_assoc, one_mul]
        abel
    _ = (2 * metric j l) • hat γ k a b c i - (2 * metric i l) • hat γ k a b c j := by
        rw [mul_assoc (hat γ k a b c l) (hat γ k a b c i) (hat γ k a b c j)]
        abel

/-- **The six on the four.** The six act on the four as on a vector:
`[hat_μ hat_ν/2, γ_h hat_λ/2] = (g_νλ γ_h hat_μ - g_μλ γ_h hat_ν)/2`. -/
theorem bracket_six_four (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (i j l : Fin 4) :
    commutator ((1 / 2 : ℂ) • (hat γ k a b c i * hat γ k a b c j)) ((1 / 2 : ℂ) • (γ h * hat γ k a b c l)) =
      (1 / 2 : ℂ) • (metric j l • (γ h * hat γ k a b c i) - metric i l • (γ h * hat γ k a b c j)) := by
  have hc : γ h * (hat γ k a b c i * hat γ k a b c j) = hat γ k a b c i * hat γ k a b c j * γ h :=
    (gamma_h_hat hγ hl i j).2.1
  have t1 : hat γ k a b c i * hat γ k a b c j * (γ h * hat γ k a b c l) =
      γ h * (hat γ k a b c i * hat γ k a b c j * hat γ k a b c l) := by
    rw [← mul_assoc, ← hc, mul_assoc]
  have t2 : γ h * hat γ k a b c l * (hat γ k a b c i * hat γ k a b c j) =
      γ h * (hat γ k a b c l * (hat γ k a b c i * hat γ k a b c j)) :=
    mul_assoc _ _ _
  rw [commutator, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, t1, t2, ← mul_sub,
    hat_triple hγ hl i j l, mul_sub, mul_smul_comm, mul_smul_comm]
  module

/-! ## Hermitian and anti-Hermitian generators -/

theorem star_I_eq : star Complex.I = -Complex.I := Complex.conj_I

theorem star_half : star (1 / 2 : ℂ) = 1 / 2 := by
  have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [e]
  exact Complex.conj_ofReal _

theorem hat_zero_conjTranspose (hγ : Motion.Frame γ) : (hat γ k a b c 0)ᴴ = -hat γ k a b c 0 := by
  rw [hat_zero, Matrix.conjTranspose_smul, hγ.herm, star_I_eq, neg_smul]

theorem hat_conjTranspose_of_ne (hγ : Motion.Frame γ) {i : Fin 4} (hi : i ≠ 0) :
    (hat γ k a b c i)ᴴ = hat γ k a b c i := by
  rw [hat_of_ne hi, hγ.herm]

theorem herm_zero_mul (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) {j : Fin 4}
    (hj : j ≠ 0) : (hat γ k a b c 0 * hat γ k a b c j)ᴴ = hat γ k a b c 0 * hat γ k a b c j := by
  rw [Matrix.conjTranspose_mul, hat_conjTranspose_of_ne hγ hj, hat_zero_conjTranspose hγ, mul_neg,
    hat_anti hγ hl hj, neg_neg]

theorem herm_gamma_h_zero (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) :
    (γ h * hat γ k a b c 0)ᴴ = γ h * hat γ k a b c 0 := by
  rw [Matrix.conjTranspose_mul, hat_zero_conjTranspose hγ, hγ.herm, neg_mul, gamma_h_anti hγ hl 0]

theorem antiHerm_mul (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) {i j : Fin 4}
    (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) :
    (hat γ k a b c i * hat γ k a b c j)ᴴ = -(hat γ k a b c i * hat γ k a b c j) := by
  rw [Matrix.conjTranspose_mul, hat_conjTranspose_of_ne hγ hj, hat_conjTranspose_of_ne hγ hi,
    hat_anti hγ hl hij.symm]

theorem antiHerm_gamma_h (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) {j : Fin 4}
    (hj : j ≠ 0) : (γ h * hat γ k a b c j)ᴴ = -(γ h * hat γ k a b c j) := by
  rw [Matrix.conjTranspose_mul, hat_conjTranspose_of_ne hγ hj, hγ.herm, gamma_h_anti hγ hl j, neg_neg]

/-- The ten generators: the six `hat_μ hat_ν / 2` (`μ < ν`) and the four `γ_h hat_μ / 2`. -/
noncomputable def generator (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k a b c : Fin 5) :
    Fin 10 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![(1 / 2 : ℂ) • (hat γ k a b c 0 * hat γ k a b c 1), (1 / 2 : ℂ) • (hat γ k a b c 0 * hat γ k a b c 2),
    (1 / 2 : ℂ) • (hat γ k a b c 0 * hat γ k a b c 3), (1 / 2 : ℂ) • (hat γ k a b c 1 * hat γ k a b c 2),
    (1 / 2 : ℂ) • (hat γ k a b c 1 * hat γ k a b c 3), (1 / 2 : ℂ) • (hat γ k a b c 2 * hat γ k a b c 3),
    (1 / 2 : ℂ) • (γ h * hat γ k a b c 0), (1 / 2 : ℂ) • (γ h * hat γ k a b c 1),
    (1 / 2 : ℂ) • (γ h * hat γ k a b c 2), (1 / 2 : ℂ) • (γ h * hat γ k a b c 3)]

theorem half_smul_conjTranspose (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ((1 / 2 : ℂ) • X)ᴴ = (1 / 2 : ℂ) • Xᴴ := by
  rw [Matrix.conjTranspose_smul, star_half]

theorem half_herm {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : Xᴴ = X) : ((1 / 2 : ℂ) • X)ᴴ = (1 / 2 : ℂ) • X := by
  rw [half_smul_conjTranspose, hX]

theorem half_antiHerm {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : Xᴴ = -X) :
    ((1 / 2 : ℂ) • X)ᴴ = -((1 / 2 : ℂ) • X) := by
  rw [half_smul_conjTranspose, hX, smul_neg]

theorem ne_zero_of_mul_self {X : Matrix (Fin 4) (Fin 4) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hX : X * X = c • 1) : X ≠ 0 := by
  rintro rfl
  rw [zero_mul] at hX
  have h00 := congrFun (congrFun hX 0) 0
  exact hc (by simpa using h00.symm)

theorem half_smul_ne_zero {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ≠ 0) : (1 / 2 : ℂ) • X ≠ 0 := by
  intro e
  apply hX
  have h2 : (2 : ℂ) • ((1 / 2 : ℂ) • X) = X := by
    rw [smul_smul]
    norm_num
  rw [← h2, e, smul_zero]

/-- A matrix that is both Hermitian and anti-Hermitian is zero. -/
theorem eq_zero_of_herm_antiHerm {X : Matrix (Fin 4) (Fin 4) ℂ} (h1 : Xᴴ = X) (h2 : Xᴴ = -X) : X = 0 := by
  have h3 : X = -X := h1.symm.trans h2
  ext i j
  have e := congrFun (congrFun h3 i) j
  rw [Matrix.neg_apply] at e
  rw [Matrix.zero_apply]
  linear_combination e / 2

theorem hat_mul_hat_sq (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) {i j : Fin 4}
    (hij : i ≠ j) :
    (hat γ k a b c i * hat γ k a b c j) * (hat γ k a b c i * hat γ k a b c j) =
      (-(metric i i * metric j j)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  calc (hat γ k a b c i * hat γ k a b c j) * (hat γ k a b c i * hat γ k a b c j)
      = hat γ k a b c i * (hat γ k a b c j * hat γ k a b c i) * hat γ k a b c j := by
        simp only [mul_assoc]
    _ = -(hat γ k a b c i * hat γ k a b c i * (hat γ k a b c j * hat γ k a b c j)) := by
        rw [hat_anti hγ hl hij.symm, mul_neg, neg_mul]
        simp only [mul_assoc]
    _ = (-(metric i i * metric j j)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [hat_mul_self hγ i, hat_mul_self hγ j, smul_mul_smul_comm, mul_one, neg_smul]

theorem gamma_h_hat_sq (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (i : Fin 4) :
    (γ h * hat γ k a b c i) * (γ h * hat γ k a b c i) =
      (-metric i i) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [← mul_assoc, conj_h_hat hγ hl i, neg_mul, hat_mul_self hγ i, neg_smul]

theorem generator_ne_zero (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (n : Fin 10) :
    generator γ h k a b c n ≠ 0 := by
  have hhh : ∀ {i j : Fin 4}, i ≠ j → hat γ k a b c i * hat γ k a b c j ≠ 0 := fun hij =>
    ne_zero_of_mul_self (neg_ne_zero.mpr (mul_ne_zero (metric_self_ne_zero _) (metric_self_ne_zero _)))
      (hat_mul_hat_sq hγ hl hij)
  have hgh : ∀ i : Fin 4, γ h * hat γ k a b c i ≠ 0 := fun i =>
    ne_zero_of_mul_self (neg_ne_zero.mpr (metric_self_ne_zero i)) (gamma_h_hat_sq hγ hl i)
  fin_cases n
  · exact half_smul_ne_zero (hhh (i := 0) (j := 1) (by decide))
  · exact half_smul_ne_zero (hhh (i := 0) (j := 2) (by decide))
  · exact half_smul_ne_zero (hhh (i := 0) (j := 3) (by decide))
  · exact half_smul_ne_zero (hhh (i := 1) (j := 2) (by decide))
  · exact half_smul_ne_zero (hhh (i := 1) (j := 3) (by decide))
  · exact half_smul_ne_zero (hhh (i := 2) (j := 3) (by decide))
  · exact half_smul_ne_zero (hgh 0)
  · exact half_smul_ne_zero (hgh 1)
  · exact half_smul_ne_zero (hgh 2)
  · exact half_smul_ne_zero (hgh 3)

/-- Each generator is Hermitian (`n = 0, 1, 2, 6`) or anti-Hermitian (the other six). -/
theorem generator_classes (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (n : Fin 10) :
    ((generator γ h k a b c n)ᴴ = generator γ h k a b c n ∧ n ∈ ({0, 1, 2, 6} : Finset (Fin 10))) ∨
      ((generator γ h k a b c n)ᴴ = -generator γ h k a b c n ∧
        n ∉ ({0, 1, 2, 6} : Finset (Fin 10))) := by
  fin_cases n
  · exact Or.inl ⟨half_herm (herm_zero_mul hγ hl (j := 1) (by decide)), by decide⟩
  · exact Or.inl ⟨half_herm (herm_zero_mul hγ hl (j := 2) (by decide)), by decide⟩
  · exact Or.inl ⟨half_herm (herm_zero_mul hγ hl (j := 3) (by decide)), by decide⟩
  · exact Or.inr ⟨half_antiHerm (antiHerm_mul hγ hl (i := 1) (j := 2) (by decide) (by decide) (by decide)),
      by decide⟩
  · exact Or.inr ⟨half_antiHerm (antiHerm_mul hγ hl (i := 1) (j := 3) (by decide) (by decide) (by decide)),
      by decide⟩
  · exact Or.inr ⟨half_antiHerm (antiHerm_mul hγ hl (i := 2) (j := 3) (by decide) (by decide) (by decide)),
      by decide⟩
  · exact Or.inl ⟨half_herm (herm_gamma_h_zero hγ hl), by decide⟩
  · exact Or.inr ⟨half_antiHerm (antiHerm_gamma_h hγ hl (j := 1) (by decide)), by decide⟩
  · exact Or.inr ⟨half_antiHerm (antiHerm_gamma_h hγ hl (j := 2) (by decide)), by decide⟩
  · exact Or.inr ⟨half_antiHerm (antiHerm_gamma_h hγ hl (j := 3) (by decide)), by decide⟩

theorem card_hermitian (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) :
    {n : Fin 10 | (generator γ h k a b c n)ᴴ = generator γ h k a b c n}.ncard = 4 := by
  have e : {n : Fin 10 | (generator γ h k a b c n)ᴴ = generator γ h k a b c n} =
      ↑({0, 1, 2, 6} : Finset (Fin 10)) := by
    ext n
    rw [Set.mem_ofPred_eq, Finset.mem_coe]
    rcases generator_classes hγ hl n with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h3 => absurd (eq_zero_of_herm_antiHerm h3 h1) (generator_ne_zero hγ hl n),
        fun h3 => absurd h3 h2⟩
  rw [e, Set.ncard_coe_finset]
  decide

theorem card_antiHermitian (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) :
    {n : Fin 10 | (generator γ h k a b c n)ᴴ = -generator γ h k a b c n}.ncard = 6 := by
  have hc : ∀ n : Fin 10,
      n ∉ ({0, 1, 2, 6} : Finset (Fin 10)) ↔ n ∈ ({3, 4, 5, 7, 8, 9} : Finset (Fin 10)) := by
    decide
  have e : {n : Fin 10 | (generator γ h k a b c n)ᴴ = -generator γ h k a b c n} =
      ↑({3, 4, 5, 7, 8, 9} : Finset (Fin 10)) := by
    ext n
    rw [Set.mem_ofPred_eq, Finset.mem_coe, ← hc n]
    rcases generator_classes hγ hl n with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h3 => absurd (eq_zero_of_herm_antiHerm h1 h3) (generator_ne_zero hγ hl n),
        fun h3 => absurd h2 h3⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
  rw [e, Set.ncard_coe_finset]
  decide

/-- **Hermitian and anti-Hermitian generators.** `hat_0 hat_j` (`j ≠ 0`) and `γ_h hat_0` are Hermitian; `hat_i hat_j` (`i ≠ j`, both
not `0`) and `γ_h hat_j` (`j ≠ 0`) are anti-Hermitian: of the ten generators four are Hermitian and six
are anti-Hermitian. -/
theorem hermitian_parts (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) :
    (∀ j : Fin 4, j ≠ 0 →
        (hat γ k a b c 0 * hat γ k a b c j)ᴴ = hat γ k a b c 0 * hat γ k a b c j) ∧
      (γ h * hat γ k a b c 0)ᴴ = γ h * hat γ k a b c 0 ∧
      (∀ i j : Fin 4, i ≠ j → i ≠ 0 → j ≠ 0 →
        (hat γ k a b c i * hat γ k a b c j)ᴴ = -(hat γ k a b c i * hat γ k a b c j)) ∧
      (∀ j : Fin 4, j ≠ 0 → (γ h * hat γ k a b c j)ᴴ = -(γ h * hat γ k a b c j)) ∧
      {n : Fin 10 | (generator γ h k a b c n)ᴴ = generator γ h k a b c n}.ncard = 4 ∧
      {n : Fin 10 | (generator γ h k a b c n)ᴴ = -generator γ h k a b c n}.ncard = 6 :=
  ⟨fun _ hj => herm_zero_mul hγ hl hj, herm_gamma_h_zero hγ hl,
    fun _ _ hij hi hj => antiHerm_mul hγ hl hij hi hj, fun _ hj => antiHerm_gamma_h hγ hl hj,
    card_hermitian hγ hl, card_antiHermitian hγ hl⟩

/-! ## Traces -/

theorem exists_other (i j : Fin 4) : ∃ x : Fin 4, x ≠ i ∧ x ≠ j := by
  revert i j
  decide

theorem exists_other_of_repeat (i j l m : Fin 4)
    (hrep : i = j ∨ i = l ∨ i = m ∨ j = l ∨ j = m ∨ l = m) :
    ∃ x : Fin 4, x ≠ i ∧ x ≠ j ∧ x ≠ l ∧ x ≠ m := by
  revert i j l m
  decide +kernel

theorem hat_gamma_h (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (x : Fin 4) :
    hat γ k a b c x * γ h = -(γ h * hat γ k a b c x) := by
  rw [gamma_h_anti hγ hl x, neg_neg]

/-- **Traces of three factors.** The trace of three `hat`, and of `γ_h` with two `hat`, is zero. -/
theorem trace_three (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (i j l : Fin 4) :
    (hat γ k a b c i * hat γ k a b c j * hat γ k a b c l).trace = 0 ∧
      (γ h * hat γ k a b c i * hat γ k a b c j).trace = 0 := by
  constructor
  · have h1 := commute_of_anti_anti (gamma_h_anti hγ hl i) (gamma_h_anti hγ hl j)
    have h2 := anti_of_commute_anti h1 (gamma_h_anti hγ hl l)
    have hg : γ h * γ h = (1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rw [hγ.sq, one_smul]
    exact trace_eq_zero_of_anticomm one_ne_zero hg h2
  · obtain ⟨x, hxi, hxj⟩ := exists_other i j
    have h1 := commute_of_anti_anti (hat_gamma_h hγ hl x) (hat_anti hγ hl hxi)
    have h2 := anti_of_commute_anti h1 (hat_anti hγ hl hxj)
    exact trace_eq_zero_of_anticomm (metric_self_ne_zero x) (hat_mul_self hγ x) h2

/-- The oriented trace `Tr(γ_h hat_μ hat_ν hat_λ hat_ρ)/4`. -/
noncomputable def orientedTrace (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k a b c : Fin 5)
    (i j l m : Fin 4) : ℂ :=
  (1 / 4 : ℂ) * (γ h * hat γ k a b c i * hat γ k a b c j * hat γ k a b c l * hat γ k a b c m).trace

theorem orientedTrace_eq_zero (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c])
    {i j l m : Fin 4} (hrep : i = j ∨ i = l ∨ i = m ∨ j = l ∨ j = m ∨ l = m) :
    orientedTrace γ h k a b c i j l m = 0 := by
  obtain ⟨x, hxi, hxj, hxl, hxm⟩ := exists_other_of_repeat i j l m hrep
  have h1 := commute_of_anti_anti (hat_gamma_h hγ hl x) (hat_anti hγ hl hxi)
  have h2 := anti_of_commute_anti h1 (hat_anti hγ hl hxj)
  have h3 := commute_of_anti_anti h2 (hat_anti hγ hl hxl)
  have h4 := anti_of_commute_anti h3 (hat_anti hγ hl hxm)
  have htr := trace_eq_zero_of_anticomm (metric_self_ne_zero x) (hat_mul_self hγ x) h4
  simp only [orientedTrace]
  rw [htr, mul_zero]

theorem orientedTrace_swap_one (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c])
    {i j : Fin 4} (hij : i ≠ j) (l m : Fin 4) :
    orientedTrace γ h k a b c j i l m = -orientedTrace γ h k a b c i j l m := by
  have e : γ h * hat γ k a b c j * hat γ k a b c i = -(γ h * hat γ k a b c i * hat γ k a b c j) := by
    rw [mul_assoc, hat_anti hγ hl hij.symm, mul_neg, ← mul_assoc]
  simp only [orientedTrace]
  rw [e, neg_mul, neg_mul, Matrix.trace_neg, mul_neg]

theorem orientedTrace_swap_two (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c])
    (i : Fin 4) {j l : Fin 4} (hjl : j ≠ l) (m : Fin 4) :
    orientedTrace γ h k a b c i l j m = -orientedTrace γ h k a b c i j l m := by
  have e : γ h * hat γ k a b c i * hat γ k a b c l * hat γ k a b c j =
      -(γ h * hat γ k a b c i * hat γ k a b c j * hat γ k a b c l) := by
    rw [mul_assoc (γ h * hat γ k a b c i), hat_anti hγ hl hjl.symm, mul_neg, ← mul_assoc]
  simp only [orientedTrace]
  rw [e, neg_mul, Matrix.trace_neg, mul_neg]

theorem orientedTrace_swap_three (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c])
    (i j : Fin 4) {l m : Fin 4} (hlm : l ≠ m) :
    orientedTrace γ h k a b c i j m l = -orientedTrace γ h k a b c i j l m := by
  have e : γ h * hat γ k a b c i * hat γ k a b c j * hat γ k a b c m * hat γ k a b c l =
      -(γ h * hat γ k a b c i * hat γ k a b c j * hat γ k a b c l * hat γ k a b c m) := by
    rw [mul_assoc (γ h * hat γ k a b c i * hat γ k a b c j), hat_anti hγ hl hlm.symm, mul_neg, ← mul_assoc]
  simp only [orientedTrace]
  rw [e, Matrix.trace_neg, mul_neg]

theorem orientedTrace_value (ω : ℂ) (hω : γ h * γ k * γ a * γ b * γ c = ω • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    orientedTrace γ h k a b c 0 1 2 3 = Complex.I * ω := by
  have e : γ h * hat γ k a b c 0 * hat γ k a b c 1 * hat γ k a b c 2 * hat γ k a b c 3 =
      (Complex.I * ω) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [hat_zero, hat_one, hat_two, hat_three, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, hω, smul_smul]
  simp only [orientedTrace]
  rw [e, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- **The oriented trace.** It is zero when two indices are equal, changes its sign when two
neighbouring indices that differ are exchanged (at each of the three places), and is `i ω` at `0 1 2 3`,
with `γ_h γ_k γ_a γ_b γ_c = ω`. -/
theorem oriented_trace (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) :
    (∀ i j l m : Fin 4, (i = j ∨ i = l ∨ i = m ∨ j = l ∨ j = m ∨ l = m) →
        orientedTrace γ h k a b c i j l m = 0) ∧
      (∀ i j l m : Fin 4, i ≠ j →
        orientedTrace γ h k a b c j i l m = -orientedTrace γ h k a b c i j l m) ∧
      (∀ i j l m : Fin 4, j ≠ l →
        orientedTrace γ h k a b c i l j m = -orientedTrace γ h k a b c i j l m) ∧
      (∀ i j l m : Fin 4, l ≠ m →
        orientedTrace γ h k a b c i j m l = -orientedTrace γ h k a b c i j l m) ∧
      ∀ ω : ℂ, γ h * γ k * γ a * γ b * γ c = ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) →
        orientedTrace γ h k a b c 0 1 2 3 = Complex.I * ω :=
  ⟨fun _ _ _ _ hrep => orientedTrace_eq_zero hγ hl hrep,
    fun _ _ l m hij => orientedTrace_swap_one hγ hl hij l m,
    fun i _ _ m hjl => orientedTrace_swap_two hγ hl i hjl m,
    fun i j _ _ hlm => orientedTrace_swap_three hγ hl i j hlm,
    fun ω hω => orientedTrace_value ω hω⟩

/-! ## The oriented trace is totally antisymmetric -/

/-- The sign change at the first place, for any two indices. -/
theorem orientedTrace_swap_one' (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c])
    (i j l m : Fin 4) : orientedTrace γ h k a b c j i l m = -orientedTrace γ h k a b c i j l m := by
  by_cases hij : i = j
  · subst hij
    rw [orientedTrace_eq_zero hγ hl (Or.inl rfl), neg_zero]
  · exact orientedTrace_swap_one hγ hl hij l m

/-- The sign change at the second place, for any two indices. -/
theorem orientedTrace_swap_two' (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c])
    (i j l m : Fin 4) : orientedTrace γ h k a b c i l j m = -orientedTrace γ h k a b c i j l m := by
  by_cases hjl : j = l
  · subst hjl
    rw [orientedTrace_eq_zero hγ hl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), neg_zero]
  · exact orientedTrace_swap_two hγ hl i hjl m

/-- The sign change at the third place, for any two indices. -/
theorem orientedTrace_swap_three' (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c])
    (i j l m : Fin 4) : orientedTrace γ h k a b c i j m l = -orientedTrace γ h k a b c i j l m := by
  by_cases hlm : l = m
  · subst hlm
    rw [orientedTrace_eq_zero hγ hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), neg_zero]
  · exact orientedTrace_swap_three hγ hl i j hlm

/-- Exchanging the indices at two places changes the sign of the oriented trace. -/
theorem orientedTrace_transpose (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c])
    (t : Fin 4 → Fin 4) {x y : Fin 4} (hxy : x ≠ y) :
    orientedTrace γ h k a b c (t (Equiv.swap x y 0)) (t (Equiv.swap x y 1)) (t (Equiv.swap x y 2))
        (t (Equiv.swap x y 3)) = -orientedTrace γ h k a b c (t 0) (t 1) (t 2) (t 3) := by
  have s1 := orientedTrace_swap_one' hγ hl
  have s2 := orientedTrace_swap_two' hγ hl
  have s3 := orientedTrace_swap_three' hγ hl
  fin_cases x <;> fin_cases y <;> simp [Equiv.swap_apply_def] at hxy ⊢
  all_goals first
    | linear_combination s1 (t 0) (t 1) (t 2) (t 3)
    | linear_combination s2 (t 0) (t 1) (t 2) (t 3)
    | linear_combination s3 (t 0) (t 1) (t 2) (t 3)
    | linear_combination s1 (t 1) (t 2) (t 0) (t 3) - s2 (t 1) (t 0) (t 2) (t 3) + s1 (t 0) (t 1) (t 2) (t 3)
    | linear_combination s2 (t 0) (t 2) (t 3) (t 1) - s3 (t 0) (t 2) (t 1) (t 3) + s2 (t 0) (t 1) (t 2) (t 3)
    | linear_combination s1 (t 1) (t 3) (t 2) (t 0) - s2 (t 1) (t 2) (t 3) (t 0) + s3 (t 1) (t 2) (t 0) (t 3) -
        s2 (t 1) (t 0) (t 2) (t 3) + s1 (t 0) (t 1) (t 2) (t 3)

/-- **The oriented trace is totally antisymmetric:** at the indices `σ 0, σ 1, σ 2, σ 3` of a
permutation `σ` it is `sign σ · i ω`. -/
theorem orientedTrace_perm (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) (ω : ℂ)
    (hω : γ h * γ k * γ a * γ b * γ c = ω • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (σ : Equiv.Perm (Fin 4)) :
    orientedTrace γ h k a b c (σ 0) (σ 1) (σ 2) (σ 3) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Complex.I * ω) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one =>
    simp only [Equiv.Perm.one_apply, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
    exact orientedTrace_value ω hω
  | mul_swap f x y hxy ih =>
    have e := orientedTrace_transpose hγ hl f hxy
    simp only [Equiv.Perm.mul_apply]
    rw [e, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    ring

/-- **The mixed trace.** If the conjugation by `γ_h` keeps `X` and changes the sign of `Y`, then
`Tr(γ_h X Y) = 0`. -/
theorem mixed_trace (hγ : Motion.Frame γ) (X Y : Matrix (Fin 4) (Fin 4) ℂ) (hX : γ h * X * γ h = X)
    (hY : γ h * Y * γ h = -Y) : (γ h * X * Y).trace = 0 := by
  have hXc : γ h * X = X * γ h := by
    calc γ h * X = γ h * X * γ h * γ h := by rw [mul_assoc (γ h * X), hγ.sq, mul_one]
      _ = X * γ h := by rw [hX]
  have hYa : γ h * Y = -(Y * γ h) := by
    calc γ h * Y = γ h * Y * γ h * γ h := by rw [mul_assoc (γ h * Y), hγ.sq, mul_one]
      _ = -(Y * γ h) := by rw [hY, neg_mul]
  have hg : γ h * γ h = (1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rw [hγ.sq, one_smul]
  exact trace_eq_zero_of_anticomm one_ne_zero hg
    (anti_of_commute_anti (commute_of_commute_commute rfl hXc) hYa)

/-! ## The probability carried by `γ_k` -/

theorem trace_vec (hγ : Motion.Frame γ) (u : Fin 5 → ℝ) : (∑ t, (u t : ℂ) • γ t).trace = 0 := by
  rw [Matrix.trace_sum]
  exact Finset.sum_eq_zero fun t _ => by rw [Matrix.trace_smul, hγ.trace_eq_zero, smul_zero]

theorem trace_vec_mul_gamma (hγ : Motion.Frame γ) (v : Fin 5 → ℝ) (s : Fin 5) :
    ((∑ t, (v t : ℂ) • γ t) * γ s).trace = 4 * (v s : ℂ) := by
  rw [Finset.sum_mul, Matrix.trace_sum, Finset.sum_eq_single s]
  · rw [smul_mul_assoc, Matrix.trace_smul, hγ.trace_mul, ite_eq_left rfl, smul_eq_mul, mul_comm]
  · intro t _ hts
    rw [smul_mul_assoc, Matrix.trace_smul, hγ.trace_mul, ite_eq_right hts, smul_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

theorem trace_vec_mul_vec (hγ : Motion.Frame γ) (u v : Fin 5 → ℝ) :
    ((∑ t, (v t : ℂ) • γ t) * (∑ t, (u t : ℂ) • γ t)).trace = 4 * ∑ t, (u t : ℂ) * (v t : ℂ) := by
  rw [hγ.trace_sum_mul_sum Finset.univ v u, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- `γ_k U γ_k = -U + 2 u_k γ_k`. -/
theorem conj_vec (hγ : Motion.Frame γ) (s : Fin 5) (u : Fin 5 → ℝ) :
    γ s * (∑ t, (u t : ℂ) • γ t) * γ s = -(∑ t, (u t : ℂ) • γ t) + (2 * (u s : ℂ)) • γ s := by
  have hterm : ∀ t, γ s * ((u t : ℂ) • γ t) * γ s =
      -((u t : ℂ) • γ t) + if t = s then (2 * (u t : ℂ)) • γ t else 0 := by
    intro t
    by_cases hts : t = s
    · rw [hts, ite_eq_left rfl, mul_smul_comm, smul_mul_assoc, hγ.sq, one_mul]
      module
    · rw [ite_eq_right hts, add_zero, mul_smul_comm, smul_mul_assoc, hγ.conj_ne (Ne.symm hts), smul_neg]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_ite_eq' Finset.univ s, ite_eq_left (Finset.mem_univ s)]

/-- **The probability carried by `γ_k`.** For `U = ∑ u_s γ_s` and `V = ∑ v_s γ_s`:
`Tr[(1 - V) γ_k (1 + U) γ_k]/8 = (1 + u·v - 2 u_k v_k)/2`. -/
theorem transported_probability (hγ : Motion.Frame γ) (k : Fin 5) (u v : Fin 5 → ℝ) :
    (1 / 8 : ℂ) * ((1 - ∑ t, (v t : ℂ) • γ t) * γ k * (1 + ∑ t, (u t : ℂ) • γ t) * γ k).trace =
      (((1 + ∑ t, u t * v t - 2 * u k * v k) / 2 : ℝ) : ℂ) := by
  have hk : γ k * ((1 + ∑ t, (u t : ℂ) • γ t) * γ k) =
      1 + (-(∑ t, (u t : ℂ) • γ t) + (2 * (u k : ℂ)) • γ k) := by
    rw [add_mul, one_mul, mul_add, hγ.sq, ← mul_assoc, conj_vec hγ k u]
  have e : (1 - ∑ t, (v t : ℂ) • γ t) * γ k * (1 + ∑ t, (u t : ℂ) • γ t) * γ k =
      (1 - ∑ t, (v t : ℂ) • γ t) * (1 + (-(∑ t, (u t : ℂ) • γ t) + (2 * (u k : ℂ)) • γ k)) := by
    rw [mul_assoc, mul_assoc, hk]
  rw [e, sub_mul, one_mul, mul_add, mul_one, mul_add, mul_neg, mul_smul_comm]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, trace_vec hγ, hγ.trace_eq_zero, trace_vec_mul_vec hγ, trace_vec_mul_gamma hγ,
    smul_eq_mul]
  push_cast
  ring

/-! ## The quarter turn -/

/-- The quarter turn about the line `k`: `H = (1 + i γ_k)/√2`. -/
noncomputable def quarterTurn (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 5) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + Complex.I • γ k)

theorem sqrt_two_inv_mul_self : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem star_sqrt_two_inv : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv]
  exact Complex.conj_ofReal _

theorem quarterTurn_conjTranspose (hγ : Motion.Frame γ) :
    (quarterTurn γ k)ᴴ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 - Complex.I • γ k) := by
  rw [quarterTurn, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hγ.herm, star_I_eq, star_sqrt_two_inv, neg_smul, ← sub_eq_add_neg]

/-- The quarter turn keeps every matrix that commutes with `γ_k`. -/
theorem quarterTurn_conj_of_comm (hγ : Motion.Frame γ) {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : γ k * X = X * γ k) : quarterTurn γ k * X * (quarterTurn γ k)ᴴ = X := by
  have hKX : (1 + Complex.I • γ k) * X = X * (1 + Complex.I • γ k) := by
    rw [add_mul, one_mul, smul_mul_assoc, hX, mul_add, mul_one, mul_smul_comm]
  have hKK : (1 + Complex.I • γ k) * (1 - Complex.I • γ k) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, hγ.sq, Complex.I_mul_I]
    module
  rw [quarterTurn_conjTranspose hγ, quarterTurn, smul_mul_assoc, smul_mul_smul_comm, hKX, mul_assoc, hKK,
    sqrt_two_inv_mul_self, mul_smul_comm, mul_one, smul_smul]
  norm_num

/-- The quarter turn carries every matrix `X` that anticommutes with `γ_k` to `(i γ_k) X`. -/
theorem quarterTurn_conj_of_anti (hγ : Motion.Frame γ) {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : γ k * X = -(X * γ k)) : quarterTurn γ k * X * (quarterTurn γ k)ᴴ = (Complex.I • γ k) * X := by
  have hKX : (1 + Complex.I • γ k) * X = X * (1 - Complex.I • γ k) := by
    rw [add_mul, one_mul, smul_mul_assoc, hX, mul_sub, mul_one, mul_smul_comm, smul_neg, ← sub_eq_add_neg]
  have hLL : (1 - Complex.I • γ k) * (1 - Complex.I • γ k) = (-2 * Complex.I) • γ k := by
    rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, hγ.sq, Complex.I_mul_I]
    module
  rw [quarterTurn_conjTranspose hγ, quarterTurn, smul_mul_assoc, smul_mul_smul_comm, hKX, mul_assoc, hLL,
    sqrt_two_inv_mul_self, mul_smul_comm, smul_smul, smul_mul_assoc, hX]
  module

/-- **The quarter turn.** `H = (1 + i γ_k)/√2` is unitary, `H² = i γ_k`, `H γ_h H† = -γ_h (i γ_k)`, and for
`j = a, b, c`: `H γ_h γ_j H† = γ_h γ_j`, `H γ_j H† = (i γ_k) γ_j`. -/
theorem quarter_turn (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) :
    quarterTurn γ k * (quarterTurn γ k)ᴴ = 1 ∧
      quarterTurn γ k * quarterTurn γ k = Complex.I • γ k ∧
      quarterTurn γ k * γ h * (quarterTurn γ k)ᴴ = -(γ h * (Complex.I • γ k)) ∧
      ∀ j ∈ ({a, b, c} : Finset (Fin 5)),
        quarterTurn γ k * (γ h * γ j) * (quarterTurn γ k)ᴴ = γ h * γ j ∧
          quarterTurn γ k * γ j * (quarterTurn γ k)ᴴ = (Complex.I • γ k) * γ j := by
  have hhk : h ≠ k := (distinct hl).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e := quarterTurn_conj_of_comm hγ (k := k) (X := 1) (by rw [mul_one, one_mul])
    rwa [mul_one] at e
  · rw [quarterTurn, smul_mul_smul_comm, sqrt_two_inv_mul_self, add_mul, one_mul, mul_add, mul_one,
      smul_mul_smul_comm, hγ.sq, Complex.I_mul_I]
    module
  · rw [quarterTurn_conj_of_anti hγ (hγ.anti hhk.symm), smul_mul_assoc, hγ.anti hhk.symm, mul_smul_comm,
      smul_neg]
  · intro j hj
    obtain ⟨hjh, hjk⟩ := ne_of_mem_space hl hj
    exact ⟨quarterTurn_conj_of_comm hγ (commute_of_anti_anti (hγ.anti hhk.symm) (hγ.anti hjk.symm)),
      quarterTurn_conj_of_anti hγ (hγ.anti hjk.symm)⟩

/-! ## The four statements together -/

/-- **The carried frame.** The relations of four dimensions, the two commutators and the oriented trace. -/
theorem carried_frame (hγ : Motion.Frame γ) (hl : Function.Injective ![h, k, a, b, c]) :
    (∀ i j : Fin 4, hat γ k a b c i * hat γ k a b c j + hat γ k a b c j * hat γ k a b c i =
        (2 * metric i j) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
      (∀ i j : Fin 4, i ≠ j →
        commutator ((1 / 2 : ℂ) • (γ h * hat γ k a b c i)) ((1 / 2 : ℂ) • (γ h * hat γ k a b c j)) =
          -((1 / 2 : ℂ) • (hat γ k a b c i * hat γ k a b c j))) ∧
      (∀ i j l : Fin 4,
        commutator ((1 / 2 : ℂ) • (hat γ k a b c i * hat γ k a b c j)) ((1 / 2 : ℂ) • (γ h * hat γ k a b c l)) =
          (1 / 2 : ℂ) • (metric j l • (γ h * hat γ k a b c i) - metric i l • (γ h * hat γ k a b c j))) ∧
      ((∀ i j l m : Fin 4, (i = j ∨ i = l ∨ i = m ∨ j = l ∨ j = m ∨ l = m) →
          orientedTrace γ h k a b c i j l m = 0) ∧
        (∀ i j l m : Fin 4, i ≠ j →
          orientedTrace γ h k a b c j i l m = -orientedTrace γ h k a b c i j l m) ∧
        (∀ i j l m : Fin 4, j ≠ l →
          orientedTrace γ h k a b c i l j m = -orientedTrace γ h k a b c i j l m) ∧
        (∀ i j l m : Fin 4, l ≠ m →
          orientedTrace γ h k a b c i j m l = -orientedTrace γ h k a b c i j l m) ∧
        ∀ ω : ℂ, γ h * γ k * γ a * γ b * γ c = ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) →
          orientedTrace γ h k a b c 0 1 2 3 = Complex.I * ω) :=
  ⟨hat_anticomm hγ hl, fun _ _ hij => bracket_four hγ hl hij, bracket_six_four hγ hl, oriented_trace hγ hl⟩

end ClosedDescription.CarriedFrame
