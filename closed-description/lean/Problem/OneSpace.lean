import Mathlib

/-!
# Problems 1, 2, 3 (b): one space; the given conditions (G1), (G2) of `ONE_PROBLEM.tex`

Seat LC5. Vectors of `ℂⁿ` are functions `Fin n → ℂ`; `⟨x, y⟩ = x† y = star x ⬝ᵥ y`; a unit vector
has `⟨v, v⟩ = 1` (`IsUnitVec`); `Θ v = J v̄` is `Theta J v = J *ᵥ star v`; `J` unitary is
`J ∈ Matrix.unitaryGroup (Fin n) ℂ`; a state is a positive semidefinite matrix of trace one.

* Problem 1: `P1`.
* Problem 2 (the equivalences, `n` even): `P2`.
* Problem 3 (b), the trace argument: `P3b_forces_four` (`P_v = v v† + (Θv)(Θv)†` as in the source).
* (G1), (G2) of `ONE_PROBLEM.tex` (with `P_v` the orthogonal projector on `span {v, Θ v}`,
  `IsOrthProjOnto`, unique by `IsOrthProjOnto.unique`): `given_conditions` derives
  `Jᵀ = -J`, `Θ² = -I`, `⟨Θv, v⟩ = 0`, `n` even and `n = 4`.
-/

namespace Problem.OneSpace

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- `v` is a unit vector: `⟨v, v⟩ = v† v = 1`. -/
def IsUnitVec (v : Fin n → ℂ) : Prop := star v ⬝ᵥ v = 1

/-- The antilinear map `Θ v = J v̄`. -/
def Theta (J : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Fin n → ℂ := J *ᵥ star v

/-! ## Scaling to unit vectors -/

theorem star_dotProduct_self_eq_sum (v : Fin n → ℂ) :
    star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

private lemma inv_sqrt_mul_inv_sqrt_mul {r : ℝ} (hr : 0 < r) :
    (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
  have hs : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  rw [← mul_inv, hs, inv_mul_cancel₀ hr.ne']

private lemma star_ofReal' (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x

theorem form_smul (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (v : Fin n → ℂ) :
    star (c • v) ⬝ᵥ (A *ᵥ (c • v)) = star c * c * (star v ⬝ᵥ (A *ᵥ v)) := by
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_assoc]

theorem self_smul (c : ℂ) (v : Fin n → ℂ) :
    star (c • v) ⬝ᵥ (c • v) = star c * c * (star v ⬝ᵥ v) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Every nonzero vector has a positive multiple that is a unit vector. -/
theorem exists_unit_smul (v : Fin n → ℂ) (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ IsUnitVec ((c : ℂ) • v) := by
  have hpos : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩
  refine ⟨(Real.sqrt (∑ i, Complex.normSq (v i)))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hpos), ?_⟩
  unfold IsUnitVec
  rw [self_smul, star_dotProduct_self_eq_sum, star_ofReal']
  exact_mod_cast inv_sqrt_mul_inv_sqrt_mul hpos

/-- `e_i = Pi.single i 1` is a unit vector. -/
theorem isUnitVec_single (i : Fin n) : IsUnitVec (Pi.single i (1 : ℂ)) := by
  unfold IsUnitVec
  rw [← Pi.single_star, star_one, single_dotProduct, one_mul, Pi.single_eq_same]

/-! ## Polarization -/

private lemma q_single (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Pi.single i (1 : ℂ) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
  rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]

private lemma q_pair (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (x : ℂ) :
    (x • Pi.single i (1 : ℂ) + Pi.single j 1) ⬝ᵥ (A *ᵥ (x • Pi.single i 1 + Pi.single j 1)) =
      A i i * (x * x) + (A i j + A j i) * x + A j j := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, q_single, smul_eq_mul]
  ring

/-- Complex polarization: a matrix whose sesquilinear form `v ↦ v† X v` vanishes is zero. -/
theorem eq_zero_of_form_eq_zero (X : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ v : Fin n → ℂ, star v ⬝ᵥ (X *ᵥ v) = 0) : X = 0 := by
  have key : ∀ u w : Fin n → ℂ, star u ⬝ᵥ (X *ᵥ w) + star w ⬝ᵥ (X *ᵥ u) = 0 := by
    intro u w
    have h1 := h (u + w)
    rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h u, h w]
      at h1
    linear_combination h1
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have key2 : ∀ u w : Fin n → ℂ, star u ⬝ᵥ (X *ᵥ w) - star w ⬝ᵥ (X *ᵥ u) = 0 := by
    intro u w
    have h1 := key u (Complex.I • w)
    rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hI] at h1
    have h2 : Complex.I * (star u ⬝ᵥ (X *ᵥ w) - star w ⬝ᵥ (X *ᵥ u)) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
  ext i j
  have k1 := key (Pi.single i 1) (Pi.single j 1)
  have k2 := key2 (Pi.single i 1) (Pi.single j 1)
  rw [← Pi.single_star, ← Pi.single_star, star_one, q_single, q_single] at k1 k2
  rw [Matrix.zero_apply]
  linear_combination (k1 + k2) / 2

/-- If `v† M v = 1` for every unit vector `v`, then `M = I`. -/
theorem eq_one_of_unit_form (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ v : Fin n → ℂ, IsUnitVec v → star v ⬝ᵥ (M *ᵥ v) = 1) : M = 1 := by
  have h2 : ∀ v : Fin n → ℂ, star v ⬝ᵥ ((M - 1) *ᵥ v) = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      simp
    obtain ⟨c, hc, hu⟩ := exists_unit_smul v hv
    have e1 := h _ hu
    rw [form_smul] at e1
    have e2 : star ((c : ℂ) • v) ⬝ᵥ ((c : ℂ) • v) = 1 := hu
    rw [self_smul] at e2
    have hc0 : star (c : ℂ) * (c : ℂ) ≠ 0 := by
      rw [star_ofReal']
      exact mul_ne_zero (by exact_mod_cast hc.ne') (by exact_mod_cast hc.ne')
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have h3 : star (c : ℂ) * (c : ℂ) * (star v ⬝ᵥ (M *ᵥ v) - star v ⬝ᵥ v) = 0 := by
      rw [mul_sub, e1, e2, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left hc0
  exact sub_eq_zero.1 (eq_zero_of_form_eq_zero _ h2)

/-! ## Problem 1 -/

/-- A state: a positive semidefinite matrix of trace one. -/
def IsState {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The pure state `v v†`. -/
def pureState {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ := vecMulVec v (star v)

theorem pureState_isState {d : ℕ} (v : Fin d → ℂ) (hv : IsUnitVec v) :
    IsState (pureState v) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_⟩
  rw [pureState, Matrix.trace_vecMulVec, dotProduct_comm]
  exact hv

theorem trace_pureState_mul {d : ℕ} (v : Fin d → ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    (pureState v * M).trace = star v ⬝ᵥ (M *ᵥ v) := by
  rw [pureState, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    Matrix.dotProduct_mulVec]

/-- **Problem 1**. "Let `w_b ≥ 0` and `ρ_b` be finitely many states on `ℂ^d`, `M = ∑_b w_b ρ_b`.
Then: `∑_b w_b Tr(ρ ρ_b) = 1` for every state `ρ` ⟺ `M = I` ⟺ `Tr(AMB) = Tr(AB)` for all
`A, B ∈ M_d(ℂ)`; pure `ρ` suffice in the first." -/
theorem P1 {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ) (_hw : ∀ b, 0 ≤ w b)
    (ρ : ι → Matrix (Fin d) (Fin d) ℂ) (_hρ : ∀ b, IsState (ρ b)) :
    ((∀ σ : Matrix (Fin d) (Fin d) ℂ, IsState σ → ∑ b, (w b : ℂ) * (σ * ρ b).trace = 1) ↔
        ∑ b, (w b : ℂ) • ρ b = 1) ∧
    (∑ b, (w b : ℂ) • ρ b = 1 ↔ ∀ A B : Matrix (Fin d) (Fin d) ℂ,
        (A * (∑ b, (w b : ℂ) • ρ b) * B).trace = (A * B).trace) ∧
    ((∀ v : Fin d → ℂ, IsUnitVec v → ∑ b, (w b : ℂ) * (pureState v * ρ b).trace = 1) ↔
        ∑ b, (w b : ℂ) • ρ b = 1) := by
  set M := ∑ b, (w b : ℂ) • ρ b with hM
  have hsum : ∀ σ : Matrix (Fin d) (Fin d) ℂ,
      ∑ b, (w b : ℂ) * (σ * ρ b).trace = (σ * M).trace := by
    intro σ
    rw [hM, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨⟨fun h => ?_, fun h σ hσ => ?_⟩, ⟨fun h A B => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h v hv => ?_⟩⟩
  · apply eq_one_of_unit_form
    intro v hv
    rw [← trace_pureState_mul, ← hsum]
    exact h _ (pureState_isState v hv)
  · rw [hsum, h, Matrix.mul_one]
    exact hσ.2
  · rw [h, Matrix.mul_one]
  · ext i j
    have h1 := h (Matrix.single j i 1) 1
    rw [Matrix.mul_one (Matrix.single j i 1 * M), Matrix.trace_single_mul,
      Matrix.trace_single_mul, one_smul, one_smul] at h1
    exact h1
  · apply eq_one_of_unit_form
    intro v hv
    rw [← trace_pureState_mul, ← hsum]
    exact h v hv
  · rw [hsum, h, Matrix.mul_one]
    exact (pureState_isState v hv).2

/-! ## Problem 2 -/

/-- `⟨Θ v, v⟩ = vᵀ J† v`. -/
theorem inner_Theta (J : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    star (Theta J v) ⬝ᵥ v = v ⬝ᵥ (Jᴴ *ᵥ v) := by
  rw [Theta, Matrix.star_mulVec, star_star, Matrix.dotProduct_mulVec]

/-- Over `ℂ` the quadratic form `v ↦ vᵀ A v` vanishes identically iff `Aᵀ = -A`. -/
theorem quad_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ v : Fin n → ℂ, v ⬝ᵥ (A *ᵥ v) = 0) ↔ Aᵀ = -A := by
  constructor
  · intro h
    have hd : ∀ i, A i i = 0 := fun i => by
      have h1 := h (Pi.single i 1)
      rwa [q_single] at h1
    ext i j
    have h1 := h ((1 : ℂ) • Pi.single i 1 + Pi.single j 1)
    rw [q_pair, hd i, hd j] at h1
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linear_combination h1
  · intro h v
    have h1 : v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (Aᵀ *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    rw [h, Matrix.neg_mulVec, dotProduct_neg] at h1
    linear_combination h1 / 2

private lemma conjT_transpose_iff (J : Matrix (Fin n) (Fin n) ℂ) : Jᴴᵀ = -Jᴴ ↔ Jᵀ = -J := by
  constructor
  · intro h
    ext i j
    have h1 := congrFun (congrFun h j) i
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.neg_apply] at h1 ⊢
    have h2 := congrArg star h1
    rwa [star_star, star_neg, star_star] at h2
  · intro h
    ext i j
    have hij : J i j = -J j i := by
      have h1 := congrFun (congrFun h j) i
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h1
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.neg_apply, hij,
      star_neg]

theorem Theta_Theta (J : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Theta J (Theta J v) = (J * Jᴴᵀ) *ᵥ v := by
  unfold Theta
  rw [Matrix.star_mulVec, star_star, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

/-- With `n ≥ 2`, for every `A` there is a unit vector `u` with `uᵀ A u = 0`. -/
theorem exists_unit_quad_zero (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ u : Fin n → ℂ, IsUnitVec u ∧ u ⬝ᵥ (A *ᵥ u) = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨w, hw0, hw⟩ : ∃ w : Fin n → ℂ, w ≠ 0 ∧ w ⬝ᵥ (A *ᵥ w) = 0 := by
    by_cases ha : A i0 i0 = 0
    · refine ⟨Pi.single i0 1, ?_, ?_⟩
      · intro h
        have h1 := congrFun h i0
        simp at h1
      · rw [q_single]
        exact ha
    · obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha
        (IsAlgClosed.isSquare (discrim (A i0 i0) (A i0 i1 + A i1 i0) (A i1 i1)))
      refine ⟨x • Pi.single i0 1 + Pi.single i1 1, ?_, ?_⟩
      · intro h
        have h1 := congrFun h i1
        simp [Pi.single_apply, h01] at h1
      · rw [q_pair]
        linear_combination hx
  obtain ⟨c, _, hu⟩ := exists_unit_smul w hw0
  refine ⟨(c : ℂ) • w, hu, ?_⟩
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hw, smul_zero, smul_zero]

/-- (G1) forces `⟨Θ v, v⟩ = 0` for every `v` (`n ≥ 2`). -/
theorem inner_Theta_zero_of_const (hn : 2 ≤ n) (J : Matrix (Fin n) (Fin n) ℂ)
    (hG1 : ∃ c : ℝ, ∀ v : Fin n → ℂ, IsUnitVec v → ‖star (Theta J v) ⬝ᵥ v‖ = c) :
    ∀ v : Fin n → ℂ, star (Theta J v) ⬝ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := hG1
  obtain ⟨u, hu, hu0⟩ := exists_unit_quad_zero hn Jᴴ
  have hc0 : c = 0 := by
    have h1 := hc u hu
    rw [inner_Theta, hu0, norm_zero] at h1
    exact h1.symm
  have hunit : ∀ v, IsUnitVec v → star (Theta J v) ⬝ᵥ v = 0 := by
    intro v hv
    have h1 := hc v hv
    rw [hc0] at h1
    exact norm_eq_zero.1 h1
  intro v
  by_cases hv : v = 0
  · subst hv
    simp
  obtain ⟨t, ht, hut⟩ := exists_unit_smul v hv
  have h1 := hunit _ hut
  rw [inner_Theta, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul] at h1
  rw [inner_Theta]
  have ht0 : (t : ℂ) * (t : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast ht.ne') (by exact_mod_cast ht.ne')
  exact (smul_eq_zero.1 h1).resolve_left ht0

theorem even_of_antisymm (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : J ∈ Matrix.unitaryGroup (Fin n) ℂ) (h : Jᵀ = -J) : Even n := by
  have hdet : J.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.1 hJ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h1
  have h2 : ((-1 : ℂ) ^ n - 1) * J.det = 0 := by linear_combination -h1
  have h3 : (-1 : ℂ) ^ n = 1 := by
    have h4 := (mul_eq_zero.1 h2).resolve_right hdet
    linear_combination h4
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h3
  norm_num at h3

/-- **Problem 2** (the equivalences; `n` even). "Let `n ≥ 2`, `J ∈ U(n)`. The following are
equivalent: `|⟨Θv,v⟩|` is the same for all unit `v`; `⟨Θv,v⟩ = 0` for all `v`; `Jᵀ = −J`;
`Θ² = −I`. Each implies that `n` is even." -/
theorem P2 (hn : 2 ≤ n) (J : Matrix (Fin n) (Fin n) ℂ) (hJ : J ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ((∃ c : ℝ, ∀ v : Fin n → ℂ, IsUnitVec v → ‖star (Theta J v) ⬝ᵥ v‖ = c) ↔
        ∀ v : Fin n → ℂ, star (Theta J v) ⬝ᵥ v = 0) ∧
    ((∀ v : Fin n → ℂ, star (Theta J v) ⬝ᵥ v = 0) ↔ Jᵀ = -J) ∧
    (Jᵀ = -J ↔ ∀ v : Fin n → ℂ, Theta J (Theta J v) = -v) ∧
    (Jᵀ = -J → Even n) := by
  have hJJ : J * Jᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hJ
  have hJJ' : Jᴴ * J = 1 := Matrix.mem_unitaryGroup_iff'.1 hJ
  refine ⟨⟨inner_Theta_zero_of_const hn J, fun h => ⟨0, fun v _ => by rw [h v, norm_zero]⟩⟩,
    ?_, ⟨fun h v => ?_, fun h => ?_⟩, even_of_antisymm J hJ⟩
  · constructor
    · intro h
      rw [← conjT_transpose_iff, ← quad_eq_zero_iff]
      intro v
      rw [← inner_Theta]
      exact h v
    · intro h v
      rw [inner_Theta]
      exact (quad_eq_zero_iff Jᴴ).2 ((conjT_transpose_iff J).2 h) v
  · rw [Theta_Theta, (conjT_transpose_iff J).2 h, Matrix.mul_neg, hJJ, Matrix.neg_mulVec,
      Matrix.one_mulVec]
  · have hM : J * Jᴴᵀ = -1 := Matrix.ext_iff_mulVec.2 fun v => by
      rw [← Theta_Theta, h v, Matrix.neg_mulVec, Matrix.one_mulVec]
    have h2 : Jᴴᵀ = -Jᴴ := by
      calc Jᴴᵀ = (Jᴴ * J) * Jᴴᵀ := by rw [hJJ', Matrix.one_mul]
        _ = Jᴴ * (J * Jᴴᵀ) := Matrix.mul_assoc _ _ _
        _ = -Jᴴ := by rw [hM, Matrix.mul_neg, Matrix.mul_one]
    exact (conjT_transpose_iff J).1 h2

/-! ## Problem 3 (b): the trace argument -/

/-- `P_v = v v† + (Θ v)(Θ v)†` (the definition of the source). -/
def Pv (J : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  vecMulVec v (star v) + vecMulVec (Theta J v) (star (Theta J v))

theorem norm_Theta (J : Matrix (Fin n) (Fin n) ℂ) (hJ : J ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (v : Fin n → ℂ) : star (Theta J v) ⬝ᵥ Theta J v = star v ⬝ᵥ v := by
  have hJJ' : Jᴴ * J = 1 := Matrix.mem_unitaryGroup_iff'.1 hJ
  unfold Theta
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hJJ',
    Matrix.one_mulVec, star_star, dotProduct_comm]

theorem trace_Pv (J : Matrix (Fin n) (Fin n) ℂ) (hJ : J ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (v : Fin n → ℂ) (hv : IsUnitVec v) : (Pv J v).trace = 2 := by
  have hv' : star v ⬝ᵥ v = 1 := hv
  rw [Pv, Matrix.trace_add, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm v,
    dotProduct_comm (Theta J v), norm_Theta J hJ, hv']
  norm_num

/-- **Problem 3 (b)**, the trace argument: "one such pair forces `n = 4`". (Proved for every
unitary `J`; `Θ² = −I` is not used.) -/
theorem P3b_forces_four (J : Matrix (Fin n) (Fin n) ℂ) (hJ : J ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (v v' : Fin n → ℂ) (hv : IsUnitVec v) (hv' : IsUnitVec v') (h : Pv J v + Pv J v' = 1) :
    n = 4 := by
  have h1 := congrArg Matrix.trace h
  rw [Matrix.trace_add, trace_Pv J hJ v hv, trace_Pv J hJ v' hv', Matrix.trace_one,
    Fintype.card_fin] at h1
  have h2 : (n : ℂ) = 4 := by
    rw [← h1]
    norm_num
  exact_mod_cast h2

/-! ## The given conditions (G1), (G2) of `ONE_PROBLEM.tex` -/

/-- `P` is the orthogonal projector of `ℂⁿ` on `span {u, w}`: Hermitian, idempotent, fixing `u` and
`w`, with range inside `span {u, w}`. -/
def IsOrthProjOnto (P : Matrix (Fin n) (Fin n) ℂ) (u w : Fin n → ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P ∧ P *ᵥ u = u ∧ P *ᵥ w = w ∧ ∀ x, ∃ a b : ℂ, P *ᵥ x = a • u + b • w

/-- The orthogonal projector on `span {u, w}` is unique. -/
theorem IsOrthProjOnto.unique {P Q : Matrix (Fin n) (Fin n) ℂ} {u w : Fin n → ℂ}
    (hP : IsOrthProjOnto P u w) (hQ : IsOrthProjOnto Q u w) : P = Q := by
  have hPQ : P * Q = Q := Matrix.ext_iff_mulVec.2 fun x => by
    obtain ⟨a, b, hx⟩ := hQ.2.2.2.2 x
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hP.2.2.1, hP.2.2.2.1]
  have hQP : Q * P = P := Matrix.ext_iff_mulVec.2 fun x => by
    obtain ⟨a, b, hx⟩ := hP.2.2.2.2 x
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hQ.2.2.1, hQ.2.2.2.1]
  calc P = Pᴴ := hP.1.symm
    _ = (Q * P)ᴴ := by rw [hQP]
    _ = Pᴴ * Qᴴ := Matrix.conjTranspose_mul _ _
    _ = P * Q := by rw [hP.1, hQ.1]
    _ = Q := hPQ

private lemma vecMulVec_mulVec' (u v x : Fin n → ℂ) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- For orthonormal `u, w`, `u u† + w w†` is the orthogonal projector on `span {u, w}`. -/
theorem isOrthProjOnto_of_orthonormal (u w : Fin n → ℂ) (hu : star u ⬝ᵥ u = 1)
    (hw : star w ⬝ᵥ w = 1) (huw : star u ⬝ᵥ w = 0) (hwu : star w ⬝ᵥ u = 0) :
    IsOrthProjOnto (vecMulVec u (star u) + vecMulVec w (star w)) u w := by
  refine ⟨?_, ?_, ?_, ?_, fun x => ⟨star u ⬝ᵥ x, star w ⬝ᵥ x, ?_⟩⟩
  · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec, Matrix.conjTranspose_vecMulVec,
      star_star, star_star]
  · simp only [add_mul, mul_add, Matrix.vecMulVec_mul_vecMulVec, hu, hw, huw, hwu, one_smul,
      zero_smul, Matrix.vecMulVec_zero, add_zero, zero_add]
  · rw [Matrix.add_mulVec, vecMulVec_mulVec', vecMulVec_mulVec', hu, hwu, one_smul, zero_smul,
      add_zero]
  · rw [Matrix.add_mulVec, vecMulVec_mulVec', vecMulVec_mulVec', huw, hw, one_smul, zero_smul,
      zero_add]
  · rw [Matrix.add_mulVec, vecMulVec_mulVec', vecMulVec_mulVec']

/-- **The given conditions.** For `n ≥ 2` and unitary `J`, with `Θ v = J v̄`:
(G1) `|⟨Θv, v⟩|` is the same number for every unit vector `v`;
(G2) for every unit vector `v` there is a unit vector `v'` with `P_v + P_{v'} = I`, `P_v` the
orthogonal projector on `span {v, Θ v}`.
Then `Jᵀ = −J`, `Θ² = −I`, `⟨Θv, v⟩ = 0` for all `v`, `n` is even, and `n = 4`. -/
theorem given_conditions (hn : 2 ≤ n) (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : J ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG1 : ∃ c : ℝ, ∀ v : Fin n → ℂ, IsUnitVec v → ‖star (Theta J v) ⬝ᵥ v‖ = c)
    (hG2 : ∀ v : Fin n → ℂ, IsUnitVec v → ∃ v' : Fin n → ℂ, IsUnitVec v' ∧
      ∃ P P' : Matrix (Fin n) (Fin n) ℂ, IsOrthProjOnto P v (Theta J v) ∧
        IsOrthProjOnto P' v' (Theta J v') ∧ P + P' = 1) :
    Jᵀ = -J ∧ (∀ v : Fin n → ℂ, Theta J (Theta J v) = -v) ∧
      (∀ v : Fin n → ℂ, star (Theta J v) ⬝ᵥ v = 0) ∧ Even n ∧ n = 4 := by
  obtain ⟨h12, h23, h34, heven⟩ := P2 hn J hJ
  have h0 : ∀ v : Fin n → ℂ, star (Theta J v) ⬝ᵥ v = 0 := h12.1 hG1
  have hT : Jᵀ = -J := h23.1 h0
  -- the orthogonal projector on `span {v, Θ v}` is `P_v` of the source
  have hproj : ∀ v : Fin n → ℂ, IsUnitVec v → ∀ P, IsOrthProjOnto P v (Theta J v) →
      P = Pv J v := by
    intro v hv P hP
    have hv' : star v ⬝ᵥ v = 1 := hv
    have hθ : star (Theta J v) ⬝ᵥ Theta J v = 1 := by rw [norm_Theta J hJ, hv']
    have h1 : star (Theta J v) ⬝ᵥ v = 0 := h0 v
    have h2 : star v ⬝ᵥ Theta J v = 0 := by
      rw [star_dotProduct, h1, star_zero]
    exact hP.unique (isOrthProjOnto_of_orthonormal v (Theta J v) hv' hθ h2 h1)
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨v', hv', P, P', hP, hP', hsum⟩ := hG2 (Pi.single i0 1) (isUnitVec_single i0)
  rw [hproj _ (isUnitVec_single i0) P hP, hproj v' hv' P' hP'] at hsum
  exact ⟨hT, h34.1 hT, h0, heven hT,
    P3b_forces_four J hJ (Pi.single i0 1) v' (isUnitVec_single i0) hv' hsum⟩

end Problem.OneSpace
