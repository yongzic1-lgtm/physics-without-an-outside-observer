import Mathlib
import Problem.System

/-!
# The mixings of the three colour lines: generators, and the signed response to successive mixings

The mixings within the three complementary lines are the unitary matrices of order three. The eight generators
are taken Hermitian and traceless with `Tr(t_a t_b) = δ_ab/2` (`gen`: the matrices of Gell-Mann halved,
`t₈ = diag(1, 1, -2)·√3/6`; `gen_isHermitian`, `trace_gen`, `trace_gen_mul_gen`). They are complete:
`Σ_a 2 Tr(Z t_a) t_a = Z - Tr(Z)/3` (`completeness`) and `Σ_a 2 Tr(t_a U t_a V) = Tr U Tr V - Tr(U V)/3`
(`sum_trace_gen`). The structure constants `f_abc = -2i Tr([t_a, t_b] t_c)` (`structureConst`) are real
(`structureConst_real`) and antisymmetric (`structureConst_swap12`, `structureConst_swap23`), with
`[t_a, t_b] = i Σ_c f_abc t_c` (`gen_comm`) and `Tr([t_a, t_b] t_c) = (i/2) f_abc` (`trace_comm_gen`);
`Tr Z² = Σ_a θ_a²/2` for `Z = Σ_a θ_a t_a` (`trace_Z_sq`).

The endpoint amplitudes on the eight labels are `D = I₈/24` with `π₃ = Tr(D†D) = 8 (1/24)² = 1/72`
(`pi3_eq`, through the library's `Problem.System.P13_A`), `k = 1/√72`, `k² = π₃` (`k_sq`). A relative mixing
`U` transports the octet output of `D` by the adjoint matrix `(Ad_U)_ba = 2 Tr(t_b U t_a U⁻¹)` (`adMat`); the
overlap with its initial value is `C₃(U) = Tr(D† Ad_U D) = Tr Ad_U/576` (`C3_eq_trace`); for unitary `U`,
`Tr Ad_U = |Tr U|² - 1` (`trace_adMat`), so `C₃(U) = (|Tr U|² - 1)/576` (`C3_eq`) and `C₃(I) = π₃`
(`C3_one`). For a triplet and its conjugate in their singlet `|1⟩ = Σ_i |i ī⟩/√3` the return after the relative
rotation `U` has the probability `P₁(U) = |⟨1|(U ⊗ I)|1⟩|² = |Tr U|²/9` (`singletProb_eq`), and
`C₃(U) = (9 P₁(U) - 1)/576` (`C3_eq_singlet`). Return and complement resolve the sign: `C₃(U) ≤ C₃(I)`
(`C3_le_C3_one`), and `C₃(U) < 0` exactly when `|Tr U| < 1` (`C3_neg_iff`); at `U = diag(1, ω, ω²)`,
`ω = e^{2πi/3}`, `C₃(U) = -1/576` (`C3_omega`). With `U_j = diag(iσ_j, 1)`: `Tr(U_x U_y) = Tr(U_y U_x) = 1`,
`U_x U_y U_z = I₃`, `U_y U_x U_z = diag(-I₂, 1)` (`pauliMixings`), and the singlet probabilities `1/9`, `1/9`,
`1`, `1/9` (`pauliMixings_singlet`). The coefficient: `(3/8) g₃² = 3/576 = 1/192` (`coefficient_eq`).
-/

namespace ClosedDescription.Transport

open Matrix

noncomputable section

theorem star_I' : star Complex.I = -Complex.I := Complex.conj_I

theorem star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

theorem sqrt3_mul_self : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrt3_pow_two : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [sq, sqrt3_mul_self]

theorem sqrt3_sq : ((Real.sqrt 3 : ℂ) / 6) * ((Real.sqrt 3 : ℂ) / 6) = 1 / 12 := by
  linear_combination sqrt3_mul_self / 36

/-! ## The eight generators -/

/-- `diag(1, 1, -2)`. -/
def diag8 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, -2]

/-- **The eight generators** `t_a`: the first seven matrices of Gell-Mann halved, and
`t₈ = diag(1, 1, -2) √3/6`. -/
def gen : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![(1 / 2 : ℂ) • (!![0, 1, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ),
    (1 / 2 : ℂ) • (!![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ),
    (1 / 2 : ℂ) • (!![1, 0, 0; 0, -1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ),
    (1 / 2 : ℂ) • (!![0, 0, 1; 0, 0, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ),
    (1 / 2 : ℂ) • (!![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ),
    (1 / 2 : ℂ) • (!![0, 0, 0; 0, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ),
    (1 / 2 : ℂ) • (!![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0] : Matrix (Fin 3) (Fin 3) ℂ),
    ((Real.sqrt 3 : ℂ) / 6) • diag8]

theorem gen_seven : gen 7 = ((Real.sqrt 3 : ℂ) / 6) • diag8 := rfl

/-- **The generators are Hermitian.** -/
theorem gen_isHermitian (a : Fin 8) : (gen a)ᴴ = gen a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gen, diag8, Matrix.conjTranspose_apply, star_I', star_ofReal']

/-- **The generators are traceless.** -/
theorem trace_gen (a : Fin 8) : (gen a).trace = 0 := by
  fin_cases a <;> simp [gen, diag8, Matrix.trace_fin_three] <;> ring

/-- **`Tr(t_a t_b) = δ_ab/2`.** -/
theorem trace_gen_mul_gen (a b : Fin 8) :
    (gen a * gen b).trace = if a = b then 1 / 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [gen, diag8, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try ring_nf) <;> (try simp only [sqrt3_pow_two, Complex.I_sq]) <;> (try ring_nf)

/-- The eighth generator in a trace: `2 Tr(t₈ U t₈ V) = Tr(d U d V)/6`, `d = diag(1, 1, -2)`. -/
theorem trace_gen_seven (U V : Matrix (Fin 3) (Fin 3) ℂ) :
    2 * (gen 7 * U * gen 7 * V).trace = (1 / 6) * (diag8 * U * diag8 * V).trace := by
  simp only [gen_seven, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  linear_combination (2 * (diag8 * U * diag8 * V).trace) * sqrt3_sq

/-- **Completeness in a trace**: `Σ_a 2 Tr(t_a U t_a V) = Tr U Tr V - Tr(U V)/3`. -/
theorem sum_trace_gen (U V : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a, 2 * (gen a * U * gen a * V).trace = U.trace * V.trace - (U * V).trace / 3 := by
  rw [Fin.sum_univ_eight, trace_gen_seven]
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [gen, diag8]
  ring_nf
  (try simp only [Complex.I_sq])
  (try ring_nf)

theorem gen_seven_smul (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    (2 * (Z * gen 7).trace) • gen 7 = (1 / 6 : ℂ) • ((Z * diag8).trace • diag8) := by
  rw [gen_seven, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul, smul_smul]
  congr 1
  linear_combination (2 * (Z * diag8).trace) * sqrt3_sq

/-- **Completeness**: `Σ_a 2 Tr(Z t_a) t_a = Z - Tr(Z)/3` for every `Z`. -/
theorem completeness (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a, (2 * (Z * gen a).trace) • gen a = Z - (Z.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [Fin.sum_univ_eight, gen_seven_smul]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [gen, diag8, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- **The structure constants** `f_abc = -2i Tr([t_a, t_b] t_c)`. -/
def structureConst (a b c : Fin 8) : ℂ :=
  -2 * Complex.I * ((gen a * gen b - gen b * gen a) * gen c).trace

/-- **`Tr([t_a, t_b] t_c) = (i/2) f_abc`.** -/
theorem trace_comm_gen (a b c : Fin 8) :
    ((gen a * gen b - gen b * gen a) * gen c).trace = (Complex.I / 2) * structureConst a b c := by
  unfold structureConst
  linear_combination ((gen a * gen b - gen b * gen a) * gen c).trace * Complex.I_mul_I

theorem star_trace_comm (a b c : Fin 8) :
    star (((gen a * gen b - gen b * gen a) * gen c).trace) =
      -((gen a * gen b - gen b * gen a) * gen c).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, gen_isHermitian, gen_isHermitian,
    gen_isHermitian, Matrix.trace_mul_comm (gen c) (gen b * gen a - gen a * gen b),
    ← Matrix.trace_neg, ← neg_mul, neg_sub]

/-- **The structure constants are real.** -/
theorem structureConst_real (a b c : Fin 8) : star (structureConst a b c) = structureConst a b c := by
  unfold structureConst
  rw [star_mul', star_mul', star_trace_comm, star_I', star_neg, star_ofNat]
  ring

/-- `f_abc = -f_bac`. -/
theorem structureConst_swap12 (a b c : Fin 8) : structureConst a b c = -structureConst b a c := by
  unfold structureConst
  rw [show gen b * gen a - gen a * gen b = -(gen a * gen b - gen b * gen a) from (neg_sub _ _).symm,
    neg_mul (gen a * gen b - gen b * gen a) (gen c), Matrix.trace_neg]
  ring

/-- `f_abc = -f_acb`. -/
theorem structureConst_swap23 (a b c : Fin 8) : structureConst a b c = -structureConst a c b := by
  unfold structureConst
  have h : ((gen a * gen c - gen c * gen a) * gen b).trace =
      -((gen a * gen b - gen b * gen a) * gen c).trace := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_cycle (gen a) (gen c) (gen b), ← Matrix.trace_mul_cycle (gen a) (gen b) (gen c)]
    ring
  rw [h]
  ring

/-- **`[t_a, t_b] = i Σ_c f_abc t_c`.** -/
theorem gen_comm (a b : Fin 8) :
    gen a * gen b - gen b * gen a = Complex.I • ∑ c, structureConst a b c • gen c := by
  have hc := completeness (gen a * gen b - gen b * gen a)
  have h0 : (gen a * gen b - gen b * gen a).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  rw [h0, zero_div, zero_smul, sub_zero] at hc
  rw [← hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul]
  congr 1
  unfold structureConst
  linear_combination (2 * ((gen a * gen b - gen b * gen a) * gen c).trace) * Complex.I_mul_I

/-- **`Tr Z² = Σ_a θ_a²/2`** for `Z = Σ_a θ_a t_a`. -/
theorem trace_Z_sq (θ : Fin 8 → ℂ) :
    ((∑ a, θ a • gen a) * (∑ b, θ b • gen b)).trace = (∑ a, θ a ^ 2) / 2 := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, trace_gen_mul_gen, smul_eq_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-! ## The octet response -/

/-- **The adjoint matrix** of a relative mixing on the eight labels: `(Ad_U)_ba = 2 Tr(t_b U t_a U⁻¹)`. -/
def adMat (U : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun b a => 2 * (gen b * U * gen a * U⁻¹).trace

/-- The endpoint amplitudes on the eight labels: `D = I₈/24`. -/
def endpointD : Matrix (Fin 8) (Fin 8) ℂ := (1 / 24 : ℂ) • 1

theorem star_inv24 : star (1 / 24 : ℂ) = 1 / 24 := by
  rw [star_div₀, star_one, star_ofNat]

/-- **`π₃ = Tr(D†D) = 8 (1/24)² = 1/72`** (the last equality is the library's `P13_A`). -/
theorem pi3_eq : (endpointDᴴ * endpointD).trace = ((1 / 72 : ℝ) : ℂ) := by
  rw [(Problem.System.P13_A).2.2]
  simp only [endpointD, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_inv24,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- `k = 1/√72` has `k² = π₃`. -/
theorem k_sq : (1 / Real.sqrt 72) ^ 2 = 1 / 72 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- **The octet overlap** `C₃(U) = Tr(D† Ad_U D)`. -/
def C3 (U : Matrix (Fin 3) (Fin 3) ℂ) : ℂ := (endpointDᴴ * adMat U * endpointD).trace

theorem C3_eq_trace (U : Matrix (Fin 3) (Fin 3) ℂ) : C3 U = (adMat U).trace / 576 := by
  simp only [C3, endpointD, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_inv24,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- **The trace of the adjoint matrix**: `Tr Ad_U = |Tr U|² - 1` for a unitary `U`. -/
theorem trace_adMat (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    (adMat U).trace = (Complex.normSq U.trace : ℂ) - 1 := by
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.1 hU)
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have h1 : (adMat U).trace = ∑ a, 2 * (gen a * U * gen a * U⁻¹).trace := by
    simp only [Matrix.trace, adMat, Matrix.diag, Matrix.of_apply]
  have hc : U.trace * star U.trace = (Complex.normSq U.trace : ℂ) := Complex.mul_conj U.trace
  rw [h1, sum_trace_gen, hinv, hUU, Matrix.trace_one, Fintype.card_fin, Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose, hc]
  push_cast
  ring

/-- **The signed octet response**: `C₃(U) = (|Tr U|² - 1)/576` for a unitary `U`. -/
theorem C3_eq (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    C3 U = (((Complex.normSq U.trace - 1) / 576 : ℝ) : ℂ) := by
  rw [C3_eq_trace, trace_adMat U hU]
  push_cast
  ring

/-- **`C₃(I) = π₃ = 1/72`.** -/
theorem C3_one : C3 1 = ((1 / 72 : ℝ) : ℂ) := by
  rw [C3_eq 1 (one_mem _), Matrix.trace_one, Fintype.card_fin]
  congr 1
  norm_num [Complex.normSq_apply]

/-! ## The singlet -/

/-- `Σ_i |i ī⟩`, not normalized. -/
def pairVec : Fin 3 × Fin 3 → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- **The singlet** `|1⟩ = Σ_i |i ī⟩/√3`. -/
def singlet : Fin 3 × Fin 3 → ℂ := ((Real.sqrt 3 : ℂ))⁻¹ • pairVec

theorem star_pairVec : star pairVec = pairVec := by
  funext p
  simp only [Pi.star_apply, pairVec]
  split_ifs <;> simp

theorem pairVec_amp (U : Matrix (Fin 3) (Fin 3) ℂ) :
    pairVec ⬝ᵥ (Matrix.kronecker U (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ pairVec) = U.trace := by
  simp [pairVec, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
    Matrix.kronecker_apply, Matrix.one_apply, Matrix.trace_fin_three]

/-- **The amplitude of the return to the singlet**: `⟨1|(U ⊗ I)|1⟩ = Tr U/3`. -/
theorem singletAmp_eq (U : Matrix (Fin 3) (Fin 3) ℂ) :
    star singlet ⬝ᵥ (Matrix.kronecker U (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ singlet) = U.trace / 3 := by
  have hs : star ((Real.sqrt 3 : ℂ))⁻¹ = ((Real.sqrt 3 : ℂ))⁻¹ := by
    rw [star_inv₀, star_ofReal']
  simp only [singlet, star_smul, star_pairVec, hs, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, pairVec_amp, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, sqrt3_mul_self]
  ring

/-- **The singlet probability** `P₁(U) = |⟨1|(U ⊗ I)|1⟩|²`. -/
def singletProb (U : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  Complex.normSq (star singlet ⬝ᵥ (Matrix.kronecker U (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ singlet))

/-- **`P₁(U) = |Tr U|²/9`.** -/
theorem singletProb_eq (U : Matrix (Fin 3) (Fin 3) ℂ) :
    singletProb U = Complex.normSq U.trace / 9 := by
  rw [singletProb, singletAmp_eq, Complex.normSq_div]
  norm_num [Complex.normSq_apply]

/-- **The same signed quantity is a function of a positive probability**: `C₃(U) = (9 P₁(U) - 1)/576`. -/
theorem C3_eq_singlet (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    C3 U = (((9 * singletProb U - 1) / 576 : ℝ) : ℂ) := by
  rw [C3_eq U hU, singletProb_eq]
  congr 1
  ring

/-- `|Tr U|² ≤ 9` for a unitary matrix of order three. -/
theorem normSq_trace_le (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    Complex.normSq U.trace ≤ 9 := by
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have hrow : ∀ i, ∑ j, Complex.normSq (U i j) = 1 := by
    intro i
    have h := congrFun (congrFun hUU i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h3 : ((∑ j, Complex.normSq (U i j) : ℝ) : ℂ) = 1 := by
      rw [← h, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, Matrix.star_apply, mul_comm]
      rfl
    exact_mod_cast h3
  have hdiag : ∀ i, ‖U i i‖ ≤ 1 := by
    intro i
    have h4 : Complex.normSq (U i i) ≤ 1 := by
      rw [← hrow i]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (U i j)) (Finset.mem_univ i)
    rw [Complex.normSq_eq_norm_sq] at h4
    nlinarith [norm_nonneg (U i i)]
  have ht : ‖U.trace‖ ≤ 3 := by
    rw [Matrix.trace_fin_three]
    calc ‖U 0 0 + U 1 1 + U 2 2‖ ≤ ‖U 0 0 + U 1 1‖ + ‖U 2 2‖ := norm_add_le _ _
      _ ≤ ‖U 0 0‖ + ‖U 1 1‖ + ‖U 2 2‖ := by linarith [norm_add_le (U 0 0) (U 1 1)]
      _ ≤ 3 := by linarith [hdiag 0, hdiag 1, hdiag 2]
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg U.trace]

/-- **Return and complement resolve the sign**: `C₃(U) ≤ C₃(I)`. -/
theorem C3_le_C3_one (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    (C3 U).re ≤ (C3 1).re := by
  rw [C3_eq U hU, C3_one, Complex.ofReal_re, Complex.ofReal_re]
  have := normSq_trace_le U hU
  linarith

/-- **`C₃(U) < 0` exactly when `|Tr U| < 1`.** -/
theorem C3_neg_iff (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    (C3 U).re < 0 ↔ ‖U.trace‖ < 1 := by
  rw [C3_eq U hU, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    have h1 : ‖U.trace‖ ^ 2 < 1 := by linarith
    nlinarith [norm_nonneg U.trace]
  · intro h
    have h1 : ‖U.trace‖ ^ 2 < 1 := by nlinarith [norm_nonneg U.trace]
    linarith

/-- `ω = e^{2πi/3}`. -/
def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h
  rw [omega3, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : (1 / 3 : ℂ) = k := by
    have h3 : (1 / 3 : ℂ) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hk]
      ring
    exact mul_right_cancel₀ hpi h3
  have h5 : ((3 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [← h2]
    ring
  have h6 : 3 * k = 1 := by exact_mod_cast h5
  omega

theorem one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  have h : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    linear_combination omega3_cube
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) omega3_ne_one
  · exact h1

theorem norm_omega3 : ‖omega3‖ = 1 := by
  have h : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [omega3, h, Complex.norm_exp_ofReal_mul_I]

/-- **At `U = diag(1, ω, ω²)`, `C₃(U) = -1/576`.** -/
theorem C3_omega : C3 (Matrix.diagonal ![1, omega3, omega3 ^ 2]) = ((-1 / 576 : ℝ) : ℂ) := by
  have hz : ∀ z : ℂ, ‖z‖ = 1 → z * star z = 1 := by
    intro z hz
    have h := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hz] at h
    rw [show star z = (starRingEnd ℂ) z from rfl, h]
    norm_num
  have hU : Matrix.diagonal ![1, omega3, omega3 ^ 2] ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h : ∀ i : Fin 3, ![1, omega3, omega3 ^ 2] i * (star ![1, omega3, omega3 ^ 2]) i = 1 := by
      intro i
      rw [Pi.star_apply]
      apply hz
      fin_cases i
      · simp
      · simp [norm_omega3]
      · simp [norm_omega3]
    rw [funext h, Matrix.diagonal_one]
  have e : (Matrix.diagonal ![1, omega3, omega3 ^ 2]).trace = 1 + omega3 + omega3 ^ 2 := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_three]
    rfl
  rw [C3_eq _ hU, e, one_add_omega3_add_sq, Complex.normSq_zero]
  norm_num

/-! ## Two orders of three mixings -/

/-- `U_x`, `U_y`, `U_z`: `diag(iσ_j, 1)` in a two-dimensional subspace of the triplet, over `ℤ[i]`. -/
def pauliU : Fin 3 → Matrix (Fin 3) (Fin 3) GaussianInt :=
  ![!![0, ⟨0, 1⟩, 0; ⟨0, 1⟩, 0, 0; 0, 0, 1],
    !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![⟨0, 1⟩, 0, 0; 0, ⟨0, -1⟩, 0; 0, 0, 1]]

/-- **Direct multiplication**: `Tr(U_x U_y) = Tr(U_y U_x) = 1`, `U_x U_y U_z = I₃`,
`U_y U_x U_z = diag(-I₂, 1)`. -/
theorem pauliMixings :
    (pauliU 0 * pauliU 1).trace = 1 ∧ (pauliU 1 * pauliU 0).trace = 1 ∧
      pauliU 0 * pauliU 1 * pauliU 2 = 1 ∧
      pauliU 1 * pauliU 0 * pauliU 2 = Matrix.diagonal ![-1, -1, 1] := by
  decide +kernel

/-- The three mixings as complex matrices. -/
def pauliC (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := (pauliU j).map GaussianInt.toComplex

/-- **The two orders give the same two-step probability `1/9`; with the same third mixing the next singlet
probabilities are `1` and `1/9`.** -/
theorem pauliMixings_singlet :
    singletProb (pauliC 0 * pauliC 1) = 1 / 9 ∧ singletProb (pauliC 1 * pauliC 0) = 1 / 9 ∧
      singletProb (pauliC 0 * pauliC 1 * pauliC 2) = 1 ∧
      singletProb (pauliC 1 * pauliC 0 * pauliC 2) = 1 / 9 := by
  obtain ⟨h1, h2, h3, h4⟩ := pauliMixings
  have hm : ∀ M N : Matrix (Fin 3) (Fin 3) GaussianInt,
      M.map GaussianInt.toComplex * N.map GaussianInt.toComplex =
        (M * N).map GaussianInt.toComplex :=
    fun M N => (Matrix.map_mul).symm
  have ht : ∀ M : Matrix (Fin 3) (Fin 3) GaussianInt,
      (M.map GaussianInt.toComplex).trace = GaussianInt.toComplex M.trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  have t3 : (1 : Matrix (Fin 3) (Fin 3) GaussianInt).trace = ((3 : ℤ) : GaussianInt) := by
    decide +kernel
  have t4 : (Matrix.diagonal ![-1, -1, 1] : Matrix (Fin 3) (Fin 3) GaussianInt).trace =
      ((-1 : ℤ) : GaussianInt) := by
    decide +kernel
  simp only [singletProb_eq, pauliC, hm, ht, h1, h2, h3, h4, t3, t4, map_one, map_intCast]
  norm_num [Complex.normSq_apply]

/-- **The coefficient**: `(3/8) g₃² = 3/576 = 1/192` for `g₃ = k = 1/√72`. -/
theorem coefficient_eq :
    (3 / 8 : ℝ) * (1 / Real.sqrt 72) ^ 2 = 3 / 576 ∧ (3 / 576 : ℝ) = 1 / 192 := by
  rw [k_sq]
  constructor <;> norm_num

end

end ClosedDescription.Transport
