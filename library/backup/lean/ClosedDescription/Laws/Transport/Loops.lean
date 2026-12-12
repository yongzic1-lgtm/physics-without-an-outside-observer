import Mathlib
import ClosedDescription.Laws.Transport.Table

/-!
# An ordered loop through third degree, the term by which noncommuting transports act on themselves,
# and a single phase

For the four generators `X₁, …, X₄` of the transports around a square (indexed here by `Fin 4`):
`X_□ = Σ_j X_j`, `Y_□ = ½ Σ_{j<k} [X_k, X_j]`, `V₂ = ½ Σ_j X_j² + Σ_{j<k} X_k X_j` and
`V₃ = ⅙ Σ_j X_j³ + ½ Σ_{j<k} (X_k² X_j + X_k X_j²) + Σ_{j<l<k} X_k X_l X_j` (`loopX`, `loopY`, `loopV2`,
`loopV3`). Then `V₂ = ½ X_□² + Y_□` (`loopV2_eq`) and `Tr Y_□ = 0` (`trace_loopY`). For anti-Hermitian
matrices `Re Tr(ABC) = ½ Tr(A[B, C])` (`reTr_three`); it vanishes for repeated factors (`tau_left_eq`,
`tau_outer_eq`, `tau_right_eq`); the linear trace is imaginary (`reTr_one`); and

  `Re Tr(I - (I + X_□ + V₂ + V₃)) = -½ Tr X_□² - Tr(X_□ Y_□)`,
  `Tr(X_□ Y_□) = ½ Σ_{j<l<k} Tr(X_k [X_l, X_j])`   (`re_trace_third`, `trace_X_Y`).

For a noncommuting pair `Y₁`, `Y₂` and `(X₁, X₂, X₃, X₄) = λ(Y₁, Y₂, [Y₂, Y₁], 0)` the cubic term is
`-Tr(X_□ Y_□) = ½ λ³ ‖[Y₂, Y₁]‖²_HS` (`noncommuting_cubic`), which is positive for `λ > 0` when the pair does
not commute, so reversing `λ` reverses a nonzero response (`noncommuting_cubic_pos`).

A single phase (`n = 1`, `U_{S'S} = e^{iθ_{S'S}}`, `PhaseTransport`): `U_□ = e^{iφ_□}` with `φ_□` the sum of
the four phases (`around_phase`), `Re Tr(I - U_□) = 1 - cos φ_□ = 2 sin²(φ_□/2)` (`re_trace_phase`),
`Y_□ = 0` for commuting scalar generators (`loopY_scalar`), and the real trace begins with `φ²/2` with no cubic
term: `|1 - cos φ - φ²/2| ≤ (5/96) φ⁴` for `|φ| ≤ 1` (`phase_second_order`).
-/

namespace ClosedDescription.Transport

open Problem.Graph Matrix Finset

noncomputable section

variable {n : ℕ}

/-! ## The real part of a trace -/

/-- `Re Tr M`, as a complex number. -/
def reTr (M : Matrix (Fin n) (Fin n) ℂ) : ℂ := ((M.trace).re : ℂ)

theorem reTr_eq (M : Matrix (Fin n) (Fin n) ℂ) : reTr M = (M.trace + Mᴴ.trace) / 2 := by
  rw [reTr, Complex.re_eq_add_conj, Matrix.trace_conjTranspose]
  rfl

theorem reTr_add (A B : Matrix (Fin n) (Fin n) ℂ) : reTr (A + B) = reTr A + reTr B := by
  simp only [reTr, Matrix.trace_add, Complex.add_re, Complex.ofReal_add]

theorem reTr_neg (A : Matrix (Fin n) (Fin n) ℂ) : reTr (-A) = -reTr A := by
  simp only [reTr, Matrix.trace_neg, Complex.neg_re, Complex.ofReal_neg]

theorem reTr_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℂ) :
    reTr (∑ i ∈ s, f i) = ∑ i ∈ s, reTr (f i) := by
  simp only [reTr, Matrix.trace_sum, Complex.re_sum, Complex.ofReal_sum]

theorem reTr_smul_real (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    reTr ((r : ℂ) • A) = r * reTr A := by
  simp only [reTr, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_mul]

theorem reTr_half (A : Matrix (Fin n) (Fin n) ℂ) : reTr ((1 / 2 : ℂ) • A) = (1 / 2) * reTr A := by
  have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h, reTr_smul_real]

theorem reTr_sixth (A : Matrix (Fin n) (Fin n) ℂ) : reTr ((1 / 6 : ℂ) • A) = (1 / 6) * reTr A := by
  have h : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by norm_num
  rw [h, reTr_smul_real]

/-- **The linear trace of an anti-Hermitian matrix is imaginary.** -/
theorem reTr_one {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = -A) : reTr A = 0 := by
  rw [reTr_eq, hA, Matrix.trace_neg]
  ring

theorem reTr_two {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    reTr (A * B) = (A * B).trace := by
  rw [reTr_eq, Matrix.conjTranspose_mul, hA, hB, neg_mul_neg, Matrix.trace_mul_comm B A]
  ring

/-- `τ(A, B, C) = Tr(A [B, C])`. -/
def tau (A B C : Matrix (Fin n) (Fin n) ℂ) : ℂ := (A * (B * C - C * B)).trace

/-- **For anti-Hermitian matrices, `Re Tr(ABC) = ½ Tr(A [B, C])`**, by conjugation and cyclicity. -/
theorem reTr_three {A B C : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = -A) (hB : Bᴴ = -B)
    (hC : Cᴴ = -C) : reTr (A * B * C) = (1 / 2) * tau A B C := by
  rw [reTr_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB, hC]
  have e : (-C * (-B * -A)).trace = -(A * C * B).trace := by
    rw [neg_mul_neg, neg_mul, Matrix.trace_neg, ← Matrix.mul_assoc, Matrix.trace_mul_cycle C B A]
  rw [e]
  unfold tau
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  ring

theorem tau_cycle (A B C : Matrix (Fin n) (Fin n) ℂ) : tau A B C = tau B C A := by
  simp only [tau, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle A C B]

theorem tau_swap (A B C : Matrix (Fin n) (Fin n) ℂ) : tau A B C = -tau A C B := by
  unfold tau
  rw [← Matrix.trace_neg, ← Matrix.mul_neg, neg_sub]

/-- **The real cubic trace vanishes for repeated factors**: `τ(A, A, C) = 0`. -/
theorem tau_left_eq (A C : Matrix (Fin n) (Fin n) ℂ) : tau A A C = 0 := by
  simp only [tau, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle A C A, sub_self]

theorem tau_right_eq (A B : Matrix (Fin n) (Fin n) ℂ) : tau A B B = 0 := by
  simp only [tau, sub_self, Matrix.mul_zero, Matrix.trace_zero]

theorem tau_outer_eq (A B : Matrix (Fin n) (Fin n) ℂ) : tau A B A = 0 := by
  rw [tau_cycle, tau_right_eq]

/-- Each ordered triple occurs twice with opposite signs: `τ(B, C, A) + τ(A, C, B) = 0`. -/
theorem tau_pair (A B C : Matrix (Fin n) (Fin n) ℂ) : tau B C A + tau A C B = 0 := by
  rw [tau_cycle B C A, tau_swap C A B, tau_cycle A C B]
  ring

theorem tau_smul (a b c : ℂ) (A B C : Matrix (Fin n) (Fin n) ℂ) :
    tau (a • A) (b • B) (c • C) = a * b * c * tau A B C := by
  simp only [tau, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_sub, smul_sub,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

theorem tau_zero_left (B C : Matrix (Fin n) (Fin n) ℂ) : tau 0 B C = 0 := by
  simp only [tau, Matrix.zero_mul, Matrix.trace_zero]

/-! ## The ordered pairs and triples of the four sides -/

/-- The ordered pairs `j < k`. -/
def ordPairs : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2

/-- The ordered triples `j < l < k`. -/
def ordTriples : Finset (Fin 4 × Fin 4 × Fin 4) :=
  univ.filter fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2

theorem ordPairs_eq : ordPairs = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
  decide +kernel

theorem ordTriples_eq : ordTriples = {(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)} := by
  decide +kernel

theorem sum_ordPairs {M : Type*} [AddCommMonoid M] (g : Fin 4 × Fin 4 → M) :
    ∑ p ∈ ordPairs, g p = g (0, 1) + g (0, 2) + g (0, 3) + g (1, 2) + g (1, 3) + g (2, 3) := by
  rw [ordPairs_eq]
  simp [add_assoc]

theorem sum_ordTriples {M : Type*} [AddCommMonoid M] (g : Fin 4 × Fin 4 × Fin 4 → M) :
    ∑ p ∈ ordTriples, g p = g (0, 1, 2) + g (0, 1, 3) + g (0, 2, 3) + g (1, 2, 3) := by
  rw [ordTriples_eq]
  simp [add_assoc]

/-! ## The loop through third degree -/

section Loop

variable (X : Fin 4 → Matrix (Fin n) (Fin n) ℂ)

/-- `X_□ = X₁ + X₂ + X₃ + X₄`. -/
def loopX : Matrix (Fin n) (Fin n) ℂ := ∑ j, X j

/-- `Y_□ = ½ Σ_{j<k} [X_k, X_j]`. -/
def loopY : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • ∑ p ∈ ordPairs, (X p.2 * X p.1 - X p.1 * X p.2)

/-- `V₂ = ½ Σ_j X_j² + Σ_{j<k} X_k X_j`. -/
def loopV2 : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • ∑ j, X j * X j + ∑ p ∈ ordPairs, X p.2 * X p.1

/-- `V₃ = ⅙ Σ_j X_j³ + ½ Σ_{j<k} (X_k² X_j + X_k X_j²) + Σ_{j<l<k} X_k X_l X_j`. -/
def loopV3 : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 6 : ℂ) • ∑ j, X j * X j * X j +
    (1 / 2 : ℂ) • ∑ p ∈ ordPairs, (X p.2 * X p.2 * X p.1 + X p.2 * X p.1 * X p.1) +
    ∑ p ∈ ordTriples, X p.2.2 * X p.2.1 * X p.1

/-- **`V₂ = ½ X_□² + Y_□`.** -/
theorem loopV2_eq : loopV2 X = (1 / 2 : ℂ) • (loopX X * loopX X) + loopY X := by
  simp only [loopV2, loopX, loopY, sum_ordPairs, Fin.sum_univ_four, add_mul, mul_add]
  module

/-- **`Tr Y_□ = 0`.** -/
theorem trace_loopY : (loopY X).trace = 0 := by
  rw [loopY, Matrix.trace_smul, Matrix.trace_sum]
  have h : ∀ p : Fin 4 × Fin 4, (X p.2 * X p.1 - X p.1 * X p.2).trace = 0 := by
    intro p
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  simp only [h, Finset.sum_const_zero, smul_zero]

theorem trace_loopX_mul_loopY :
    (loopX X * loopY X).trace = (1 / 2) * ∑ m, ∑ p ∈ ordPairs, tau (X m) (X p.2) (X p.1) := by
  rw [loopX, loopY, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
    Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  rfl

/-- **`Tr(X_□ Y_□) = ½ Σ_{j<l<k} Tr(X_k [X_l, X_j])`**: each triple occurs twice with opposite signs and
once with the sign of `Tr(X_k [X_l, X_j])`. -/
theorem trace_X_Y :
    (loopX X * loopY X).trace = (1 / 2) * ∑ p ∈ ordTriples, tau (X p.2.2) (X p.2.1) (X p.1) := by
  rw [trace_loopX_mul_loopY]
  simp only [sum_ordPairs, sum_ordTriples, Fin.sum_univ_four, tau_left_eq, tau_outer_eq, add_zero,
    zero_add]
  linear_combination (1 / 2 : ℂ) * (tau_pair (X 0) (X 1) (X 2) + tau_pair (X 0) (X 1) (X 3) +
    tau_pair (X 0) (X 2) (X 3) + tau_pair (X 1) (X 2) (X 3))

variable {X}

theorem reTr_X (hX : ∀ j, (X j)ᴴ = -X j) (a : Fin 4) : reTr (X a) = 0 := reTr_one (hX a)

theorem reTr_XX (hX : ∀ j, (X j)ᴴ = -X j) (a b : Fin 4) : reTr (X a * X b) = (X a * X b).trace :=
  reTr_two (hX a) (hX b)

theorem reTr_XXX (hX : ∀ j, (X j)ᴴ = -X j) (a b c : Fin 4) :
    reTr (X a * X b * X c) = (1 / 2) * tau (X a) (X b) (X c) :=
  reTr_three (hX a) (hX b) (hX c)

theorem reTr_loopX (hX : ∀ j, (X j)ᴴ = -X j) : reTr (loopX X) = 0 := by
  simp only [loopX, reTr_sum, reTr_X hX, Finset.sum_const_zero]

theorem reTr_loopV2 (hX : ∀ j, (X j)ᴴ = -X j) :
    reTr (loopV2 X) = (1 / 2) * (loopX X * loopX X).trace := by
  simp only [loopV2, loopX, reTr_add, reTr_half, reTr_sum, reTr_XX hX, sum_ordPairs,
    Fin.sum_univ_four, add_mul, mul_add, Matrix.trace_add]
  linear_combination (-1 / 2 : ℂ) * (Matrix.trace_mul_comm (X 0) (X 1) +
    Matrix.trace_mul_comm (X 0) (X 2) + Matrix.trace_mul_comm (X 0) (X 3) +
    Matrix.trace_mul_comm (X 1) (X 2) + Matrix.trace_mul_comm (X 1) (X 3) +
    Matrix.trace_mul_comm (X 2) (X 3))

theorem reTr_loopV3 (hX : ∀ j, (X j)ᴴ = -X j) : reTr (loopV3 X) = (loopX X * loopY X).trace := by
  rw [trace_X_Y]
  simp only [loopV3, reTr_add, reTr_half, reTr_sixth, reTr_sum, reTr_XXX hX, tau_left_eq,
    tau_right_eq, mul_zero, add_zero, Finset.sum_const_zero, zero_add, Finset.mul_sum]

/-- **The real trace of the loop through third degree**:
`Re Tr(I - (I + X_□ + V₂ + V₃)) = -½ Tr X_□² - Tr(X_□ Y_□)`. -/
theorem re_trace_third (hX : ∀ j, (X j)ᴴ = -X j) :
    reTr (1 - (1 + loopX X + loopV2 X + loopV3 X)) =
      -(1 / 2) * (loopX X * loopX X).trace - (loopX X * loopY X).trace := by
  have e : (1 : Matrix (Fin n) (Fin n) ℂ) - (1 + loopX X + loopV2 X + loopV3 X) =
      -(loopX X + loopV2 X + loopV3 X) := by abel
  rw [e, reTr_neg, reTr_add, reTr_add, reTr_loopX hX, reTr_loopV2 hX, reTr_loopV3 hX]
  ring

end Loop

/-! ## A noncommuting pair -/

/-- `(X₁, X₂, X₃, X₄) = λ(Y₁, Y₂, [Y₂, Y₁], 0)` around a square. -/
def pairLoop (Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) (lam : ℝ) : Fin 4 → Matrix (Fin n) (Fin n) ℂ :=
  ![(lam : ℂ) • Y₁, (lam : ℂ) • Y₂, (lam : ℂ) • (Y₂ * Y₁ - Y₁ * Y₂), 0]

/-- For an anti-Hermitian `C`, `Tr C² = -‖C‖²_HS`. -/
theorem trace_mul_self_of_antiHerm {C : Matrix (Fin n) (Fin n) ℂ} (hC : Cᴴ = -C) :
    (C * C).trace = -((∑ i, ∑ j, Complex.normSq (C i j) : ℝ) : ℂ) := by
  have h : (C * C).trace = -(Cᴴ * C).trace := by
    rw [hC, neg_mul, Matrix.trace_neg, neg_neg]
  rw [h]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

/-- **The term by which a noncommuting pair acts on itself**: for anti-Hermitian `Y₁`, `Y₂` and
`(X₁, X₂, X₃, X₄) = λ(Y₁, Y₂, [Y₂, Y₁], 0)`, the cubic term of the real trace is
`-Tr(X_□ Y_□) = -½ λ³ Tr([Y₂, Y₁]²) = ½ λ³ ‖[Y₂, Y₁]‖²_HS`. -/
theorem noncommuting_cubic (Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) (h₁ : Y₁ᴴ = -Y₁) (h₂ : Y₂ᴴ = -Y₂)
    (lam : ℝ) :
    -(loopX (pairLoop Y₁ Y₂ lam) * loopY (pairLoop Y₁ Y₂ lam)).trace =
      ((lam ^ 3 / 2 * ∑ i, ∑ j, Complex.normSq ((Y₂ * Y₁ - Y₁ * Y₂) i j) : ℝ) : ℂ) := by
  have e0 : pairLoop Y₁ Y₂ lam 0 = (lam : ℂ) • Y₁ := rfl
  have e1 : pairLoop Y₁ Y₂ lam 1 = (lam : ℂ) • Y₂ := rfl
  have e2 : pairLoop Y₁ Y₂ lam 2 = (lam : ℂ) • (Y₂ * Y₁ - Y₁ * Y₂) := rfl
  have e3 : pairLoop Y₁ Y₂ lam 3 = 0 := rfl
  have hC : (Y₂ * Y₁ - Y₁ * Y₂)ᴴ = -(Y₂ * Y₁ - Y₁ * Y₂) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h₁, h₂,
      neg_mul_neg, neg_mul_neg, neg_sub]
  have ht : tau (Y₂ * Y₁ - Y₁ * Y₂) Y₂ Y₁ =
      -((∑ i, ∑ j, Complex.normSq ((Y₂ * Y₁ - Y₁ * Y₂) i j) : ℝ) : ℂ) :=
    trace_mul_self_of_antiHerm hC
  rw [trace_X_Y, sum_ordTriples]
  simp only [e0, e1, e2, e3, tau_zero_left, add_zero, tau_smul, ht]
  push_cast
  ring

theorem normSq_sum_pos {C : Matrix (Fin n) (Fin n) ℂ} (hC : C ≠ 0) :
    0 < ∑ i, ∑ j, Complex.normSq (C i j) := by
  have hnn : ∀ i, 0 ≤ ∑ j, Complex.normSq (C i j) :=
    fun i => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hnn i) (Ne.symm ?_)
  intro h0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)] at h0
  apply hC
  ext i j
  have h1 := h0 i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)] at h1
  exact Complex.normSq_eq_zero.1 (h1 j (Finset.mem_univ j))

/-- **Reversing `λ` reverses a nonzero response**: for a noncommuting pair and `λ > 0` the cubic term is
positive, and at `-λ` it is its negative. -/
theorem noncommuting_cubic_pos (Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) (h₁ : Y₁ᴴ = -Y₁)
    (h₂ : Y₂ᴴ = -Y₂) (hc : Y₂ * Y₁ - Y₁ * Y₂ ≠ 0) (lam : ℝ) (hl : 0 < lam) :
    0 < lam ^ 3 / 2 * ∑ i, ∑ j, Complex.normSq ((Y₂ * Y₁ - Y₁ * Y₂) i j) ∧
      -(loopX (pairLoop Y₁ Y₂ (-lam)) * loopY (pairLoop Y₁ Y₂ (-lam))).trace =
        -(-(loopX (pairLoop Y₁ Y₂ lam) * loopY (pairLoop Y₁ Y₂ lam)).trace) := by
  refine ⟨mul_pos (by positivity) (normSq_sum_pos hc), ?_⟩
  rw [noncommuting_cubic Y₁ Y₂ h₁ h₂, noncommuting_cubic Y₁ Y₂ h₁ h₂]
  push_cast
  ring

/-! ## A single phase -/

/-- **A transport by a single phase** (`n = 1`): `U_{S'S} = e^{iθ_{S'S}}` with `θ_{SS'} = -θ_{S'S}`. -/
structure PhaseTransport where
  θ : Vtx → Fin 5 → ℝ
  back : ∀ S t, θ (step S t) t = -θ S t

namespace PhaseTransport

/-- The transport `e^{iθ}` of dimension one. -/
def toTransport (P : PhaseTransport) : Transport 1 where
  U S t := Complex.exp (P.θ S t * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  back S t := by
    beta_reduce
    rw [smul_mul_smul_comm, one_mul, ← Complex.exp_add, P.back]
    push_cast
    rw [neg_mul, neg_add_cancel, Complex.exp_zero, one_smul]

/-- `φ_□`: the sum of the four phases around the square at `S` in the lines `c`, `d`. -/
def phi (P : PhaseTransport) (S : Vtx) (c d : Fin 5) : ℝ :=
  P.θ S c + P.θ (step S c) d + P.θ (step (step S c) d) c + P.θ (step S d) d

/-- **The transports commute**: `U_□ = e^{iφ_□}`. -/
theorem around_phase (P : PhaseTransport) (S : Vtx) (c d : Fin 5) :
    P.toTransport.around S c d = Complex.exp (P.phi S c d * Complex.I) • 1 := by
  simp only [Transport.around, toTransport, smul_mul_smul_comm, one_mul, ← Complex.exp_add]
  congr 2
  simp only [phi]
  push_cast
  ring

/-- **`Re Tr(I - U_□) = 1 - cos φ_□ = 2 sin²(φ_□/2)`.** -/
theorem re_trace_phase (P : PhaseTransport) (S : Vtx) (c d : Fin 5) :
    ((1 - P.toTransport.around S c d).trace).re = 1 - Real.cos (P.phi S c d) ∧
      1 - Real.cos (P.phi S c d) = 2 * Real.sin (P.phi S c d / 2) ^ 2 := by
  constructor
  · rw [around_phase, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    simp [Complex.exp_ofReal_mul_I_re]
  · have h1 := Real.cos_two_mul (P.phi S c d / 2)
    have h2 := Real.sin_sq_add_cos_sq (P.phi S c d / 2)
    rw [show 2 * (P.phi S c d / 2) = P.phi S c d by ring] at h1
    rw [h1]
    linarith

end PhaseTransport

/-- For commuting scalar generators `Y_□ = 0`. -/
theorem loopY_scalar (c : Fin 4 → ℂ) :
    loopY (fun j => c j • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
  have h : ∀ j k : Fin 4, c k • (1 : Matrix (Fin n) (Fin n) ℂ) * c j • 1 - c j • 1 * c k • 1 = 0 := by
    intro j k
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c k), sub_self]
  simp only [loopY, h, Finset.sum_const_zero, smul_zero]

/-- **The real trace of a single phase begins with `φ²/2` and has no cubic term**:
`|1 - cos φ - φ²/2| ≤ (5/96) φ⁴` for `|φ| ≤ 1`. -/
theorem phase_second_order (φ : ℝ) (hφ : |φ| ≤ 1) :
    |(1 - Real.cos φ) - φ ^ 2 / 2| ≤ |φ| ^ 4 * (5 / 96) := by
  rw [show (1 - Real.cos φ) - φ ^ 2 / 2 = -(Real.cos φ - (1 - φ ^ 2 / 2)) by ring, abs_neg]
  exact Real.cos_bound hφ

end

end ClosedDescription.Transport
