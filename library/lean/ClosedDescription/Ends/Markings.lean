import Mathlib
import Problem.Graph
import Problem.Fixed
import Problem.Charges
import Problem.Det80
import ClosedDescription.Unit.Observables
import ClosedDescription.Unit.TwoDescriptions
import ClosedDescription.Ends.CommonPhase

/-!
# Markings: the relative phase shifts of the pair

The two systems of the pair, in their joint state, can be changed by a phase that the system applies to
part of its own joint outcomes: a marking, the phase `c` on a proper part `D` of the six antisymmetric joint
outcomes. A marking is asked to change the overlap of the two marginals at its first use, to restore it at
its second, and still to leave a change of the joint state. This chapter shows, in finite statements:

* the overlap of the two marginals of a joint vector `ξ` of the antisymmetric pair is
  `r(ξ) = ½ − ¼ |Q(ξ)|²`, `Q(ξ) = Σ ξ_a²` (`overlap_vecA`);
* the restoration makes the square of the phase real, for every proper part, and then `c = ±i`
  (`phase_of_marking`); the part is real, a set of coordinates after renaming;
* at a turn the records single out four markings, `D = ∅, {h}, {h, k}, C`, of rank `d = 0, 1, 2, 3`; every
  invariant marking is a product of them; their probes read `¼, ½, ¼` and the return after two uses is zero;
  the rank counts the split pairs, `d(6 − d)`;
* on the walk of the eighty arrivals, two systems carrying the same marking give a step the sign
  `(−1)^{[t ∈ D]}`; an undamped mode has one common phase `χ` per step, with `χ² = (−1)^d`; the character is a
  power of the determinant; removing the arrival phases leaves `ψ = u c^d B ψ`, so the weight of a step in the
  marking of rank `d` is `u_d = c^{−d}/4`, the root of least modulus (`sector_weight`);
* the internal reading by the quarter turns of the lines (a signed six-cycle and a signed five-cycle) gives
  `det q_D = c^d`: the joint return is certain at `d = 0` and impossible at `d = 2`;
* the rotations that keep the records of a marking: `𝔨_D = 𝔰𝔬(6 − d) ⊕ 𝔰𝔬(d)`, the common rotations `𝔰𝔬(5)`
  of dimension ten, and the relative rotations that keep a turn, `𝔩 = R₁ ⊕ R₂ ⊕ R₃` of dimensions
  `3, 1, 8` (`finrank_R`);
* the charge `Q = n̂_k − ⅓ Σ_{s ∈ C} n̂_s` on the sixteen joint outcomes, `Z_Q = iQ`, and the charges
  `+1, −1, 0` of the three rotations of `R₁` (`charge_eigen`, `charge_commutator`);
* the form of the marking `d = 2` on real coefficients has signature `(4, 2)`; its null rays are the pairs of
  unit halves up to sign, charted by `ℝ^{3,1}`; the central rotation turns every null vector into a timelike
  one.

Thing: the system's own last steps (a marking).
Unknown: the weight of a step in each marking.
Uses: the pairing; layer 2 (`Problem.Graph.B`, `Problem.Fixed.P7d_fixed_vectors`, `CommonPhase.common_phase`,
`Problem.Det80`).
Gives: `Problem.Charges.P9a_phase` and `phase_of_marking` (the phase of a marking is `±i`); the four markings
(`turnMarking`, `marking_factorization`); the weights `u_d` (`sector_weight`); the multiplicities `3, 1, 8`
(`finrank_R`); the charge (`charge_eigen`).
-/

noncomputable section

namespace ClosedDescription.Markings

open Matrix

/-! ## 1. The joint vectors of the pair and the overlap of their marginals

A joint vector of the pair is written by its matrix of coefficients `C` (as in `Pairing`): an operation
`X` of the first system acts as `C ↦ X C`, of the second as `C ↦ C Xᵀ`, the exchange of the two systems
as `C ↦ Cᵀ`. The pair state `Ω` has the coefficients `J / 2`. -/

section Overlap

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The joint state `Ω` of the pair, by its matrix of coefficients: half the pairing. -/
def omega (J : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • J

/-- The marginal of the first system, `ρ₁ = Tr₂ |C⟩⟨C|`. -/
def marg₁ (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := C * Cᴴ

/-- The marginal of the second system, `ρ₂ = Tr₁ |C⟩⟨C|`. -/
def marg₂ (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := (Cᴴ * C)ᵀ

/-- The overlap of the two marginals that the pair reads, `r = Tr(ρ₁ ρ₂)`. -/
def overlap (C : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := (marg₁ C * marg₂ C).trace

/-- `Σ_t x_t γ_t` over the five lines (the coordinates `1, …, 5` of `x`). -/
def lineSum (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 6 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ t : Fin 5, x t.succ • γ t

/-- `M(x) = x₀ + i Σ_t x_t γ_t`. -/
def cliff (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 6 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  x 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) + Complex.I • lineSum γ x

/-- `M̃(x) = x₀ − i Σ_t x_t γ_t`. -/
def cliffBar (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 6 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  x 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Complex.I • lineSum γ x

/-- The joint vector with the coefficients `ξ` in `e₀ = Ω`, `e_t = i (γ_t ⊗ 1) Ω`: `(M(ξ) ⊗ 1) Ω`. -/
def vecA (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (ξ : Fin 6 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  cliff γ ξ * omega J

/-- `Q(ξ) = Σ_a ξ_a²`. -/
def quad (ξ : Fin 6 → ℂ) : ℂ := ∑ a, ξ a ^ 2

/-- `Σ_a |ξ_a|²`. -/
def sqNorm (ξ : Fin 6 → ℂ) : ℝ := ∑ a, Complex.normSq (ξ a)

/-- `Σ_a x_a y_a`. -/
def dot6 (x y : Fin 6 → ℂ) : ℂ := ∑ a, x a * y a

theorem dot6_eq (x y : Fin 6 → ℂ) : dot6 x y = x 0 * y 0 + ∑ t : Fin 5, x t.succ * y t.succ := by
  unfold dot6
  exact Fin.sum_univ_succ _

theorem two_eq_smul_one : (2 : Matrix (Fin 4) (Fin 4) ℂ) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [two_smul, one_add_one_eq_two]

/-- The anticommutation relations, summed: `S(x) S(y) + S(y) S(x) = 2 (Σ_t x_t y_t)`. -/
theorem lineSum_anticomm (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0)
    (x y : Fin 6 → ℂ) :
    lineSum γ x * lineSum γ y + lineSum γ y * lineSum γ x =
      (2 * ∑ t : Fin 5, x t.succ * y t.succ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hterm : ∀ s t : Fin 5, (x s.succ • γ s) * (y t.succ • γ t) +
      (y t.succ • γ t) * (x s.succ • γ s) =
      (x s.succ * y t.succ) • (if s = t then (2 : Matrix (Fin 4) (Fin 4) ℂ) else 0) := by
    intro s t
    rw [← hrel s t, smul_add, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (y t.succ) (x s.succ)]
  have hswap : (∑ i : Fin 5, ∑ j : Fin 5, (y i.succ • γ i) * (x j.succ • γ j)) =
      ∑ j : Fin 5, ∑ i : Fin 5, (y i.succ • γ i) * (x j.succ • γ j) := Finset.sum_comm
  have hdiag : ∀ s : Fin 5, (∑ t : Fin 5, (x s.succ * y t.succ) •
      (if s = t then (2 : Matrix (Fin 4) (Fin 4) ℂ) else 0)) =
      (x s.succ * y s.succ) • (2 : Matrix (Fin 4) (Fin 4) ℂ) := by
    intro s
    rw [Finset.sum_eq_single s]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (Ne.symm hb), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h
  unfold lineSum
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, hswap, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, hterm, hdiag]
  rw [← Finset.sum_smul, two_eq_smul_one, smul_smul]
  congr 1
  ring

/-- The product of two elements of the form `a + i A` and `b − i B`, symmetrized. -/
theorem pair_expand (a b : ℂ) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    (a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + Complex.I • A) * (b • 1 - Complex.I • B) +
      (b • (1 : Matrix (Fin 4) (Fin 4) ℂ) + Complex.I • B) * (a • 1 - Complex.I • A) =
      (2 * (a * b)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (A * B + B * A) := by
  simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, Complex.I_mul_I]
  module

theorem pair_expand' (a b : ℂ) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    (a • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Complex.I • A) * (b • 1 + Complex.I • B) +
      (b • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Complex.I • B) * (a • 1 + Complex.I • A) =
      (2 * (a * b)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (A * B + B * A) := by
  simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, Complex.I_mul_I]
  module

/-- The Clifford relation for `M`: `M(x) M̃(y) + M(y) M̃(x) = 2 (x · y)`. -/
theorem cliff_mul_cliffBar_add (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0)
    (x y : Fin 6 → ℂ) :
    cliff γ x * cliffBar γ y + cliff γ y * cliffBar γ x =
      (2 * dot6 x y) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold cliff cliffBar
  rw [pair_expand, lineSum_anticomm hrel x y, ← add_smul, dot6_eq]
  congr 1
  ring

/-- The Clifford relation for `M̃`: `M̃(x) M(y) + M̃(y) M(x) = 2 (x · y)`. -/
theorem cliffBar_mul_cliff_add (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0)
    (x y : Fin 6 → ℂ) :
    cliffBar γ x * cliff γ y + cliffBar γ y * cliff γ x =
      (2 * dot6 x y) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold cliff cliffBar
  rw [pair_expand', lineSum_anticomm hrel x y, ← add_smul, dot6_eq]
  congr 1
  ring

theorem dot6_self (x : Fin 6 → ℂ) : dot6 x x = quad x := by
  unfold dot6 quad
  exact Finset.sum_congr rfl fun a _ => (sq (x a)).symm

/-- `M(x) M̃(x) = Q(x)`. -/
theorem cliff_mul_cliffBar_self (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0)
    (x : Fin 6 → ℂ) :
    cliff γ x * cliffBar γ x = quad x • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := cliff_mul_cliffBar_add hrel x x
  have h2 : (2 : ℂ) • (cliff γ x * cliffBar γ x) = (2 : ℂ) • (quad x • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [two_smul, h, smul_smul, dot6_self]
  exact smul_right_injective _ two_ne_zero h2

theorem trace_lineSum (htr : ∀ t, (γ t).trace = 0) (x : Fin 6 → ℂ) : (lineSum γ x).trace = 0 := by
  unfold lineSum
  rw [Matrix.trace_sum]
  simp [Matrix.trace_smul, htr]

theorem trace_lineSum_mul (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0)
    (x y : Fin 6 → ℂ) :
    (lineSum γ x * lineSum γ y).trace = 4 * ∑ t : Fin 5, x t.succ * y t.succ := by
  have h := congrArg Matrix.trace (lineSum_anticomm hrel x y)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (lineSum γ y), Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at h
  push_cast at h
  linear_combination h / 2

/-- `Tr(M(x) M̃(y)) = 4 (x · y)`. -/
theorem trace_cliff_mul_cliffBar (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0)
    (htr : ∀ t, (γ t).trace = 0) (x y : Fin 6 → ℂ) :
    (cliff γ x * cliffBar γ y).trace = 4 * dot6 x y := by
  have e : cliff γ x * cliffBar γ y = (x 0 * y 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (x 0 * Complex.I) • lineSum γ y + (Complex.I * y 0) • lineSum γ x +
      lineSum γ x * lineSum γ y := by
    unfold cliff cliffBar
    simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, Complex.I_mul_I]
    module
  rw [e, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, trace_lineSum htr, trace_lineSum htr, trace_lineSum_mul hrel, Matrix.trace_one,
    Fintype.card_fin, dot6_eq]
  simp only [smul_eq_mul, mul_zero, sub_zero, add_zero]
  push_cast
  ring

/-- For a Hermitian matrix, `Hᵀ = H̄`. -/
theorem transpose_eq_map_star_of_herm {H : Matrix (Fin 4) (Fin 4) ℂ} (hH : Hᴴ = H) :
    Hᵀ = H.map star := by
  ext i j
  have h := congrFun (congrFun hH j) i
  rw [Matrix.conjTranspose_apply] at h
  rw [Matrix.transpose_apply, Matrix.map_apply, ← h]

/-- `(M(x))ᴴ = M̃(x̄)`. -/
theorem cliff_conjTranspose (hherm : ∀ t, (γ t)ᴴ = γ t) (x : Fin 6 → ℂ) :
    (cliff γ x)ᴴ = cliffBar γ (star x) := by
  unfold cliff cliffBar lineSum
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum, hherm, Pi.star_apply, Complex.star_def, Complex.conj_I, neg_smul,
    sub_eq_add_neg]

/-- **The first transfer** (`(1 ⊗ γ_t) Ω = (γ_t ⊗ 1) Ω`, coefficients): `J γ_tᵀ = γ_t J`. -/
theorem J_mul_transpose_gamma (hγ : IsFrame J γ) (t : Fin 5) : J * (γ t)ᵀ = γ t * J := by
  obtain ⟨hh, -, hc⟩ := hγ.shared t
  rw [transpose_eq_map_star_of_herm hh, hc]

theorem J_mul_transpose_cliff (hγ : IsFrame J γ) (x : Fin 6 → ℂ) :
    J * (cliff γ x)ᵀ = cliff γ x * J := by
  unfold cliff lineSum
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sum,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_one, Matrix.one_mul, J_mul_transpose_gamma hγ]

/-- Every joint vector `(M(ξ) ⊗ 1) Ω` changes sign under the exchange of the two systems. -/
theorem vecA_transpose (hJ : IsPairing J) (hγ : IsFrame J γ) (ξ : Fin 6 → ℂ) :
    (vecA J γ ξ)ᵀ = -vecA J γ ξ := by
  unfold vecA omega
  rw [Matrix.transpose_mul, Matrix.transpose_smul, hJ.antisymm, Matrix.smul_mul, neg_mul,
    J_mul_transpose_cliff hγ, Matrix.mul_smul, smul_neg]

/-- **Antisymmetric joint vectors have equal marginals**: `𝖯 C = -C` gives `ρ₂ = ρ₁`. -/
theorem marg₂_eq_marg₁ {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : Cᵀ = -C) : marg₂ C = marg₁ C := by
  unfold marg₁ marg₂
  rw [Matrix.transpose_mul, hC, ← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, hC,
    Matrix.conjTranspose_neg, neg_mul_neg]

/-- `4 ρ₁ = M(ξ) M(ξ)ᴴ`. -/
theorem marg₁_vecA (hJ : IsPairing J) (hherm : ∀ t, (γ t)ᴴ = γ t) (ξ : Fin 6 → ℂ) :
    marg₁ (vecA J γ ξ) = (1 / 4 : ℂ) • (cliff γ ξ * cliffBar γ (star ξ)) := by
  rw [← cliff_conjTranspose hherm]
  unfold marg₁ vecA omega
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul]
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  rw [hs]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J, hJ.mul_conjTranspose, Matrix.one_mul]
  norm_num

/-- `N = M(ξ) M(ξ)ᴴ` satisfies `N² = 2 |ξ|² N − |Q(ξ)|²`. -/
theorem cliff_sq (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0) (ξ : Fin 6 → ℂ) :
    (cliff γ ξ * cliffBar γ (star ξ)) * (cliff γ ξ * cliffBar γ (star ξ)) =
      (2 * dot6 (star ξ) ξ) • (cliff γ ξ * cliffBar γ (star ξ)) -
        (quad ξ * quad (star ξ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : cliffBar γ (star ξ) * cliff γ ξ =
      (2 * dot6 (star ξ) ξ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - cliffBar γ ξ * cliff γ (star ξ) := by
    rw [eq_sub_iff_add_eq, cliffBar_mul_cliff_add hrel]
  calc (cliff γ ξ * cliffBar γ (star ξ)) * (cliff γ ξ * cliffBar γ (star ξ))
      = cliff γ ξ * (cliffBar γ (star ξ) * cliff γ ξ) * cliffBar γ (star ξ) := by
        simp only [Matrix.mul_assoc]
    _ = cliff γ ξ * ((2 * dot6 (star ξ) ξ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          cliffBar γ ξ * cliff γ (star ξ)) * cliffBar γ (star ξ) := by rw [h1]
    _ = (2 * dot6 (star ξ) ξ) • (cliff γ ξ * cliffBar γ (star ξ)) -
          (cliff γ ξ * cliffBar γ ξ) * (cliff γ (star ξ) * cliffBar γ (star ξ)) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, Matrix.mul_assoc]
    _ = _ := by
        rw [cliff_mul_cliffBar_self hrel ξ, cliff_mul_cliffBar_self hrel (star ξ),
          smul_mul_smul_comm, one_mul]

theorem quad_star (ξ : Fin 6 → ℂ) : quad (star ξ) = star (quad ξ) := by
  simp only [quad, Pi.star_apply, star_sum, star_pow]

theorem dot6_star_left (ξ : Fin 6 → ℂ) : dot6 (star ξ) ξ = (sqNorm ξ : ℂ) := by
  simp only [dot6, sqNorm, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Pi.star_apply,
    Complex.star_def]

theorem dot6_star_right (ξ : Fin 6 → ℂ) : dot6 ξ (star ξ) = (sqNorm ξ : ℂ) := by
  rw [← dot6_star_left]
  unfold dot6
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **The overlap of the marginals**: on the joint vector with the coefficients `ξ`,
`r = Tr(ρ₁ ρ₂) = |ξ|⁴/2 − |Q(ξ)|²/4`; for a state (`|ξ| = 1`) this is `1/2 − |Q(ξ)|²/4`. -/
theorem overlap_vecA (hJ : IsPairing J) (hγ : IsFrame J γ) (ξ : Fin 6 → ℂ) :
    overlap (vecA J γ ξ) = ((sqNorm ξ ^ 2 / 2 - Complex.normSq (quad ξ) / 4 : ℝ) : ℂ) := by
  have hherm : ∀ t, (γ t)ᴴ = γ t := fun t => (hγ.shared t).1
  have htr : ∀ t, (γ t).trace = 0 := fun t => (hγ.shared t).2.1
  have hrel := hγ.rel
  unfold overlap
  rw [marg₂_eq_marg₁ (vecA_transpose hJ hγ ξ), marg₁_vecA hJ hherm, smul_mul_smul_comm, cliff_sq hrel,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    trace_cliff_mul_cliffBar hrel htr, Matrix.trace_one, Fintype.card_fin, dot6_star_left,
    dot6_star_right, quad_star, Complex.star_def, Complex.mul_conj]
  simp only [smul_eq_mul]
  push_cast
  ring

end Overlap

/-! ## 2. A phase restored on its second use -/

section Phase

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The phase `c` on the part set apart by the projector `P`: `q = 1 − P + c P`. -/
def marking (P : Matrix (Fin 6) (Fin 6) ℂ) (c : ℂ) : Matrix (Fin 6) (Fin 6) ℂ := 1 - P + c • P

variable {P : Matrix (Fin 6) (Fin 6) ℂ}

theorem proj_facts (hPP : P * P = P) :
    (1 - P) * P = 0 ∧ P * (1 - P) = 0 ∧ (1 - P) * (1 - P) = 1 - P := by
  have hXP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have hPX : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  refine ⟨hXP, hPX, ?_⟩
  rw [sub_mul, one_mul, hPX, sub_zero]

/-- Two phases on the same part compose: `q(c) q(c') = q(c c')`. -/
theorem marking_mul (hPP : P * P = P) (c c' : ℂ) :
    marking P c * marking P c' = marking P (c * c') := by
  obtain ⟨hXP, hPX, hXX⟩ := proj_facts hPP
  unfold marking
  simp only [add_mul, mul_add, hXX, mul_smul_comm, smul_mul_assoc, hXP, hPX, hPP, smul_zero,
    add_zero, zero_add, smul_smul]
  rw [mul_comm c' c]

theorem marking_one : marking P 1 = 1 := by
  unfold marking
  rw [one_smul, sub_add_cancel]

theorem marking_conjTranspose (hPh : Pᴴ = P) (c : ℂ) : (marking P c)ᴴ = marking P (star c) := by
  unfold marking
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hPh]

theorem marking_transpose (c : ℂ) : (marking P c)ᵀ = marking Pᵀ c := by
  unfold marking
  rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]

theorem marking_map_star (c : ℂ) : (marking P c).map star = marking (P.map star) (star c) := by
  unfold marking
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.map_apply, star_mul']
  · simp [Matrix.map_apply, Matrix.one_apply_ne h, star_mul']

theorem star_mul_self_of_norm {c : ℂ} (hc : ‖c‖ = 1) : star c * c = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
  norm_num

/-- A phase of modulus one on a part is unitary. -/
theorem marking_unitary (hPh : Pᴴ = P) (hPP : P * P = P) {c : ℂ} (hc : ‖c‖ = 1) :
    (marking P c)ᴴ * marking P c = 1 ∧ marking P c * (marking P c)ᴴ = 1 := by
  have hcc : star c * c = 1 := star_mul_self_of_norm hc
  have hcc' : c * star c = 1 := by rw [mul_comm]; exact hcc
  rw [marking_conjTranspose hPh, marking_mul hPP, marking_mul hPP, hcc, hcc', marking_one]
  exact ⟨rfl, rfl⟩

theorem quad_eq_dot (ξ : Fin 6 → ℂ) : quad ξ = ξ ⬝ᵥ ξ := by
  unfold quad dotProduct
  exact Finset.sum_congr rfl fun a _ => sq (ξ a)

theorem sqNorm_eq_dot (ξ : Fin 6 → ℂ) : (sqNorm ξ : ℂ) = star ξ ⬝ᵥ ξ := by
  rw [← dot6_star_left]
  rfl

/-- `Q(W ξ) = ξᵀ (Wᵀ W) ξ`. -/
theorem quad_mulVec (W : Matrix (Fin 6) (Fin 6) ℂ) (ξ : Fin 6 → ℂ) :
    quad (W *ᵥ ξ) = ξ ⬝ᵥ ((Wᵀ * W) *ᵥ ξ) := by
  calc quad (W *ᵥ ξ) = (W *ᵥ ξ) ⬝ᵥ (W *ᵥ ξ) := quad_eq_dot _
    _ = (ξ ᵥ* Wᵀ) ⬝ᵥ (W *ᵥ ξ) := by rw [Matrix.vecMul_transpose]
    _ = ξ ⬝ᵥ (Wᵀ *ᵥ (W *ᵥ ξ)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = ξ ⬝ᵥ ((Wᵀ * W) *ᵥ ξ) := by rw [Matrix.mulVec_mulVec]

theorem sqNorm_mulVec_unitary {U : Matrix (Fin 6) (Fin 6) ℂ} (hU : Uᴴ * U = 1) (ξ : Fin 6 → ℂ) :
    sqNorm (U *ᵥ ξ) = sqNorm ξ := by
  have h : (sqNorm (U *ᵥ ξ) : ℂ) = (sqNorm ξ : ℂ) := by
    rw [sqNorm_eq_dot, sqNorm_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  exact_mod_cast h

/-- The overlap read on the joint vector with the coefficients `ξ` (in the basis `e_a`). -/
def readOverlap (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    (ξ : Fin 6 → ℂ) : ℂ :=
  overlap (vecA J γ ξ)

/-- A unitary `U` keeps the overlap exactly when it keeps `|Q|`. -/
theorem readOverlap_unitary_iff (hJ : IsPairing J) (hγ : IsFrame J γ)
    {U : Matrix (Fin 6) (Fin 6) ℂ} (hU : Uᴴ * U = 1) (ξ : Fin 6 → ℂ) :
    readOverlap J γ (U *ᵥ ξ) = readOverlap J γ ξ ↔
      Complex.normSq (quad (U *ᵥ ξ)) = Complex.normSq (quad ξ) := by
  unfold readOverlap
  rw [overlap_vecA hJ hγ, overlap_vecA hJ hγ, sqNorm_mulVec_unitary hU, Complex.ofReal_inj]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]

theorem quad_smul (c : ℂ) (ξ : Fin 6 → ℂ) : quad (c • ξ) = c ^ 2 * quad ξ := by
  unfold quad
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]

theorem sqNorm_smul (t : ℝ) (ξ : Fin 6 → ℂ) : sqNorm ((t : ℂ) • ξ) = t ^ 2 * sqNorm ξ := by
  unfold sqNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal, sq]

theorem sqNorm_pos {ξ : Fin 6 → ℂ} (h : ξ ≠ 0) : 0 < sqNorm ξ := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
    ⟨a, Finset.mem_univ _, Complex.normSq_pos.2 ha⟩

/-- A condition on the states holds on all vectors: `|Q(W ξ)| = |Q(ξ)|` is homogeneous. -/
theorem restoration_all (W : Matrix (Fin 6) (Fin 6) ℂ)
    (h : ∀ ξ, sqNorm ξ = 1 → Complex.normSq (quad (W *ᵥ ξ)) = Complex.normSq (quad ξ)) (ξ : Fin 6 → ℂ) :
    Complex.normSq (quad (W *ᵥ ξ)) = Complex.normSq (quad ξ) := by
  by_cases h0 : ξ = 0
  · rw [h0, Matrix.mulVec_zero]
  have hs := sqNorm_pos h0
  set t : ℝ := (Real.sqrt (sqNorm ξ))⁻¹ with ht
  have ht2 : t ^ 2 * sqNorm ξ = 1 := by
    rw [ht, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  have hu := h ((t : ℂ) • ξ) (by rw [sqNorm_smul, ht2])
  rw [Matrix.mulVec_smul, quad_smul, quad_smul, Complex.normSq_mul, Complex.normSq_mul] at hu
  have htne : t ≠ 0 := by
    rw [ht]
    exact inv_ne_zero (Real.sqrt_pos.2 hs).ne'
  have ht0 : Complex.normSq ((t : ℂ) ^ 2) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero]
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 htne)
  exact mul_left_cancel₀ ht0 hu

theorem single_dot_mulVec_single (A : Matrix (Fin 6) (Fin 6) ℂ) (a b : Fin 6) :
    Pi.single a (1 : ℂ) ⬝ᵥ (A *ᵥ Pi.single b 1) = A a b := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- The bilinear form of `A` on `e_a + z e_b`. -/
theorem form_two (A : Matrix (Fin 6) (Fin 6) ℂ) (a b : Fin 6) (z : ℂ) :
    (Pi.single a (1 : ℂ) + z • Pi.single b 1) ⬝ᵥ (A *ᵥ (Pi.single a 1 + z • Pi.single b 1)) =
      A a a + z * (A a b + A b a) + z ^ 2 * A b b := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, single_dot_mulVec_single, smul_eq_mul]
  ring

/-- **The restoration of all overlaps fixes `Wᵀ W`**: if `|ξᵀ A ξ| = |ξᵀ ξ|` for
every vector, with `A` symmetric, then `A = λ 1`. -/
theorem eq_smul_one_of_form {A : Matrix (Fin 6) (Fin 6) ℂ} (hsymm : Aᵀ = A)
    (h : ∀ ξ : Fin 6 → ℂ, Complex.normSq (ξ ⬝ᵥ (A *ᵥ ξ)) = Complex.normSq (quad ξ)) :
    A = A 0 0 • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  -- the isotropic vectors `e_a ± i e_b` have `Q = 0`, hence `ξᵀ A ξ = 0`
  have hiso : ∀ a b : Fin 6, a ≠ b → ∀ z : ℂ, z ^ 2 = -1 → A a a + z * (A a b + A b a) - A b b = 0 := by
    intro a b hab z hz
    have hq : quad (Pi.single a (1 : ℂ) + z • Pi.single b 1) = 0 := by
      rw [quad_eq_dot]
      have := form_two (1 : Matrix (Fin 6) (Fin 6) ℂ) a b z
      rw [Matrix.one_mulVec] at this
      rw [this, Matrix.one_apply_eq, Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab),
        Matrix.one_apply_eq, hz]
      ring
    have h1 := h (Pi.single a (1 : ℂ) + z • Pi.single b 1)
    rw [hq, Complex.normSq_zero, Complex.normSq_eq_zero, form_two, hz] at h1
    linear_combination h1
  have hab_sym : ∀ a b : Fin 6, A b a = A a b := fun a b => by
    have := congrFun (congrFun hsymm a) b
    rwa [Matrix.transpose_apply] at this
  have hdiag : ∀ a b : Fin 6, a ≠ b → A a a = A b b ∧ A a b = 0 := by
    intro a b hab
    have hp := hiso a b hab Complex.I Complex.I_sq
    have hm := hiso a b hab (-Complex.I) (by rw [neg_sq, Complex.I_sq])
    rw [hab_sym a b] at hp hm
    constructor
    · linear_combination (hp + hm) / 2
    · have h2 : (4 * Complex.I) * A a b = 0 := by linear_combination hp - hm
      exact (mul_eq_zero.1 h2).resolve_left
        (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.I_ne_zero)
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one]
    by_cases hi : i = 0
    · rw [hi]
    · exact (hdiag 0 i (Ne.symm hi)).1.symm
  · rw [Matrix.one_apply_ne hij, mul_zero]
    exact (hdiag i j hij).2

/-- A vector annihilated by a projector `P ≠ 1`. -/
theorem exists_ker (hPP : P * P = P) (hP1 : P ≠ 1) : ∃ w : Fin 6 → ℂ, w ≠ 0 ∧ P *ᵥ w = 0 := by
  by_contra hcon
  push_neg at hcon
  apply hP1
  have h : ∀ v : Fin 6 → ℂ, (1 - P) *ᵥ v = 0 := by
    intro v
    by_contra hv
    have hw := hcon ((1 - P) *ᵥ v) hv
    apply hw
    rw [Matrix.mulVec_mulVec, (proj_facts hPP).2.1, Matrix.zero_mulVec]
  have h0 : 1 - P = 0 := by
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  exact (sub_eq_zero.1 h0).symm

/-- The trace of a projector is the sum of the squares of its entries. -/
theorem trace_proj (hPh : Pᴴ = P) (hPP : P * P = P) :
    P.trace = ((∑ i, ∑ j, Complex.normSq (P j i) : ℝ) : ℂ) := by
  have e : P = Pᴴ * P := by rw [hPh, hPP]
  conv_lhs => rw [e]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem trace_proj_ne_zero (hP0 : P ≠ 0) :
    (∑ i, ∑ j, Complex.normSq (P j i) : ℝ) ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, P j i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hP0 (Matrix.ext fun a b => hcon b a)
  apply ne_of_gt
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ _, Complex.normSq_pos.2 hij⟩

theorem trace_map_star (M : Matrix (Fin 6) (Fin 6) ℂ) : (M.map star).trace = star M.trace := by
  unfold Matrix.trace
  rw [star_sum]
  rfl

/-- The conjugate of a projector has the same trace. -/
theorem trace_map_star_proj (hPh : Pᴴ = P) (hPP : P * P = P) : (P.map star).trace = P.trace := by
  rw [trace_map_star, trace_proj hPh hPP, Complex.star_def, Complex.conj_ofReal]

/-- The conjugate of a projector is a projector. -/
theorem map_star_mul_self (hPP : P * P = P) : P.map star * P.map star = P.map star := by
  have e : P.map star * P.map star = (P * P).map star := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, star_sum, star_mul']
  rw [e, hPP]

/-- **The phase of a marking is `±i`, derived**. Let `P` project onto a
proper nonzero part of the six directions of the antisymmetric pair, and `q = 1 − P + c P` with
`|c| = 1`. If one use changes some overlap, two uses restore every overlap, and `q²` is not a multiple
of `1`, then the part is real (`P̄ = P`) and `c = ±i`. That `c²` is real is derived here, not assumed:
conjugation either keeps both eigenspaces of `q²` (then `c² = c̄²`) or exchanges them (then `qᵀ q = c`
and the first use already restores every overlap). -/
theorem phase_of_marking (hJ : IsPairing J) (hγ : IsFrame J γ) (hPh : Pᴴ = P) (hPP : P * P = P)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) (c : ℂ) (hc : ‖c‖ = 1)
    (hchange : ∃ ξ, sqNorm ξ = 1 ∧ readOverlap J γ (marking P c *ᵥ ξ) ≠ readOverlap J γ ξ)
    (hrestore : ∀ ξ, sqNorm ξ = 1 →
      readOverlap J γ ((marking P c * marking P c) *ᵥ ξ) = readOverlap J γ ξ)
    (hjoint : ∀ μ : ℂ, marking P c * marking P c ≠ μ • (1 : Matrix (Fin 6) (Fin 6) ℂ)) :
    P.map star = P ∧ c ^ 2 = -1 ∧ (c = Complex.I ∨ c = -Complex.I) := by
  set W := marking P c * marking P c with hWdef
  clear_value W
  have hW : W = marking P (c * c) := by rw [hWdef]; exact marking_mul hPP c c
  have hWu : Wᴴ * W = 1 := by
    rw [hW]
    exact (marking_unitary hPh hPP (by rw [norm_mul, hc, one_mul])).1
  -- the restoration reads `|ξᵀ (Wᵀ W) ξ| = |ξᵀ ξ|`
  have hform : ∀ ξ : Fin 6 → ℂ,
      Complex.normSq (ξ ⬝ᵥ ((Wᵀ * W) *ᵥ ξ)) = Complex.normSq (quad ξ) := by
    intro ξ
    rw [← quad_mulVec]
    exact restoration_all W (fun η hη => (readOverlap_unitary_iff hJ hγ hWu η).1 (hrestore η hη)) ξ
  have hsymm : (Wᵀ * W)ᵀ = Wᵀ * W := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hA0 : Wᵀ * W = (Wᵀ * W) 0 0 • (1 : Matrix (Fin 6) (Fin 6) ℂ) :=
    eq_smul_one_of_form hsymm hform
  obtain ⟨lam, hA⟩ : ∃ lam : ℂ, Wᵀ * W = lam • (1 : Matrix (Fin 6) (Fin 6) ℂ) := ⟨_, hA0⟩
  -- hence `W = λ W̄`
  have hWW : W * Wᴴ = 1 := by
    rw [hW]
    exact (marking_unitary hPh hPP (by rw [norm_mul, hc, one_mul])).2
  have hWbar : W = lam • W.map star := by
    have h1 : Wᵀ = lam • Wᴴ := by
      calc Wᵀ = Wᵀ * (W * Wᴴ) := by rw [hWW, Matrix.mul_one]
        _ = (Wᵀ * W) * Wᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = lam • Wᴴ := by rw [hA, Matrix.smul_mul, Matrix.one_mul]
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_transpose, Matrix.transpose_smul] at h2
    have h2' : Wᴴᵀ = W.map star := by
      ext i j
      rfl
    rw [h2'] at h2
    exact h2
  -- conjugation sends the eigenvalue one to `λ̄`: `λ = 1` or `λ = c²`
  obtain ⟨w, hw0, hPw⟩ := exists_ker hPP hP1
  have hWw : W *ᵥ w = w := by
    rw [hW]
    unfold marking
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPw,
      smul_zero, sub_zero, add_zero]
  have hbar : W.map star = star lam • W := by
    have h3 : W.map star = (lam • W.map star).map star := by
      conv_lhs => rw [hWbar]
    rw [h3]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
  set Pb := P.map star with hPb
  clear_value Pb
  have hPbPb : Pb * Pb = Pb := by rw [hPb]; exact map_star_mul_self hPP
  have hWbar_eq : W.map star = marking Pb (star (c * c)) := by rw [hW, marking_map_star, hPb]
  have hstar1 : (star (c * c) - 1) • (Pb *ᵥ w) = (star lam - 1) • w := by
    have h4 : W.map star *ᵥ w = star lam • w := by rw [hbar, Matrix.smul_mulVec, hWw]
    rw [hWbar_eq] at h4
    unfold marking at h4
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h4
    rw [sub_smul, sub_smul, one_smul, one_smul, ← h4]
    abel
  have hcases : lam = 1 ∨ lam = c * c := by
    have hu : (star (c * c) - 1) • (Pb *ᵥ w) = (star lam - 1) • (Pb *ᵥ w) := by
      have h5 := congrArg (fun v => Pb *ᵥ v) hstar1
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPbPb] at h5
      exact h5
    by_cases hl : star lam - 1 = 0
    · left
      have h1 : star lam = 1 := sub_eq_zero.1 hl
      have h2 := congrArg star h1
      rwa [star_star, star_one] at h2
    · right
      have hwu : w = Pb *ᵥ w := by
        have h6 : (star lam - 1) • w = (star lam - 1) • (Pb *ᵥ w) := by
          rw [← hstar1]
          exact hu
        exact smul_right_injective _ hl h6
      rw [← hwu] at hstar1
      have h7 : (star (c * c) - star lam) • w = 0 := by
        rw [show star (c * c) - star lam = (star (c * c) - 1) - (star lam - 1) by ring, sub_smul,
          hstar1, sub_self]
      have h8 : star (c * c) - star lam = 0 := (smul_eq_zero.1 h7).resolve_right hw0
      have h9 : star lam = star (c * c) := (sub_eq_zero.1 h8).symm
      have h10 := congrArg star h9
      rwa [star_star, star_star] at h10
  have hcc : star c * c = 1 := star_mul_self_of_norm hc
  have hne1 : c * c ≠ 1 := by
    intro h1
    apply hjoint 1
    rw [hW, h1, marking_one, one_smul]
  rcases hcases with hl | hl
  · -- conjugation keeps both eigenspaces: `c² = c̄²`
    rw [hl, one_smul] at hWbar
    have h10 : marking P (c * c) = marking Pb (star (c * c)) := by
      rw [← hW, ← hWbar_eq]
      exact hWbar
    have hP : (c * c - 1) • P = (star (c * c) - 1) • Pb := by
      rw [← sub_eq_zero]
      have h11 : (c * c - 1) • P - (star (c * c) - 1) • Pb =
          marking P (c * c) - marking Pb (star (c * c)) := by
        unfold marking
        module
      rw [h11, h10, sub_self]
    have htr := congrArg Matrix.trace hP
    rw [Matrix.trace_smul, Matrix.trace_smul, hPb, trace_map_star_proj hPh hPP, trace_proj hPh hPP,
      smul_eq_mul, smul_eq_mul] at htr
    have hT := trace_proj_ne_zero hP0
    have hreal : c * c = star (c * c) := by
      have h12 : (c * c - 1 - (star (c * c) - 1)) *
          ((∑ i, ∑ j, Complex.normSq (P j i) : ℝ) : ℂ) = 0 := by rw [sub_mul, htr, sub_self]
      have h13 := (mul_eq_zero.1 h12).resolve_right (Complex.ofReal_ne_zero.2 hT)
      linear_combination h13
    have hreal' : ∃ r : ℝ, c ^ 2 = (r : ℂ) := by
      have h14 : (starRingEnd ℂ) (c ^ 2) = c ^ 2 := by
        rw [sq]
        exact hreal.symm
      exact Complex.conj_eq_iff_real.1 h14
    have hc2 : c ^ 2 ≠ 1 := by
      rw [sq]
      exact hne1
    have hpm := Problem.Charges.unitPhase c hreal' hc hc2
    have hsq : c ^ 2 = -1 := by
      rcases hpm with h | h <;> rw [h] <;> simp [neg_sq, Complex.I_sq]
    refine ⟨?_, hsq, hpm⟩
    -- the part is real
    have h15 : c * c - 1 ≠ 0 := sub_ne_zero.2 hne1
    rw [← hreal] at hP
    exact (smul_right_injective _ h15 hP).symm
  · -- conjugation exchanges the eigenspaces: then `qᵀ q = c` and the first use restores every overlap
    exfalso
    have hcc2 : (c * c) * star (c * c) = 1 := by
      rw [star_mul', show c * c * (star c * star c) = (star c * c) * (star c * c) by ring, hcc,
        one_mul]
    rw [hl] at hWbar
    have h10 : marking P (c * c) = (c * c) • marking Pb (star (c * c)) := by
      rw [← hW, ← hWbar_eq]
      exact hWbar
    have hPbar : Pb = 1 - P := by
      -- `1 + (c² − 1) P = c² (1 + (c̄² − 1) P̄) = c² + (1 − c²) P̄`
      have h19 : (c * c) • marking Pb (star (c * c)) =
          (c * c) • (1 : Matrix (Fin 6) (Fin 6) ℂ) - (c * c) • Pb +
            (c * c * star (c * c)) • Pb := by
        unfold marking
        module
      rw [hcc2, one_smul] at h19
      rw [h19] at h10
      have h16 : (c * c - 1) • P = (c * c - 1) • (1 - Pb) := by
        rw [← sub_eq_zero]
        have h18 : (c * c - 1) • P - (c * c - 1) • (1 - Pb) =
            marking P (c * c) - ((c * c) • (1 : Matrix (Fin 6) (Fin 6) ℂ) - (c * c) • Pb + Pb) := by
          unfold marking
          module
        rw [h18, h10, sub_self]
      have h15 : c * c - 1 ≠ 0 := sub_ne_zero.2 hne1
      have h20 : P = 1 - Pb := smul_right_injective _ h15 h16
      rw [h20, sub_sub_cancel]
    -- `qᵀ q = c`
    have hPT : Pᵀ = Pb := by
      ext i j
      have h21 := congrFun (congrFun hPh j) i
      rw [Matrix.conjTranspose_apply] at h21
      rw [Matrix.transpose_apply, hPb, Matrix.map_apply, ← h21]
    obtain ⟨hXP, hPX, hXX⟩ := proj_facts hPP
    have hqq : (marking P c)ᵀ * marking P c = c • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
      rw [marking_transpose, hPT, hPbar]
      unfold marking
      simp only [sub_sub_cancel, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hPX, hXP, hXX, hPP,
        smul_zero, zero_add, add_zero]
      module
    obtain ⟨ξ, hξ, hne⟩ := hchange
    apply hne
    have hqu : (marking P c)ᴴ * marking P c = 1 := (marking_unitary hPh hPP hc).1
    rw [readOverlap_unitary_iff hJ hγ hqu, quad_mulVec, hqq, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.normSq_mul, ← quad_eq_dot,
      Complex.normSq_eq_norm_sq, hc]
    ring

end Phase

/-! ## 3. The antisymmetric pair space: six orthonormal directions -/

section Antisymmetric

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The exchange reverses the pair: `𝖯 Ω = −Ω`. -/
theorem omega_transpose (hJ : IsPairing J) : (omega J)ᵀ = -omega J := by
  unfold omega
  rw [Matrix.transpose_smul, hJ.antisymm, smul_neg]

theorem omega_mul_conjTranspose (hJ : IsPairing J) :
    omega J * (omega J)ᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold omega
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hJ.mul_conjTranspose, smul_smul]
  congr 1
  rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  norm_num

/-- **The marginal of the pair** (second identity): `⟨Ω|(X ⊗ 1)|Ω⟩ = ¼ Tr X`. -/
theorem omega_marginal (hJ : IsPairing J) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ((omega J)ᴴ * (X * omega J)).trace = (1 / 4 : ℂ) * X.trace := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, omega_mul_conjTranspose hJ, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

/-- **The amplitude of a product vector** (first identity): `⟨Ω|v ⊗ w⟩ = ½ ⟨Θ w|v⟩`. -/
theorem omega_product (v w : Fin 4 → ℂ) :
    ((omega J)ᴴ * vecMulVec v w).trace =
      (1 / 2 : ℂ) * (star (Problem.OneSpace.Theta J w) ⬝ᵥ v) := by
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, omega, Matrix.smul_apply, smul_eq_mul, Problem.OneSpace.Theta,
    Matrix.mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_four, star_add, star_mul', star_star, hs]
  ring

/-- **The transfer of a product**: `(1 ⊗ γ_t) Ω = (γ_t ⊗ 1) Ω`. -/
theorem flip_one (hγ : IsFrame J γ) (t : Fin 5) : omega J * (γ t)ᵀ = γ t * omega J := by
  unfold omega
  rw [Matrix.smul_mul, J_mul_transpose_gamma hγ, Matrix.mul_smul]

/-- **The transfer reverses the order**: `(1 ⊗ γ_s γ_t) Ω = −(γ_s γ_t ⊗ 1) Ω`, `s ≠ t`. -/
theorem flip_two (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) :
    omega J * (γ s * γ t)ᵀ = -(γ s * γ t * omega J) := by
  have hanti : γ t * γ s = -(γ s * γ t) := by
    have h := hγ.rel s t
    rw [if_neg hst] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, flip_one hγ, Matrix.mul_assoc, flip_one hγ,
    ← Matrix.mul_assoc, hanti, neg_mul]

/-- One step leaves the pair antisymmetric. -/
theorem oneStep_transpose (hJ : IsPairing J) (hγ : IsFrame J γ) (t : Fin 5) :
    (γ t * omega J)ᵀ = -(γ t * omega J) := by
  rw [Matrix.transpose_mul, omega_transpose hJ, neg_mul, flip_one hγ]

/-- Two different lines make the pair symmetric. -/
theorem twoLine_transpose (hJ : IsPairing J) (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) :
    (γ s * γ t * omega J)ᵀ = γ s * γ t * omega J := by
  rw [Matrix.transpose_mul, omega_transpose hJ, neg_mul, flip_two hγ hst, neg_neg]

theorem dot6_comm (x y : Fin 6 → ℂ) : dot6 x y = dot6 y x := by
  unfold dot6
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **The six directions are orthonormal**: `⟨vecA ξ, vecA η⟩ = Σ_a ξ̄_a η_a`. -/
theorem inner_vecA (hJ : IsPairing J) (hγ : IsFrame J γ) (ξ η : Fin 6 → ℂ) :
    ((vecA J γ ξ)ᴴ * vecA J γ η).trace = dot6 (star ξ) η := by
  have hherm : ∀ t, (γ t)ᴴ = γ t := fun t => (hγ.shared t).1
  have htr : ∀ t, (γ t).trace = 0 := fun t => (hγ.shared t).2.1
  have e1 : (vecA J γ ξ)ᴴ * vecA J γ η =
      (omega J)ᴴ * (cliffBar γ (star ξ) * cliff γ η * omega J) := by
    unfold vecA
    rw [Matrix.conjTranspose_mul, cliff_conjTranspose hherm]
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, omega_mul_conjTranspose hJ, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, Matrix.trace_mul_comm, trace_cliff_mul_cliffBar hγ.rel htr,
    smul_eq_mul, dot6_comm]
  ring

theorem sqNorm_eq_zero {ξ : Fin 6 → ℂ} (h : sqNorm ξ = 0) : ξ = 0 := by
  by_contra hξ
  exact (sqNorm_pos hξ).ne' h

theorem vecA_eq_zero (hJ : IsPairing J) (hγ : IsFrame J γ) {ξ : Fin 6 → ℂ}
    (h : vecA J γ ξ = 0) : ξ = 0 := by
  have h1 := inner_vecA hJ hγ ξ ξ
  rw [h, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, dot6_star_left] at h1
  exact sqNorm_eq_zero (by exact_mod_cast h1.symm)

theorem lineSum_add (x y : Fin 6 → ℂ) : lineSum γ (x + y) = lineSum γ x + lineSum γ y := by
  unfold lineSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [Pi.add_apply, add_smul]

theorem lineSum_smul (a : ℂ) (x : Fin 6 → ℂ) : lineSum γ (a • x) = a • lineSum γ x := by
  unfold lineSum
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem cliff_add (x y : Fin 6 → ℂ) : cliff γ (x + y) = cliff γ x + cliff γ y := by
  unfold cliff
  rw [lineSum_add, Pi.add_apply, add_smul, smul_add]
  abel

theorem cliff_smul (a : ℂ) (x : Fin 6 → ℂ) : cliff γ (a • x) = a • cliff γ x := by
  unfold cliff
  rw [lineSum_smul, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, smul_comm Complex.I a]

/-- `ξ ↦ (M(ξ) ⊗ 1) Ω` as a linear map. -/
def vecAₗ (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin 6 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun ξ := vecA J γ ξ
  map_add' x y := by
    simp only [vecA, cliff_add, Matrix.add_mul]
  map_smul' a x := by
    simp only [vecA, cliff_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The joint vectors that change sign under the exchange of the two systems. -/
def antisymmSub : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {C | Cᵀ = -C}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Matrix.transpose_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [Matrix.transpose_smul, ha, smul_neg]

theorem eq_zero_of_upper {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : Cᵀ = -C)
    (h01 : C 0 1 = 0) (h02 : C 0 2 = 0) (h03 : C 0 3 = 0) (h12 : C 1 2 = 0) (h13 : C 1 3 = 0)
    (h23 : C 2 3 = 0) : C = 0 := by
  have hs : ∀ i j, C j i = -C i j := fun i j => by
    have h := congrFun (congrFun hC i) j
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  have hd : ∀ i, C i i = 0 := fun i => by
    have h := hs i i
    linear_combination h / 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hd, h01, h02, h03, h12, h13, h23, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]

/-- The six entries above the diagonal of an antisymmetric matrix. -/
def upperEntries : antisymmSub →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun C := ![C.1 0 1, C.1 0 2, C.1 0 3, C.1 1 2, C.1 1 3, C.1 2 3]
  map_add' a b := by
    ext i
    fin_cases i <;> rfl
  map_smul' c a := by
    ext i
    fin_cases i <;> rfl

theorem upperEntries_injective : Function.Injective upperEntries := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨C, hC⟩ h
  have h0 : ∀ k : Fin 6, upperEntries ⟨C, hC⟩ k = 0 := fun k => congrFun h k
  have e01 := h0 0
  have e02 := h0 1
  have e03 := h0 2
  have e12 := h0 3
  have e13 := h0 4
  have e23 := h0 5
  simp only [upperEntries, LinearMap.coe_mk, AddHom.coe_mk] at e01 e02 e03 e12 e13 e23
  have hC0 : C = 0 := eq_zero_of_upper hC (by simpa using e01) (by simpa using e02)
    (by simpa using e03) (by simpa using e12) (by simpa using e13) (by simpa using e23)
  subst hC0
  rfl

theorem finrank_antisymmSub_le : Module.finrank ℂ antisymmSub ≤ 6 := by
  have h := LinearMap.finrank_le_finrank_of_injective upperEntries_injective
  rwa [Module.finrank_fin_fun] at h

theorem vecAₗ_injective (hJ : IsPairing J) (hγ : IsFrame J γ) : Function.Injective (vecAₗ J γ) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  exact vecA_eq_zero hJ hγ hξ

theorem range_vecAₗ_le (hJ : IsPairing J) (hγ : IsFrame J γ) :
    LinearMap.range (vecAₗ J γ) ≤ antisymmSub := by
  rintro C ⟨ξ, rfl⟩
  exact vecA_transpose hJ hγ ξ

/-- **The antisymmetric pair space is spanned by the six directions**: the joint vectors that
change sign under the exchange are exactly the `(M(ξ) ⊗ 1) Ω`. -/
theorem range_vecAₗ (hJ : IsPairing J) (hγ : IsFrame J γ) :
    LinearMap.range (vecAₗ J γ) = antisymmSub := by
  apply Submodule.eq_of_le_of_finrank_le (range_vecAₗ_le hJ hγ)
  rw [LinearMap.finrank_range_of_inj (vecAₗ_injective hJ hγ), Module.finrank_fin_fun]
  exact finrank_antisymmSub_le

/-- **`dim 𝒜 = 6`**. -/
theorem finrank_antisymmSub (hJ : IsPairing J) (hγ : IsFrame J γ) :
    Module.finrank ℂ antisymmSub = 6 := by
  rw [← range_vecAₗ hJ hγ, LinearMap.finrank_range_of_inj (vecAₗ_injective hJ hγ),
    Module.finrank_fin_fun]

theorem antisymm_iff (hJ : IsPairing J) (hγ : IsFrame J γ) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Cᵀ = -C ↔ ∃ ξ, vecA J γ ξ = C := by
  have h : C ∈ antisymmSub ↔ C ∈ LinearMap.range (vecAₗ J γ) := by rw [range_vecAₗ hJ hγ]
  exact h

/-- **The marginals of an antisymmetric state**: for a state of
`𝒜`, `ρ₁ = ρ₂ = ¼ (1 + T)` with `Tr T = 0` and `T² = (1 − |Q(ξ)|²) 1`. -/
theorem marginals_vecA (hJ : IsPairing J) (hγ : IsFrame J γ) (ξ : Fin 6 → ℂ) (hξ : sqNorm ξ = 1) :
    marg₂ (vecA J γ ξ) = marg₁ (vecA J γ ξ) ∧
      ∃ T : Matrix (Fin 4) (Fin 4) ℂ, marg₁ (vecA J γ ξ) = (1 / 4 : ℂ) • (1 + T) ∧ T.trace = 0 ∧
        T * T = ((1 - Complex.normSq (quad ξ) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hherm : ∀ t, (γ t)ᴴ = γ t := fun t => (hγ.shared t).1
  have htr : ∀ t, (γ t).trace = 0 := fun t => (hγ.shared t).2.1
  refine ⟨marg₂_eq_marg₁ (vecA_transpose hJ hγ ξ), cliff γ ξ * cliffBar γ (star ξ) - 1, ?_, ?_, ?_⟩
  · rw [marg₁_vecA hJ hherm]
    congr 1
    abel
  · rw [Matrix.trace_sub, trace_cliff_mul_cliffBar hγ.rel htr, Matrix.trace_one, Fintype.card_fin,
      dot6_star_right, hξ]
    push_cast
    ring
  · have hN := cliff_sq hγ.rel ξ
    rw [dot6_star_left, hξ, quad_star, Complex.star_def, Complex.mul_conj] at hN
    rw [sub_mul, mul_sub, mul_sub, hN, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    push_cast
    module

/-- The real and imaginary parts of a state: with `E = M(a) M(b)ᴴ` for real
`a`, `b`, `E + Eᴴ = 2 (a·b)`, `E Eᴴ = |a|² |b|²`, `Tr E = 4 a·b`. -/
theorem real_parts (hγ : IsFrame J γ) (a b : Fin 6 → ℂ) (ha : star a = a) (hb : star b = b) :
    cliff γ a * (cliff γ b)ᴴ + (cliff γ a * (cliff γ b)ᴴ)ᴴ =
        (2 * dot6 a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      (cliff γ a * (cliff γ b)ᴴ) * (cliff γ a * (cliff γ b)ᴴ)ᴴ =
        (quad a * quad b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      (cliff γ a * (cliff γ b)ᴴ).trace = 4 * dot6 a b := by
  have hherm : ∀ t, (γ t)ᴴ = γ t := fun t => (hγ.shared t).1
  have htr : ∀ t, (γ t).trace = 0 := fun t => (hγ.shared t).2.1
  have hrel := hγ.rel
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, cliff_conjTranspose hherm,
      cliff_conjTranspose hherm, ha, hb]
    exact cliff_mul_cliffBar_add hrel a b
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, cliff_conjTranspose hherm,
      cliff_conjTranspose hherm, ha, hb]
    calc cliff γ a * cliffBar γ b * (cliff γ b * cliffBar γ a)
        = cliff γ a * (cliffBar γ b * cliff γ b) * cliffBar γ a := by simp only [Matrix.mul_assoc]
      _ = cliff γ a * ((quad b) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * cliffBar γ a := by
          have h := cliffBar_mul_cliff_add hrel b b
          have h2 : (2 : ℂ) • (cliffBar γ b * cliff γ b) =
              (2 : ℂ) • (quad b • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
            rw [two_smul, h, smul_smul, dot6_self]
          rw [smul_right_injective _ two_ne_zero h2]
      _ = (quad a * quad b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, cliff_mul_cliffBar_self hrel, smul_smul,
            mul_comm]
  · rw [cliff_conjTranspose hherm, hb]
    exact trace_cliff_mul_cliffBar hrel htr a b

end Antisymmetric

/-! ## 4. Coordinate markings, the probes and their readings -/

section Probes

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

open Problem.Charges (PD)

theorem PD_herm (D : Finset (Fin 6)) : (PD D)ᴴ = PD D := by
  unfold PD
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  ext a
  by_cases h : a ∈ D <;> simp [h]

theorem PD_idem (D : Finset (Fin 6)) : PD D * PD D = PD D := by
  unfold PD
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext a
  by_cases h : a ∈ D <;> simp [h]

/-- A coordinate marking is diagonal: `q_D = diag(c on D, 1 off D)`. -/
theorem marking_PD (D : Finset (Fin 6)) (c : ℂ) :
    marking (PD D) c = Matrix.diagonal fun a => if a ∈ D then c else 1 := by
  unfold marking PD
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ D <;> simp [hi]
  · simp [hij]

theorem marking_PD_mulVec (D : Finset (Fin 6)) (c : ℂ) (ξ : Fin 6 → ℂ) (a : Fin 6) :
    (marking (PD D) c *ᵥ ξ) a = (if a ∈ D then c else 1) * ξ a := by
  rw [marking_PD, Matrix.mulVec_diagonal]

/-- In coordinates adapted to the part, `Q(q_Dᵐ ξ) = Σ_{a ∉ D} ξ_a² + c^{2m} Σ_{a ∈ D} ξ_a²`. -/
theorem quad_marking_pow (D : Finset (Fin 6)) (c : ℂ) (m : ℕ) (ξ : Fin 6 → ℂ) :
    quad ((marking (PD D) c) ^ m *ᵥ ξ) =
      ∑ a ∈ Dᶜ, ξ a ^ 2 + c ^ (2 * m) * ∑ a ∈ D, ξ a ^ 2 := by
  rw [marking_PD, Matrix.diagonal_pow]
  unfold quad
  simp only [Matrix.mulVec_diagonal, Pi.pow_apply]
  rw [← Finset.sum_compl_add_sum D]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_compl] at ha
    rw [if_neg ha, one_pow, one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [if_pos ha, mul_pow, ← pow_mul, mul_comm m 2]

/-- With `c² = −1`, `Q(q_D ξ) = Σ_{a ∉ D} ξ_a² − Σ_{a ∈ D} ξ_a²`. -/
theorem quad_marking_frame (D : Finset (Fin 6)) {c : ℂ} (hc : c ^ 2 = -1) (ξ : Fin 6 → ℂ) :
    quad (marking (PD D) c *ᵥ ξ) = ∑ a ∈ Dᶜ, ξ a ^ 2 - ∑ a ∈ D, ξ a ^ 2 := by
  have h := quad_marking_pow D c 1 ξ
  rw [pow_one, mul_one, hc] at h
  rw [h]
  ring

theorem marking_PD_unitary (D : Finset (Fin 6)) {c : ℂ} (hc : ‖c‖ = 1) :
    (marking (PD D) c)ᴴ * marking (PD D) c = 1 :=
  (marking_unitary (PD_herm D) (PD_idem D) hc).1

/-- With `c = ±i` the second use restores every overlap. -/
theorem readOverlap_marking_sq (hJ : IsPairing J) (hγ : IsFrame J γ) (D : Finset (Fin 6)) {c : ℂ}
    (hc : c ^ 2 = -1) (hcn : ‖c‖ = 1) (ξ : Fin 6 → ℂ) :
    readOverlap J γ ((marking (PD D) c * marking (PD D) c) *ᵥ ξ) = readOverlap J γ ξ := by
  have hu : (marking (PD D) c * marking (PD D) c)ᴴ * (marking (PD D) c * marking (PD D) c) = 1 := by
    rw [marking_mul (PD_idem D)]
    exact marking_PD_unitary D (by rw [norm_mul, hcn, one_mul])
  rw [readOverlap_unitary_iff hJ hγ hu, ← sq, quad_marking_pow,
    show c ^ (2 * 2) = 1 by rw [pow_mul, hc]; norm_num, one_mul, Finset.sum_compl_add_sum]
  rfl

/-- The probe `ξ_ab = (e_a + e_b)/√2`. -/
def probe (a b : Fin 6) : Fin 6 → ℂ := fun x => if x = a ∨ x = b then ((Real.sqrt 2)⁻¹ : ℝ) else 0

theorem inv_sqrt_two_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

theorem sum_probe {a b : Fin 6} (hab : a ≠ b) (f : Fin 6 → ℂ → ℂ) (hf : ∀ x, f x 0 = 0) :
    ∑ x, f x (probe a b x) = f a ((Real.sqrt 2)⁻¹ : ℝ) + f b ((Real.sqrt 2)⁻¹ : ℝ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩)]
  have h0 : ∑ x ∈ (Finset.univ.erase a).erase b, f x (probe a b x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    have : probe a b x = 0 := by
      unfold probe
      rw [if_neg]
      push_neg
      exact ⟨hx.2.1, hx.1⟩
    rw [this, hf]
  rw [h0, add_zero]
  unfold probe
  rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]

theorem sqNorm_probe {a b : Fin 6} (hab : a ≠ b) : sqNorm (probe a b) = 1 := by
  unfold sqNorm
  have h := sum_probe hab (fun _ z => ((Complex.normSq z : ℝ) : ℂ)) (fun x => by simp)
  have h2 : ((∑ x, Complex.normSq (probe a b x) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, h, Complex.normSq_ofReal, ← Complex.ofReal_add, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact_mod_cast h2

/-- **The probes after `m` uses**: for `a ∉ D`, `b ∈ D` and any phase `c`,
`Q(q_Dᵐ ξ_ab) = (1 + c^{2m})/2` and `⟨ξ_ab|q_Dᵐ ξ_ab⟩ = (1 + cᵐ)/2`. -/
theorem probe_marking_pow {D : Finset (Fin 6)} {a b : Fin 6} (hab : a ≠ b) (ha : a ∉ D) (hb : b ∈ D)
    (c : ℂ) (m : ℕ) :
    quad ((marking (PD D) c) ^ m *ᵥ probe a b) = (1 + c ^ (2 * m)) / 2 ∧
      star (probe a b) ⬝ᵥ ((marking (PD D) c) ^ m *ᵥ probe a b) = (1 + c ^ m) / 2 := by
  have hpow : (marking (PD D) c) ^ m = Matrix.diagonal fun x => (if x ∈ D then c else 1) ^ m := by
    rw [marking_PD, Matrix.diagonal_pow]
    rfl
  have hs := inv_sqrt_two_sq
  have hsr : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  constructor
  · unfold quad
    rw [hpow]
    simp only [Matrix.mulVec_diagonal]
    rw [sum_probe hab (fun x z => ((if x ∈ D then c else 1) ^ m * z) ^ 2) (fun x => by simp),
      if_neg ha, if_pos hb, one_pow, one_mul, mul_pow, ← pow_mul, mul_comm m 2]
    linear_combination (1 + c ^ (2 * m)) * hs
  · rw [hpow]
    unfold dotProduct
    simp only [Matrix.mulVec_diagonal, Pi.star_apply]
    rw [sum_probe hab (fun x z => star z * ((if x ∈ D then c else 1) ^ m * z)) (fun x => by simp),
      if_neg ha, if_pos hb, one_pow, one_mul, hsr]
    linear_combination (1 + c ^ m) * hs

/-- `|1 + e^{iφ}|² = 2 + 2 cos φ`. -/
theorem normSq_one_add_exp (φ : ℝ) :
    Complex.normSq (1 + Complex.exp (φ * Complex.I)) = 2 + 2 * Real.cos φ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- **The readings of the probes**: with `c = e^{iθ}`, `a ∉ D`, `b ∈ D`,
`r(q_Dᵐ ξ_ab) = ¼ (1 + sin²(mθ))` and `|⟨ξ_ab|q_Dᵐ ξ_ab⟩|² = ½ (1 + cos(mθ))`. -/
theorem probe_readings (hJ : IsPairing J) (hγ : IsFrame J γ) {D : Finset (Fin 6)} {a b : Fin 6}
    (hab : a ≠ b) (ha : a ∉ D) (hb : b ∈ D) (θ : ℝ) (m : ℕ) :
    readOverlap J γ ((marking (PD D) (Complex.exp (θ * Complex.I))) ^ m *ᵥ probe a b) =
        (((1 + Real.sin (m * θ) ^ 2) / 4 : ℝ) : ℂ) ∧
      Complex.normSq (star (probe a b) ⬝ᵥ
        ((marking (PD D) (Complex.exp (θ * Complex.I))) ^ m *ᵥ probe a b)) = (1 + Real.cos (m * θ)) / 2 := by
  obtain ⟨hq, hr⟩ := probe_marking_pow hab ha hb (Complex.exp (θ * Complex.I)) m
  have hcn : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu : ((marking (PD D) (Complex.exp (θ * Complex.I))) ^ m)ᴴ *
      (marking (PD D) (Complex.exp (θ * Complex.I))) ^ m = 1 := by
    have hpow : ∀ n : ℕ, (marking (PD D) (Complex.exp (θ * Complex.I))) ^ n =
        marking (PD D) (Complex.exp (θ * Complex.I) ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, marking_one]
      | succ n ih => rw [pow_succ, ih, marking_mul (PD_idem D), ← pow_succ]
    rw [hpow]
    exact marking_PD_unitary D (by rw [norm_pow, hcn, one_pow])
  have hexp : ∀ n : ℕ, Complex.exp (θ * Complex.I) ^ n = Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
    intro n
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  constructor
  · unfold readOverlap
    rw [overlap_vecA hJ hγ, sqNorm_mulVec_unitary hu, sqNorm_probe hab, hq, hexp]
    congr 1
    rw [Complex.normSq_div, normSq_one_add_exp, h4]
    have hc2 : Real.cos (((2 * m : ℕ) : ℝ) * θ) = 2 * Real.cos (m * θ) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      congr 1
      push_cast
      ring
    rw [hc2]
    have hsc := Real.sin_sq_add_cos_sq ((m : ℝ) * θ)
    linear_combination (-1 / 4 : ℝ) * hsc
  · rw [hr, hexp, Complex.normSq_div, normSq_one_add_exp, h4]
    ring

/-- **The first three records**: with `c² = −1` the overlap reads `¼, ½, ¼` on the
probe after `0, 1, 2` uses, and the return of the probe after two uses is impossible. -/
theorem probe_records (hJ : IsPairing J) (hγ : IsFrame J γ) {D : Finset (Fin 6)} {a b : Fin 6}
    (hab : a ≠ b) (ha : a ∉ D) (hb : b ∈ D) {c : ℂ} (hc : c ^ 2 = -1) (hcn : ‖c‖ = 1) :
    readOverlap J γ ((marking (PD D) c) ^ 0 *ᵥ probe a b) = 1 / 4 ∧
      readOverlap J γ ((marking (PD D) c) ^ 1 *ᵥ probe a b) = 1 / 2 ∧
      readOverlap J γ ((marking (PD D) c) ^ 2 *ᵥ probe a b) = 1 / 4 ∧
      star (probe a b) ⬝ᵥ ((marking (PD D) c) ^ 2 *ᵥ probe a b) = 0 := by
  have hpow : ∀ n : ℕ, (marking (PD D) c) ^ n = marking (PD D) (c ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, marking_one]
    | succ n ih => rw [pow_succ, ih, marking_mul (PD_idem D), ← pow_succ]
  have hu : ∀ n : ℕ, ((marking (PD D) c) ^ n)ᴴ * (marking (PD D) c) ^ n = 1 := by
    intro n
    rw [hpow]
    exact marking_PD_unitary D (by rw [norm_pow, hcn, one_pow])
  have hread : ∀ n : ℕ, readOverlap J γ ((marking (PD D) c) ^ n *ᵥ probe a b) =
      (((1 : ℝ) / 2 - Complex.normSq ((1 + c ^ (2 * n)) / 2) / 4 : ℝ) : ℂ) := by
    intro n
    unfold readOverlap
    rw [overlap_vecA hJ hγ, sqNorm_mulVec_unitary (hu n), sqNorm_probe hab,
      (probe_marking_pow hab ha hb c n).1]
    norm_num
  have hc4 : c ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hread]
    norm_num
  · rw [hread, show 2 * 1 = 2 by rfl, hc]
    norm_num
  · rw [hread, show 2 * 2 = 4 by rfl, hc4]
    norm_num
  · rw [(probe_marking_pow hab ha hb c 2).2, hc]
    ring

end Probes

/-! ## 5. Distinguishing the split: what the readings cannot tell apart, and what they count -/

section Split

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

open Problem.Charges (PD)

theorem readOverlap_eq (hJ : IsPairing J) (hγ : IsFrame J γ) (ξ : Fin 6 → ℂ) :
    readOverlap J γ ξ = ((sqNorm ξ ^ 2 / 2 - Complex.normSq (quad ξ) / 4 : ℝ) : ℂ) :=
  overlap_vecA hJ hγ ξ

/-- A common permutation of the six directions keeps `Q` and `|ξ|`. -/
theorem quad_perm (σ : Equiv.Perm (Fin 6)) (ξ : Fin 6 → ℂ) : quad (fun a => ξ (σ.symm a)) = quad ξ := by
  unfold quad
  exact Equiv.sum_comp σ.symm (fun a => ξ a ^ 2)

theorem sqNorm_perm (σ : Equiv.Perm (Fin 6)) (ξ : Fin 6 → ℂ) :
    sqNorm (fun a => ξ (σ.symm a)) = sqNorm ξ := by
  unfold sqNorm
  exact Equiv.sum_comp σ.symm (fun a => Complex.normSq (ξ a))

/-- **The names of the directions**: a common permutation `Π_σ` of the six directions,
carrying the marked part with it, a complementary choice of the phase origin (`q_{Dᶜ}(c̄) = c̄ q_D(c)`),
and the simultaneous conjugation, all keep the overlap. -/
theorem names_keep_overlap (hJ : IsPairing J) (hγ : IsFrame J γ) (D : Finset (Fin 6)) {c : ℂ}
    (hcn : ‖c‖ = 1) (ξ : Fin 6 → ℂ) (σ : Equiv.Perm (Fin 6)) :
    readOverlap J γ (marking (PD (D.map σ.toEmbedding)) c *ᵥ fun a => ξ (σ.symm a)) =
        readOverlap J γ (marking (PD D) c *ᵥ ξ) ∧
      marking (PD Dᶜ) (star c) = star c • marking (PD D) c ∧
      readOverlap J γ (marking (PD Dᶜ) (star c) *ᵥ ξ) = readOverlap J γ (marking (PD D) c *ᵥ ξ) ∧
      readOverlap J γ (marking (PD D) (star c) *ᵥ star ξ) = readOverlap J γ (marking (PD D) c *ᵥ ξ) := by
  have hcc : star c * c = 1 := star_mul_self_of_norm hcn
  have hperm : (marking (PD (D.map σ.toEmbedding)) c *ᵥ fun a => ξ (σ.symm a)) =
      fun a => (marking (PD D) c *ᵥ ξ) (σ.symm a) := by
    funext a
    rw [marking_PD_mulVec, marking_PD_mulVec]
    simp only [Finset.mem_map_equiv]
  have hcc' : (starRingEnd ℂ) c * c = 1 := by rw [← Complex.star_def]; exact hcc
  have hcompl : marking (PD Dᶜ) (star c) = star c • marking (PD D) c := by
    rw [marking_PD, marking_PD]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ D
      · simp [hi, hcc']
      · simp [hi]
    · simp [hij]
  have hconj : marking (PD D) (star c) *ᵥ star ξ = star (marking (PD D) c *ᵥ ξ) := by
    funext a
    simp only [marking_PD_mulVec, Pi.star_apply, star_mul']
    by_cases ha : a ∈ D <;> simp [ha]
  refine ⟨?_, hcompl, ?_, ?_⟩
  · rw [hperm, readOverlap_eq hJ hγ, readOverlap_eq hJ hγ, quad_perm, sqNorm_perm]
  · rw [hcompl, Matrix.smul_mulVec, readOverlap_eq hJ hγ, readOverlap_eq hJ hγ, quad_smul,
      Complex.normSq_mul, map_pow]
    have hsq : sqNorm (star c • (marking (PD D) c *ᵥ ξ)) = sqNorm (marking (PD D) c *ᵥ ξ) := by
      unfold sqNorm
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_eq_norm_sq, norm_star, hcn]
      ring
    have hn : Complex.normSq (star c) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_star, hcn]; norm_num
    rw [hsq, hn]
    norm_num
  · rw [hconj, readOverlap_eq hJ hγ, readOverlap_eq hJ hγ, quad_star, Complex.star_def,
      Complex.normSq_conj]
    have hsq : sqNorm (star (marking (PD D) c *ᵥ ξ)) = sqNorm (marking (PD D) c *ᵥ ξ) := by
      unfold sqNorm
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.normSq_conj]
    rw [hsq]

/-- **A phase that keeps every coordinate projector is a coordinate marking**. -/
theorem coordinate_of_commute {P : Matrix (Fin 6) (Fin 6) ℂ} (hPP : P * P = P) {c : ℂ} (hc1 : c ≠ 1)
    (hcomm : ∀ a : Fin 6, marking P c * PD {a} = PD {a} * marking P c) : ∃ D, P = PD D := by
  have hP : ∀ a : Fin 6, P * PD {a} = PD {a} * P := by
    intro a
    have h := hcomm a
    have h2 : (c - 1) • (P * PD {a} - PD {a} * P) = 0 := by
      have e : (c - 1) • (P * PD {a} - PD {a} * P) =
          marking P c * PD {a} - PD {a} * marking P c := by
        unfold marking
        simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc,
          mul_smul_comm]
        module
      rw [e, h, sub_self]
    have h3 := (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc1)
    exact sub_eq_zero.1 h3
  have hdiag : ∀ i j, i ≠ j → P i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun (hP j) i) j
    simp [PD, Matrix.mul_diagonal, Matrix.diagonal_mul, hij] at h
    exact h
  refine ⟨Finset.univ.filter fun a => P a a = 1, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have h := congrFun (congrFun hPP i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun b _ hb => by rw [hdiag i b (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ i) h)] at h
    have h01 : P i i = 0 ∨ P i i = 1 := by
      have : P i i * (P i i - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.1 h1)
    unfold PD
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  · unfold PD
    rw [hdiag i j hij]
    simp [hij]

/-- The rank modulo complementation, `d = min(dim D, 6 − dim D)`. -/
def rankMod (k : ℕ) : ℕ := min k (6 - k)

theorem rankMod_values : rankMod 0 = 0 ∧ rankMod 1 = 1 ∧ rankMod 2 = 2 ∧ rankMod 3 = 3 ∧
    rankMod 4 = 2 ∧ rankMod 5 = 1 ∧ rankMod 6 = 0 := by
  decide

/-- **A real probe is realized by a unitary**: for real `x` with `Q(x) = 1`,
`M(x)` is unitary. -/
theorem cliff_unitary_of_real (hγ : IsFrame J γ) {x : Fin 6 → ℂ} (hx : star x = x) (hq : quad x = 1) :
    cliff γ x * (cliff γ x)ᴴ = 1 := by
  rw [cliff_conjTranspose fun t => (hγ.shared t).1, hx, cliff_mul_cliffBar_self hγ.rel, hq, one_smul]

/-- **The return of a probe**: `p_ab = |c_a + c_b|²/4`. -/
theorem probe_return (D : Finset (Fin 6)) (c : ℂ) {a b : Fin 6} (hab : a ≠ b) :
    star (probe a b) ⬝ᵥ (marking (PD D) c *ᵥ probe a b) =
      ((if a ∈ D then c else 1) + (if b ∈ D then c else 1)) / 2 := by
  have hs := inv_sqrt_two_sq
  have hsr : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  unfold dotProduct
  simp only [marking_PD_mulVec, Pi.star_apply]
  rw [sum_probe hab (fun x z => star z * ((if x ∈ D then c else 1) * z)) (fun x => by simp), hsr]
  linear_combination ((if a ∈ D then c else 1) + (if b ∈ D then c else 1)) * hs

/-- **The count of the split pairs**: the pairs `a < b` split by the part
number `dim D · (6 − dim D)`: `0, 5, 8, 9` for `d = 0, 1, 2, 3`. -/
theorem split_count : ∀ D : Finset (Fin 6),
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1 < p.2 ∧ ¬(p.1 ∈ D ↔ p.2 ∈ D)).card =
      D.card * (6 - D.card) := by
  decide +kernel

/-- With `c = ±i` a split pair returns with probability `½`, every other pair with certainty. -/
theorem probe_return_values (D : Finset (Fin 6)) {c : ℂ} (hc : c ^ 2 = -1) (hcn : ‖c‖ = 1)
    {a b : Fin 6} (hab : a ≠ b) :
    Complex.normSq (star (probe a b) ⬝ᵥ (marking (PD D) c *ᵥ probe a b)) =
      if (a ∈ D ↔ b ∈ D) then 1 else 1 / 2 := by
  have hpm : c = Complex.I ∨ c = -Complex.I :=
    Problem.Charges.unitPhase c ⟨-1, by rw [hc]; norm_num⟩ hcn (by rw [hc]; norm_num)
  rw [probe_return D c hab, Complex.normSq_div]
  have h4 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [h4]
  rcases hpm with rfl | rfl <;> by_cases ha : a ∈ D <;> by_cases hb : b ∈ D <;>
    simp [ha, hb, Complex.normSq_apply] <;> norm_num

/-- **An arbitrary real projector**: for a unit vector `ξ` and `c = ±i`,
`|⟨ξ|q ξ⟩|² = (1 − s)² + s²` with `s = ⟨ξ|P|ξ⟩` (a real number for a Hermitian `P`). -/
theorem return_real_projector {P : Matrix (Fin 6) (Fin 6) ℂ} (hPh : Pᴴ = P) {c : ℂ}
    (hc : c ^ 2 = -1) (hcn : ‖c‖ = 1) {ξ : Fin 6 → ℂ} (hξ : sqNorm ξ = 1) :
    Complex.normSq (star ξ ⬝ᵥ (marking P c *ᵥ ξ)) =
      (1 - (star ξ ⬝ᵥ (P *ᵥ ξ)).re) ^ 2 + (star ξ ⬝ᵥ (P *ᵥ ξ)).re ^ 2 := by
  have h1 : star (star ξ ⬝ᵥ (P *ᵥ ξ)) = star ξ ⬝ᵥ (P *ᵥ ξ) := by
    rw [← star_dotProduct_star, star_star, Matrix.star_mulVec, hPh, ← Matrix.dotProduct_mulVec]
  have him : (star ξ ⬝ᵥ (P *ᵥ ξ)).im = 0 := by
    have h2 := congrArg Complex.im h1
    rw [Complex.star_def, Complex.conj_im] at h2
    linarith
  have hq : star ξ ⬝ᵥ (marking P c *ᵥ ξ) =
      1 - star ξ ⬝ᵥ (P *ᵥ ξ) + c * (star ξ ⬝ᵥ (P *ᵥ ξ)) := by
    unfold marking
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ← sqNorm_eq_dot, hξ, Complex.ofReal_one]
  have hpm : c = Complex.I ∨ c = -Complex.I :=
    Problem.Charges.unitPhase c ⟨-1, by rw [hc]; norm_num⟩ hcn (by rw [hc]; norm_num)
  rw [hq]
  rcases hpm with rfl | rfl <;>
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_im, Complex.sub_im,
      Complex.one_im, Complex.mul_im, him] <;> ring

/-- **The sphere means**: if the means of `x_a²`, `x_a⁴`, `x_a² x_b²` over the unit
sphere of `ℝ⁶` are the same for all coordinates, kept by a quarter rotation in a coordinate plane
(`4 m₄ = 2 m₄ + 6 m₂₂`) and normalized (`6 m₂ = 1`, `6 m₄ + 30 m₂₂ = 1`), then `m₄ = 1/16`,
`m₂₂ = 1/48`, `⟨β⟩ = d/6`, `⟨β²⟩ = d(d+2)/48` and `⟨r(q_D x)⟩ = ¼ + d(6−d)/48`. -/
theorem sphere_means (m2 m4 m22 : ℚ) (h2 : 6 * m2 = 1) (hrot : 4 * m4 = 2 * m4 + 6 * m22)
    (h4 : 6 * m4 + 30 * m22 = 1) (d : ℕ) :
    m4 = 1 / 16 ∧ m22 = 1 / 48 ∧ (d : ℚ) * m2 = d / 6 ∧
      (d : ℚ) * m4 + d * (d - 1) * m22 = d * (d + 2) / 48 ∧
      1 / 2 - 1 / 4 * (1 - 4 * ((d : ℚ) * m2) + 4 * ((d : ℚ) * m4 + d * (d - 1) * m22)) =
        1 / 4 + d * (6 - d) / 48 := by
  have hm4 : m4 = 1 / 16 := by linarith
  have hm22 : m22 = 1 / 48 := by linarith
  have hm2 : m2 = 1 / 6 := by linarith
  subst hm4 hm22 hm2
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> ring

theorem sphere_mean_values :
    (1 / 4 + (0 : ℚ) * (6 - 0) / 48 = 1 / 4) ∧ (1 / 4 + (1 : ℚ) * (6 - 1) / 48 = 17 / 48) ∧
      (1 / 4 + (2 : ℚ) * (6 - 2) / 48 = 5 / 12) ∧ (1 / 4 + (3 : ℚ) * (6 - 3) / 48 = 7 / 16) := by
  norm_num

end Split

/-! ## 6. The split at a turn: the four markings -/

section Turn

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem gamma_sq (hγ : IsFrame J γ) (s : Fin 5) : γ s * γ s = 1 := by
  have h := hγ.rel s s
  rw [if_pos rfl] at h
  have h2 : (2 : ℂ) • (γ s * γ s) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [two_smul, h, two_eq_smul_one]
  exact smul_right_injective _ two_ne_zero h2

theorem gamma_anticomm (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) : γ s * γ t = -(γ t * γ s) := by
  have h := hγ.rel s t
  rw [if_neg hst] at h
  exact eq_neg_of_add_eq_zero_left h

/-- A single direction: `vecA (Pi.single t.succ z) = (i z) (γ_t ⊗ 1) Ω`. -/
theorem vecA_single (t : Fin 5) (z : ℂ) :
    vecA J γ (Pi.single t.succ z) = (Complex.I * z) • (γ t * omega J) := by
  unfold vecA cliff lineSum
  have h0 : (Pi.single t.succ z : Fin 6 → ℂ) 0 = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero t).symm _
  have hs : ∑ s : Fin 5, (Pi.single t.succ z : Fin 6 → ℂ) s.succ • γ s = z • γ t := by
    rw [Finset.sum_eq_single t]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne ((Fin.succ_injective _).ne hb), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ t) h
  rw [h0, hs, zero_smul, zero_add, smul_smul, Matrix.smul_mul]

/-- **A step takes `e₀` to `−i e_t`** (the record one step earlier):
`(γ_t ⊗ 1) Ω = −i e_t`. -/
theorem step_record (t : Fin 5) : γ t * omega J = vecA J γ (Pi.single t.succ (-Complex.I)) := by
  rw [vecA_single, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- The antisymmetric part of a joint vector, `P_𝒜 C = (C − Cᵀ)/2`. -/
def antiPart (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (C - Cᵀ)

theorem antiPart_of_antisymm {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : Cᵀ = -C) : antiPart C = C := by
  unfold antiPart
  rw [hC, sub_neg_eq_add, ← two_smul ℂ C, smul_smul]
  norm_num

theorem antiPart_of_symm {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : Cᵀ = C) : antiPart C = 0 := by
  unfold antiPart
  rw [hC, sub_self, smul_zero]

theorem omega_mul_transpose_mul (hγ : IsFrame J γ) (t : Fin 5) (Z : Matrix (Fin 4) (Fin 4) ℂ) :
    omega J * ((γ t)ᵀ * Z) = γ t * (omega J * Z) := by
  rw [← Matrix.mul_assoc, flip_one hγ, Matrix.mul_assoc]

/-- Three different lines, read backwards, change sign: `γ_k γ_h γ_t = −γ_t γ_h γ_k`. -/
theorem three_reverse (hγ : IsFrame J γ) {t h k : Fin 5} (hth : t ≠ h) (htk : t ≠ k) (hhk : h ≠ k) :
    γ k * γ h * γ t = -(γ t * γ h * γ k) := by
  calc γ k * γ h * γ t = γ k * (γ h * γ t) := Matrix.mul_assoc _ _ _
    _ = γ k * (-(γ t * γ h)) := by rw [gamma_anticomm hγ (Ne.symm hth)]
    _ = -(γ k * γ t * γ h) := by rw [mul_neg, ← Matrix.mul_assoc]
    _ = -(-(γ t * γ k) * γ h) := by rw [gamma_anticomm hγ (Ne.symm htk)]
    _ = γ t * (γ k * γ h) := by rw [neg_mul, neg_neg, Matrix.mul_assoc]
    _ = γ t * (-(γ h * γ k)) := by rw [gamma_anticomm hγ (Ne.symm hhk)]
    _ = -(γ t * γ h * γ k) := by rw [mul_neg, ← Matrix.mul_assoc]

/-- **The continuations of the record two steps earlier**: at a turn that
enters on `k` and leaves on `h`, `r₂ = (γ_h γ_k ⊗ 1) Ω`, and of its five one-line continuations
`P_𝒜 (γ_t ⊗ 1) r₂ = −i e_k` for `t = h`, `i e_h` for `t = k`, and `0` on the three other lines: one
step distinguishes `h`, two steps the span of `h, k`, and the rest is the triple `C`. -/
theorem continuations_of_record (hJ : IsPairing J) (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k)
    (t : Fin 5) :
    antiPart (γ t * (γ h * γ k * omega J)) =
      if t = h then vecA J γ (Pi.single k.succ (-Complex.I))
      else if t = k then vecA J γ (Pi.single h.succ Complex.I) else 0 := by
  by_cases hth : t = h
  · subst hth
    rw [if_pos rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gamma_sq hγ, Matrix.one_mul,
      antiPart_of_antisymm (oneStep_transpose hJ hγ k), step_record]
  · rw [if_neg hth]
    by_cases htk : t = k
    · subst htk
      rw [if_pos rfl]
      have e : γ t * (γ h * γ t * omega J) = -(γ h * omega J) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gamma_anticomm hγ hth, neg_mul, neg_mul,
          Matrix.mul_assoc (γ h), gamma_sq hγ, Matrix.mul_one]
      have hA : (-(γ h * omega J))ᵀ = -(-(γ h * omega J)) := by
        rw [Matrix.transpose_neg, oneStep_transpose hJ hγ]
      rw [e, antiPart_of_antisymm hA, vecA_single, Complex.I_mul_I, neg_one_smul]
    · rw [if_neg htk]
      apply antiPart_of_symm
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.transpose_mul, omega_transpose hJ, neg_mul]
      have hT : omega J * (γ t * γ h * γ k)ᵀ = γ k * γ h * γ t * omega J := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc, omega_mul_transpose_mul hγ, flip_one hγ]
      rw [hT, three_reverse hγ hth htk hhk, neg_mul, neg_neg]

/-- The three complementary lines of the turn from `k` to `h`. -/
def complLines (h k : Fin 5) : Finset (Fin 5) := (Finset.univ.erase h).erase k

/-- **The four markings at a turn**, with `e₀` as the phase origin: `∅`, `{h}`, `{h, k}`,
`C`. -/
def turnMarking (h k : Fin 5) : Fin 4 → Finset (Fin 5) := ![∅, {h}, {h, k}, complLines h k]

/-- The four markings have the ranks `d = 0, 1, 2, 3`. -/
theorem turnMarking_card : ∀ h k : Fin 5, h ≠ k → ∀ d : Fin 4, (turnMarking h k d).card = d.val := by
  decide +kernel

/-- The five line directions as directions of the antisymmetric pair (coordinates `1, …, 5`). -/
def liftLines (D : Finset (Fin 5)) : Finset (Fin 6) := D.map ⟨Fin.succ, Fin.succ_injective _⟩

theorem mem_liftLines (D : Finset (Fin 5)) (t : Fin 5) : t.succ ∈ liftLines D ↔ t ∈ D := by
  unfold liftLines
  simp [Finset.mem_map, Fin.succ_inj]

theorem zero_not_mem_liftLines (D : Finset (Fin 5)) : (0 : Fin 6) ∉ liftLines D := by
  unfold liftLines
  simp [Finset.mem_map, Fin.succ_ne_zero]

/-- **An invariant marking includes all of `C` or none**: a set of lines kept by every
relabelling that fixes the ordered turn `k → h` contains the triple `C` or is disjoint from it. -/
theorem invariant_marking {h k : Fin 5} (U : Finset (Fin 5))
    (hU : ∀ σ : Equiv.Perm (Fin 5), σ h = h → σ k = k → U.map σ.toEmbedding = U) :
    complLines h k ⊆ U ∨ Disjoint U (complLines h k) := by
  by_cases hex : ∃ c ∈ complLines h k, c ∈ U
  · left
    obtain ⟨c, hc, hcU⟩ := hex
    intro c' hc'
    unfold complLines at hc hc'
    rw [Finset.mem_erase, Finset.mem_erase] at hc hc'
    have hσ := hU (Equiv.swap c c') (Equiv.swap_apply_of_ne_of_ne (Ne.symm hc.2.1) (Ne.symm hc'.2.1))
      (Equiv.swap_apply_of_ne_of_ne (Ne.symm hc.1) (Ne.symm hc'.1))
    rw [← hσ, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
    exact hcU
  · right
    rw [Finset.disjoint_left]
    intro c hcU hc
    exact hex ⟨c, hc, hcU⟩

/-- **The exponents of a marking at a turn**: for a set `U` of lines that
contains all of `C` or none, on every line `a`,
`[a ∈ U] = (m_h − m_k) [a = h] + m_k [a ∈ {h, k}] + m_C [a ∈ C]`. -/
theorem marking_exponents : ∀ h k : Fin 5, h ≠ k → ∀ U : Finset (Fin 5),
    (complLines h k ⊆ U ∨ Disjoint U (complLines h k)) → ∀ a : Fin 5,
      (if a ∈ U then 1 else 0 : ℤ) =
        ((if h ∈ U then 1 else 0) - (if k ∈ U then 1 else 0)) * (if a = h then 1 else 0) +
        (if k ∈ U then 1 else 0) * (if a ∈ ({h, k} : Finset (Fin 5)) then 1 else 0) +
        (if complLines h k ⊆ U then 1 else 0) * (if a ∈ complLines h k then 1 else 0) := by
  decide +kernel

/-- **`q_U = q_{h}^{m_h − m_k} q_{hk}^{m_k} q_C^{m_C}`** on the five line modes:
the entry of `q_U` on the line `a` is the product of the entries of the three turn-defined markings. -/
theorem marking_factorization {h k : Fin 5} (hhk : h ≠ k) (U : Finset (Fin 5))
    (hU : complLines h k ⊆ U ∨ Disjoint U (complLines h k)) {c : ℂ} (hc : c ≠ 0) (a : Fin 5) :
    (if a ∈ U then c else 1) =
      (c ^ (if a = h then 1 else 0 : ℤ)) ^ ((if h ∈ U then 1 else 0) - (if k ∈ U then 1 else 0) : ℤ) *
        (c ^ (if a ∈ ({h, k} : Finset (Fin 5)) then 1 else 0 : ℤ)) ^ (if k ∈ U then 1 else 0 : ℤ) *
        (c ^ (if a ∈ complLines h k then 1 else 0 : ℤ)) ^ (if complLines h k ⊆ U then 1 else 0 : ℤ) := by
  have e := marking_exponents h k hhk U hU a
  calc (if a ∈ U then c else 1) = c ^ (if a ∈ U then (1 : ℤ) else 0) := by split_ifs <;> simp
    _ = _ := by
      rw [e, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ hc, ← zpow_add₀ hc]
      congr 1
      ring

/-- **Eight supports**: the sets of lines that contain all of `C` or none are eight. -/
theorem eight_supports : ∀ h k : Fin 5, h ≠ k →
    ((Finset.univ : Finset (Finset (Fin 5))).filter fun U =>
      complLines h k ⊆ U ∨ Disjoint U (complLines h k)).card = 8 := by
  decide +kernel

/-- **`q_{k}` returns `ξ_{0h}` with certainty, `q_{h}` with probability `½`**. -/
theorem turn_probes {h k : Fin 5} (hhk : h ≠ k) {c : ℂ} (hc : c ^ 2 = -1) (hcn : ‖c‖ = 1) :
    Complex.normSq (star (probe 0 h.succ) ⬝ᵥ
        (marking (Problem.Charges.PD (liftLines {k})) c *ᵥ probe 0 h.succ)) = 1 ∧
      Complex.normSq (star (probe 0 h.succ) ⬝ᵥ
        (marking (Problem.Charges.PD (liftLines {h})) c *ᵥ probe 0 h.succ)) = 1 / 2 := by
  have h0 : (0 : Fin 6) ≠ h.succ := (Fin.succ_ne_zero h).symm
  rw [probe_return_values _ hc hcn h0, probe_return_values _ hc hcn h0]
  have hk : h.succ ∉ liftLines {k} := by
    rw [mem_liftLines, Finset.mem_singleton]
    exact hhk
  have hh : h.succ ∈ liftLines {h} := by rw [mem_liftLines, Finset.mem_singleton]
  simp [zero_not_mem_liftLines, hk, hh]

end Turn

/-! ## 7. The step of a marking on the walk: the paired sign, the common phase, `χ² = (−1)^d` -/

section Walk

open Problem.Graph ClosedDescription.RestEnergy ClosedDescription.CommonPhase

/-- `g_D(S) = (−1)^{|S ∩ D|}`. -/
def gD (D S : Finset (Fin 5)) : ℤ := (-1) ^ (S ∩ D).card

/-- The paired sign of a step along the line `t`: `(−1)^{[t ∈ D]}`. -/
def pairSign (D : Finset (Fin 5)) (t : Fin 5) : ℤ := if t ∈ D then -1 else 1

theorem gD_sq (D S : Finset (Fin 5)) : gD D S * gD D S = 1 := by
  unfold gD
  rw [← mul_pow]
  norm_num

theorem pairSign_sq (D : Finset (Fin 5)) (t : Fin 5) : (pairSign D t : ℂ) ^ 2 = 1 := by
  unfold pairSign
  split_ifs <;> norm_num

/-- **The paired step**: `(−1)^{[t ∈ D]} = (−1)^d g_D(S △ t̄)/g_D(S)`, for every set `D`
of lines (of any size) and every point `S`. -/
theorem pairSign_eq : ∀ (D : Finset (Fin 5)) (S : Vtx) (t : Fin 5),
    pairSign D t * gD D S.1 = (-1) ^ D.card * gD D (step S t).1 := by
  decide +kernel

/-- **Two participants carrying the same marking**: with `c² = −1`,
`(q_Dᵀ q_D)₀₀ (q_Dᵀ q_D)_tt = (−1)^{[t ∈ D]}`. -/
theorem pairFactor (D : Finset (Fin 5)) {c : ℂ} (hc : c ^ 2 = -1) (t : Fin 5) :
    ((marking (Problem.Charges.PD (liftLines D)) c)ᵀ * marking (Problem.Charges.PD (liftLines D)) c) 0 0 *
      ((marking (Problem.Charges.PD (liftLines D)) c)ᵀ *
        marking (Problem.Charges.PD (liftLines D)) c) t.succ t.succ = (pairSign D t : ℂ) := by
  simp only [marking_PD, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, if_neg (zero_not_mem_liftLines D), mul_one, one_mul]
  unfold pairSign
  by_cases htD : t ∈ D
  · rw [if_pos ((mem_liftLines D t).2 htD), if_pos htD, ← sq, hc]
    norm_num
  · rw [if_neg (fun h => htD ((mem_liftLines D t).1 h)), if_neg htD]
    norm_num

/-- The paired transfer: the step with the paired sign of the line taken. -/
def pairedStep (D : Finset (Fin 5)) : Matrix Flag Flag ℤ :=
  Matrix.of fun x y => pairSign D x.2 * (B x y : ℤ)

/-- `G = diag(g_D(S))` on the eighty arrivals. -/
def gDiag (D : Finset (Fin 5)) : Matrix Flag Flag ℤ := Matrix.diagonal fun x => gD D x.1.1

theorem gDiag_mul_self (D : Finset (Fin 5)) : gDiag D * gDiag D = 1 := by
  unfold gDiag
  rw [Matrix.diagonal_mul_diagonal]
  simp only [gD_sq]
  exact Matrix.diagonal_one

/-- **The paired transfer is `(−1)^d G B G⁻¹`**, with `G⁻¹ = G`. -/
theorem pairedStep_eq (D : Finset (Fin 5)) :
    pairedStep D = (-1) ^ D.card • (gDiag D * B.map (fun n : ℕ => (n : ℤ)) * gDiag D) := by
  ext x y
  simp only [pairedStep, gDiag, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.map_apply, smul_eq_mul]
  by_cases hB : x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2)
  · have hstep : x.1 = step y.1 x.2 := Subtype.ext hB.2
    have hxy := pairSign_eq D y.1 x.2
    rw [← hstep] at hxy
    have hB1 : B x y = 1 := by simp only [B, Matrix.of_apply, if_pos hB]
    rw [hB1]
    push_cast
    linear_combination (gD D y.1.1) * hxy - (pairSign D x.2) * (gD_sq D y.1.1)
  · have hB0 : B x y = 0 := by simp only [B, Matrix.of_apply, if_neg hB]
    rw [hB0]
    push_cast
    ring

/-- The point reached from `S` along the lines of a word. -/
def walkEnd : Vtx → List (Fin 5) → Vtx
  | S, [] => S
  | S, t :: w => walkEnd (step S t) w

theorem pairSign_word (D : Finset (Fin 5)) : ∀ (w : List (Fin 5)) (S : Vtx),
    (w.map (pairSign D)).prod * gD D S.1 = (-1) ^ (D.card * w.length) * gD D (walkEnd S w).1
  | [], S => by simp [walkEnd]
  | t :: w, S => by
      have ih := pairSign_word D w (step S t)
      have h1 := pairSign_eq D S t
      simp only [List.map_cons, List.prod_cons, List.length_cons, walkEnd]
      calc pairSign D t * (w.map (pairSign D)).prod * gD D S.1
          = (w.map (pairSign D)).prod * (pairSign D t * gD D S.1) := by ring
        _ = (w.map (pairSign D)).prod * ((-1) ^ D.card * gD D (step S t).1) := by rw [h1]
        _ = (-1) ^ D.card * ((w.map (pairSign D)).prod * gD D (step S t).1) := by ring
        _ = (-1) ^ D.card * ((-1) ^ (D.card * w.length) * gD D (walkEnd (step S t) w).1) := by rw [ih]
        _ = (-1) ^ (D.card * (w.length + 1)) * gD D (walkEnd (step S t) w).1 := by ring

/-- **Around every closed word the paired phase is `(−1)^{dL}`**: the ratio of the
signs telescopes. -/
theorem pairSign_closed (D : Finset (Fin 5)) (w : List (Fin 5)) (S : Vtx) (hclosed : walkEnd S w = S) :
    (w.map (pairSign D)).prod = (-1) ^ (D.card * w.length) := by
  have h := pairSign_word D w S
  rw [hclosed] at h
  have hg : gD D S.1 ≠ 0 := by
    unfold gD
    exact pow_ne_zero _ (by norm_num)
  exact mul_right_cancel₀ hg h

theorem square_closes : ∀ a b : Fin 5, step (step (step (step vEmpty a) b) a) b = vEmpty := by
  decide +kernel

/-- **The phase around a square**: with the common-phase form of the weights,
the four turns along the lines `a, b, a, b` from the arrival `(∅, b)` carry `χ⁴`. -/
theorem square_phase {w : Turn → ℂ} {χ : ℂ} {r : Flag → ℂ} (hr0 : ∀ x, r x ≠ 0)
    (hform : ∀ τ : Turn, w τ = χ * r τ.target / r (source τ)) {a b : Fin 5} (hab : a ≠ b) :
    w ⟨((vEmpty, b), a), hab⟩ * w ⟨((step vEmpty a, a), b), Ne.symm hab⟩ *
        w ⟨((step (step vEmpty a) b, b), a), hab⟩ *
        w ⟨((step (step (step vEmpty a) b) a, a), b), Ne.symm hab⟩ = χ ^ 4 := by
  have key : ∀ p q s t : ℂ, p ≠ 0 → q ≠ 0 → s ≠ 0 → t ≠ 0 →
      χ * q / p * (χ * s / q) * (χ * t / s) * (χ * p / t) = χ ^ 4 := by
    intro p q s t hp hq hs ht
    field_simp
  rw [hform, hform, hform, hform]
  simp only [Turn.target, CommonPhase.source]
  rw [square_closes a b]
  exact key _ _ _ _ (hr0 _) (hr0 _) (hr0 _) (hr0 _)

/-- **The phase around the five-step closed path**: the five turns along the
lines `0, 1, 2, 3, 4` from the arrival `(∅, 4)` carry `χ⁵`. -/
theorem five_phase {w : Turn → ℂ} {χ : ℂ} {r : Flag → ℂ} (hr0 : ∀ x, r x ≠ 0)
    (hform : ∀ τ : Turn, w τ = χ * r τ.target / r (source τ)) :
    w ⟨((vEmpty, 4), 0), by decide⟩ * w ⟨((step vEmpty 0, 0), 1), by decide⟩ *
        w ⟨((step (step vEmpty 0) 1, 1), 2), by decide⟩ *
        w ⟨((step (step (step vEmpty 0) 1) 2, 2), 3), by decide⟩ *
        w ⟨((step (step (step (step vEmpty 0) 1) 2) 3, 3), 4), by decide⟩ = χ ^ 5 := by
  have key : ∀ p q s t u : ℂ, p ≠ 0 → q ≠ 0 → s ≠ 0 → t ≠ 0 → u ≠ 0 →
      χ * q / p * (χ * s / q) * (χ * t / s) * (χ * u / t) * (χ * p / u) = χ ^ 5 := by
    intro p q s t u hp hq hs ht hu
    field_simp
  rw [hform, hform, hform, hform, hform]
  simp only [Turn.target, CommonPhase.source]
  rw [fifth_step]
  exact key _ _ _ _ _ (hr0 _) (hr0 _) (hr0 _) (hr0 _) (hr0 _)

theorem eq_of_pow_four_five {x y : ℂ} (hy : y ≠ 0) (h4 : x ^ 4 = y ^ 4) (h5 : x ^ 5 = y ^ 5) : x = y := by
  have hx4 : x ^ 4 ≠ 0 := by rw [h4]; exact pow_ne_zero 4 hy
  have h : (x - y) * x ^ 4 = 0 := by linear_combination h5 - y * h4
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hx4)

theorem prod_pairSign_lines : ∀ D : Finset (Fin 5),
    pairSign D 0 * pairSign D 1 * pairSign D 2 * pairSign D 3 * pairSign D 4 = (-1) ^ D.card := by
  decide +kernel

/-- **Comparing two copies**: let the steps carry single-participant phases
`w` with an undamped mode (an eigenvalue `λ = 4χ` of modulus four), and let two participants carrying
the same marking supply one phase each, so that the paired phase of a step is its paired sign. Then the
square gives `[χ²(−1)^d]⁴ = 1`, the five-step path `[χ²(−1)^d]⁵ = 1`, hence `χ² = (−1)^d`. -/
theorem chi_sq (D : Finset (Fin 5)) (w : Turn → ℂ) (hw : ∀ τ, ‖w τ‖ = 1) (lam : ℂ) (hlam : ‖lam‖ = 4)
    (r : Flag → ℂ) (hr : r ≠ 0) (heig : (weightedStep w).mulVec r = lam • r)
    (hpair : ∀ τ : Turn, w τ ^ 2 = (pairSign D τ.1.2 : ℂ)) :
    (lam / 4) ^ 2 = (-1) ^ D.card := by
  obtain ⟨hr0, -, hform⟩ := common_phase w hw lam hlam r hr heig
  have hform' : ∀ τ : Turn, w τ = lam / 4 * r τ.target / r (source τ) := hform
  have hsq := square_phase hr0 hform' (a := 0) (b := 1) (by decide)
  have h5 := five_phase hr0 hform'
  have hs8 : (lam / 4) ^ 8 = 1 := by
    have e : ((lam / 4) ^ 4) ^ 2 = 1 := by
      rw [← hsq, mul_pow, mul_pow, mul_pow, hpair, hpair, hpair, hpair]
      have h0 := pairSign_sq D 0
      have h1 := pairSign_sq D 1
      show (pairSign D 0 : ℂ) * (pairSign D 1 : ℂ) * (pairSign D 0 : ℂ) * (pairSign D 1 : ℂ) = 1
      linear_combination ((pairSign D 1 : ℂ) ^ 2) * h0 + h1
    rw [← e]
    ring
  have hs10 : (lam / 4) ^ 10 = (-1) ^ D.card := by
    have e : ((lam / 4) ^ 5) ^ 2 = (-1) ^ D.card := by
      rw [← h5, mul_pow, mul_pow, mul_pow, mul_pow, hpair, hpair, hpair, hpair, hpair]
      show (pairSign D 0 : ℂ) * (pairSign D 1 : ℂ) * (pairSign D 2 : ℂ) * (pairSign D 3 : ℂ) *
        (pairSign D 4 : ℂ) = (-1) ^ D.card
      exact_mod_cast prod_pairSign_lines D
    rw [← e]
    ring
  calc (lam / 4) ^ 2 = (lam / 4) ^ 2 * (lam / 4) ^ 8 := by rw [hs8, mul_one]
    _ = (lam / 4) ^ 10 := by ring
    _ = (-1) ^ D.card := hs10

/-- **The undamped eigenvalue is a function of the phases**: two undamped modes of the same
phases have the same eigenvalue; it is fixed by the phases around one square and one five-step path. -/
theorem chi_unique (w : Turn → ℂ) (hw : ∀ τ, ‖w τ‖ = 1) {lam lam' : ℂ} (hl : ‖lam‖ = 4) (hl' : ‖lam'‖ = 4)
    {r r' : Flag → ℂ} (hr : r ≠ 0) (hr' : r' ≠ 0) (he : (weightedStep w).mulVec r = lam • r)
    (he' : (weightedStep w).mulVec r' = lam' • r') : lam = lam' := by
  obtain ⟨hr0, -, hform⟩ := common_phase w hw lam hl r hr he
  obtain ⟨hr0', -, hform'⟩ := common_phase w hw lam' hl' r' hr' he'
  have h4 := (square_phase hr0 hform (a := 0) (b := 1) (by decide)).symm.trans
    (square_phase hr0' hform' (a := 0) (b := 1) (by decide))
  have h5 := (five_phase hr0 hform).symm.trans (five_phase hr0' hform')
  have hy : lam' / 4 ≠ 0 := by
    intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rw [h0, norm_zero] at hl'
      norm_num at hl'
    · norm_num at h0
  have := eq_of_pow_four_five hy h4 h5
  linear_combination 4 * this

/-- **The character is multiplicative**: if the phases of a product of two markings are the
products of their phases, then `χ(q q') = χ(q) χ(q')`; and `|χ| = 1`. -/
theorem chi_mul (w w' : Turn → ℂ) (hw : ∀ τ, ‖w τ‖ = 1) (hw' : ∀ τ, ‖w' τ‖ = 1)
    {lam lam' lam'' : ℂ} (hl : ‖lam‖ = 4) (hl' : ‖lam'‖ = 4) (hl'' : ‖lam''‖ = 4)
    {r r' r'' : Flag → ℂ} (hr : r ≠ 0) (hr' : r' ≠ 0) (hr'' : r'' ≠ 0)
    (he : (weightedStep w).mulVec r = lam • r) (he' : (weightedStep w').mulVec r' = lam' • r')
    (he'' : (weightedStep fun τ => w τ * w' τ).mulVec r'' = lam'' • r'') :
    lam'' / 4 = lam / 4 * (lam' / 4) ∧ ‖lam'' / 4‖ = 1 := by
  have hww : ∀ τ, ‖w τ * w' τ‖ = 1 := fun τ => by rw [norm_mul, hw, hw', one_mul]
  obtain ⟨hr0, -, hform⟩ := common_phase w hw lam hl r hr he
  obtain ⟨hr0', -, hform'⟩ := common_phase w' hw' lam' hl' r' hr' he'
  obtain ⟨hr0'', -, hform''⟩ := common_phase _ hww lam'' hl'' r'' hr'' he''
  have hs := square_phase hr0 hform (a := 0) (b := 1) (by decide)
  have hs' := square_phase hr0' hform' (a := 0) (b := 1) (by decide)
  have hs'' := square_phase hr0'' hform'' (a := 0) (b := 1) (by decide)
  have hf := five_phase hr0 hform
  have hf' := five_phase hr0' hform'
  have hf'' := five_phase hr0'' hform''
  have hnz : lam / 4 * (lam' / 4) ≠ 0 := by
    have h1 : lam ≠ 0 := fun h => by rw [h, norm_zero] at hl; norm_num at hl
    have h2 : lam' ≠ 0 := fun h => by rw [h, norm_zero] at hl'; norm_num at hl'
    exact mul_ne_zero (div_ne_zero h1 (by norm_num)) (div_ne_zero h2 (by norm_num))
  refine ⟨eq_of_pow_four_five hnz ?_ ?_, ?_⟩
  · rw [← hs'', mul_pow, ← hs, ← hs']
    beta_reduce
    ring
  · rw [← hf'', mul_pow, ← hf, ← hf']
    beta_reduce
    ring
  · rw [norm_div, hl'']
    norm_num

/-- **The characters of the coordinate markings**: a character `χ` of the diagonal markings
with entries `i^{x_a}` (`x : (ℤ/4)⁶`), invariant under the permutations of the six directions, is a power
of the determinant: `χ(q) = (det q)^k = i^{k Σ_a x_a}` for one `k < 4`. -/
theorem character_is_det_power (χ : (Fin 6 → ZMod 4) → ℂ) (h0 : χ 0 = 1)
    (hmul : ∀ x y, χ (x + y) = χ x * χ y) (hperm : ∀ (σ : Equiv.Perm (Fin 6)) x, χ (x ∘ σ) = χ x) :
    ∃ k : ℕ, k < 4 ∧ ∀ x, χ x = Complex.I ^ (k * ∑ a, (x a).val) := by
  have hgen : ∀ a : Fin 6, χ (Pi.single a 1) = χ (Pi.single 0 1) := by
    intro a
    have e : (Pi.single a (1 : ZMod 4) : Fin 6 → ZMod 4) = Pi.single 0 1 ∘ (Equiv.swap a 0) := by
      funext b
      simp only [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [e, hperm]
  have hnsmul : ∀ (n : ℕ) (x : Fin 6 → ZMod 4), χ (n • x) = χ x ^ n := by
    intro n x
    induction n with
    | zero => rw [zero_smul, h0, pow_zero]
    | succ n ih => rw [succ_nsmul, hmul, ih, pow_succ]
  have hsum : ∀ (s : Finset (Fin 6)) (f : Fin 6 → Fin 6 → ZMod 4),
      χ (∑ a ∈ s, f a) = ∏ a ∈ s, χ (f a) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hmul, ih]
  have hdecomp : ∀ x : Fin 6 → ZMod 4,
      x = ∑ a, (x a).val • (Pi.single a (1 : ZMod 4) : Fin 6 → ZMod 4) := by
    intro x
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro a _ hab
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hab), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ b) h
  have h4 : (4 • Pi.single 0 1 : Fin 6 → ZMod 4) = 0 := by decide
  have hζ4 : χ (Pi.single 0 1) ^ 4 = 1 := by rw [← hnsmul, h4, h0]
  obtain ⟨k, hk, hkζ⟩ : ∃ k : ℕ, k < 4 ∧ χ (Pi.single 0 1) = Complex.I ^ k := by
    have h : (χ (Pi.single 0 1) - 1) * (χ (Pi.single 0 1) + 1) * (χ (Pi.single 0 1) - Complex.I) *
        (χ (Pi.single 0 1) + Complex.I) = 0 := by
      linear_combination hζ4 + (1 - χ (Pi.single 0 1) ^ 2) * Complex.I_sq
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact ⟨0, by norm_num, by rw [pow_zero]; linear_combination h⟩
        · exact ⟨2, by norm_num, by rw [Complex.I_sq]; linear_combination h⟩
      · exact ⟨1, by norm_num, by rw [pow_one]; linear_combination h⟩
    · exact ⟨3, by norm_num, by rw [pow_succ, Complex.I_sq]; linear_combination h⟩
  have hgen' : ∀ a : Fin 6, χ (Pi.single a 1) = Complex.I ^ k := fun a => (hgen a).trans hkζ
  refine ⟨k, hk, fun x => ?_⟩
  conv_lhs => rw [hdecomp x]
  rw [hsum]
  simp only [hnsmul, hgen', ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

/-- **The singleton condition**: if a single coordinate marking with the entry `i`
has `χ² = −1`, then `k = 1` or `k = 3` (the two are exchanged by the common conjugation). -/
theorem character_orientation (k : ℕ) (hk : k < 4) (h : (Complex.I ^ k) ^ 2 = -1) : k = 1 ∨ k = 3 := by
  interval_cases k
  · norm_num at h
  · left
    rfl
  · exfalso
    rw [Complex.I_sq] at h
    norm_num at h
  · right
    rfl

/-- **`χ(q_D) = c^{kd}`**: on the marking with the entry `i` on `d` directions. -/
theorem character_marking (k : ℕ) (D : Finset (Fin 6)) :
    Complex.I ^ (k * ∑ a, ((if a ∈ D then 1 else 0 : ZMod 4)).val) = (Complex.I ^ D.card) ^ k := by
  have hs : ∀ D : Finset (Fin 6), ∑ a, ((if a ∈ D then 1 else 0 : ZMod 4)).val = D.card := by
    decide +kernel
  rw [hs D, ← pow_mul, mul_comm]

end Walk

/-! ## 8. The weights of the steps in the four markings -/

section Sectors

open Problem.Graph ClosedDescription.RestEnergy ClosedDescription.CommonPhase

theorem weightedStep_common (χ : ℂ) (z : Flag → ℂ) (x y : Flag) :
    weightedStep (fun τ => χ * z τ.target / z (source τ)) x y = (B x y : ℂ) * (χ * z x / z y) := by
  simp only [weightedStep, Matrix.of_apply, B]
  split_ifs with h
  · have hx : Turn.target ⟨(y, x.2), h.1⟩ = x := Prod.ext (Subtype.ext h.2.symm) rfl
    rw [hx, Nat.cast_one, one_mul]
    rfl
  · simp

/-- **Removing the arrival phases**: when every step carries `χ z(target)/z(source)`,
the marked law `ψ̃ = u B_f ψ̃` is the law `ψ = u χ B ψ` for `ψ = ψ̃/z`. -/
theorem remove_arrival_phases (χ u : ℂ) (z : Flag → ℂ) (hz : ∀ x, z x ≠ 0) (ψt : Flag → ℂ) (x : Flag) :
    ψt x = u * ((weightedStep fun τ => χ * z τ.target / z (source τ)) *ᵥ ψt) x ↔
      ψt x / z x = u * χ * ∑ y, (B x y : ℂ) * (ψt y / z y) := by
  have e : ((weightedStep fun τ => χ * z τ.target / z (source τ)) *ᵥ ψt) x =
      χ * z x * ∑ y, (B x y : ℂ) * (ψt y / z y) := by
    rw [mulVec_apply_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [weightedStep_common]
    ring
  rw [e]
  constructor
  · intro h
    rw [div_eq_iff (hz x), h]
    ring
  · intro h
    rw [div_eq_iff (hz x)] at h
    rw [h]
    ring

/-- **The stationary law**: `ψ = w B ψ` with `ψ ≥ 0`, `ψ ≠ 0` (and any complex `w`) gives
`w = ¼` and `ψ` constant. -/
theorem stationary (ψ : Flag → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (hne : ψ ≠ 0) (w : ℂ)
    (h : ∀ x, (ψ x : ℂ) = w * ∑ y, (B x y : ℂ) * ψ y) : w = 1 / 4 ∧ ∃ c : ℝ, ∀ x, ψ x = c := by
  have hcolC : ∀ y : Flag, ∑ x, (B x y : ℂ) = 4 := fun y => by
    rw [← Nat.cast_sum, column_sums y]
    norm_num
  have hpos : 0 < ∑ x, ψ x := by
    obtain ⟨x0, hx0⟩ : ∃ x, ψ x ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hne (funext hc)
    exact Finset.sum_pos' (fun x _ => hψ x)
      ⟨x0, Finset.mem_univ _, lt_of_le_of_ne (hψ x0) (Ne.symm hx0)⟩
  have hsum : ((∑ x, ψ x : ℝ) : ℂ) = w * 4 * ((∑ x, ψ x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc ∑ x, (ψ x : ℂ) = ∑ x, w * ∑ y, (B x y : ℂ) * ψ y := Finset.sum_congr rfl fun x _ => h x
      _ = w * ∑ y, (∑ x, (B x y : ℂ)) * ψ y := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
      _ = w * 4 * ∑ x, (ψ x : ℂ) := by
        simp only [hcolC, ← Finset.mul_sum]
        ring
  have hw : w = 1 / 4 := by
    have h1 : (1 - w * 4) * ((∑ x, ψ x : ℝ) : ℂ) = 0 := by linear_combination hsum
    have h2 := (mul_eq_zero.1 h1).resolve_right (Complex.ofReal_ne_zero.2 hpos.ne')
    linear_combination -h2 / 4
  refine ⟨hw, ?_⟩
  have hreal : ∀ x, ψ x = 1 / 4 * ∑ y, (B x y : ℝ) * ψ y := by
    intro x
    have h1 := h x
    rw [hw] at h1
    have h2 : ((ψ x : ℝ) : ℂ) = ((1 / 4 * ∑ y, (B x y : ℝ) * ψ y : ℝ) : ℂ) := by
      push_cast
      exact h1
    exact_mod_cast h2
  obtain ⟨-, c, hc⟩ := Problem.Fixed.P7d_fixed_vectors ψ hψ hne (1 / 4) (by norm_num) hreal
  exact ⟨c, hc⟩

/-- **The weight of a step in each marking**: the law `ψ = u c^d B ψ` with `ψ ≥ 0`,
`ψ ≠ 0` gives `u_d = ¼ c^{−d}`. -/
theorem sector_weight (ψ : Flag → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (hne : ψ ≠ 0) (u c : ℂ) (hc : c ≠ 0) (d : ℕ)
    (h : ∀ x, (ψ x : ℂ) = u * c ^ d * ∑ y, (B x y : ℂ) * ψ y) : u = (c ^ d)⁻¹ / 4 := by
  have h1 := (stationary ψ hψ hne (u * c ^ d) h).1
  have hcd : c ^ d ≠ 0 := pow_ne_zero d hc
  field_simp
  linear_combination 4 * h1

/-- With `c² = −1` the four weights are `u₀ = ¼`, `u₁ = −c/4`, `u₂ = −¼`, `u₃ = c/4`. -/
theorem sector_values {c : ℂ} (hc : c ^ 2 = -1) :
    (c ^ 0)⁻¹ / 4 = 1 / 4 ∧ (c ^ 1)⁻¹ / 4 = -c / 4 ∧ (c ^ 2)⁻¹ / 4 = -1 / 4 ∧ (c ^ 3)⁻¹ / 4 = c / 4 := by
  have hinv : c⁻¹ = -c := inv_eq_of_mul_eq_one_right (by linear_combination -hc)
  refine ⟨by norm_num, by rw [pow_one, hinv], by rw [hc]; norm_num, ?_⟩
  rw [pow_succ, hc, mul_inv, hinv]
  ring

/-- **The weight is the zero of least modulus**: the zeros of `u ↦ det(1 − u c^d B)`
are the zeros of `det(1 − z B)` divided by `c^d`: `u_d = ¼ c^{−d}` is one, every other has modulus `½`
or `1`, and `u_d` has the least modulus. -/
theorem marked_zeros {c : ℂ} (hc : ‖c‖ = 1) (d : ℕ) :
    Problem.Det80.PC.IsRoot ((c ^ d)⁻¹ / 4 * c ^ d) ∧
      (∀ u : ℂ, Problem.Det80.PC.IsRoot (u * c ^ d) →
        u = (c ^ d)⁻¹ / 4 ∨ ‖u‖ = 1 / 2 ∨ ‖u‖ = 1) ∧
      (∀ u : ℂ, Problem.Det80.PC.IsRoot (u * c ^ d) → u ≠ (c ^ d)⁻¹ / 4 →
        ‖(c ^ d)⁻¹ / 4‖ < ‖u‖) := by
  have hcd : c ^ d ≠ 0 := pow_ne_zero d (by intro h; rw [h, norm_zero] at hc; norm_num at hc)
  have hn : ‖c ^ d‖ = 1 := by rw [norm_pow, hc, one_pow]
  have hud : (c ^ d)⁻¹ / 4 * c ^ d = 1 / 4 := by field_simp
  have hiff : ∀ u : ℂ, u * c ^ d = 1 / 4 ↔ u = (c ^ d)⁻¹ / 4 := by
    intro u
    constructor
    · intro h
      field_simp
      linear_combination 4 * h
    · intro h
      rw [h, hud]
  refine ⟨by rw [hud]; exact Problem.Det80.quarter_root, ?_, ?_⟩
  · intro u hu
    rcases Problem.Det80.roots_modulus _ hu with h | h | h
    · exact Or.inl ((hiff u).1 h)
    · right; left
      rw [norm_mul, hn, mul_one] at h
      exact h
    · right; right
      rw [norm_mul, hn, mul_one] at h
      exact h
  · intro u hu hne
    have h1 := Problem.Det80.least_zero _ hu (fun h => hne ((hiff u).1 h))
    rw [norm_mul, hn, mul_one] at h1
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [norm_div, norm_inv, hn, inv_one, h4]
    linarith

theorem entry_norm_le (w : Turn → ℂ) (hw : ∀ τ, ‖w τ‖ ≤ 1) (x y : Flag) :
    ‖weightedStep w x y‖ ≤ (B x y : ℝ) := by
  simp only [weightedStep, Matrix.of_apply, B]
  split_ifs
  · rw [Nat.cast_one]
    exact hw _
  · simp

/-- Every eigenvalue of a step with phases of modulus at most one has modulus at most four. -/
theorem eigenvalue_norm_le (w : Turn → ℂ) (hw : ∀ τ, ‖w τ‖ ≤ 1) (lam : ℂ) (r : Flag → ℂ) (hr : r ≠ 0)
    (heig : (weightedStep w).mulVec r = lam • r) : ‖lam‖ ≤ 4 := by
  obtain ⟨x0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => ‖r x‖)
    ⟨((vEmpty, 0) : Flag), Finset.mem_univ _⟩
  have hpos : 0 < ‖r x0‖ := by
    obtain ⟨x1, hx1⟩ := Function.ne_iff.1 hr
    exact lt_of_lt_of_le (norm_pos_iff.2 hx1) (hmax x1 (Finset.mem_univ _))
  have h1 := congrFun heig x0
  rw [mulVec_apply_sum, Pi.smul_apply, smul_eq_mul] at h1
  have hrow : ∑ y, (B x0 y : ℝ) = 4 := by
    rw [← Nat.cast_sum, row_sums x0]
    norm_num
  have h2 : ‖lam‖ * ‖r x0‖ ≤ 4 * ‖r x0‖ := by
    calc ‖lam‖ * ‖r x0‖ = ‖∑ y, weightedStep w x0 y * r y‖ := by rw [h1, norm_mul]
      _ ≤ ∑ y, ‖weightedStep w x0 y * r y‖ := norm_sum_le _ _
      _ ≤ ∑ y, (B x0 y : ℝ) * ‖r x0‖ := Finset.sum_le_sum fun y _ => by
          rw [norm_mul]
          exact mul_le_mul (entry_norm_le w hw x0 y) (hmax y (Finset.mem_univ _)) (norm_nonneg _)
            (Nat.cast_nonneg _)
      _ = 4 * ‖r x0‖ := by rw [← Finset.sum_mul, hrow]
  exact le_of_mul_le_mul_right h2 hpos

theorem lines_exist : ∀ D : Finset (Fin 5), 1 ≤ D.card ∧ D.card ≤ 3 →
    ∃ a b b' : Fin 5, a ∈ D ∧ b ∉ D ∧ b' ∉ D ∧ b ≠ b' := by
  decide +kernel

/-- **Phases on the marked lines only give no undamped mode**: if only the steps
along the lines of `D`, `1 ≤ |D| ≤ 3`, carry `c = ±i`, the squares on two lines on the same side and on
two lines on opposite sides carry different phases (`+1`, `−1`) at the same length, so the step has no
eigenvalue of modulus four; every eigenvalue has modulus below four. -/
theorem line_marking_below_four (D : Finset (Fin 5)) (hD : 1 ≤ D.card ∧ D.card ≤ 3) {c : ℂ}
    (hc : c ^ 2 = -1) (hcn : ‖c‖ = 1) (lam : ℂ) (r : Flag → ℂ) (hr : r ≠ 0)
    (heig : (weightedStep fun τ => if τ.1.2 ∈ D then c else 1).mulVec r = lam • r) : ‖lam‖ < 4 := by
  have hw : ∀ τ : Turn, ‖(if τ.1.2 ∈ D then c else 1)‖ = 1 := fun τ => by
    split_ifs
    · exact hcn
    · exact norm_one
  have hle := eigenvalue_norm_le _ (fun τ => (hw τ).le) lam r hr heig
  refine lt_of_le_of_ne hle fun hlam => ?_
  obtain ⟨hr0, -, hform⟩ := common_phase _ hw lam hlam r hr heig
  obtain ⟨a, b, b', ha, hb, hb', hbb⟩ := lines_exist D hD
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have h1 := square_phase hr0 hform hab
  have h2 := square_phase hr0 hform hbb
  simp only [ha, hb, hb', if_true, if_false] at h1 h2
  have h3 : c * 1 * c * 1 = 1 * 1 * 1 * 1 := h1.trans h2.symm
  rw [show c * 1 * c * 1 = c ^ 2 by ring, hc] at h3
  norm_num at h3

end Sectors

/-! ## 9. Common rotations and what keeps a marking -/

section Rotations

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The coefficients of a common rotation: `L_st e_t = e_s`, `L_st e_s = −e_t`, the others to zero. -/
def rotVec (s t : Fin 5) (x : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun a => if a = s.succ then x t.succ else if a = t.succ then -x s.succ else 0

theorem gamma_comm (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) (r : Fin 5) :
    γ s * γ t * γ r - γ r * (γ s * γ t) =
      (2 : ℂ) • ((if r = t then γ s else 0) - (if r = s then γ t else 0)) := by
  by_cases hrt : r = t
  · subst hrt
    have hrs : r ≠ s := Ne.symm hst
    rw [if_pos rfl, if_neg hrs, sub_zero, Matrix.mul_assoc, gamma_sq hγ, Matrix.mul_one,
      ← Matrix.mul_assoc, gamma_anticomm hγ hrs, neg_mul, Matrix.mul_assoc, gamma_sq hγ,
      Matrix.mul_one, sub_neg_eq_add, two_smul]
  · rw [if_neg hrt]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl, zero_sub, ← Matrix.mul_assoc, gamma_sq hγ, Matrix.one_mul, Matrix.mul_assoc,
        gamma_anticomm hγ (Ne.symm hrt), mul_neg, ← Matrix.mul_assoc, gamma_sq hγ, Matrix.one_mul,
        smul_neg, two_smul]
      abel
    · rw [if_neg hrs, sub_zero, smul_zero, sub_eq_zero]
      calc γ s * γ t * γ r = γ s * (γ t * γ r) := Matrix.mul_assoc _ _ _
        _ = γ s * (-(γ r * γ t)) := by rw [gamma_anticomm hγ (Ne.symm hrt)]
        _ = -(γ s * γ r * γ t) := by rw [mul_neg, ← Matrix.mul_assoc]
        _ = -(-(γ r * γ s) * γ t) := by rw [gamma_anticomm hγ (Ne.symm hrs)]
        _ = γ r * (γ s * γ t) := by rw [neg_mul, neg_neg, Matrix.mul_assoc]

end Rotations

/-! ## 10. Real antisymmetric matrices supported on allowed positions, and their dimension -/

section AntiSupp

variable {n : ℕ}

/-- The real antisymmetric `n × n` matrices whose entries vanish off the positions `allowed`. -/
def antiSupp (allowed : Fin n → Fin n → Prop) [DecidableRel allowed] :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {L | Lᵀ = -L ∧ ∀ a b, ¬allowed a b → L a b = 0}
  add_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    refine ⟨by rw [Matrix.transpose_add, hA1, hB1, neg_add], fun a b h => ?_⟩
    rw [Matrix.add_apply, hA2 a b h, hB2 a b h, add_zero]
  zero_mem' := ⟨by simp, fun a b _ => rfl⟩
  smul_mem' := by
    rintro c A ⟨hA1, hA2⟩
    refine ⟨by rw [Matrix.transpose_smul, hA1, smul_neg], fun a b h => ?_⟩
    rw [Matrix.smul_apply, hA2 a b h, smul_zero]

/-- The allowed positions above the diagonal. -/
def upperAllowed (allowed : Fin n → Fin n → Prop) [DecidableRel allowed] : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ allowed p.1 p.2

theorem mem_upperAllowed (allowed : Fin n → Fin n → Prop) [DecidableRel allowed] (a b : Fin n) :
    (a, b) ∈ upperAllowed allowed ↔ a < b ∧ allowed a b := by
  simp [upperAllowed]

/-- The matrix with the given entries above the diagonal, antisymmetric. -/
def antiOf (allowed : Fin n → Fin n → Prop) [DecidableRel allowed]
    (f : upperAllowed allowed → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    if h : (a, b) ∈ upperAllowed allowed then f ⟨(a, b), h⟩
    else if h' : (b, a) ∈ upperAllowed allowed then -f ⟨(b, a), h'⟩ else 0

theorem antiOf_mem (allowed : Fin n → Fin n → Prop) [DecidableRel allowed]
    (hsymm : ∀ a b, allowed a b ↔ allowed b a) (f : upperAllowed allowed → ℝ) :
    antiOf allowed f ∈ antiSupp allowed := by
  refine ⟨?_, fun a b hab => ?_⟩
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, antiOf, Matrix.of_apply]
    by_cases h1 : (b, a) ∈ upperAllowed allowed
    · have h2 : (a, b) ∉ upperAllowed allowed := by
        rw [mem_upperAllowed] at h1 ⊢
        exact fun h => lt_asymm h1.1 h.1
      rw [dif_pos h1, dif_neg h2, dif_pos h1, neg_neg]
    · rw [dif_neg h1]
      by_cases h2 : (a, b) ∈ upperAllowed allowed
      · rw [dif_pos h2, dif_neg h1, dif_pos h2]
      · rw [dif_neg h2, dif_neg h2, dif_neg h1, neg_zero]
  · have h1 : (a, b) ∉ upperAllowed allowed := by
      rw [mem_upperAllowed]
      exact fun h => hab h.2
    have h2 : (b, a) ∉ upperAllowed allowed := by
      rw [mem_upperAllowed]
      exact fun h => hab ((hsymm b a).1 h.2)
    simp only [antiOf, Matrix.of_apply, dif_neg h1, dif_neg h2]

/-- **The dimension of the antisymmetric matrices on allowed positions** is the number of allowed
positions above the diagonal. -/
def antiSuppEquiv (allowed : Fin n → Fin n → Prop) [DecidableRel allowed]
    (hsymm : ∀ a b, allowed a b ↔ allowed b a) :
    antiSupp allowed ≃ₗ[ℝ] (upperAllowed allowed → ℝ) where
  toFun L p := L.1 p.1.1 p.1.2
  invFun f := ⟨antiOf allowed f, antiOf_mem allowed hsymm f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv L := by
    obtain ⟨L, hL1, hL2⟩ := L
    apply Subtype.ext
    ext a b
    simp only [antiOf, Matrix.of_apply]
    have hs : ∀ i j, L j i = -L i j := fun i j => by
      have h := congrFun (congrFun hL1 i) j
      rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
    by_cases h1 : (a, b) ∈ upperAllowed allowed
    · rw [dif_pos h1]
    · rw [dif_neg h1]
      by_cases h2 : (b, a) ∈ upperAllowed allowed
      · rw [dif_pos h2, hs b a]
      · rw [dif_neg h2]
        rw [mem_upperAllowed] at h1 h2
        by_cases hab : allowed a b
        · rcases lt_trichotomy a b with h | h | h
          · exact absurd ⟨h, hab⟩ h1
          · subst h
            have := hs a a
            linarith
          · exact absurd ⟨h, (hsymm a b).1 hab⟩ h2
        · exact (hL2 a b hab).symm
  right_inv f := by
    funext p
    obtain ⟨⟨a, b⟩, hp⟩ := p
    show antiOf allowed f a b = f ⟨(a, b), hp⟩
    simp only [antiOf, Matrix.of_apply, dif_pos hp]

theorem finrank_antiSupp (allowed : Fin n → Fin n → Prop) [DecidableRel allowed]
    (hsymm : ∀ a b, allowed a b ↔ allowed b a) :
    Module.finrank ℝ (antiSupp allowed) = (upperAllowed allowed).card := by
  rw [(antiSuppEquiv allowed hsymm).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- **The common rotations: `R₀ = 𝔰𝔬(5)`, `dim R₀ = 10`**: the real antisymmetric matrices on
the six directions that fix `e₀` have dimension ten. -/
theorem finrank_R0 : Module.finrank ℝ (antiSupp (n := 6) fun a b => a ≠ 0 ∧ b ≠ 0) = 10 := by
  rw [finrank_antiSupp _ (fun a b => And.comm)]
  decide +kernel

/-- **What keeps a marking**: the real antisymmetric matrices that keep both blocks of a part
`D` of dimension `k`, `𝔨_D = 𝔰𝔬(6 − k) ⊕ 𝔰𝔬(k)`, have dimension `k(k−1)/2 + (6−k)(5−k)/2`:
`15, 10, 7, 6` for `d = 0, 1, 2, 3`. -/
theorem finrank_kD (D : Finset (Fin 6)) :
    Module.finrank ℝ (antiSupp (n := 6) fun a b => (a ∈ D ↔ b ∈ D)) =
      D.card * (D.card - 1) / 2 + (6 - D.card) * (5 - D.card) / 2 := by
  rw [finrank_antiSupp _ (fun a b => Iff.comm)]
  revert D
  decide +kernel

theorem kD_values : (0 * (0 - 1) / 2 + (6 - 0) * (5 - 0) / 2 : ℕ) = 15 ∧
    (1 * (1 - 1) / 2 + (6 - 1) * (5 - 1) / 2 : ℕ) = 10 ∧
    (2 * (2 - 1) / 2 + (6 - 2) * (5 - 2) / 2 : ℕ) = 7 ∧
    (3 * (3 - 1) / 2 + (6 - 3) * (5 - 3) / 2 : ℕ) = 6 := by
  decide

/-- The real form of a part: `G_D = diag(1 − 2[a ∈ D])`. -/
def formMat (D : Finset (Fin 6)) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal fun a => if a ∈ D then -1 else 1

/-- A real generator that commutes with the marking `q_D` (`c ≠ 1`) and keeps the form `G_D`
is antisymmetric in each block and zero between the blocks. -/
theorem kD_iff (D : Finset (Fin 6)) {c : ℂ} (hc1 : c ≠ 1) (L : Matrix (Fin 6) (Fin 6) ℝ) :
    (Lᵀ * formMat D + formMat D * L = 0 ∧
      L.map (fun x : ℝ => (x : ℂ)) * marking (Problem.Charges.PD D) c =
        marking (Problem.Charges.PD D) c * L.map (fun x : ℝ => (x : ℂ))) ↔
      L ∈ antiSupp (n := 6) fun a b => (a ∈ D ↔ b ∈ D) := by
  have hcomm : L.map (fun x : ℝ => (x : ℂ)) * marking (Problem.Charges.PD D) c =
      marking (Problem.Charges.PD D) c * L.map (fun x : ℝ => (x : ℂ)) ↔
      ∀ a b, ¬(a ∈ D ↔ b ∈ D) → L a b = 0 := by
    rw [marking_PD]
    constructor
    · intro h a b hab
      have h1 := congrFun (congrFun h a) b
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply] at h1
      by_cases ha : a ∈ D
      · have hb : b ∉ D := fun hb => hab ⟨fun _ => hb, fun _ => ha⟩
        rw [if_neg hb, if_pos ha, mul_one] at h1
        have h2 : (L a b : ℂ) * (1 - c) = 0 := by linear_combination h1
        have h3 := (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 (Ne.symm hc1))
        exact_mod_cast h3
      · have hb : b ∈ D := by
          by_contra hb
          exact hab ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        rw [if_pos hb, if_neg ha, one_mul] at h1
        have h2 : (L a b : ℂ) * (c - 1) = 0 := by linear_combination h1
        have h3 := (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hc1)
        exact_mod_cast h3
    · intro h
      ext a b
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
      by_cases hab : (a ∈ D ↔ b ∈ D)
      · by_cases ha : a ∈ D
        · rw [if_pos (hab.1 ha), if_pos ha, mul_comm]
        · rw [if_neg (fun hb => ha (hab.2 hb)), if_neg ha, mul_comm]
      · rw [h a b hab]
        simp
  rw [hcomm]
  constructor
  · rintro ⟨hform, hzero⟩
    refine ⟨?_, hzero⟩
    ext a b
    have h1 := congrFun (congrFun hform a) b
    simp only [formMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.zero_apply] at h1
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    by_cases hab : (a ∈ D ↔ b ∈ D)
    · by_cases ha : a ∈ D
      · rw [if_pos (hab.1 ha), if_pos ha] at h1
        linarith
      · rw [if_neg (fun hb => ha (hab.2 hb)), if_neg ha] at h1
        linarith
    · rw [hzero a b hab, hzero b a (fun h => hab h.symm), neg_zero]
  · rintro ⟨hanti, hzero⟩
    refine ⟨?_, hzero⟩
    ext a b
    simp only [formMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.zero_apply]
    have hs : L b a = -L a b := by
      have h := congrFun (congrFun hanti a) b
      rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
    by_cases hab : (a ∈ D ↔ b ∈ D)
    · by_cases ha : a ∈ D
      · rw [if_pos (hab.1 ha), if_pos ha, hs]
        ring
      · rw [if_neg (fun hb => ha (hab.2 hb)), if_neg ha, hs]
        ring
    · rw [hzero a b hab, hzero b a (fun h => hab h.symm)]
      ring

/-- **The centre of `𝔰𝔬(p)` is zero for `p ≥ 3`**: an antisymmetric matrix that commutes
with every antisymmetric matrix vanishes (the rotation in the plane `(b, c)`, `c ∉ {a, b}`, reverses the
entry `ab`). -/
theorem centre_so {p : ℕ} (hp : 3 ≤ p) (Z : Matrix (Fin p) (Fin p) ℝ) (hZ : Zᵀ = -Z)
    (hcomm : ∀ A : Matrix (Fin p) (Fin p) ℝ, Aᵀ = -A → Z * A = A * Z) : Z = 0 := by
  have hs : ∀ i j, Z j i = -Z i j := fun i j => by
    have h := congrFun (congrFun hZ i) j
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  have hoff : ∀ a b : Fin p, a ≠ b → Z a b = 0 := by
    intro a b hab
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin p, c ≠ a ∧ c ≠ b := by
      by_contra hcon
      push_neg at hcon
      have hsub : (Finset.univ : Finset (Fin p)) ⊆ {a, b} := by
        intro x _
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr (hcon x hxa)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : ({a, b} : Finset (Fin p)).card ≤ 2 :=
        (Finset.card_insert_le a {b}).trans (by rw [Finset.card_singleton])
      omega
    set A : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j =>
      (if i = b ∧ j = c then 1 else 0) - (if i = c ∧ j = b then 1 else 0) with hAdef
    have hA : Aᵀ = -A := by
      ext i j
      simp only [hAdef, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      by_cases hi : i = b <;> by_cases hj : j = c <;> by_cases hi' : i = c <;> by_cases hj' : j = b <;>
        simp [hi, hj, hi', hj', hcb, Ne.symm hcb]
    have h := congrFun (congrFun (hcomm A hA) a) c
    simp only [Matrix.mul_apply] at h
    have e1 : ∑ k, Z a k * A k c = Z a b := by
      rw [Finset.sum_eq_single b]
      · simp [hAdef, Ne.symm hcb]
      · intro k _ hk
        simp [hAdef, hk, hcb]
      · intro h0
        exact absurd (Finset.mem_univ b) h0
    have e2 : ∑ k, A a k * Z k c = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [hAdef, hab, Ne.symm hca]
    rw [e1, e2] at h
    exact h
  ext a b
  by_cases hab : a = b
  · subst hab
    have := hs a a
    rw [Matrix.zero_apply]
    linarith
  · rw [hoff a b hab, Matrix.zero_apply]

/-- `𝔰𝔬(2)` is commutative: its centre is all of it. -/
theorem centre_so_two (Z A : Matrix (Fin 2) (Fin 2) ℝ) (hZ : Zᵀ = -Z) (hA : Aᵀ = -A) : Z * A = A * Z := by
  have hz : ∀ i j, Z j i = -Z i j := fun i j => by
    have h := congrFun (congrFun hZ i) j
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  have ha : ∀ i j, A j i = -A i j := fun i j => by
    have h := congrFun (congrFun hA i) j
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  have hz0 : Z 0 0 = 0 := by linarith [hz 0 0]
  have hz1 : Z 1 1 = 0 := by linarith [hz 1 1]
  have ha0 : A 0 0 = 0 := by linarith [ha 0 0]
  have ha1 : A 1 1 = 0 := by linarith [ha 1 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hz0, hz1, ha0, ha1, hz 0 1, ha 0 1] <;> ring

end AntiSupp

/-! ## 11. The relative rotations that keep a turn: `𝔩 = R₁ ⊕ R₂ ⊕ R₃`, multiplicities `3, 1, 8`

The five lines are ordered `h = 0`, `k = 1`, `C = {2, 3, 4}` (any other naming is a
relabelling). A relative rotation is an anti-Hermitian `5 × 5` matrix. -/

section Algebras

/-- The matrix unit `E_ab`. -/
def Eu (a b : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

/-- `𝔩`: the traceless relative rotations that keep the plane `V_hk` (hence also `V_C`). -/
def InL (Z : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  Zᴴ = -Z ∧ Z.trace = 0 ∧ ∀ a b : Fin 5, ((a : ℕ) < 2 ↔ ¬(b : ℕ) < 2) → Z a b = 0

/-- `𝔥`: those that also fix `ε_h`. -/
def InH (Z : Matrix (Fin 5) (Fin 5) ℂ) : Prop := InL Z ∧ ∀ a, Z a 0 = 0

/-- `𝔠 ⊂ 𝔥`: those that also fix `ε_k`. -/
def InC (Z : Matrix (Fin 5) (Fin 5) ℂ) : Prop := InH Z ∧ ∀ a, Z a 1 = 0

/-- `⟨X, Y⟩ = Re Tr(Xᴴ Y)`. -/
def ip (X Y : Matrix (Fin 5) (Fin 5) ℂ) : ℝ := (Xᴴ * Y).trace.re

/-- The general element of `𝔩` in twelve real coordinates. -/
def lComb (v : Fin 12 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![((4 * v 2 : ℝ) : ℂ) * Complex.I, -(v 0 : ℂ) + (v 1 : ℂ) * Complex.I, 0, 0, 0;
    (v 0 : ℂ) + (v 1 : ℂ) * Complex.I, ((-v 2 + v 3 : ℝ) : ℂ) * Complex.I, 0, 0, 0;
    0, 0, ((-v 2 - v 3 / 3 + v 4 : ℝ) : ℂ) * Complex.I, (v 6 : ℂ) + (v 7 : ℂ) * Complex.I,
      (v 8 : ℂ) + (v 9 : ℂ) * Complex.I;
    0, 0, -(v 6 : ℂ) + (v 7 : ℂ) * Complex.I, ((-v 2 - v 3 / 3 - v 4 + v 5 : ℝ) : ℂ) * Complex.I,
      (v 10 : ℂ) + (v 11 : ℂ) * Complex.I;
    0, 0, -(v 8 : ℂ) + (v 9 : ℂ) * Complex.I, -(v 10 : ℂ) + (v 11 : ℂ) * Complex.I,
      ((-v 2 - v 3 / 3 - v 5 : ℝ) : ℂ) * Complex.I]

/-- The coordinates as a linear map. -/
def lCombₗ : (Fin 12 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℂ where
  toFun := lComb
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lComb] <;> push_cast <;> ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lComb, Complex.real_smul] <;> push_cast <;> ring

theorem lCombₗ_apply (v : Fin 12 → ℝ) : lCombₗ v = lComb v := rfl

/-- **The basis of `R₁`**: `E_kh − E_hk`, `i(E_hk + E_kh)`,
`i diag(4, −1, −1, −1, −1)`; and `Z_Q = i diag(0, 1, −⅓, −⅓, −⅓)`. -/
theorem lComb_named :
    lComb (Pi.single 0 1) = Eu 1 0 - Eu 0 1 ∧
      lComb (Pi.single 1 1) = Complex.I • (Eu 0 1 + Eu 1 0) ∧
      lComb (Pi.single 2 1) = Complex.I • Matrix.diagonal ![4, -1, -1, -1, -1] ∧
      lComb (Pi.single 3 1) = Complex.I • Matrix.diagonal ![0, 1, -1 / 3, -1 / 3, -1 / 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [lComb, Eu, Pi.single_apply, Matrix.diagonal_apply] <;> push_cast <;> ring

theorem InL_lComb (v : Fin 12 → ℝ) : InL (lComb v) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lComb, Complex.ext_iff, Complex.star_def] <;> ring
  · simp [lComb, Matrix.trace, Fin.sum_univ_five]
    push_cast
    ring
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;> simp [lComb]

theorem lComb_injective : Function.Injective lCombₗ := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [lCombₗ_apply] at hv
  have e : ∀ a b : Fin 5, lComb v a b = 0 := fun a b => by rw [hv]; rfl
  have r01 := congrArg Complex.re (e 0 1)
  have m01 := congrArg Complex.im (e 0 1)
  have m00 := congrArg Complex.im (e 0 0)
  have m11 := congrArg Complex.im (e 1 1)
  have m22 := congrArg Complex.im (e 2 2)
  have m33 := congrArg Complex.im (e 3 3)
  have r23 := congrArg Complex.re (e 2 3)
  have m23 := congrArg Complex.im (e 2 3)
  have r24 := congrArg Complex.re (e 2 4)
  have m24 := congrArg Complex.im (e 2 4)
  have r34 := congrArg Complex.re (e 3 4)
  have m34 := congrArg Complex.im (e 3 4)
  simp [lComb] at r01 m01 m00 m11 m22 m33 r23 m23 r24 m24 r34 m34
  funext i
  fin_cases i <;> simp <;> linarith

/-- The facts of an element of `𝔩`, entry by entry. -/
theorem InL_entries {Z : Matrix (Fin 5) (Fin 5) ℂ} (hZ : InL Z) :
    (∀ a b, (Z b a).re = -(Z a b).re ∧ (Z b a).im = (Z a b).im) ∧
      (Z 0 0).im + (Z 1 1).im + (Z 2 2).im + (Z 3 3).im + (Z 4 4).im = 0 := by
  obtain ⟨hH, htr, -⟩ := hZ
  have hab : ∀ a b, (Z b a).re = -(Z a b).re ∧ (Z b a).im = (Z a b).im := by
    intro a b
    have h := congrFun (congrFun hH a) b
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h1
    rw [Complex.star_def, Complex.conj_im, Complex.neg_im] at h2
    exact ⟨h1, by linarith⟩
  refine ⟨hab, ?_⟩
  have h := congrArg Complex.im htr
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five, Complex.add_im, Complex.zero_im] at h
  exact h

/-- The coordinates of an element of `𝔩`. -/
def lCoef (Z : Matrix (Fin 5) (Fin 5) ℂ) : Fin 12 → ℝ :=
  ![-(Z 0 1).re, (Z 0 1).im, (Z 0 0).im / 4, (Z 1 1).im + (Z 0 0).im / 4,
    (Z 2 2).im + (Z 0 0).im / 4 + ((Z 1 1).im + (Z 0 0).im / 4) / 3,
    (Z 3 3).im + (Z 2 2).im + 2 * ((Z 0 0).im / 4 + ((Z 1 1).im + (Z 0 0).im / 4) / 3),
    (Z 2 3).re, (Z 2 3).im, (Z 2 4).re, (Z 2 4).im, (Z 3 4).re, (Z 3 4).im]

/-- **Every element of `𝔩` is in the coordinates**. -/
theorem lComb_lCoef {Z : Matrix (Fin 5) (Fin 5) ℂ} (hZ : InL Z) : lComb (lCoef Z) = Z := by
  obtain ⟨hab, htr⟩ := InL_entries hZ
  have hz := hZ.2.2
  have hre : ∀ a, (Z a a).re = 0 := fun a => by
    have := (hab a a).1
    linarith
  have z02 : Z 0 2 = 0 := hz 0 2 (by decide)
  have z03 : Z 0 3 = 0 := hz 0 3 (by decide)
  have z04 : Z 0 4 = 0 := hz 0 4 (by decide)
  have z12 : Z 1 2 = 0 := hz 1 2 (by decide)
  have z13 : Z 1 3 = 0 := hz 1 3 (by decide)
  have z14 : Z 1 4 = 0 := hz 1 4 (by decide)
  have z20 : Z 2 0 = 0 := hz 2 0 (by decide)
  have z21 : Z 2 1 = 0 := hz 2 1 (by decide)
  have z30 : Z 3 0 = 0 := hz 3 0 (by decide)
  have z31 : Z 3 1 = 0 := hz 3 1 (by decide)
  have z40 : Z 4 0 = 0 := hz 4 0 (by decide)
  have z41 : Z 4 1 = 0 := hz 4 1 (by decide)
  have h01 := hab 0 1
  have h23 := hab 2 3
  have h24 := hab 2 4
  have h34 := hab 3 4
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [lComb, lCoef, z02, z03, z04, z12, z13, z14, z20, z21, z30, z31, z40, z41] <;>
    linarith [hre 0, hre 1, hre 2, hre 3, hre 4, h01.1, h01.2, h23.1, h23.2, h24.1, h24.2, h34.1,
      h34.2, htr]

theorem InL_iff (Z : Matrix (Fin 5) (Fin 5) ℂ) : InL Z ↔ Z ∈ LinearMap.range lCombₗ := by
  constructor
  · intro hZ
    exact ⟨lCoef Z, lComb_lCoef hZ⟩
  · rintro ⟨v, rfl⟩
    exact InL_lComb v

/-- **`dim 𝔩 = 12`**. -/
theorem finrank_l : Module.finrank ℝ (LinearMap.range lCombₗ) = 12 := by
  rw [LinearMap.finrank_range_of_inj lComb_injective, Module.finrank_fin_fun]

theorem ip_eq_sum (X Y : Matrix (Fin 5) (Fin 5) ℂ) :
    ip X Y = ∑ i, ∑ k, ((X k i).re * (Y k i).re + (X k i).im * (Y k i).im) := by
  unfold ip
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `⟨lComb v, lComb w⟩`: the coordinates are orthogonal but for the three diagonal ones of `C`. -/
theorem ip_lComb (v w : Fin 12 → ℝ) :
    ip (lComb v) (lComb w) =
      2 * (v 0 * w 0 + v 1 * w 1) + 16 * v 2 * w 2 + (-v 2 + v 3) * (-w 2 + w 3) +
        (-v 2 - v 3 / 3 + v 4) * (-w 2 - w 3 / 3 + w 4) +
        (-v 2 - v 3 / 3 - v 4 + v 5) * (-w 2 - w 3 / 3 - w 4 + w 5) +
        (-v 2 - v 3 / 3 - v 5) * (-w 2 - w 3 / 3 - w 5) +
        2 * (v 6 * w 6 + v 7 * w 7 + v 8 * w 8 + v 9 * w 9 + v 10 * w 10 + v 11 * w 11) := by
  rw [ip_eq_sum]
  simp [Fin.sum_univ_five, lComb, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

/-- The embeddings of the coordinates of `R₁`, `R₂`, `R₃`. -/
def emb1 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ) where
  toFun w := ![w 0, w 1, w 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

def emb2 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ) where
  toFun w := ![0, 0, 0, w 0, 0, 0, 0, 0, 0, 0, 0, 0]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

def emb3 : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ) where
  toFun w := ![0, 0, 0, 0, w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

theorem emb1_injective : Function.Injective emb1 := by
  intro a b h
  funext i
  fin_cases i
  · simpa [emb1] using congrFun h 0
  · simpa [emb1] using congrFun h 1
  · simpa [emb1] using congrFun h 2

theorem emb2_injective : Function.Injective emb2 := by
  intro a b h
  funext i
  fin_cases i
  simpa [emb2] using congrFun h 3

theorem emb3_injective : Function.Injective emb3 := by
  intro a b h
  funext i
  fin_cases i
  · simpa [emb3] using congrFun h 4
  · simpa [emb3] using congrFun h 5
  · simpa [emb3] using congrFun h 6
  · simpa [emb3] using congrFun h 7
  · simpa [emb3] using congrFun h 8
  · simpa [emb3] using congrFun h 9
  · simpa [emb3] using congrFun h 10
  · simpa [emb3] using congrFun h 11

/-- `R₁`, `R₂`, `R₃` as the spans. -/
def R1 : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) := LinearMap.range (lCombₗ ∘ₗ emb1)
def R2 : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) := LinearMap.range (lCombₗ ∘ₗ emb2)
def R3 : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) := LinearMap.range (lCombₗ ∘ₗ emb3)

/-- **The multiplicities: `(dim R₁, dim R₂, dim R₃) = (3, 1, 8)`**. -/
theorem finrank_R : Module.finrank ℝ R1 = 3 ∧ Module.finrank ℝ R2 = 1 ∧ Module.finrank ℝ R3 = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [R1, LinearMap.finrank_range_of_inj (fun a b h => emb1_injective (lComb_injective h)),
      Module.finrank_fin_fun]
  · rw [R2, LinearMap.finrank_range_of_inj (fun a b h => emb2_injective (lComb_injective h)),
      Module.finrank_fin_fun]
  · rw [R3, LinearMap.finrank_range_of_inj (fun a b h => emb3_injective (lComb_injective h)),
      Module.finrank_fin_fun]

/-- **`R₃ = 𝔠 = 𝔰𝔲(V_C)`**: the elements of `𝔩` that fix `ε_h` and `ε_k`. -/
theorem R3_eq (Z : Matrix (Fin 5) (Fin 5) ℂ) : InC Z ↔ Z ∈ R3 := by
  constructor
  · rintro ⟨⟨hL, h0⟩, h1⟩
    refine ⟨![lCoef Z 4, lCoef Z 5, lCoef Z 6, lCoef Z 7, lCoef Z 8, lCoef Z 9, lCoef Z 10, lCoef Z 11], ?_⟩
    rw [LinearMap.comp_apply, lCombₗ_apply]
    conv_rhs => rw [← lComb_lCoef hL]
    have e00 := h0 0
    have e01 := h1 0
    have e11 := h1 1
    congr 1
    funext i
    fin_cases i <;> simp [emb3, lCoef, e00, e01, e11]
  · rintro ⟨w, rfl⟩
    rw [LinearMap.comp_apply, lCombₗ_apply]
    refine ⟨⟨InL_lComb _, fun a => ?_⟩, fun a => ?_⟩ <;> fin_cases a <;> simp [lComb, emb3]

/-- **`R₂ = 𝔥 ⊖ 𝔠 = ℝ Z_Q`**. -/
theorem R2_eq (Z : Matrix (Fin 5) (Fin 5) ℂ) : (InH Z ∧ ∀ W, InC W → ip Z W = 0) ↔ Z ∈ R2 := by
  constructor
  · rintro ⟨⟨hL, h0⟩, hperp⟩
    have hZ := lComb_lCoef hL
    have e10 := h0 1
    have e00 := h0 0
    have f01 : (Z 0 1).re = 0 ∧ (Z 0 1).im = 0 := by
      have h := (InL_entries hL).1 1 0
      rw [e10] at h
      simpa using h
    have hc : ∀ j : Fin 8, ip (lComb (lCoef Z)) (lComb (emb3 (Pi.single j 1))) = 0 := by
      intro j
      rw [hZ]
      apply hperp
      rw [R3_eq]
      exact ⟨Pi.single j 1, rfl⟩
    have hc0 := hc 0
    have hc1 := hc 1
    have hc2 := hc 2
    have hc3 := hc 3
    have hc4 := hc 4
    have hc5 := hc 5
    have hc6 := hc 6
    have hc7 := hc 7
    simp only [ip_lComb] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
    simp [emb3, lCoef, Pi.single_apply, e00, f01.1, f01.2] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
    refine ⟨![lCoef Z 3], ?_⟩
    rw [LinearMap.comp_apply, lCombₗ_apply]
    conv_rhs => rw [← hZ]
    congr 1
    funext i
    fin_cases i <;> simp [emb2, lCoef, e00, f01.1, f01.2] <;> linarith
  · rintro ⟨w, rfl⟩
    rw [LinearMap.comp_apply, lCombₗ_apply]
    refine ⟨⟨InL_lComb _, fun a => ?_⟩, fun W hW => ?_⟩
    · fin_cases a <;> simp [lComb, emb2]
    · obtain ⟨u, rfl⟩ := (R3_eq W).1 hW
      rw [LinearMap.comp_apply, lCombₗ_apply, ip_lComb]
      simp [emb2, emb3]
      ring

/-- **`R₁ = 𝔩 ⊖ 𝔥`**: orthogonality to `R₃` makes the `C` block scalar,
orthogonality to `Z_Q` sets it equal to the `kk` entry, tracelessness sets the `hh` entry to `−4` times
it. -/
theorem R1_eq (Z : Matrix (Fin 5) (Fin 5) ℂ) : (InL Z ∧ ∀ W, InH W → ip Z W = 0) ↔ Z ∈ R1 := by
  constructor
  · rintro ⟨hL, hperp⟩
    have hZ := lComb_lCoef hL
    have hH : ∀ j : Fin 9, ip (lComb (lCoef Z))
        (lComb ![0, 0, 0, (Pi.single j (1 : ℝ) : Fin 9 → ℝ) 0, (Pi.single j (1 : ℝ) : Fin 9 → ℝ) 1,
          (Pi.single j (1 : ℝ) : Fin 9 → ℝ) 2, (Pi.single j (1 : ℝ) : Fin 9 → ℝ) 3,
          (Pi.single j (1 : ℝ) : Fin 9 → ℝ) 4, (Pi.single j (1 : ℝ) : Fin 9 → ℝ) 5,
          (Pi.single j (1 : ℝ) : Fin 9 → ℝ) 6, (Pi.single j (1 : ℝ) : Fin 9 → ℝ) 7,
          (Pi.single j (1 : ℝ) : Fin 9 → ℝ) 8]) = 0 := by
      intro j
      rw [hZ]
      apply hperp
      refine ⟨InL_lComb _, fun a => ?_⟩
      fin_cases a <;> simp [lComb]
    have h0 := hH 0
    have h1 := hH 1
    have h2 := hH 2
    have h3 := hH 3
    have h4 := hH 4
    have h5 := hH 5
    have h6 := hH 6
    have h7 := hH 7
    have h8 := hH 8
    simp only [ip_lComb] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    simp [lCoef, Pi.single_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨![lCoef Z 0, lCoef Z 1, lCoef Z 2], ?_⟩
    rw [LinearMap.comp_apply, lCombₗ_apply]
    conv_rhs => rw [← hZ]
    congr 1
    funext i
    fin_cases i <;> simp [emb1, lCoef] <;> linarith
  · rintro ⟨w, rfl⟩
    rw [LinearMap.comp_apply, lCombₗ_apply]
    refine ⟨InL_lComb _, fun W hW => ?_⟩
    obtain ⟨hWL, hW0⟩ := hW
    have hWe := lComb_lCoef hWL
    rw [← hWe, ip_lComb]
    have e10 := hW0 1
    have e00 := hW0 0
    have f01 : (W 0 1).re = 0 ∧ (W 0 1).im = 0 := by
      have h := (InL_entries hWL).1 1 0
      rw [e10] at h
      simpa using h
    simp [emb1, lCoef, e00, f01.1, f01.2]
    ring

/-- **`𝔩 = R₁ ⊕ R₂ ⊕ R₃` orthogonally**. -/
theorem R_orthogonal (u : Fin 3 → ℝ) (t : Fin 1 → ℝ) (w : Fin 8 → ℝ) :
    ip (lComb (emb1 u)) (lComb (emb2 t)) = 0 ∧ ip (lComb (emb1 u)) (lComb (emb3 w)) = 0 ∧
      ip (lComb (emb2 t)) (lComb (emb3 w)) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [ip_lComb] <;> simp [emb1, emb2, emb3] <;> ring

theorem l_sum (v : Fin 12 → ℝ) :
    v = emb1 ![v 0, v 1, v 2] + emb2 ![v 3] + emb3 ![v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11] := by
  funext i
  fin_cases i <;> simp [emb1, emb2, emb3]

/-- **Every nonzero element of `R₁` changes `ε_h`**. -/
theorem R1_changes_h (u : Fin 3 → ℝ) (h : ∀ a, lComb (emb1 u) a 0 = 0) : u = 0 := by
  have a0 : u 0 = 0 := by
    have := congrArg Complex.re (h 1)
    simpa [lComb, emb1] using this
  have a1 : u 1 = 0 := by
    have := congrArg Complex.im (h 1)
    simpa [lComb, emb1] using this
  have a2 : u 2 = 0 := by
    have := congrArg Complex.im (h 0)
    simpa [lComb, emb1] using this
  funext i
  fin_cases i <;> simp [a0, a1, a2]

/-- The charge on the lines: `Q = diag(0, 1, −⅓, −⅓, −⅓)`. -/
def Qline : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![0, 1, -1 / 3, -1 / 3, -1 / 3]

/-- **The charges of the three generators of `R₁`**: the commutator with the charge
has the eigenvalues `+1`, `−1`, `0` on `E_kh`, `E_hk` and the diagonal generator. -/
theorem charge_commutator :
    Qline * Eu 1 0 - Eu 1 0 * Qline = Eu 1 0 ∧ Qline * Eu 0 1 - Eu 0 1 * Qline = -Eu 0 1 ∧
      Qline * Matrix.diagonal ![4, -1, -1, -1, -1] - Matrix.diagonal ![4, -1, -1, -1, -1] * Qline = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Qline, Eu, Matrix.mul_apply, Fin.sum_univ_five, Matrix.diagonal_apply]

/-- `Z_Q = i Q`. -/
theorem ZQ_eq : lComb (emb2 ![1]) = Complex.I • Qline := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lComb, emb2, Qline, Matrix.diagonal_apply] <;> push_cast <;> ring

/-- `Y₀ = diag(½, ½, −⅓, −⅓, −⅓)`. -/
def Y0 : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![1 / 2, 1 / 2, -1 / 3, -1 / 3, -1 / 3]

/-- **The decomposition of `𝔩`**: for `Z ∈ 𝔩` with `iα = Tr(Z|V_hk)`,
`Z − iα Y₀` has traceless blocks on `V_hk` and on `V_C`. -/
theorem l_blocks {Z : Matrix (Fin 5) (Fin 5) ℂ} (hZ : InL Z) :
    (Z - (Z 0 0 + Z 1 1) • Y0) 0 0 + (Z - (Z 0 0 + Z 1 1) • Y0) 1 1 = 0 ∧
      (Z - (Z 0 0 + Z 1 1) • Y0) 2 2 + (Z - (Z 0 0 + Z 1 1) • Y0) 3 3 +
        (Z - (Z 0 0 + Z 1 1) • Y0) 4 4 = 0 := by
  have htr := hZ.2.1
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five] at htr
  constructor
  · simp [Y0, Matrix.diagonal_apply]
    ring
  · simp [Y0, Matrix.diagonal_apply]
    linear_combination htr

theorem Eu_transpose (s t : Fin 5) : (Eu s t)ᵀ = Eu t s := by
  ext a b
  simp only [Eu, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : b = s <;> by_cases h2 : a = t <;> simp [h1, h2]

/-- The entries of `Z (E_st − E_ts) + (E_st − E_ts) Zᵀ`. -/
theorem wedge_entry (Z : Matrix (Fin 5) (Fin 5) ℂ) (s t r q : Fin 5) :
    (Z * (Eu s t - Eu t s) + (Eu s t - Eu t s) * Zᵀ) r q =
      ((if q = t then Z r s else 0) - (if q = s then Z r t else 0)) +
        ((if r = s then Z q t else 0) - (if r = t then Z q s else 0)) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Eu, Matrix.of_apply,
    Matrix.transpose_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · by_cases hq : q = t
      · simp [hq]
      · simp [hq]
    · by_cases hq : q = s
      · simp [hq]
      · simp [hq]
  · congr 1
    · by_cases hr : r = s
      · simp [hr]
      · simp [hr]
    · by_cases hr : r = t
      · simp [hr]
      · simp [hr]

/-- **The faithful action on `Λ²ℂ⁵`**: writing `ε_s ∧ ε_t` as the antisymmetric
matrix `E_st − E_ts`, a relative rotation acts by `A ↦ Z A + A Zᵀ`; if it kills every such `A`, it is
zero: the off-diagonal entries are read by changing one factor, the sums `Z_ss + Z_tt` by keeping both,
and if all such sums vanish then every `Z_ss = 0`. -/
theorem wedge_faithful (Z : Matrix (Fin 5) (Fin 5) ℂ)
    (h : ∀ A : Matrix (Fin 5) (Fin 5) ℂ, Aᵀ = -A → Z * A + A * Zᵀ = 0) : Z = 0 := by
  have hA : ∀ s t : Fin 5, (Eu s t - Eu t s)ᵀ = -(Eu s t - Eu t s) := fun s t => by
    rw [Matrix.transpose_sub, Eu_transpose, Eu_transpose, neg_sub]
  have hzero : ∀ s t r q : Fin 5,
      ((if q = t then Z r s else 0) - (if q = s then Z r t else 0)) +
        ((if r = s then Z q t else 0) - (if r = t then Z q s else 0)) = 0 := by
    intro s t r q
    rw [← wedge_entry, h _ (hA s t)]
    rfl
  have hoff : ∀ r s : Fin 5, r ≠ s → Z r s = 0 := by
    intro r s hrs
    obtain ⟨t, htr, hts⟩ : ∃ t : Fin 5, t ≠ r ∧ t ≠ s := by
      revert r s
      decide
    have h1 := hzero s t r t
    rw [if_pos rfl, if_neg hts, if_neg hrs, if_neg (Ne.symm htr)] at h1
    simpa using h1
  have hdiag2 : ∀ s t : Fin 5, s ≠ t → Z s s + Z t t = 0 := by
    intro s t hst
    have h1 := hzero s t s t
    rw [if_pos rfl, if_neg (Ne.symm hst), if_pos rfl, if_neg hst] at h1
    simpa using h1
  ext i j
  by_cases hij : i = j
  · subst hij
    obtain ⟨a, b, hai, hbi, hab⟩ : ∃ a b : Fin 5, a ≠ i ∧ b ≠ i ∧ a ≠ b := by
      revert i
      decide
    have h1 := hdiag2 i a (Ne.symm hai)
    have h2 := hdiag2 i b (Ne.symm hbi)
    have h3 := hdiag2 a b hab
    rw [Matrix.zero_apply]
    linear_combination (h1 + h2 - h3) / 2
  · rw [hoff i j hij, Matrix.zero_apply]

/-- The Hodge map of `ℂ³`: `ε_a ↦ ε_b ∧ ε_c` for `(a, b, c)` cyclic. -/
def hodge3 (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, v 2, -v 1; -v 2, 0, v 0; v 1, -v 0, 0]

/-- **`Λ² V_C = 3̄`**: on `Λ²ℂ³` a matrix `Z` acts as `(Tr Z) − Zᵀ` in the Hodge basis;
for a traceless anti-Hermitian `Z` this is `Z̄`, the conjugate representation. The top power is a
singlet: `Tr Z = 0`. -/
theorem wedge_two_three (Z : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    Z * hodge3 v + hodge3 v * Zᵀ = hodge3 (Z.trace • v - Zᵀ *ᵥ v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodge3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace, Matrix.mulVec, Matrix.vecMul,
      dotProduct, Matrix.transpose_apply] <;> ring

end Algebras

/-! ## 12. The charge on the pair -/

section Charge

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The ordered product `γ_S` of the generators along a list of lines. -/
def gprod (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (l : List (Fin 5)) : Matrix (Fin 4) (Fin 4) ℂ :=
  (l.map γ).prod

/-- Conjugating an ordered product of different lines by `γ_s` multiplies it by `(−1)^{length}`,
or by `(−1)^{length + 1}` when `s` is among the lines. -/
theorem gamma_conj_gprod (hγ : IsFrame J γ) (s : Fin 5) : ∀ l : List (Fin 5), l.Nodup →
    γ s * gprod γ l * γ s = (if s ∈ l then (-1 : ℂ) ^ (l.length + 1) else (-1) ^ l.length) • gprod γ l
  | [], _ => by simp [gprod, gamma_sq hγ]
  | a :: l, hl => by
      have hnd := List.nodup_cons.1 hl
      have ih := gamma_conj_gprod hγ s l hnd.2
      have hg : gprod γ (a :: l) = γ a * gprod γ l := by simp [gprod]
      rw [hg]
      by_cases has : a = s
      · subst has
        rw [if_neg hnd.1] at ih
        have hP : gprod γ l * γ a = (-1 : ℂ) ^ l.length • (γ a * gprod γ l) := by
          have h2 : γ a * (γ a * gprod γ l * γ a) = γ a * ((-1 : ℂ) ^ l.length • gprod γ l) := by
            rw [ih]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gamma_sq hγ, Matrix.one_mul,
            Matrix.mul_smul] at h2
          exact h2
        have hpow : (-1 : ℂ) ^ ((a :: l).length + 1) = (-1) ^ l.length := by
          rw [List.length_cons, pow_succ, pow_succ]
          ring
        rw [if_pos (by simp), hpow, ← Matrix.mul_assoc, gamma_sq hγ, Matrix.one_mul, hP]
      · have e : γ s * (γ a * gprod γ l) * γ s = -(γ a * (γ s * gprod γ l * γ s)) := by
          rw [← Matrix.mul_assoc, gamma_anticomm hγ (Ne.symm has), neg_mul, neg_mul]
          simp only [Matrix.mul_assoc]
        rw [e, ih, Matrix.mul_smul, ← neg_smul]
        congr 1
        by_cases hsl : s ∈ l
        · rw [if_pos hsl, if_pos (List.mem_cons_of_mem a hsl), List.length_cons,
            pow_succ (-1 : ℂ) (l.length + 1)]
          ring
        · have hs' : s ∉ a :: l := by
            rw [List.mem_cons]
            push_neg
            exact ⟨Ne.symm has, hsl⟩
          rw [if_neg hsl, if_neg hs', List.length_cons, pow_succ]
          ring

/-- The joint outcome `|S⟩ = (γ_S ⊗ 1) Ω` of a set `S` of lines, `γ_S` the ordered product. -/
def ketS (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (S : Finset (Fin 5)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  gprod γ (S.sort (· ≤ ·)) * omega J

/-- **`(γ_s ⊗ γ_s)|S⟩ = (−1)^{[s ∈ S]} |S⟩`** for even `S`, for every frame. -/
theorem pairStep_eigen (hγ : IsFrame J γ) (S : Finset (Fin 5)) (hS : Even S.card) (s : Fin 5) :
    γ s * ketS J γ S * (γ s)ᵀ = (if s ∈ S then (-1 : ℂ) else 1) • ketS J γ S := by
  unfold ketS
  have e : γ s * (gprod γ (S.sort (· ≤ ·)) * omega J) * (γ s)ᵀ =
      (γ s * gprod γ (S.sort (· ≤ ·)) * γ s) * omega J := by
    simp only [Matrix.mul_assoc, flip_one hγ]
  rw [e, gamma_conj_gprod hγ s _ (Finset.sort_nodup _ _), Matrix.smul_mul]
  congr 1
  simp only [Finset.mem_sort, Finset.length_sort]
  split_ifs
  · exact (Even.add_one hS).neg_one_pow
  · exact hS.neg_one_pow

/-- The number operator `n̂_s = (1 − γ_s ⊗ γ_s)/2` on joint vectors. -/
def numberOp (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (s : Fin 5) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (C - γ s * C * (γ s)ᵀ)

/-- **The five number operators have the eigenvalues `[s ∈ S]` on `|S⟩`**. -/
theorem numberOp_eigen (hγ : IsFrame J γ) (S : Finset (Fin 5)) (hS : Even S.card) (s : Fin 5) :
    numberOp γ s (ketS J γ S) = (if s ∈ S then (1 : ℂ) else 0) • ketS J γ S := by
  unfold numberOp
  rw [pairStep_eigen hγ S hS s]
  split_ifs <;> module

/-- The charge `Q = n̂_k − ⅓ Σ_{s ∈ C} n̂_s`. -/
def chargeOp (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  numberOp γ k C - (1 / 3 : ℂ) • ∑ s ∈ complLines h k, numberOp γ s C

/-- `T₃ = ½ (n̂_k − n̂_h)` and `Y = Q − T₃`. -/
def isospinOp (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (numberOp γ k C - numberOp γ h C)

def hyperOp (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  chargeOp γ h k C - isospinOp γ h k C

theorem complLines_eq (h k : Fin 5) : complLines h k = (Finset.univ.erase h).erase k := rfl

/-- **The charge of `S` is `[k ∈ S] − |S ∩ C|/3`**: `Q|S⟩ = (6Q)/6 |S⟩` with the
library's `6Q = 6 n_k − 2 Σ_{a ≠ h,k} n_a`; likewise `T₃` and `Y = j/2 − l/3`. -/
theorem charge_eigen (hγ : IsFrame J γ) (h k : Fin 5) (S : Finset (Fin 5)) (hS : Even S.card) :
    chargeOp γ h k (ketS J γ S) = ((Problem.Charges.sixQ h k S : ℂ) / 6) • ketS J γ S ∧
      isospinOp γ h k (ketS J γ S) = ((Problem.Charges.sixT3 h k S : ℂ) / 6) • ketS J γ S ∧
      hyperOp γ h k (ketS J γ S) = ((Problem.Charges.sixY h k S : ℂ) / 6) • ketS J γ S := by
  have hsum : ∑ s ∈ complLines h k, numberOp γ s (ketS J γ S) =
      ((Problem.Charges.others h k S : ℤ) : ℂ) • ketS J γ S := by
    rw [Finset.sum_congr rfl fun s _ => numberOp_eigen hγ S hS s, ← Finset.sum_smul]
    congr 1
    unfold Problem.Charges.others Problem.Charges.num
    rw [complLines_eq]
    push_cast
    rfl
  have hQ : chargeOp γ h k (ketS J γ S) = ((Problem.Charges.sixQ h k S : ℂ) / 6) • ketS J γ S := by
    unfold chargeOp
    rw [hsum, numberOp_eigen hγ S hS k, Problem.Charges.sixQ_eq]
    unfold Problem.Charges.num
    push_cast
    split_ifs <;> module
  have hT : isospinOp γ h k (ketS J γ S) = ((Problem.Charges.sixT3 h k S : ℂ) / 6) • ketS J γ S := by
    unfold isospinOp Problem.Charges.sixT3 Problem.Charges.num
    rw [numberOp_eigen hγ S hS k, numberOp_eigen hγ S hS h]
    push_cast
    split_ifs <;> module
  refine ⟨hQ, hT, ?_⟩
  unfold hyperOp
  rw [hQ, hT, ← sub_smul]
  congr 1
  rw [Problem.Charges.sixQ]
  push_cast
  ring

/-- `ρ(Z)` for a diagonal relative rotation: `Σ_s z_s n̂_s`. -/
def rhoDiag (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (z : Fin 5 → ℂ) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ s, z s • numberOp γ s C

/-- **`Z_Q` acts as `iQ` and `Y₀` as `Y` on the pair**, for the
lines `h = 0`, `k = 1`. -/
theorem rhoDiag_charge (C : Matrix (Fin 4) (Fin 4) ℂ) :
    rhoDiag γ (fun s => Complex.I * ![0, 1, -1 / 3, -1 / 3, -1 / 3] s) C = Complex.I • chargeOp γ 0 1 C ∧
      rhoDiag γ ![1 / 2, 1 / 2, -1 / 3, -1 / 3, -1 / 3] C = hyperOp γ 0 1 C := by
  have hC : complLines 0 1 = {2, 3, 4} := by decide
  have h234 : ∀ f : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ,
      ∑ s ∈ ({2, 3, 4} : Finset (Fin 5)), f s = f 2 + f 3 + f 4 := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  constructor
  · unfold rhoDiag chargeOp
    rw [hC, Fin.sum_univ_five, h234]
    simp
    module
  · unfold rhoDiag hyperOp chargeOp isospinOp
    rw [hC, Fin.sum_univ_five, h234]
    simp
    module

end Charge

/-! ## 13. Common rotations; the form of a marking on real coefficients; its null rays and their chart -/

section Cone

open Problem.Charges (PD)

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **First part**: a common rotation generated by `G = γ_s γ_t / 2` acts on `(X ⊗ 1) Ω`
through `[G, X]`: `(G ⊗ 1 + 1 ⊗ G)(X ⊗ 1) Ω = ([G, X] ⊗ 1) Ω`. -/
theorem common_generator (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ((1 / 2 : ℂ) • (γ s * γ t)) * (X * omega J) + (X * omega J) * ((1 / 2 : ℂ) • (γ s * γ t))ᵀ =
      ((1 / 2 : ℂ) • (γ s * γ t) * X - X * ((1 / 2 : ℂ) • (γ s * γ t))) * omega J := by
  have h2 : X * omega J * (γ s * γ t)ᵀ = -(X * (γ s * γ t) * omega J) := by
    rw [Matrix.mul_assoc, flip_two hγ hst, Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
  have h3 : (X * omega J) * ((1 / 2 : ℂ) • (γ s * γ t))ᵀ = -((1 / 2 : ℂ) • (X * (γ s * γ t) * omega J)) := by
    rw [Matrix.transpose_smul, Matrix.mul_smul, h2, smul_neg]
  rw [h3]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- **Second part**: on the coefficients `[γ_s γ_t / 2, M(x)] = M(L_st x)`, where
`L_st e_t = e_s`, `L_st e_s = −e_t` and `L_st` kills `e₀` and the other lines. -/
theorem common_rotation_coeffs (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) (x : Fin 6 → ℂ) :
    (1 / 2 : ℂ) • (γ s * γ t) * cliff γ x - cliff γ x * ((1 / 2 : ℂ) • (γ s * γ t)) =
      cliff γ (rotVec s t x) := by
  set G := (1 / 2 : ℂ) • (γ s * γ t) with hG
  clear_value G
  have hcomm : ∀ r, G * γ r - γ r * G = (if r = t then γ s else 0) - (if r = s then γ t else 0) := by
    intro r
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, gamma_comm hγ hst r, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hlin : ∀ (a : ℂ) (Y : Matrix (Fin 4) (Fin 4) ℂ), G * (a • Y) - (a • Y) * G = a • (G * Y - Y * G) := by
    intro a Y
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have hsum : ∀ f : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ,
      G * (∑ r, f r) - (∑ r, f r) * G = ∑ r, (G * f r - f r * G) := by
    intro f
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have e1 : G * (x 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) - (x 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * G = 0 := by
    rw [hlin, Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero]
  have e2 : G * (Complex.I • ∑ r : Fin 5, x r.succ • γ r) - (Complex.I • ∑ r : Fin 5, x r.succ • γ r) * G =
      Complex.I • (x t.succ • γ s - x s.succ • γ t) := by
    rw [hlin, hsum]
    congr 1
    simp only [hlin, hcomm, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hL : G * cliff γ x - cliff γ x * G = Complex.I • (x t.succ • γ s - x s.succ • γ t) := by
    unfold cliff lineSum
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, e1, e2, zero_add]
  have h0 : rotVec s t x 0 = 0 := by
    simp [rotVec, (Fin.succ_ne_zero s).symm, (Fin.succ_ne_zero t).symm]
  have hr : ∀ r : Fin 5, rotVec s t x r.succ • γ r =
      (if r = s then x t.succ • γ s else 0) + (if r = t then -x s.succ • γ t else 0) := by
    intro r
    by_cases hrs : r = s
    · rw [hrs]
      simp [rotVec, hst]
    · by_cases hrt : r = t
      · rw [hrt]
        simp [rotVec, Ne.symm hst]
      · simp [rotVec, hrs, hrt]
  have hR : cliff γ (rotVec s t x) = Complex.I • (x t.succ • γ s - x s.succ • γ t) := by
    unfold cliff lineSum
    rw [h0, zero_smul, zero_add, Finset.sum_congr rfl (fun r _ => hr r), Finset.sum_add_distrib]
    simp [sub_eq_add_neg, neg_smul]
  rw [hL, hR]

/-- The matrix unit `E_{s, t}` on the six coefficients (lines `s`, `t`). -/
def Pm (s t : Fin 5) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun a b => if a = s.succ ∧ b = t.succ then 1 else 0

/-- The matrix of `L_st`. -/
def Lmat (s t : Fin 5) : Matrix (Fin 6) (Fin 6) ℝ := Pm s t - (Pm s t)ᵀ

/-- `L_st e_r = δ_tr e_s − δ_sr e_t`, `L_st e₀ = 0`, as the action on coefficients. -/
theorem Lmat_mulVec (s t : Fin 5) (x : Fin 6 → ℝ) (a : Fin 6) :
    (Lmat s t *ᵥ x) a = (if a = s.succ then x t.succ else 0) - (if a = t.succ then x s.succ else 0) := by
  have h1 : ∀ p q : Fin 6, ∑ b, (if a = p ∧ b = q then (1 : ℝ) else 0) * x b = if a = p then x q else 0 := by
    intro p q
    by_cases hp : a = p
    · simp [hp]
    · simp [hp]
  have h2 : ∀ p q : Fin 6, ∑ b, (if b = p ∧ a = q then (1 : ℝ) else 0) * x b = if a = q then x p else 0 := by
    intro p q
    by_cases hq : a = q
    · simp [hq]
    · simp [hq]
  simp only [Matrix.mulVec, dotProduct, Lmat, Pm, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
    sub_mul, Finset.sum_sub_distrib, h1, h2]

/-- **The common rotations `R₀`**: each `L_st` is a real antisymmetric matrix fixing `e₀`; these
form `𝔰𝔬(5)`, whose dimension is ten (`finrank_R0`). -/
theorem Lmat_mem_R0 (s t : Fin 5) : Lmat s t ∈ antiSupp (n := 6) fun a b => a ≠ 0 ∧ b ≠ 0 := by
  refine ⟨?_, fun a b hab => ?_⟩
  · rw [Lmat, Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  · have h : a = 0 ∨ b = 0 := by tauto
    rcases h with rfl | rfl
    · simp [Lmat, Pm, (Fin.succ_ne_zero s).symm, (Fin.succ_ne_zero t).symm]
    · simp [Lmat, Pm, (Fin.succ_ne_zero s).symm, (Fin.succ_ne_zero t).symm]

/-- The real form of a marking: `(x, y)_D = xᵀ G_D y`, `(G_D)_aa = 1 − 2[a ∈ D]`. -/
def formD (D : Finset (Fin 6)) (x y : Fin 6 → ℝ) : ℝ := x ⬝ᵥ (formMat D *ᵥ y)

theorem formD_eq (D : Finset (Fin 6)) (x y : Fin 6 → ℝ) :
    formD D x y = ∑ a, (if a ∈ D then -1 else 1) * x a * y a := by
  unfold formD formMat
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- On real coefficients the reading of a marking with `c² = −1` is the form `G_D`,
`Q(q_D x) = (x, x)_D`. -/
theorem quad_marking_real (D : Finset (Fin 6)) {c : ℂ} (hc : c ^ 2 = -1) (x : Fin 6 → ℝ) :
    quad (marking (PD D) c *ᵥ fun a => (x a : ℂ)) = (formD D x x : ℂ) := by
  rw [quad_marking_frame D hc, formD_eq, ← Finset.sum_compl_add_sum D, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [if_neg (Finset.mem_compl.1 ha)]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [if_pos ha]
    push_cast
    ring

/-- `|x₊|² = Σ_{a ∉ D} x_a²` and `|x₋|² = Σ_{a ∈ D} x_a²`. -/
def plusSq (D : Finset (Fin 6)) (x : Fin 6 → ℝ) : ℝ := ∑ a ∈ Dᶜ, x a ^ 2

def minusSq (D : Finset (Fin 6)) (x : Fin 6 → ℝ) : ℝ := ∑ a ∈ D, x a ^ 2

theorem formD_self (D : Finset (Fin 6)) (x : Fin 6 → ℝ) : formD D x x = plusSq D x - minusSq D x := by
  rw [formD_eq, ← Finset.sum_compl_add_sum D, plusSq, minusSq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [if_neg (Finset.mem_compl.1 ha)]
    ring
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [if_pos ha]
    ring

/-- **The signature `(4, 2)`**: for `D = {h, k}` the form `G_D` has four positive and two
negative directions. -/
theorem signature_hk {h k : Fin 5} (hk : h ≠ k) :
    ({h.succ, k.succ} : Finset (Fin 6))ᶜ.card = 4 ∧ ({h.succ, k.succ} : Finset (Fin 6)).card = 2 := by
  have h2 : ({h.succ, k.succ} : Finset (Fin 6)).card = 2 :=
    Finset.card_pair fun e => hk (Fin.succ_injective _ e)
  refine ⟨?_, h2⟩
  rw [Finset.card_compl, h2]
  simp

/-- **Null vectors**: a nonzero null vector has `|x₊| = |x₋| > 0`. -/
theorem null_blocks (D : Finset (Fin 6)) {x : Fin 6 → ℝ} (hx : x ≠ 0) (hnull : formD D x x = 0) :
    0 < plusSq D x ∧ plusSq D x = minusSq D x := by
  rw [formD_self] at hnull
  have heq : plusSq D x = minusSq D x := by linarith
  refine ⟨?_, heq⟩
  have htot : plusSq D x + minusSq D x = ∑ a, x a ^ 2 := by
    rw [plusSq, minusSq, Finset.sum_compl_add_sum]
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hx (funext hcon)
  have hpos : 0 < ∑ b, x b ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha)))
      (Finset.single_le_sum (fun b _ => sq_nonneg (x b)) (Finset.mem_univ a))
  linarith

/-- Scaling keeps a null vector null, with equal halves. -/
theorem null_scale (D : Finset (Fin 6)) {x : Fin 6 → ℝ} (hnull : formD D x x = 0) (l : ℝ) :
    formD D (l • x) (l • x) = 0 ∧ plusSq D (l • x) = minusSq D (l • x) := by
  have hf : formD D (l • x) (l • x) = l ^ 2 * formD D x x := by
    rw [formD_eq, formD_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h0 : formD D (l • x) (l • x) = 0 := by rw [hf, hnull, mul_zero]
  refine ⟨h0, ?_⟩
  rw [formD_self] at h0
  linarith

/-- **The representatives of a null ray**: on the ray of a nonzero null `x`,
`|λ x₊| = 1` holds exactly for `λ = ±1/|x₊|`, and then `|λ x₋| = 1` as well (`null_scale`); conversely a pair
of unit halves is null (`unit_halves_null`). So the null rays are the pairs `(x₊, x₋)` of unit vectors up to
a common sign; for `D = {h, k}` these are `S³ × S¹` up to `±1`. -/
theorem null_ray_rep (D : Finset (Fin 6)) {x : Fin 6 → ℝ} (hx : x ≠ 0) (hnull : formD D x x = 0) (l : ℝ) :
    plusSq D (l • x) = 1 ↔ (l = (Real.sqrt (plusSq D x))⁻¹ ∨ l = -(Real.sqrt (plusSq D x))⁻¹) := by
  have hsc : plusSq D (l • x) = l ^ 2 * plusSq D x := by
    unfold plusSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hpos, -⟩ := null_blocks D hx hnull
  have hs : Real.sqrt (plusSq D x) ^ 2 = plusSq D x := Real.sq_sqrt hpos.le
  rw [hsc]
  constructor
  · intro h
    have h1 : (l * Real.sqrt (plusSq D x)) * (l * Real.sqrt (plusSq D x)) = 1 := by
      calc (l * Real.sqrt (plusSq D x)) * (l * Real.sqrt (plusSq D x))
          = l ^ 2 * Real.sqrt (plusSq D x) ^ 2 := by ring
        _ = 1 := by rw [hs, h]
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2
    · exact Or.inl (eq_inv_of_mul_eq_one_left h2)
    · right
      have h3 : (-l) * Real.sqrt (plusSq D x) = 1 := by rw [neg_mul, h2, neg_neg]
      have h4 := eq_inv_of_mul_eq_one_left h3
      linarith
  · rintro (h | h)
    · rw [h, inv_pow, hs, inv_mul_cancel₀ hpos.ne']
    · rw [h, neg_sq, inv_pow, hs, inv_mul_cancel₀ hpos.ne']

theorem unit_halves_null (D : Finset (Fin 6)) {x : Fin 6 → ℝ} (hp : plusSq D x = 1) (hm : minusSq D x = 1) :
    formD D x x = 0 := by
  rw [formD_self, hp, hm, sub_self]

/-- A sum over the six coefficients that vanishes off two of them. -/
theorem sum_two {M : Type*} [AddCommMonoid M] {p q : Fin 6} (hpq : p ≠ q) (f : Fin 6 → M)
    (hf : ∀ a, a ≠ p → a ≠ q → f a = 0) : ∑ a, f a = f p + f q := by
  have hz : ∀ a ∈ (Finset.univ : Finset (Fin 6)), a ∉ ({p, q} : Finset (Fin 6)) → f a = 0 := by
    intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact hf a ha.1 ha.2
  rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_pair hpq]

/-- The form `G_{hk}` in the coordinates `e₀, e_h, e_k, e_C`. -/
theorem formD_hk {h k : Fin 5} (hk : h ≠ k) (x : Fin 6 → ℝ) :
    formD {h.succ, k.succ} x x =
      x 0 ^ 2 - x h.succ ^ 2 - x k.succ ^ 2 + ∑ j ∈ complLines h k, x j.succ ^ 2 := by
  have hmem : ∀ t : Fin 5, t.succ ∈ ({h.succ, k.succ} : Finset (Fin 6)) ↔ (t = h ∨ t = k) := by
    intro t
    simp [Fin.succ_inj]
  have h0 : (0 : Fin 6) ∉ ({h.succ, k.succ} : Finset (Fin 6)) := by
    simp [(Fin.succ_ne_zero h).symm, (Fin.succ_ne_zero k).symm]
  rw [formD_eq, Fin.sum_univ_succ, if_neg h0]
  have hsplit : ∀ f : Fin 5 → ℝ, ∑ t, f t = f h + f k + ∑ t ∈ complLines h k, f t := by
    intro f
    rw [complLines, ← Finset.add_sum_erase _ f (Finset.mem_univ h),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hk, Finset.mem_univ k⟩), add_assoc]
  rw [hsplit]
  have hC : ∀ t ∈ complLines h k,
      (if t.succ ∈ ({h.succ, k.succ} : Finset (Fin 6)) then (-1 : ℝ) else 1) * x t.succ * x t.succ =
        x t.succ ^ 2 := by
    intro t ht
    have ht' : ¬(t = h ∨ t = k) := by
      simp only [complLines, Finset.mem_erase] at ht
      tauto
    rw [if_neg (fun hh => ht' ((hmem t).1 hh))]
    ring
  rw [Finset.sum_congr rfl hC, if_pos ((hmem h).2 (Or.inl rfl)), if_pos ((hmem k).2 (Or.inr rfl))]
  ring

/-- **The chart of the null rays**: on the chosen representatives `x₀ + x_h = 1`,
with `y² = Σ_{j ∈ C} x_j² − x_k²`, the null equation `(x₀ − x_h)(x₀ + x_h) = −y²` holds exactly when
`(x₀, x_h) = ½(1 − y², 1 + y²)`. -/
theorem chart_null {h k : Fin 5} (hk : h ≠ k) (x : Fin 6 → ℝ) (hchart : x 0 + x h.succ = 1) :
    formD {h.succ, k.succ} x x = 0 ↔
      (x 0 = (1 - (∑ j ∈ complLines h k, x j.succ ^ 2 - x k.succ ^ 2)) / 2 ∧
        x h.succ = (1 + (∑ j ∈ complLines h k, x j.succ ^ 2 - x k.succ ^ 2)) / 2) := by
  rw [formD_hk hk]
  constructor
  · intro h0
    have e : (x 0 - x h.succ) * (x 0 + x h.succ) = -(∑ j ∈ complLines h k, x j.succ ^ 2 - x k.succ ^ 2) := by
      linear_combination h0
    rw [hchart, mul_one] at e
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- `⟨y, v⟩ = Σ_{j ∈ C} y_j v_j − y_k v_k` on the chart coordinates `y_k`, `y_C`. -/
def mink (h k : Fin 5) (y v : Fin 6 → ℝ) : ℝ :=
  ∑ j ∈ complLines h k, y j.succ * v j.succ - y k.succ * v k.succ

/-- The chart: `x₀ = ½(1 − y²)`, `x_h = ½(1 + y²)`, the other coordinates `y`. -/
def chartPt (h k : Fin 5) (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun a => if a = 0 then (1 - mink h k y y) / 2 else if a = h.succ then (1 + mink h k y y) / 2 else y a

/-- The displacement of the chart: `dx₀ = −⟨y, v⟩`, `dx_h = ⟨y, v⟩`, the other coordinates `v`. -/
def chartTan (h k : Fin 5) (y v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun a => if a = 0 then -mink h k y v else if a = h.succ then mink h k y v else v a

/-- The chart moves exactly as `x(y + εv) = x(y) + ε dx + ε² (−⟨v,v⟩/2, ⟨v,v⟩/2, 0)`. -/
theorem chart_expansion (h k : Fin 5) (y v : Fin 6 → ℝ) (ε : ℝ) :
    chartPt h k (y + ε • v) = chartPt h k y + ε • chartTan h k y v +
      (ε ^ 2 / 2) • (fun a => if a = 0 then -mink h k v v else if a = h.succ then mink h k v v else 0) := by
  have hs : ∑ j ∈ complLines h k, (y + ε • v) j.succ * (y + ε • v) j.succ =
      ∑ j ∈ complLines h k, y j.succ * y j.succ + 2 * ε * ∑ j ∈ complLines h k, y j.succ * v j.succ +
        ε ^ 2 * ∑ j ∈ complLines h k, v j.succ * v j.succ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hm : mink h k (y + ε • v) (y + ε • v) =
      mink h k y y + 2 * ε * mink h k y v + ε ^ 2 * mink h k v v := by
    unfold mink
    rw [hs]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  funext a
  simp only [chartPt, chartTan, hm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases ha0 : a = 0
  · simp only [if_pos ha0]
    ring
  · by_cases hah : a = h.succ
    · simp only [if_neg ha0, if_pos hah]
      ring
    · simp only [if_neg ha0, if_neg hah]
      ring

/-- `dx₀ = −dx_h`, and the form on the displacement is the Minkowski form of the chart,
`(dx, dx)_D = Σ_{j ∈ C} v_j² − v_k²`: the chart is `ℝ^{3,1}`. -/
theorem chart_tangent {h k : Fin 5} (hk : h ≠ k) (y v : Fin 6 → ℝ) :
    chartTan h k y v 0 = -chartTan h k y v h.succ ∧
      formD {h.succ, k.succ} (chartTan h k y v) (chartTan h k y v) = mink h k v v := by
  have hh0 : h.succ ≠ 0 := Fin.succ_ne_zero h
  have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
  have hkh : k.succ ≠ h.succ := fun e => hk (Fin.succ_injective _ e).symm
  constructor
  · simp only [chartTan, eq_self_iff_true, ↓reduceIte, if_neg hh0]
  · rw [formD_hk hk]
    have hC : ∀ j ∈ complLines h k, chartTan h k y v j.succ ^ 2 = v j.succ * v j.succ := by
      intro j hj
      simp only [complLines, Finset.mem_erase] at hj
      have hjh : j.succ ≠ h.succ := fun e => hj.2.1 (Fin.succ_injective _ e)
      simp only [chartTan, if_neg (Fin.succ_ne_zero j), if_neg hjh]
      ring
    rw [Finset.sum_congr rfl hC]
    simp only [chartTan, eq_self_iff_true, ↓reduceIte, if_neg hh0, if_neg hk0, if_neg hkh, mink]
    ring

/-- **`L = L_hk` on a null vector**: `(x, Lx)_D = 0` and `(Lx, Lx)_D = −|x₋|²`
for `D = {h, k}`. -/
theorem form_L {h k : Fin 5} (hk : h ≠ k) (x : Fin 6 → ℝ) :
    formD {h.succ, k.succ} x (Lmat h k *ᵥ x) = 0 ∧
      formD {h.succ, k.succ} (Lmat h k *ᵥ x) (Lmat h k *ᵥ x) = -minusSq {h.succ, k.succ} x := by
  have hkh : k.succ ≠ h.succ := fun e => hk (Fin.succ_injective _ e).symm
  have hD : ∀ a, a = h.succ ∨ a = k.succ → a ∈ ({h.succ, k.succ} : Finset (Fin 6)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hL0 : ∀ a, a ≠ h.succ → a ≠ k.succ → (Lmat h k *ᵥ x) a = 0 := by
    intro a h1 h2
    rw [Lmat_mulVec, if_neg h1, if_neg h2, sub_zero]
  have hLh : (Lmat h k *ᵥ x) h.succ = x k.succ := by
    rw [Lmat_mulVec, if_pos rfl, if_neg hkh.symm, sub_zero]
  have hLk : (Lmat h k *ᵥ x) k.succ = -x h.succ := by
    rw [Lmat_mulVec, if_neg hkh, if_pos rfl, zero_sub]
  constructor
  · rw [formD_eq, sum_two hkh.symm]
    · rw [if_pos (hD _ (Or.inl rfl)), if_pos (hD _ (Or.inr rfl)), hLh, hLk]
      ring
    · intro a h1 h2
      simp [hL0 a h1 h2]
  · rw [formD_eq, sum_two hkh.symm]
    · rw [if_pos (hD _ (Or.inl rfl)), if_pos (hD _ (Or.inr rfl)), hLh, hLk, minusSq,
        Finset.sum_pair hkh.symm]
      ring
    · intro a h1 h2
      simp [hL0 a h1 h2]

/-- **`Lx` is timelike**: `(Lx, Lx)_D < 0` for every nonzero null `x`; with
`|x_±| = 1` it is `−1`. -/
theorem form_L_neg {h k : Fin 5} (hk : h ≠ k) {x : Fin 6 → ℝ} (hx : x ≠ 0)
    (hnull : formD {h.succ, k.succ} x x = 0) :
    formD {h.succ, k.succ} (Lmat h k *ᵥ x) (Lmat h k *ᵥ x) < 0 := by
  rw [(form_L hk x).2]
  obtain ⟨hpos, heq⟩ := null_blocks _ hx hnull
  linarith

/-- **Two timelike vectors are never orthogonal** (the step "their inner product cannot cross
zero"): for a form with one negative direction, `⟨u,u⟩ < 0` and `⟨v,v⟩ < 0` give `⟨u,v⟩ ≠ 0`. -/
theorem timelike_not_orthogonal {n : ℕ} (u₀ v₀ : ℝ) (u v : Fin n → ℝ)
    (hu : ∑ i, u i ^ 2 - u₀ ^ 2 < 0) (hv : ∑ i, v i ^ 2 - v₀ ^ 2 < 0) :
    ∑ i, u i * v i - u₀ * v₀ ≠ 0 := by
  intro h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have e : ∑ i, u i * v i = u₀ * v₀ := by linarith
  rw [e] at hcs
  have hU : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have hV : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have p1 : 0 < (u₀ ^ 2 - ∑ i, u i ^ 2) * v₀ ^ 2 := mul_pos (by linarith) (by linarith)
  have p2 : 0 ≤ (∑ i, u i ^ 2) * (v₀ ^ 2 - ∑ i, v i ^ 2) := mul_nonneg hU (by linarith)
  nlinarith [p1, p2, hcs]

end Cone

/-! ## 14. The internal reading of a marking: quarter turns, the six-cycle and the five-cycle -/

section Cycles

open Problem.Charges (PD)

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **First part**: `B_j ∝ 1 + iγ_j` on both participants sends `M` to `B_j M B_j`:
`(B_j ⊗ B_j)(M ⊗ 1) Ω = (B_j M B_j ⊗ 1) Ω`. -/
theorem both_quarter (hγ : IsFrame J γ) (j : Fin 5) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (1 + Complex.I • γ j) * (M * omega J) * (1 + Complex.I • γ j)ᵀ =
      (1 + Complex.I • γ j) * M * (1 + Complex.I • γ j) * omega J := by
  have hΩ : omega J * (1 + Complex.I • γ j)ᵀ = (1 + Complex.I • γ j) * omega J := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, flip_one hγ, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [hΩ]

/-- The quarter turn `T_j` on the six coefficients: `e₀ ↦ e_j`, `e_j ↦ −e₀`, the others fixed. -/
def quarterVec (j : Fin 5) (x : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun a => if a = 0 then -x j.succ else if a = j.succ then x 0 else x a

/-- **Second part**: `(1 + iγ_j) M(x) (1 + iγ_j) = 2 M(T_j x)`; with `B_j = (1 + iγ_j)/√2`
this is `B_j M(x) B_j = M(T_j x)`. -/
theorem quarter_coeffs (hγ : IsFrame J γ) (j : Fin 5) (x : Fin 6 → ℂ) :
    (1 + Complex.I • γ j) * cliff γ x * (1 + Complex.I • γ j) = (2 : ℂ) • cliff γ (quarterVec j x) := by
  set P := (1 : Matrix (Fin 4) (Fin 4) ℂ) + Complex.I • γ j with hPdef
  clear_value P
  have hP2 : P * 1 * P = (2 * Complex.I) • γ j := by
    rw [hPdef]
    simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, gamma_sq hγ]
    rw [Complex.I_mul_I]
    module
  have hPj : P * γ j * P = (2 * Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [hPdef]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc, gamma_sq hγ]
    rw [Complex.I_mul_I]
    module
  have hPr : ∀ r, r ≠ j → P * γ r * P = (2 : ℂ) • γ r := by
    intro r hr
    have e1 : γ j * γ r = -(γ r * γ j) := gamma_anticomm hγ (Ne.symm hr)
    have e2 : γ j * (γ r * γ j) = -γ r := by
      rw [← Matrix.mul_assoc, e1, neg_mul, Matrix.mul_assoc, gamma_sq hγ, Matrix.mul_one]
    rw [hPdef]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
    rw [e2, e1, Complex.I_mul_I]
    module
  have hlin : ∀ (a : ℂ) (Y : Matrix (Fin 4) (Fin 4) ℂ), P * (a • Y) * P = a • (P * Y * P) := by
    intro a Y
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hadd : ∀ Y Z : Matrix (Fin 4) (Fin 4) ℂ, P * (Y + Z) * P = P * Y * P + P * Z * P := by
    intro Y Z
    rw [Matrix.mul_add, Matrix.add_mul]
  have hsum : ∀ g : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ, P * (∑ r, g r) * P = ∑ r, P * g r * P := by
    intro g
    rw [Finset.mul_sum, Finset.sum_mul]
  have hq0 : quarterVec j x 0 = -x j.succ := by simp [quarterVec]
  have hqj : quarterVec j x j.succ = x 0 := by simp [quarterVec, Fin.succ_ne_zero]
  have hqr : ∀ r, r ≠ j → quarterVec j x r.succ = x r.succ := by
    intro r hr
    simp [quarterVec, Fin.succ_ne_zero, hr]
  have e1 : ∑ r ∈ Finset.univ.erase j, P * (x r.succ • γ r) * P =
      (2 : ℂ) • ∑ r ∈ Finset.univ.erase j, x r.succ • γ r := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hlin, hPr r (Finset.ne_of_mem_erase hr), smul_comm]
  have e2 : ∑ r ∈ Finset.univ.erase j, quarterVec j x r.succ • γ r =
      ∑ r ∈ Finset.univ.erase j, x r.succ • γ r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hqr r (Finset.ne_of_mem_erase hr)]
  unfold cliff lineSum
  rw [hadd, hlin, hlin, hsum, hP2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlin, hPj, hq0, hqj, e1, e2]
  match_scalars <;>
    first
    | ring1
    | linear_combination (2 * x j.succ) * Complex.I_sq
    | linear_combination (-2 * x j.succ) * Complex.I_sq

/-- The six-cycle `S = T₅ ⋯ T₁` (the quarter turns of the five lines in order). -/
def sixCycle (x : Fin 6 → ℂ) : Fin 6 → ℂ :=
  quarterVec 4 (quarterVec 3 (quarterVec 2 (quarterVec 1 (quarterVec 0 x))))

/-- `S` is a signed six-cycle: `e₀ ↦ e₁ ↦ −e₂`, `e_j ↦ −e_{j+1}`, `e₅ ↦ −e₀`. -/
theorem sixCycle_eq (x : Fin 6 → ℂ) : sixCycle x = ![-x 5, x 0, -x 1, -x 2, -x 3, -x 4] := by
  funext a
  fin_cases a <;> simp [sixCycle, quarterVec, Fin.ext_iff] <;> rfl

/-- `S⁶ = −1`. -/
theorem sixCycle_six (x : Fin 6 → ℂ) : sixCycle^[6] x = -x := by
  funext a
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, sixCycle_eq]
  fin_cases a <;> simp

/-- `(S q)⁶ = S⁶ det q` for every diagonal `q = diag d`. -/
theorem sixCycle_marked (d x : Fin 6 → ℂ) :
    (fun y => sixCycle (fun a => d a * y a))^[6] x = (∏ a, d a) • sixCycle^[6] x := by
  rw [sixCycle_six]
  funext a
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, sixCycle_eq]
  fin_cases a <;> simp [Fin.prod_univ_six] <;> ring

/-- `det q_D = c^{dim D}`. -/
theorem det_marking (D : Finset (Fin 6)) (c : ℂ) : (marking (PD D) c).det = c ^ D.card := by
  rw [marking_PD, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **For a marking**: `(S q_D)⁶ = S⁶ det q_D`. -/
theorem sixCycle_marking (D : Finset (Fin 6)) (c : ℂ) (x : Fin 6 → ℂ) :
    (fun y => sixCycle (marking (PD D) c *ᵥ y))^[6] x = (marking (PD D) c).det • sixCycle^[6] x := by
  have hf : (fun y => sixCycle (marking (PD D) c *ᵥ y)) =
      fun y => sixCycle (fun a => (if a ∈ D then c else 1) * y a) := by
    funext y
    congr 1
    funext a
    exact marking_PD_mulVec D c y a
  rw [hf, sixCycle_marked, marking_PD, Matrix.det_diagonal]

/-- `T_j⁻¹`: `e_j ↦ e₀`, `e₀ ↦ −e_j`. -/
def quarterInv (j : Fin 5) (x : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun a => if a = 0 then x j.succ else if a = j.succ then -x 0 else x a

theorem quarter_inv (j : Fin 5) (x : Fin 6 → ℂ) :
    quarterVec j (quarterInv j x) = x ∧ quarterInv j (quarterVec j x) = x := by
  constructor <;> funext a <;> by_cases h0 : a = 0
  · subst h0
    simp [quarterVec, quarterInv]
  · by_cases hj : a = j.succ
    · subst hj
      simp [quarterVec, quarterInv, Fin.succ_ne_zero]
    · simp [quarterVec, quarterInv, h0, hj]
  · subst h0
    simp [quarterVec, quarterInv]
  · by_cases hj : a = j.succ
    · subst hj
      simp [quarterVec, quarterInv, Fin.succ_ne_zero]
    · simp [quarterVec, quarterInv, h0, hj]

/-- `T_a T_b T_a⁻¹`. -/
def rotPair (a b : Fin 5) (x : Fin 6 → ℂ) : Fin 6 → ℂ := quarterVec a (quarterVec b (quarterInv a x))

/-- **`T_a T_b T_a⁻¹` interchanges `e_a` and `e_b` up to sign and fixes `e₀`**:
`e_a ↦ e_b`, `e_b ↦ −e_a`, the rest fixed. -/
theorem rotPair_apply {a b : Fin 5} (hab : a ≠ b) (x : Fin 6 → ℂ) :
    rotPair a b x 0 = x 0 ∧ rotPair a b x b.succ = x a.succ ∧ rotPair a b x a.succ = -x b.succ ∧
      ∀ c : Fin 6, c ≠ 0 → c ≠ a.succ → c ≠ b.succ → rotPair a b x c = x c := by
  have hba : b.succ ≠ a.succ := fun e => hab (Fin.succ_injective _ e).symm
  refine ⟨?_, ?_, ?_, fun c h0 ha hb => ?_⟩
  · simp [rotPair, quarterVec, quarterInv, Fin.succ_ne_zero, hba, hba.symm, hab, Ne.symm hab]
  · simp [rotPair, quarterVec, quarterInv, Fin.succ_ne_zero, hba, hba.symm, hab, Ne.symm hab]
  · simp [rotPair, quarterVec, quarterInv, Fin.succ_ne_zero, hba, hba.symm, hab, Ne.symm hab]
  · simp [rotPair, quarterVec, quarterInv, h0, ha, hb]

/-- The five-cycle `L = R(4,5) R(3,4) R(2,3) R(1,2)` of four such interchanges. -/
def fiveCycle (x : Fin 6 → ℂ) : Fin 6 → ℂ := rotPair 3 4 (rotPair 2 3 (rotPair 1 2 (rotPair 0 1 x)))

/-- `L` is a signed five-cycle on `e₁, …, e₅` fixing `e₀`. -/
theorem fiveCycle_eq (x : Fin 6 → ℂ) : fiveCycle x = ![x 0, -x 2, -x 3, -x 4, -x 5, x 1] := by
  funext a
  fin_cases a <;> simp [fiveCycle, rotPair, quarterVec, quarterInv, Fin.ext_iff] <;> rfl

/-- `L⁵ = 1`. -/
theorem fiveCycle_five (x : Fin 6 → ℂ) : fiveCycle^[5] x = x := by
  funext a
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fiveCycle_eq]
  fin_cases a <;> simp

/-- **The five-cycle reading**: for diagonal `q = diag d` with `q e₀ = e₀`,
`L⁻⁵ (L q)⁵ = E₀ + (det q)(1 − E₀)` (here `L⁵ = 1`). -/
theorem fiveCycle_marked (d x : Fin 6 → ℂ) (hd : d 0 = 1) :
    (fun y => fiveCycle (fun a => d a * y a))^[5] x = fun a => (if a = 0 then 1 else ∏ b, d b) * x a := by
  funext a
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fiveCycle_eq]
  fin_cases a <;> simp [Fin.prod_univ_six, hd] <;> ring

/-- The five-cycle reading of a marking that fixes `e₀`: it is the marking of all five lines by
`det q_D = c^d` (`det_marking`). -/
theorem fiveCycle_marking (D : Finset (Fin 6)) (hD : (0 : Fin 6) ∉ D) (c : ℂ) (x : Fin 6 → ℂ) :
    (fun y => fiveCycle (marking (PD D) c *ᵥ y))^[5] x =
      marking (PD (Finset.univ.erase 0)) (c ^ D.card) *ᵥ x := by
  have hf : (fun y => fiveCycle (marking (PD D) c *ᵥ y)) =
      fun y => fiveCycle (fun a => (if a ∈ D then c else 1) * y a) := by
    funext y
    congr 1
    funext a
    exact marking_PD_mulVec D c y a
  have hp : ∏ b, (if b ∈ D then c else 1) = c ^ D.card := by
    rw [← det_marking, marking_PD, Matrix.det_diagonal]
  rw [hf, fiveCycle_marked (fun a => if a ∈ D then c else 1) x (by simp [hD])]
  funext a
  rw [marking_PD_mulVec]
  by_cases ha : a = 0
  · rw [if_pos ha, if_neg (by simp [ha])]
  · rw [if_neg ha, hp, if_pos (by simp [ha])]

/-- `|(1 + δ)/2|² = (1 + Re δ)/2` for `|δ| = 1`. -/
theorem half_return {δ : ℂ} (hδ : ‖δ‖ = 1) : Complex.normSq ((1 + δ) / 2) = (1 + δ.re) / 2 := by
  have h1 : δ.re * δ.re + δ.im * δ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hδ, one_pow]
  have h2 : Complex.normSq (2 : ℂ) = 4 := by
    rw [Complex.normSq_apply]
    norm_num
  rw [Complex.normSq_div, Complex.normSq_apply (1 + δ), h2]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
  nlinarith [h1]

/-- **The return**: after the five-cycle reading the probe `ξ_{0j}` returns with
probability `(1 + Re det q_D)/2`. -/
theorem cycle_return (j : Fin 5) {δ : ℂ} (hδ : ‖δ‖ = 1) :
    Complex.normSq (star (probe 0 j.succ) ⬝ᵥ (marking (PD (Finset.univ.erase 0)) δ *ᵥ probe 0 j.succ)) =
      (1 + δ.re) / 2 := by
  have h0 : (0 : Fin 6) ∉ Finset.univ.erase (0 : Fin 6) := by simp
  have hj : j.succ ∈ Finset.univ.erase (0 : Fin 6) := by simp [Fin.succ_ne_zero]
  rw [probe_return _ _ (Fin.succ_ne_zero j).symm, if_neg h0, if_pos hj]
  exact half_return hδ

/-- The probe after a reading: `(e₀ + z e_j)/√2`. -/
def probeZ (j : Fin 5) (z : ℂ) : Fin 6 → ℂ :=
  fun a => if a = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else if a = j.succ then z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- A marking of the lines `D ∌ e₀` takes the probe `ξ_{0j}`, `j ∈ D`, to `(e₀ + c e_j)/√2`. -/
theorem marking_probe (D : Finset (Fin 6)) (hD : (0 : Fin 6) ∉ D) {j : Fin 5} (hj : j.succ ∈ D) (c : ℂ) :
    marking (PD D) c *ᵥ probe 0 j.succ = probeZ j c := by
  funext a
  rw [marking_PD_mulVec]
  by_cases ha : a = 0
  · subst ha
    simp [probe, probeZ, hD]
  · by_cases haj : a = j.succ
    · subst haj
      simp [probe, probeZ, hj, Fin.succ_ne_zero]
    · simp [probe, probeZ, ha, haj]

theorem cliff_probeZ (j : Fin 5) (z : ℂ) :
    cliff γ (probeZ j z) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Complex.I * z)) • γ j := by
  unfold cliff lineSum
  rw [Finset.sum_eq_single j]
  · simp [probeZ]
    module
  · intro r _ hr
    have h1 : r.succ ≠ j.succ := fun e => hr (Fin.succ_injective _ e)
    simp [probeZ, Fin.succ_ne_zero, h1, hr]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem cliffBar_probeZ (j : Fin 5) (z : ℂ) :
    cliffBar γ (star (probeZ j z)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Complex.I * star z)) • γ j := by
  unfold cliffBar lineSum
  rw [Finset.sum_eq_single j]
  · simp [probeZ]
    module
  · intro r _ hr
    have h1 : r.succ ≠ j.succ := fun e => hr (Fin.succ_injective _ e)
    simp [probeZ, Fin.succ_ne_zero, h1, hr]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **The marginal of the read probe**: `ρ₁ = ¼ (1 − Im z · γ_j)` for `|z| = 1`. -/
theorem marg_probeZ (hJ : IsPairing J) (hγ : IsFrame J γ) (j : Fin 5) {z : ℂ} (hz : ‖z‖ = 1) :
    marg₁ (vecA J γ (probeZ j z)) = (1 / 4 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) - (z.im : ℂ) • γ j) := by
  have hherm : ∀ t, (γ t)ᴴ = γ t := fun t => (hγ.shared t).1
  have hr2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← sq, inv_sqrt_two_sq]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hsub : z - star z = (2 * z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.star_def] <;> ring
  rw [marg₁_vecA hJ hherm, cliff_probeZ, cliffBar_probeZ]
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hr
  clear_value r
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, gamma_sq hγ]
  match_scalars <;>
    first
    | linear_combination (1 - Complex.I ^ 2 * z * star z) * hr2 - (1 / 2 * z * star z) * Complex.I_sq +
        (1 / 2) * hzz
    | linear_combination (Complex.I * (z - star z)) * hr2 + (1 / 2 * Complex.I) * hsub +
        (z.im : ℂ) * Complex.I_sq

/-- **The sign reading of the probe**: on `(e₀ + z e_j)/√2`,
`|z| = 1`, the local reading `γ_j = +1` has probability `(1 − Im z)/2`. -/
theorem sign_prob (hJ : IsPairing J) (hγ : IsFrame J γ) (j : Fin 5) {z : ℂ} (hz : ‖z‖ = 1) :
    (Matrix.trace (marg₁ (vecA J γ (probeZ j z)) * ((1 / 2 : ℂ) • (1 + γ j)))).re = (1 - z.im) / 2 := by
  have htr : (γ j).trace = 0 := (hγ.shared j).2.1
  have hT : Matrix.trace (marg₁ (vecA J γ (probeZ j z)) * ((1 / 2 : ℂ) • (1 + γ j))) =
      (((1 - z.im) / 2 : ℝ) : ℂ) := by
    rw [marg_probeZ hJ hγ j hz]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, gamma_sq hγ, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one,
      htr, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  rw [hT, Complex.ofReal_re]

/-- A common phase `z` of the marking cancels from `det q / ⟨e₀|q|e₀⟩⁶`. -/
theorem factor_common_phase (d : Fin 6 → ℂ) {z : ℂ} (hz : z ≠ 0) (hd : d 0 ≠ 0) :
    (∏ a, z * d a) / (z * d 0) ^ 6 = (∏ a, d a) / d 0 ^ 6 := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 6 hz)]

/-- With `c² = −1` the joint return `(1 + Re c^d)/2` is certain for `d = 0` and
impossible for `d = 2`. -/
theorem return_d0_d2 {c : ℂ} (hc : c ^ 2 = -1) : (1 + (c ^ 0).re) / 2 = 1 ∧ (1 + (c ^ 2).re) / 2 = 0 := by
  rw [hc]
  norm_num

end Cycles

end ClosedDescription.Markings
