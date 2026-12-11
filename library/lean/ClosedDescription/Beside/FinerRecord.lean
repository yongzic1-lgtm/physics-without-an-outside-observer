import Mathlib
import ClosedDescription.Ends.Markings
import ClosedDescription.Return.Reading

/-!
# The finer record of the contact of the turn plane

A joint vector of the pair is written by its matrix of coefficients `C`: an operation `X` of the first
system acts as `C ↦ X C`, of the second as `C ↦ C Xᵀ`, an operation `X ⊗ Y` on the two as `C ↦ X C Yᵀ`
(`vec_kronecker`), and the inner product is `⟨A, C⟩ = Tr(Aᴴ C)`; the pair state is `Ω = J/2`. At the turn
that arrives along `k` and leaves along `h`, with the three lines of space `a, b, c`, the contact of the plane
of the turn is an operator `K = 8 (R₊ + R₋)` on the two systems, with the chiral parts `R_σ`, and the
chirality is `Γ = i γ_h (γ_h γ_a)(γ_h γ_b)(γ_h γ_c)`. This chapter writes the same on the joint vectors.

* The product of the five lines is a sign: `γ_h γ_k γ_a γ_b γ_c = ω`, `ω = ±1`, and `Γ = i ω γ_h γ_k`
  (`volume_sign`).
* The plane of the turn is spanned by the two modes `e_t = i (γ_t ⊗ 1) Ω`, `t = h, k`, which are orthonormal
  (`orthonormal`). The chirality turns one into the other, `Γ e_k = i ω e_h`, `Γ e_h = -i ω e_k`, and acts on
  a mode from either system alike, `e_t Γᵀ = Γ e_t` (`chirality_modes`).
* The states of the two senses of the turn, `s_c = (e_k + c e_h)/√2`, `c = ±i`, are orthonormal, and on each
  the chirality from either system has the value `σ = -i ω c`, the helicity of the sense (`sense_helicity`).
* `K/8 = |e_h⟩⟨e_h| + |e_k⟩⟨e_k| = |s_i⟩⟨s_i| + |s_{-i}⟩⟨s_{-i}|` (`plane`), and each chiral part is the
  projector on the state of one sense: `R_σ = |s_c⟩⟨s_c|` for `σ = -i ω c` (`contactR_eq_ket`).
* The quarter turn `U = (1 + i γ_k)/√2` of the line `k`, made by both systems, carries `Ω` to `e_k` and
  keeps `e_h`; it carries the two normalized readings `√2 ((1 + c i γ_h)/2) Ω = (Ω + c e_h)/√2` of `h` on the
  pair at rest to the two states `s_c` (`quarter_turn`).
* The charge `Q = n̂_k - ⅓ Σ_{s ∈ C} n̂_s` is `-1` on `γ_k Ω` and `0` on `γ_h Ω` (`charge_line_states`).
* On the two line states `γ_t Ω` a common helicity has the weight `(1 - n·m)/8` and opposite helicities the
  weight zero: the transfer of the second system across the pair reverses the chirality and keeps a
  direction of space (`helicity_weight_states`).

The proofs use two finite facts: five different lines are all the lines, so a matrix that commutes with
them is a multiple of `1`; and a matrix that anticommutes with the three lines of space is a combination
of `γ_h` and `γ_k`, because `γ_t X + X γ_t` (`t = h, k`) commutes with all five (`eq_of_anti_space`).

Thing: the plane of a turn on the joint vectors of the pair, and the sense of the turn.
Unknown: the state that a sense of the turn leaves, and its helicity.
Uses: `Markings` (`omega`, `flip_one`, `omega_mul_transpose_mul`, `omega_mul_conjTranspose`, `omega_marginal`, `gamma_sq`, `gamma_anticomm`, `three_reverse`, `numberOp`, `chargeOp`, `complLines`); `Reading` (`omegaC`, `chirality`, `chirality_eq`, `gamma_mul_chirality`, `chiralProj`, `chiralProj_mul`, `conj_chiralProj`, `spaceDir`, `conj_spaceDir`, `contactK`, `contactR`, `lineTest`, `eight_lineTests`, `trace_helicity_weight`); `TwoDescriptions` (`IsFrame`, `IsFrame.eq_smul_one_of_commute`); `Motion` (`Frame`, `Frame.conj_ne`, `Frame.trace_mul`); `Observables` (`IsPairing`, `IsPairing.conjTranspose_mul`); Mathlib.
Gives: `volume_sign`, `chirality_modes`, `sense_helicity`, `orthonormal`, `vec_kronecker`, `contactR_eq_ket`, `plane`, `quarter_turn`, `charge_line_states`, `helicity_weight_states`, `finer_record`.
-/

noncomputable section

namespace ClosedDescription.FinerRecord

open scoped Matrix Kronecker

/-! ## 1. Joint vectors as vectors of sixteen coefficients -/

/-- The sixteen coefficients `C_{ij}` of a joint vector of the pair, as a vector on the pairs `(i, j)`. -/
def vec (C : Matrix (Fin 4) (Fin 4) ℂ) : Fin 4 × Fin 4 → ℂ := fun p => C p.1 p.2

/-- The projector `|C⟩⟨C|` on a joint vector, an operator on the two systems. -/
def ket (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  Matrix.vecMulVec (vec C) (star (vec C))

theorem vec_add (A B : Matrix (Fin 4) (Fin 4) ℂ) : vec (A + B) = vec A + vec B := rfl

theorem vec_sub (A B : Matrix (Fin 4) (Fin 4) ℂ) : vec (A - B) = vec A - vec B := rfl

theorem vec_smul (z : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) : vec (z • A) = z • vec A := rfl

theorem vec_zero : vec (0 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := rfl

/-- **An operation on each system** acts on the coefficients as `C ↦ X C Yᵀ`:
`(X ⊗ Y) vec C = vec (X C Yᵀ)`. -/
theorem vec_kronecker (X Y C : Matrix (Fin 4) (Fin 4) ℂ) :
    (X ⊗ₖ Y) *ᵥ vec C = vec (X * C * Yᵀ) := by
  funext p
  simp only [vec, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `|C⟩⟨C| vec D = ⟨C, D⟩ vec C`. -/
theorem ket_mulVec (C D : Matrix (Fin 4) (Fin 4) ℂ) : ket C *ᵥ vec D = (Cᴴ * D).trace • vec C := by
  funext p
  simp only [ket, vec, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `(X ⊗ Y) |C⟩⟨C| = |X C Yᵀ⟩⟨C|`. -/
theorem kronecker_mul_ket (X Y C : Matrix (Fin 4) (Fin 4) ℂ) :
    (X ⊗ₖ Y) * ket C = Matrix.vecMulVec (vec (X * C * Yᵀ)) (star (vec C)) := by
  rw [ket, Matrix.mul_vecMulVec, vec_kronecker]

/-- Two operators on the two systems that agree on every joint vector are equal. -/
theorem matrix_eq_of_mulVec {A B : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hAB : ∀ C : Matrix (Fin 4) (Fin 4) ℂ, A *ᵥ vec C = B *ᵥ vec C) : A = B := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  have hv : vec (Matrix.of fun i j => v (i, j)) = v := by
    funext p
    rfl
  simpa only [Matrix.toLin'_apply, hv] using hAB (Matrix.of fun i j => v (i, j))

/-! ## 2. Numbers -/

theorem sqrt_two_mul_self : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem inv_sqrt_two_mul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, sqrt_two_mul_self]
  norm_num

theorem star_inv_sqrt_two : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

theorem star_inv_sqrt_two_mul :
    star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [star_inv_sqrt_two, inv_sqrt_two_mul]

/-- `1/√2 = √2/2`. -/
theorem inv_sqrt_two_eq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) * (1 / 2) :=
  (eq_inv_of_mul_eq_one_left (by linear_combination (1 / 2 : ℂ) * sqrt_two_mul_self)).symm

theorem star_I : star Complex.I = -Complex.I := by
  rw [Complex.star_def, Complex.conj_I]

/-! ## 3. Five lines -/

set_option linter.unusedSimpArgs false in
/-- Five pairwise anticommuting elements of square one: their product commutes with each of them and
has the square one. -/
theorem five_product {R : Type*} [Ring R] (g0 g1 g2 g3 g4 : R) (s0 : g0 * g0 = 1) (s1 : g1 * g1 = 1)
    (s2 : g2 * g2 = 1) (s3 : g3 * g3 = 1) (s4 : g4 * g4 = 1)
    (a10 : g1 * g0 = -(g0 * g1)) (a20 : g2 * g0 = -(g0 * g2)) (a21 : g2 * g1 = -(g1 * g2))
    (a30 : g3 * g0 = -(g0 * g3)) (a31 : g3 * g1 = -(g1 * g3)) (a32 : g3 * g2 = -(g2 * g3))
    (a40 : g4 * g0 = -(g0 * g4)) (a41 : g4 * g1 = -(g1 * g4)) (a42 : g4 * g2 = -(g2 * g4))
    (a43 : g4 * g3 = -(g3 * g4)) :
    g0 * g1 * g2 * g3 * g4 * g0 = g0 * (g0 * g1 * g2 * g3 * g4) ∧
      g0 * g1 * g2 * g3 * g4 * g1 = g1 * (g0 * g1 * g2 * g3 * g4) ∧
      g0 * g1 * g2 * g3 * g4 * g2 = g2 * (g0 * g1 * g2 * g3 * g4) ∧
      g0 * g1 * g2 * g3 * g4 * g3 = g3 * (g0 * g1 * g2 * g3 * g4) ∧
      g0 * g1 * g2 * g3 * g4 * g4 = g4 * (g0 * g1 * g2 * g3 * g4) ∧
      g0 * g1 * g2 * g3 * g4 * (g0 * g1 * g2 * g3 * g4) = 1 := by
  have q0 : ∀ x, g0 * (g0 * x) = x := fun x => by rw [← mul_assoc, s0, one_mul]
  have q1 : ∀ x, g1 * (g1 * x) = x := fun x => by rw [← mul_assoc, s1, one_mul]
  have q2 : ∀ x, g2 * (g2 * x) = x := fun x => by rw [← mul_assoc, s2, one_mul]
  have q3 : ∀ x, g3 * (g3 * x) = x := fun x => by rw [← mul_assoc, s3, one_mul]
  have q4 : ∀ x, g4 * (g4 * x) = x := fun x => by rw [← mul_assoc, s4, one_mul]
  have b10 : ∀ x, g1 * (g0 * x) = -(g0 * (g1 * x)) := fun x => by
    rw [← mul_assoc, a10, neg_mul, mul_assoc]
  have b20 : ∀ x, g2 * (g0 * x) = -(g0 * (g2 * x)) := fun x => by
    rw [← mul_assoc, a20, neg_mul, mul_assoc]
  have b21 : ∀ x, g2 * (g1 * x) = -(g1 * (g2 * x)) := fun x => by
    rw [← mul_assoc, a21, neg_mul, mul_assoc]
  have b30 : ∀ x, g3 * (g0 * x) = -(g0 * (g3 * x)) := fun x => by
    rw [← mul_assoc, a30, neg_mul, mul_assoc]
  have b31 : ∀ x, g3 * (g1 * x) = -(g1 * (g3 * x)) := fun x => by
    rw [← mul_assoc, a31, neg_mul, mul_assoc]
  have b32 : ∀ x, g3 * (g2 * x) = -(g2 * (g3 * x)) := fun x => by
    rw [← mul_assoc, a32, neg_mul, mul_assoc]
  have b40 : ∀ x, g4 * (g0 * x) = -(g0 * (g4 * x)) := fun x => by
    rw [← mul_assoc, a40, neg_mul, mul_assoc]
  have b41 : ∀ x, g4 * (g1 * x) = -(g1 * (g4 * x)) := fun x => by
    rw [← mul_assoc, a41, neg_mul, mul_assoc]
  have b42 : ∀ x, g4 * (g2 * x) = -(g2 * (g4 * x)) := fun x => by
    rw [← mul_assoc, a42, neg_mul, mul_assoc]
  have b43 : ∀ x, g4 * (g3 * x) = -(g3 * (g4 * x)) := fun x => by
    rw [← mul_assoc, a43, neg_mul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_assoc, mul_neg, neg_mul, neg_neg, mul_one, s0, s1, s2, s3, s4, q0, q1, q2, q3, q4,
      a10, a20, a21, a30, a31, a32, a40, a41, a42, a43, b10, b20, b21, b30, b31, b32, b40, b41, b42, b43]

/-- Five different lines are all the lines. -/
theorem five_lines_univ {h k a b c : Fin 5} (hhk : h ≠ k) (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({h, k, a, b, c} : Finset (Fin 5)) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp [hhk, hha, hhb, hhc, hka, hkb, hkc, hab, hac, hbc]

/-- A property of the five different lines is a property of every line. -/
theorem forall_line {h k a b c : Fin 5} (hhk : h ≠ k) (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {P : Fin 5 → Prop} (ph : P h) (pk : P k) (pa : P a) (pb : P b) (pc : P c) (s : Fin 5) : P s := by
  have hs : s ∈ ({h, k, a, b, c} : Finset (Fin 5)) := by
    rw [five_lines_univ hhk hha hhb hhc hka hkb hkc hab hac hbc]
    exact Finset.mem_univ s
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- A frame of a pairing is a frame of five lines. -/
theorem frame_of (hγ : IsFrame J γ) : Motion.Frame γ := ⟨fun s => (hγ.shared s).1, hγ.rel⟩

/-- For a Hermitian matrix, `(Hᵀ)ᴴ = Hᵀ`. -/
theorem conjTranspose_transpose_of_herm {H : Matrix (Fin 4) (Fin 4) ℂ} (hH : Hᴴ = H) : (Hᵀ)ᴴ = Hᵀ := by
  ext a b
  have e := congrFun (congrFun hH a) b
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at e ⊢
  rw [← e, star_star]

/-! ## 4. The product of the five lines -/

section Volume

variable {h k a b c : Fin 5}

/-- The product of the five lines commutes with every line. -/
theorem volume_commute (hγ : IsFrame J γ) (hhk : h ≠ k) (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : Fin 5) :
    γ h * γ k * γ a * γ b * γ c * γ s = γ s * (γ h * γ k * γ a * γ b * γ c) := by
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := five_product (γ h) (γ k) (γ a) (γ b) (γ c)
    (Markings.gamma_sq hγ h) (Markings.gamma_sq hγ k) (Markings.gamma_sq hγ a)
    (Markings.gamma_sq hγ b) (Markings.gamma_sq hγ c)
    (Markings.gamma_anticomm hγ hhk.symm) (Markings.gamma_anticomm hγ hha.symm)
    (Markings.gamma_anticomm hγ hka.symm) (Markings.gamma_anticomm hγ hhb.symm)
    (Markings.gamma_anticomm hγ hkb.symm) (Markings.gamma_anticomm hγ hab.symm)
    (Markings.gamma_anticomm hγ hhc.symm) (Markings.gamma_anticomm hγ hkc.symm)
    (Markings.gamma_anticomm hγ hac.symm) (Markings.gamma_anticomm hγ hbc.symm)
  exact forall_line hhk hha hhb hhc hka hkb hkc hab hac hbc
    (P := fun s => γ h * γ k * γ a * γ b * γ c * γ s = γ s * (γ h * γ k * γ a * γ b * γ c))
    c0 c1 c2 c3 c4 s

/-- The product of the five lines has the square one. -/
theorem volume_sq (hγ : IsFrame J γ) (hhk : h ≠ k) (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    γ h * γ k * γ a * γ b * γ c * (γ h * γ k * γ a * γ b * γ c) = 1 :=
  (five_product (γ h) (γ k) (γ a) (γ b) (γ c)
    (Markings.gamma_sq hγ h) (Markings.gamma_sq hγ k) (Markings.gamma_sq hγ a)
    (Markings.gamma_sq hγ b) (Markings.gamma_sq hγ c)
    (Markings.gamma_anticomm hγ hhk.symm) (Markings.gamma_anticomm hγ hha.symm)
    (Markings.gamma_anticomm hγ hka.symm) (Markings.gamma_anticomm hγ hhb.symm)
    (Markings.gamma_anticomm hγ hkb.symm) (Markings.gamma_anticomm hγ hab.symm)
    (Markings.gamma_anticomm hγ hhc.symm) (Markings.gamma_anticomm hγ hkc.symm)
    (Markings.gamma_anticomm hγ hac.symm) (Markings.gamma_anticomm hγ hbc.symm)).2.2.2.2.2

/-- The product of the five lines is a multiple of `1`. -/
theorem volume_exists (hγ : IsFrame J γ) (hhk : h ≠ k) (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ ω : ℂ, γ h * γ k * γ a * γ b * γ c = ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  ⟨_, hγ.eq_smul_one_of_commute (volume_commute hγ hhk hha hhb hhc hka hkb hkc hab hac hbc)⟩

/-- The multiple is a sign. -/
theorem volume_eq_one_or (hγ : IsFrame J γ) (hhk : h ≠ k) (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {ω : ℂ}
    (hω : γ h * γ k * γ a * γ b * γ c = ω • 1) : ω = 1 ∨ ω = -1 := by
  have h1 := volume_sq hγ hhk hha hhb hhc hka hkb hkc hab hac hbc
  rw [hω, smul_mul_smul_comm, Matrix.one_mul] at h1
  have h2 := congrFun (congrFun h1 0) 0
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  exact mul_self_eq_one_iff.1 h2

/-- `ω_C = γ_a γ_b γ_c = -ω γ_h γ_k`. -/
theorem omegaC_eq_volume (hγ : IsFrame J γ) (hhk : h ≠ k) {ω : ℂ}
    (hω : γ h * γ k * γ a * γ b * γ c = ω • 1) : Reading.omegaC γ a b c = -(ω • (γ h * γ k)) := by
  have qh : ∀ X, γ h * (γ h * X) = X := fun X => by
    rw [← Matrix.mul_assoc, Markings.gamma_sq hγ, Matrix.one_mul]
  have qk : ∀ X, γ k * (γ k * X) = X := fun X => by
    rw [← Matrix.mul_assoc, Markings.gamma_sq hγ, Matrix.one_mul]
  have e1 : γ a * γ b * γ c = γ k * γ h * (γ h * γ k * γ a * γ b * γ c) := by
    simp only [Matrix.mul_assoc, qh, qk]
  unfold Reading.omegaC
  rw [e1, hω, Matrix.mul_smul, Matrix.mul_one, Markings.gamma_anticomm hγ hhk.symm, smul_neg]

/-- **The chirality is `i ω γ_h γ_k`.** -/
theorem chirality_eq_volume (hγ : IsFrame J γ) (hhk : h ≠ k) (hhb : h ≠ b) {ω : ℂ}
    (hω : γ h * γ k * γ a * γ b * γ c = ω • 1) :
    Reading.chirality γ h a b c = (Complex.I * ω) • (γ h * γ k) := by
  rw [Reading.chirality_eq (frame_of hγ) hhb, omegaC_eq_volume hγ hhk hω, smul_neg, neg_neg, smul_smul]

/-- **The sign of the five.** For a frame and five different lines the product of the five is a
multiple `ω` of `1`; `ω = ±1`; and the chirality is `Γ = i ω γ_h γ_k`. -/
theorem volume_sign (hγ : IsFrame J γ) (hhk : h ≠ k) (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ ω : ℂ, γ h * γ k * γ a * γ b * γ c = ω • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
      ∀ ω : ℂ, γ h * γ k * γ a * γ b * γ c = ω • 1 →
        (ω = 1 ∨ ω = -1) ∧ Reading.chirality γ h a b c = (Complex.I * ω) • (γ h * γ k) :=
  ⟨volume_exists hγ hhk hha hhb hhc hka hkb hkc hab hac hbc, fun _ hω =>
    ⟨volume_eq_one_or hγ hhk hha hhb hhc hka hkb hkc hab hac hbc hω,
      chirality_eq_volume hγ hhk hhb hω⟩⟩

end Volume

/-! ## 5. The two modes of the plane and the two senses of the turn -/

/-- The mode `e_t = i (γ_t ⊗ 1) Ω` of the line `t`, by its coefficients. -/
def mode (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (t : Fin 5) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.I • (γ t * Markings.omega J)

/-- The state of a sense of the turn, `s_c = (e_k + c e_h)/√2`. -/
def sense (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h k : Fin 5) (c : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (mode J γ k + c • mode J γ h)

/-- `Ωᴴ Ω = ¼`. -/
theorem omega_conjTranspose_mul (hJ : IsPairing J) :
    (Markings.omega J)ᴴ * Markings.omega J = (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold Markings.omega
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hJ.conjTranspose_mul, smul_smul]
  congr 1
  rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  norm_num

/-- The transfer across the pair reverses the product of the three lines of space: `Ω ω_Cᵀ = -ω_C Ω`. -/
theorem omega_mul_omegaC_transpose (hγ : IsFrame J γ) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    Markings.omega J * (Reading.omegaC γ a b c)ᵀ = -(Reading.omegaC γ a b c * Markings.omega J) := by
  unfold Reading.omegaC
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Markings.omega_mul_transpose_mul hγ,
    Markings.omega_mul_transpose_mul hγ, Markings.flip_one hγ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Markings.three_reverse hγ hab hac hbc, neg_mul]

/-- **The transfer reverses the chirality**: `Ω Γᵀ = -Γ Ω`. -/
theorem omega_mul_chirality_transpose (hγ : IsFrame J γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    Markings.omega J * (Reading.chirality γ h a b c)ᵀ =
      -(Reading.chirality γ h a b c * Markings.omega J) := by
  rw [Reading.chirality_eq (frame_of hγ) hhb, Matrix.transpose_neg, Matrix.transpose_smul, mul_neg,
    Matrix.mul_smul, omega_mul_omegaC_transpose hγ hab hac hbc, neg_mul, Matrix.smul_mul, smul_neg]

/-- **The chirality acts on a mode from either system alike** (a line `t` outside space). -/
theorem mode_mul_chirality_transpose (hγ : IsFrame J γ) {h a b c t : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c) :
    mode J γ t * (Reading.chirality γ h a b c)ᵀ = Reading.chirality γ h a b c * mode J γ t := by
  unfold mode
  rw [Matrix.smul_mul, Matrix.mul_assoc, omega_mul_chirality_transpose hγ hhb hab hac hbc, mul_neg,
    ← Matrix.mul_assoc, Reading.gamma_mul_chirality (frame_of hγ) hhb hta htb htc, neg_mul, neg_neg,
    Matrix.mul_smul, Matrix.mul_assoc]

theorem chirality_mul_mode_k (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k) (hhb : h ≠ b)
    {ω : ℂ} (hω : γ h * γ k * γ a * γ b * γ c = ω • 1) :
    Reading.chirality γ h a b c * mode J γ k = (Complex.I * ω) • mode J γ h := by
  rw [chirality_eq_volume hγ hhk hhb hω]
  unfold mode
  rw [smul_mul_smul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc (γ k), Markings.gamma_sq hγ,
    Matrix.one_mul, smul_smul]

theorem chirality_mul_mode_h (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k) (hhb : h ≠ b)
    {ω : ℂ} (hω : γ h * γ k * γ a * γ b * γ c = ω • 1) :
    Reading.chirality γ h a b c * mode J γ h = -(Complex.I * ω) • mode J γ k := by
  rw [chirality_eq_volume hγ hhk hhb hω]
  unfold mode
  rw [smul_mul_smul_comm, ← Matrix.mul_assoc, Motion.Frame.conj_ne (frame_of hγ) hhk, neg_mul, smul_neg,
    smul_smul, neg_mul, neg_smul]

/-- **The chirality on the modes.** The chirality on the two modes of the plane. -/
theorem chirality_modes (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k) (hha : h ≠ a)
    (hhb : h ≠ b) (hhc : h ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {ω : ℂ} (hω : γ h * γ k * γ a * γ b * γ c = ω • 1) :
    Reading.chirality γ h a b c * mode J γ k = (Complex.I * ω) • mode J γ h ∧
      Reading.chirality γ h a b c * mode J γ h = -(Complex.I * ω) • mode J γ k ∧
      mode J γ h * (Reading.chirality γ h a b c)ᵀ = Reading.chirality γ h a b c * mode J γ h ∧
      mode J γ k * (Reading.chirality γ h a b c)ᵀ = Reading.chirality γ h a b c * mode J γ k :=
  ⟨chirality_mul_mode_k hγ hhk hhb hω, chirality_mul_mode_h hγ hhk hhb hω,
    mode_mul_chirality_transpose hγ hhb hab hac hbc hha hhb hhc,
    mode_mul_chirality_transpose hγ hhb hab hac hbc hka hkb hkc⟩

/-- **The helicity of a sense.** On the state `s_c` of a sense of the turn, `c = ±i`, the chirality
from either system has the value `σ = -i ω c`. -/
theorem sense_helicity (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k) (hha : h ≠ a)
    (hhb : h ≠ b) (hhc : h ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {ω : ℂ} (hω : γ h * γ k * γ a * γ b * γ c = ω • 1) (z : ℂ)
    (hz : z = Complex.I ∨ z = -Complex.I) :
    Reading.chirality γ h a b c * sense J γ h k z = (-(Complex.I * ω * z)) • sense J γ h k z ∧
      sense J γ h k z * (Reading.chirality γ h a b c)ᵀ = (-(Complex.I * ω * z)) • sense J γ h k z := by
  have hzz : z * z = -1 := by
    rcases hz with rfl | rfl
    · exact Complex.I_mul_I
    · rw [neg_mul_neg, Complex.I_mul_I]
  have hG : Reading.chirality γ h a b c * sense J γ h k z = (-(Complex.I * ω * z)) • sense J γ h k z := by
    unfold sense
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, chirality_mul_mode_k hγ hhk hhb hω,
      chirality_mul_mode_h hγ hhk hhb hω]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * ω) * mode J γ h i j) * hzz
  have hT : sense J γ h k z * (Reading.chirality γ h a b c)ᵀ =
      Reading.chirality γ h a b c * sense J γ h k z := by
    unfold sense
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul,
      mode_mul_chirality_transpose hγ hhb hab hac hbc hka hkb hkc,
      mode_mul_chirality_transpose hγ hhb hab hac hbc hha hhb hhc, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_smul]
  exact ⟨hG, hT.trans hG⟩

/-- `e_tᴴ = -i Ωᴴ γ_t`. -/
theorem conjTranspose_mode (hγ : IsFrame J γ) (t : Fin 5) :
    (mode J γ t)ᴴ = (-Complex.I) • ((Markings.omega J)ᴴ * γ t) := by
  unfold mode
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (hγ.shared t).1, star_I]

/-- The modes of the lines are orthonormal: `⟨e_s, e_t⟩ = δ_st`. -/
theorem inner_mode (hJ : IsPairing J) (hγ : IsFrame J γ) (s t : Fin 5) :
    ((mode J γ s)ᴴ * mode J γ t).trace = if s = t then 1 else 0 := by
  rw [conjTranspose_mode hγ, mode, smul_mul_smul_comm, Matrix.trace_smul,
    show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (γ s), Markings.omega_marginal hJ, Motion.Frame.trace_mul (frame_of hγ)]
  split_ifs <;> norm_num

theorem inner_mode_self (hJ : IsPairing J) (hγ : IsFrame J γ) (t : Fin 5) :
    ((mode J γ t)ᴴ * mode J γ t).trace = 1 := by
  rw [inner_mode hJ hγ, ite_eq_left rfl]

theorem inner_mode_ne (hJ : IsPairing J) (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) :
    ((mode J γ s)ᴴ * mode J γ t).trace = 0 := by
  rw [inner_mode hJ hγ, ite_eq_right hst]

/-- `⟨s_c, s_c'⟩ = (1 + c̄ c')/2`. -/
theorem inner_sense (hJ : IsPairing J) (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k) (z z' : ℂ) :
    ((sense J γ h k z)ᴴ * sense J γ h k z').trace = 1 / 2 * (1 + star z * z') := by
  have hα := star_inv_sqrt_two_mul
  unfold sense
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    inner_mode_self hJ hγ, inner_mode_ne hJ hγ hhk, inner_mode_ne hJ hγ hhk.symm]
  linear_combination (1 + star z * z') * hα

/-- **Orthonormal.** The two modes are orthonormal, and so are the states of the two senses. -/
theorem orthonormal (hJ : IsPairing J) (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k) :
    (∀ t : Fin 5, ((mode J γ t)ᴴ * mode J γ t).trace = 1) ∧
      ((mode J γ h)ᴴ * mode J γ k).trace = 0 ∧
      (∀ z : ℂ, z = Complex.I ∨ z = -Complex.I → ((sense J γ h k z)ᴴ * sense J γ h k z).trace = 1) ∧
      ((sense J γ h k Complex.I)ᴴ * sense J γ h k (-Complex.I)).trace = 0 := by
  refine ⟨inner_mode_self hJ hγ, inner_mode_ne hJ hγ hhk, fun z hz => ?_, ?_⟩
  · rw [inner_sense hJ hγ hhk]
    rcases hz with rfl | rfl
    · rw [star_I]
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    · rw [star_neg, star_I]
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · rw [inner_sense hJ hγ hhk, star_I]
    linear_combination (1 / 2 : ℂ) * Complex.I_sq

/-! ## 6. The plane of the turn -/

/-- A matrix that anticommutes with `A` and with `X`: `B X + X B` commutes with `A`, if `A`
anticommutes with `B`. -/
theorem anticomm_sum_comm {A B X : Matrix (Fin 4) (Fin 4) ℂ} (hAB : A * B = -(B * A))
    (hAX : A * X = -(X * A)) : (B * X + X * B) * A = A * (B * X + X * B) := by
  have hAB' : ∀ Z, A * (B * Z) = -(B * (A * Z)) := fun Z => by
    rw [← Matrix.mul_assoc, hAB, neg_mul, Matrix.mul_assoc]
  have hAX' : ∀ Z, A * (X * Z) = -(X * (A * Z)) := fun Z => by
    rw [← Matrix.mul_assoc, hAX, neg_mul, Matrix.mul_assoc]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hAB, hAX, hAB', hAX', mul_neg, neg_neg]

/-- **A matrix that anticommutes with the three lines of space is a combination of `γ_h` and `γ_k`**:
`X = ¼ Tr(γ_h X) γ_h + ¼ Tr(γ_k X) γ_k`. -/
theorem eq_of_anti_space (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k) (hha : h ≠ a)
    (hhb : h ≠ b) (hhc : h ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {X : Matrix (Fin 4) (Fin 4) ℂ} (ha : γ a * X = -(X * γ a))
    (hb : γ b * X = -(X * γ b)) (hc : γ c * X = -(X * γ c)) :
    X = ((γ h * X).trace / 4) • γ h + ((γ k * X).trace / 4) • γ k := by
  obtain ⟨ω, hω⟩ := volume_exists hγ hhk hha hhb hhc hka hkb hkc hab hac hbc
  have hω1 := volume_eq_one_or hγ hhk hha hhb hhc hka hkb hkc hab hac hbc hω
  have hω0 : ω ≠ 0 := by
    rcases hω1 with rfl | rfl <;> norm_num
  have hC : γ a * γ b * γ c = -(ω • (γ h * γ k)) := omegaC_eq_volume hγ hhk hω
  have qh : ∀ Z, γ h * (γ h * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, Markings.gamma_sq hγ, Matrix.one_mul]
  have qk : ∀ Z, γ k * (γ k * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, Markings.gamma_sq hγ, Matrix.one_mul]
  -- the product of the three lines of space anticommutes with `X`
  have hW : γ a * γ b * γ c * X = -(X * (γ a * γ b * γ c)) := by
    have ha' : ∀ Z, γ a * (X * Z) = -(X * (γ a * Z)) := fun Z => by
      rw [← Matrix.mul_assoc, ha, neg_mul, Matrix.mul_assoc]
    have hb' : ∀ Z, γ b * (X * Z) = -(X * (γ b * Z)) := fun Z => by
      rw [← Matrix.mul_assoc, hb, neg_mul, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc, hc, ha', hb', mul_neg, neg_neg]
  -- hence so does `γ_h γ_k`
  have R : γ h * γ k * X = -(X * (γ h * γ k)) := by
    rw [hC, neg_mul, Matrix.smul_mul, mul_neg, Matrix.mul_smul, neg_neg] at hW
    refine smul_right_injective _ hω0 ?_
    show ω • (γ h * γ k * X) = ω • -(X * (γ h * γ k))
    rw [smul_neg, ← hW, neg_neg]
  have E1 : γ k * X * γ h = γ h * X * γ k := by
    calc γ k * X * γ h = γ h * (γ h * γ k * X) * γ h := by simp only [Matrix.mul_assoc, qh]
      _ = γ h * (-(X * (γ h * γ k))) * γ h := by rw [R]
      _ = -(γ h * X * γ h * (γ k * γ h)) := by simp only [mul_neg, neg_mul, Matrix.mul_assoc]
      _ = γ h * X * γ h * (γ h * γ k) := by
          rw [Markings.gamma_anticomm hγ hhk.symm, mul_neg, neg_neg]
      _ = γ h * X * γ k := by simp only [Matrix.mul_assoc, qh]
  have E2 : γ k * X * γ k = -(γ h * X * γ h) := by
    calc γ k * X * γ k = γ h * (γ h * γ k * X) * γ k := by simp only [Matrix.mul_assoc, qh]
      _ = γ h * (-(X * (γ h * γ k))) * γ k := by rw [R]
      _ = -(γ h * X * γ h * (γ k * γ k)) := by simp only [mul_neg, neg_mul, Matrix.mul_assoc]
      _ = -(γ h * X * γ h) := by rw [Markings.gamma_sq hγ, Matrix.mul_one]
  -- `γ_h X + X γ_h` and `γ_k X + X γ_k` commute with the five lines
  have Bh_h : (γ h * X + X * γ h) * γ h = γ h * (γ h * X + X * γ h) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, qh, Markings.gamma_sq hγ, Matrix.mul_one]
    abel
  have Bh_k : (γ h * X + X * γ h) * γ k = γ k * (γ h * X + X * γ h) := by
    have e : γ k * (γ h * X + X * γ h) = X * (γ h * γ k) + γ h * X * γ k := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Markings.gamma_anticomm hγ hhk.symm,
        neg_mul, R, neg_neg, E1]
    rw [e, Matrix.add_mul, Matrix.mul_assoc X]
    abel
  have Bk_k : (γ k * X + X * γ k) * γ k = γ k * (γ k * X + X * γ k) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, qk, Markings.gamma_sq hγ, Matrix.mul_one]
    abel
  have Bk_h : (γ k * X + X * γ k) * γ h = γ h * (γ k * X + X * γ k) := by
    have e : γ h * (γ k * X + X * γ k) = X * (γ k * γ h) + γ k * X * γ h := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R, ← E1,
        Markings.gamma_anticomm hγ hhk.symm, mul_neg]
    rw [e, Matrix.add_mul, Matrix.mul_assoc X]
    abel
  have hBh : γ h * X + X * γ h = ((γ h * X + X * γ h).trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    hγ.eq_smul_one_of_commute (forall_line hhk hha hhb hhc hka hkb hkc hab hac hbc
      (P := fun s => (γ h * X + X * γ h) * γ s = γ s * (γ h * X + X * γ h)) Bh_h Bh_k
      (anticomm_sum_comm (Markings.gamma_anticomm hγ hha.symm) ha)
      (anticomm_sum_comm (Markings.gamma_anticomm hγ hhb.symm) hb)
      (anticomm_sum_comm (Markings.gamma_anticomm hγ hhc.symm) hc))
  have hBk : γ k * X + X * γ k = ((γ k * X + X * γ k).trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    hγ.eq_smul_one_of_commute (forall_line hhk hha hhb hhc hka hkb hkc hab hac hbc
      (P := fun s => (γ k * X + X * γ k) * γ s = γ s * (γ k * X + X * γ k)) Bk_h Bk_k
      (anticomm_sum_comm (Markings.gamma_anticomm hγ hka.symm) ha)
      (anticomm_sum_comm (Markings.gamma_anticomm hγ hkb.symm) hb)
      (anticomm_sum_comm (Markings.gamma_anticomm hγ hkc.symm) hc))
  have tBh : (γ h * X + X * γ h).trace = 2 * (γ h * X).trace := by
    rw [Matrix.trace_add, Matrix.trace_mul_comm X (γ h)]
    ring
  have tBk : (γ k * X + X * γ k).trace = 2 * (γ k * X).trace := by
    rw [Matrix.trace_add, Matrix.trace_mul_comm X (γ k)]
    ring
  have hsum : γ h * (γ h * X + X * γ h) + γ k * (γ k * X + X * γ k) = (2 : ℂ) • X := by
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, Markings.gamma_sq hγ, Matrix.one_mul]
    rw [E2, two_smul]
    abel
  have e2 : (2 : ℂ) • X = (2 : ℂ) • (((γ h * X).trace / 4) • γ h + ((γ k * X).trace / 4) • γ k) := by
    rw [← hsum, hBh, hBk, tBh, tBk, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one]
    module
  exact smul_right_injective _ two_ne_zero e2

/-- **A joint vector that the three lines of space reverse lies in the plane of the turn**:
`Y = ⟨e_h, Y⟩ e_h + ⟨e_k, Y⟩ e_k`. -/
theorem eq_plane_of_conj (hJ : IsPairing J) (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k)
    (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {Y : Matrix (Fin 4) (Fin 4) ℂ} (ha : γ a * Y * (γ a)ᵀ = -Y)
    (hb : γ b * Y * (γ b)ᵀ = -Y) (hc : γ c * Y * (γ c)ᵀ = -Y) :
    Y = ((mode J γ h)ᴴ * Y).trace • mode J γ h + ((mode J γ k)ᴴ * Y).trace • mode J γ k := by
  obtain ⟨X, hX⟩ : ∃ X, X = (4 : ℂ) • (Y * (Markings.omega J)ᴴ) := ⟨_, rfl⟩
  have hXY : X * Markings.omega J = Y := by
    rw [hX, Matrix.smul_mul, Matrix.mul_assoc, omega_conjTranspose_mul hJ, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
    norm_num
  have hinv : Markings.omega J * ((4 : ℂ) • (Markings.omega J)ᴴ) = 1 := by
    rw [Matrix.mul_smul, Markings.omega_mul_conjTranspose hJ, smul_smul]
    norm_num
  have anti : ∀ j, γ j * Y * (γ j)ᵀ = -Y → γ j * X = -(X * γ j) := by
    intro j hj
    have e0 : γ j * Y * (γ j)ᵀ = γ j * X * γ j * Markings.omega J := by
      rw [← hXY]
      simp only [Matrix.mul_assoc, Markings.flip_one hγ]
    have e1 : γ j * X * γ j * Markings.omega J * ((4 : ℂ) • (Markings.omega J)ᴴ) =
        -(X * Markings.omega J) * ((4 : ℂ) • (Markings.omega J)ᴴ) := by
      rw [← e0, hj, hXY]
    rw [Matrix.mul_assoc (γ j * X * γ j), hinv, Matrix.mul_one, neg_mul, Matrix.mul_assoc X, hinv,
      Matrix.mul_one] at e1
    calc γ j * X = γ j * X * γ j * γ j := by
          rw [Matrix.mul_assoc (γ j * X), Markings.gamma_sq hγ, Matrix.mul_one]
      _ = -(X * γ j) := by rw [e1, neg_mul]
  have hspan := eq_of_anti_space hγ hhk hha hhb hhc hka hkb hkc hab hac hbc (anti a ha) (anti b hb)
    (anti c hc)
  have coeff : ∀ t : Fin 5, ((mode J γ t)ᴴ * Y).trace • mode J γ t =
      ((γ t * X).trace / 4) • (γ t * Markings.omega J) := by
    intro t
    have hT : (γ t * X).trace = 4 * ((Markings.omega J)ᴴ * γ t * Y).trace := by
      rw [hX, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc]
    rw [conjTranspose_mode hγ, mode, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_smul, hT]
    congr 1
    linear_combination (-((Markings.omega J)ᴴ * γ t * Y).trace) * Complex.I_sq
  calc Y = X * Markings.omega J := hXY.symm
    _ = (((γ h * X).trace / 4) • γ h + ((γ k * X).trace / 4) • γ k) * Markings.omega J := by
        rw [← hspan]
    _ = ((γ h * X).trace / 4) • (γ h * Markings.omega J) +
          ((γ k * X).trace / 4) • (γ k * Markings.omega J) := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    _ = _ := by rw [coeff h, coeff k]

/-- A number operator reverses what it keeps: `(γ_j ⊗ γ_j) n̂_j C = -n̂_j C`. -/
theorem numberOp_conj (hγ : IsFrame J γ) (j : Fin 5) (Z : Matrix (Fin 4) (Fin 4) ℂ) :
    γ j * Markings.numberOp γ j Z * (γ j)ᵀ = -Markings.numberOp γ j Z := by
  unfold Markings.numberOp
  have hT : (γ j)ᵀ * (γ j)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Markings.gamma_sq hγ, Matrix.transpose_one]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← smul_neg, neg_sub]
  congr 1
  congr 1
  rw [show γ j * (γ j * Z * (γ j)ᵀ) * (γ j)ᵀ = γ j * γ j * Z * ((γ j)ᵀ * (γ j)ᵀ) by
      simp only [Matrix.mul_assoc],
    Markings.gamma_sq hγ, hT, Matrix.one_mul, Matrix.mul_one]

/-- The number operators of two different lines commute: a joint vector that `γ_i ⊗ γ_i` reverses is
still reversed after `n̂_j`. -/
theorem numberOp_conj_other (hγ : IsFrame J γ) {i j : Fin 5} (hij : i ≠ j) {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : γ i * Z * (γ i)ᵀ = -Z) :
    γ i * Markings.numberOp γ j Z * (γ i)ᵀ = -Markings.numberOp γ j Z := by
  unfold Markings.numberOp
  have hTT : (γ j)ᵀ * (γ i)ᵀ = -((γ i)ᵀ * (γ j)ᵀ) := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Markings.gamma_anticomm hγ hij,
      Matrix.transpose_neg]
  have e : γ i * (γ j * Z * (γ j)ᵀ) * (γ i)ᵀ = -(γ j * Z * (γ j)ᵀ) := by
    calc γ i * (γ j * Z * (γ j)ᵀ) * (γ i)ᵀ = γ i * γ j * Z * ((γ j)ᵀ * (γ i)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = γ j * γ i * Z * ((γ i)ᵀ * (γ j)ᵀ) := by
          rw [Markings.gamma_anticomm hγ hij, hTT, neg_mul, mul_neg, neg_mul, neg_neg]
      _ = γ j * (γ i * Z * (γ i)ᵀ) * (γ j)ᵀ := by simp only [Matrix.mul_assoc]
      _ = -(γ j * Z * (γ j)ᵀ) := by rw [hZ, mul_neg, neg_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, e, hZ, ← smul_neg, neg_sub,
    sub_neg_eq_add, neg_add_eq_sub]

/-- The number operator of a line `j` keeps the inner product with the mode of another line `t`. -/
theorem inner_mode_numberOp (hγ : IsFrame J γ) {t j : Fin 5} (htj : t ≠ j) (Z : Matrix (Fin 4) (Fin 4) ℂ) :
    ((mode J γ t)ᴴ * Markings.numberOp γ j Z).trace = ((mode J γ t)ᴴ * Z).trace := by
  have hh : (γ j)ᴴ = γ j := (hγ.shared j).1
  have hconj : γ j * mode J γ t * (γ j)ᵀ = -mode J γ t := by
    unfold mode
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (γ j * γ t) (Markings.omega J), Markings.flip_one hγ, ← Matrix.mul_assoc,
      Motion.Frame.conj_ne (frame_of hγ) htj.symm, neg_mul, smul_neg]
  have e1 : (γ j * mode J γ t * (γ j)ᵀ)ᴴ = (γ j)ᵀ * (mode J γ t)ᴴ * γ j := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hh, conjTranspose_transpose_of_herm hh,
      Matrix.mul_assoc]
  have hT : ((mode J γ t)ᴴ * (γ j * Z * (γ j)ᵀ)).trace = -((mode J γ t)ᴴ * Z).trace := by
    calc ((mode J γ t)ᴴ * (γ j * Z * (γ j)ᵀ)).trace
        = ((mode J γ t)ᴴ * γ j * Z * (γ j)ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = ((γ j)ᵀ * ((mode J γ t)ᴴ * γ j * Z)).trace := Matrix.trace_mul_comm _ _
      _ = ((γ j * mode J γ t * (γ j)ᵀ)ᴴ * Z).trace := by
          rw [e1]
          simp only [Matrix.mul_assoc]
      _ = -((mode J γ t)ᴴ * Z).trace := by
          rw [hconj, Matrix.conjTranspose_neg, neg_mul, Matrix.trace_neg]
  unfold Markings.numberOp
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, hT, smul_eq_mul]
  ring

/-- The test of a line on the two systems acts on a joint vector as the number operator. -/
theorem lineTest_mulVec_vec (j : Fin 5) (Z : Matrix (Fin 4) (Fin 4) ℂ) :
    Reading.lineTest γ j *ᵥ vec Z = vec (Markings.numberOp γ j Z) := by
  unfold Reading.lineTest Markings.numberOp
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, vec_kronecker, vec_smul, vec_sub]

/-- `K/8 = n̂_a n̂_b n̂_c`. -/
theorem contactK_div_eight (a b c : Fin 5) :
    (1 / 8 : ℂ) • Reading.contactK γ a b c =
      Reading.lineTest γ a * Reading.lineTest γ b * Reading.lineTest γ c := by
  rw [← Reading.eight_lineTests, smul_smul]
  norm_num

/-- **The contact of the turn plane is eight times the projector on the two modes**:
`K/8 = |e_h⟩⟨e_h| + |e_k⟩⟨e_k|`. -/
theorem plane_modes (hJ : IsPairing J) (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k)
    (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (1 / 8 : ℂ) • Reading.contactK γ a b c = ket (mode J γ h) + ket (mode J γ k) := by
  apply matrix_eq_of_mulVec
  intro C
  rw [contactK_div_eight, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, lineTest_mulVec_vec,
    lineTest_mulVec_vec, lineTest_mulVec_vec, Matrix.add_mulVec, ket_mulVec, ket_mulVec]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Markings.numberOp γ a (Markings.numberOp γ b (Markings.numberOp γ c C)) :=
    ⟨_, rfl⟩
  rw [← hY]
  have hYa : γ a * Y * (γ a)ᵀ = -Y := by
    rw [hY]
    exact numberOp_conj hγ a _
  have hYb : γ b * Y * (γ b)ᵀ = -Y := by
    rw [hY]
    exact numberOp_conj_other hγ hab.symm (numberOp_conj hγ b _)
  have hYc : γ c * Y * (γ c)ᵀ = -Y := by
    rw [hY]
    exact numberOp_conj_other hγ hac.symm (numberOp_conj_other hγ hbc.symm (numberOp_conj hγ c _))
  have hin : ∀ t, t ≠ a → t ≠ b → t ≠ c → ((mode J γ t)ᴴ * Y).trace = ((mode J γ t)ᴴ * C).trace := by
    intro t hta htb htc
    rw [hY, inner_mode_numberOp hγ hta, inner_mode_numberOp hγ htb, inner_mode_numberOp hγ htc]
  rw [eq_plane_of_conj hJ hγ hhk hha hhb hhc hka hkb hkc hab hac hbc hYa hYb hYc, hin h hha hhb hhc,
    hin k hka hkb hkc, vec_add, vec_smul, vec_smul]

/-- The two senses together are the two modes: `|s_i⟩⟨s_i| + |s_{-i}⟩⟨s_{-i}| = |e_h⟩⟨e_h| + |e_k⟩⟨e_k|`. -/
theorem ket_senses {h k : Fin 5} :
    ket (sense J γ h k Complex.I) + ket (sense J γ h k (-Complex.I)) =
      ket (mode J γ h) + ket (mode J γ k) := by
  have hα := star_inv_sqrt_two_mul
  ext p q
  simp only [ket, sense, vec, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul', star_add, star_neg, star_I]
  linear_combination (2 * mode J γ k p.1 p.2 * star (mode J γ k q.1 q.2) +
      2 * mode J γ h p.1 p.2 * star (mode J γ h q.1 q.2)) * hα +
    (-2 * mode J γ h p.1 p.2 * star (mode J γ h q.1 q.2) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * Complex.I_sq

/-- **The plane of the turn**: `|s_i⟩⟨s_i| + |s_{-i}⟩⟨s_{-i}| = K/8 = |e_h⟩⟨e_h| + |e_k⟩⟨e_k|`. -/
theorem plane (hJ : IsPairing J) (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k) (hha : h ≠ a)
    (hhb : h ≠ b) (hhc : h ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ket (sense J γ h k Complex.I) + ket (sense J γ h k (-Complex.I)) =
        (1 / 8 : ℂ) • Reading.contactK γ a b c ∧
      ket (sense J γ h k Complex.I) + ket (sense J γ h k (-Complex.I)) =
        ket (mode J γ h) + ket (mode J γ k) :=
  ⟨by rw [ket_senses, plane_modes hJ hγ hhk hha hhb hhc hka hkb hkc hab hac hbc], ket_senses⟩

/-! ## 7. The chiral parts of the contact are the two senses -/

/-- On a joint vector that `G` multiplies by `λ` from either system, the projector `P_σ = (1 + σ G)/2`
from both systems multiplies by `((1 + σ λ)/2)²`. -/
theorem chiral_sandwich {G s : Matrix (Fin 4) (Fin 4) ℂ} {lam : ℂ} (σ : ℝ) (hs : G * s = lam • s)
    (hs' : s * Gᵀ = lam • s) :
    ((1 / 2 : ℂ) • (1 + (σ : ℂ) • G)) * s * ((1 / 2 : ℂ) • (1 + (σ : ℂ) • G))ᵀ =
      ((1 + σ * lam) / 2 * ((1 + σ * lam) / 2)) • s := by
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hs, hs']
  module

/-- **The chiral parts are the two senses.** Each chiral part of the contact is the projector on the
state of one sense of the turn: `R_σ = |s_c⟩⟨s_c|` for `σ = -i ω c`, `c = ±i`. -/
theorem contactR_eq_ket (hJ : IsPairing J) (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k)
    (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {ω : ℂ} (hω : γ h * γ k * γ a * γ b * γ c = ω • 1) (σ : ℝ) (z : ℂ)
    (hz : z = Complex.I ∨ z = -Complex.I) (hσ : (σ : ℂ) = -(Complex.I * ω * z)) :
    Reading.contactR γ h a b c σ = ket (sense J γ h k z) := by
  have hω1 := volume_eq_one_or hγ hhk hha hhb hhc hka hkb hkc hab hac hbc hω
  have hωω : ω * ω = 1 := by
    rcases hω1 with rfl | rfl <;> norm_num
  have hzz : z * z = -1 := by
    rcases hz with rfl | rfl
    · exact Complex.I_mul_I
    · rw [neg_mul_neg, Complex.I_mul_I]
  have hσσ : (σ : ℂ) * σ = 1 := by
    rw [hσ]
    linear_combination ω * ω * z * z * Complex.I_sq - z * z * hωω - hzz
  have hplane : (1 / 8 : ℂ) • Reading.contactK γ a b c =
      ket (sense J γ h k Complex.I) + ket (sense J γ h k (-Complex.I)) := by
    rw [plane_modes hJ hγ hhk hha hhb hhc hka hkb hkc hab hac hbc, ket_senses]
  have heig : ∀ w : ℂ, w = Complex.I ∨ w = -Complex.I →
      Reading.chiralProj γ h a b c σ * sense J γ h k w * (Reading.chiralProj γ h a b c σ)ᵀ =
        ((1 + σ * (-(Complex.I * ω * w))) / 2 * ((1 + σ * (-(Complex.I * ω * w))) / 2)) •
          sense J γ h k w := by
    intro w hw
    obtain ⟨e1, e2⟩ := sense_helicity hγ hhk hha hhb hhc hka hkb hkc hab hac hbc hω w hw
    exact chiral_sandwich σ e1 e2
  unfold Reading.contactR
  rw [← Matrix.mul_smul, hplane, mul_add, kronecker_mul_ket, kronecker_mul_ket,
    heig Complex.I (Or.inl rfl), heig (-Complex.I) (Or.inr rfl)]
  rcases hz with rfl | rfl
  · have e1 : (1 + (σ : ℂ) * (-(Complex.I * ω * Complex.I))) / 2 *
        ((1 + (σ : ℂ) * (-(Complex.I * ω * Complex.I))) / 2) = 1 := by
      rw [← hσ, hσσ]
      norm_num
    have e2 : (1 + (σ : ℂ) * (-(Complex.I * ω * -Complex.I))) / 2 *
        ((1 + (σ : ℂ) * (-(Complex.I * ω * -Complex.I))) / 2) = 0 := by
      have e : -(Complex.I * ω * -Complex.I) = -(σ : ℂ) := by
        rw [hσ]
        ring
      rw [e, mul_neg, hσσ]
      norm_num
    rw [e1, e2, one_smul, zero_smul, vec_zero, Matrix.zero_vecMulVec, add_zero]
    rfl
  · have e1 : (1 + (σ : ℂ) * (-(Complex.I * ω * Complex.I))) / 2 *
        ((1 + (σ : ℂ) * (-(Complex.I * ω * Complex.I))) / 2) = 0 := by
      have e : -(Complex.I * ω * Complex.I) = -(σ : ℂ) := by
        rw [hσ]
        ring
      rw [e, mul_neg, hσσ]
      norm_num
    have e2 : (1 + (σ : ℂ) * (-(Complex.I * ω * -Complex.I))) / 2 *
        ((1 + (σ : ℂ) * (-(Complex.I * ω * -Complex.I))) / 2) = 1 := by
      rw [← hσ, hσσ]
      norm_num
    rw [e1, e2, one_smul, zero_smul, vec_zero, Matrix.zero_vecMulVec, zero_add]
    rfl

/-! ## 8. The quarter turn of the line `k` -/

/-- The quarter turn `U = (1 + i γ_k)/√2` of the line `k`. -/
def quarterTurn (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + Complex.I • γ k)

theorem quarter_core_omega (hγ : IsFrame J γ) (k : Fin 5) :
    (1 + Complex.I • γ k) * Markings.omega J * (1 + Complex.I • γ k)ᵀ =
      (2 * Complex.I) • (γ k * Markings.omega J) := by
  have f1 : Markings.omega J * (γ k)ᵀ = γ k * Markings.omega J := Markings.flip_one hγ k
  have f2 : γ k * Markings.omega J * (γ k)ᵀ = Markings.omega J := by
    rw [Matrix.mul_assoc, f1, ← Matrix.mul_assoc, Markings.gamma_sq hγ, Matrix.one_mul]
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, f1, f2]
  -- the coefficients of `Ω` and of `γ_k Ω`, with `i² = -1`
  match_scalars <;>
    first
    | linear_combination
    | linear_combination Complex.I_sq

theorem quarter_core_mode (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k) :
    (1 + Complex.I • γ k) * (γ h * Markings.omega J) * (1 + Complex.I • γ k)ᵀ =
      (2 : ℂ) • (γ h * Markings.omega J) := by
  have qk : ∀ Z, γ k * (γ k * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, Markings.gamma_sq hγ, Matrix.one_mul]
  have g1 : γ h * Markings.omega J * (γ k)ᵀ = γ h * γ k * Markings.omega J := by
    rw [Matrix.mul_assoc, Markings.flip_one hγ, ← Matrix.mul_assoc]
  have g3 : γ k * (γ h * Markings.omega J) = -(γ h * γ k * Markings.omega J) := by
    rw [← Matrix.mul_assoc, Markings.gamma_anticomm hγ hhk.symm, neg_mul]
  have g4 : γ h * γ k * Markings.omega J * (γ k)ᵀ = γ h * Markings.omega J := by
    simp only [Matrix.mul_assoc, Markings.flip_one hγ, qk]
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, g1, g3, g4, neg_mul,
    smul_neg]
  -- the coefficients of `γ_h Ω` and of `γ_h γ_k Ω`, with `i² = -1`
  match_scalars <;>
    first
    | linear_combination
    | linear_combination (-1 : ℂ) * Complex.I_sq

theorem quarterTurn_omega (hγ : IsFrame J γ) (k : Fin 5) :
    quarterTurn γ k * Markings.omega J * (quarterTurn γ k)ᵀ = mode J γ k := by
  unfold quarterTurn mode
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [quarter_core_omega hγ k, smul_smul]
  congr 1
  linear_combination (2 * Complex.I) * inv_sqrt_two_mul

theorem quarterTurn_mode (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k) :
    quarterTurn γ k * mode J γ h * (quarterTurn γ k)ᵀ = mode J γ h := by
  unfold quarterTurn mode
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [quarter_core_mode hγ hhk, smul_smul]
  congr 1
  linear_combination (2 * Complex.I) * inv_sqrt_two_mul

/-- A reading of `h` on the pair at rest, normalized: `(Ω + c e_h)/√2 = √2 ((1 + c i γ_h)/2) Ω`. -/
theorem rest_reading (h : Fin 5) (z : ℂ) :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Markings.omega J + z • mode J γ h) =
      ((Real.sqrt 2 : ℝ) : ℂ) • (((1 / 2 : ℂ) • (1 + (z * Complex.I) • γ h)) * Markings.omega J) := by
  unfold mode
  rw [inv_sqrt_two_eq, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  module

theorem quarterTurn_ray (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k) (z : ℂ) :
    quarterTurn γ k * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Markings.omega J + z • mode J γ h)) *
        (quarterTurn γ k)ᵀ = sense J γ h k z := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    quarterTurn_omega hγ k, quarterTurn_mode hγ hhk]
  rfl

/-- **The quarter turn.** The quarter turn `U = (1 + i γ_k)/√2` of the line `k`, made by both systems, carries
`Ω` to `e_k` and keeps `e_h`; the normalized readings `(Ω + c e_h)/√2 = √2 ((1 + c i γ_h)/2) Ω` of `h` on the
pair at rest go to the states `s_c` of the two senses. -/
theorem quarter_turn (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k) :
    quarterTurn γ k * Markings.omega J * (quarterTurn γ k)ᵀ = mode J γ k ∧
      quarterTurn γ k * mode J γ h * (quarterTurn γ k)ᵀ = mode J γ h ∧
      ∀ z : ℂ, z = Complex.I ∨ z = -Complex.I →
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Markings.omega J + z • mode J γ h) =
            ((Real.sqrt 2 : ℝ) : ℂ) • (((1 / 2 : ℂ) • (1 + (z * Complex.I) • γ h)) * Markings.omega J) ∧
          quarterTurn γ k * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Markings.omega J + z • mode J γ h)) *
              (quarterTurn γ k)ᵀ = sense J γ h k z :=
  ⟨quarterTurn_omega hγ k, quarterTurn_mode hγ hhk, fun z _ =>
    ⟨rest_reading h z, quarterTurn_ray hγ hhk z⟩⟩

/-! ## 9. The charge of the two line states -/

/-- `n̂_s (γ_t Ω) = [s ≠ t] γ_t Ω`. -/
theorem numberOp_line (hγ : IsFrame J γ) (s t : Fin 5) :
    Markings.numberOp γ s (γ t * Markings.omega J) = if s = t then 0 else γ t * Markings.omega J := by
  unfold Markings.numberOp
  have e : γ s * (γ t * Markings.omega J) * (γ s)ᵀ = γ s * γ t * γ s * Markings.omega J := by
    simp only [Matrix.mul_assoc, Markings.flip_one hγ]
  rw [e]
  split_ifs with hst
  · subst hst
    rw [Markings.gamma_sq hγ, Matrix.one_mul, sub_self, smul_zero]
  · rw [Motion.Frame.conj_ne (frame_of hγ) hst, neg_mul, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num

/-- **The charge of the line states.** The charge `Q = n̂_k - ⅓ Σ_{s ∈ C} n̂_s` is `-1` on `γ_k Ω`
and `0` on `γ_h Ω`. -/
theorem charge_line_states (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k) :
    Markings.chargeOp γ h k (γ k * Markings.omega J) = -(γ k * Markings.omega J) ∧
      Markings.chargeOp γ h k (γ h * Markings.omega J) = 0 := by
  have hcard : (Markings.complLines h k).card = 3 := by
    rw [Markings.complLines, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hhk.symm, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ h)]
    simp
  have hmem : ∀ s ∈ Markings.complLines h k, s ≠ h ∧ s ≠ k := by
    intro s hs
    rw [Markings.complLines, Finset.mem_erase, Finset.mem_erase] at hs
    exact ⟨hs.2.1, hs.1⟩
  have hsum : ∀ t, (t = h ∨ t = k) →
      ∑ s ∈ Markings.complLines h k, Markings.numberOp γ s (γ t * Markings.omega J) =
        (3 : ℂ) • (γ t * Markings.omega J) := by
    intro t ht
    have e : ∀ s ∈ Markings.complLines h k,
        Markings.numberOp γ s (γ t * Markings.omega J) = γ t * Markings.omega J := by
      intro s hs
      have hst : s ≠ t := by
        rcases ht with rfl | rfl
        · exact (hmem s hs).1
        · exact (hmem s hs).2
      rw [numberOp_line hγ s t, ite_eq_right hst]
    rw [Finset.sum_congr rfl e, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul (R := ℂ)]
    norm_num
  constructor
  · unfold Markings.chargeOp
    rw [numberOp_line hγ k k, ite_eq_left rfl, hsum k (Or.inr rfl), smul_smul]
    norm_num
  · unfold Markings.chargeOp
    rw [numberOp_line hγ k h, ite_eq_right hhk.symm, hsum h (Or.inl rfl), smul_smul]
    norm_num

/-! ## 10. The weight of a common helicity on the two line states -/

/-- `D_σ(n) = P_σ (1 + Γ(n))/2`: for a unit direction `n` of space, the projector on the massless states
that move along `n` with the chirality `σ`. -/
def helicityProj (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h a b c : Fin 5) (σ : ℝ) (n : Fin 5 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Reading.chiralProj γ h a b c σ * ((1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c n))

/-- The transfer keeps a direction of space: `Ω Γ(n)ᵀ = Γ(n) Ω`. -/
theorem omega_mul_spaceDir_transpose (hγ : IsFrame J γ) (a b c : Fin 5) (v : Fin 5 → ℝ) :
    Markings.omega J * (Reading.spaceDir γ a b c v)ᵀ = Reading.spaceDir γ a b c v * Markings.omega J := by
  unfold Reading.spaceDir
  rw [Matrix.transpose_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.mul_smul, Markings.flip_one hγ, Matrix.smul_mul]

/-- The transfer exchanges the two chiral projectors: `Ω P_τᵀ = P_{-τ} Ω`. -/
theorem omega_mul_chiralProj_transpose (hγ : IsFrame J γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (τ : ℝ) :
    Markings.omega J * (Reading.chiralProj γ h a b c τ)ᵀ =
      Reading.chiralProj γ h a b c (-τ) * Markings.omega J := by
  unfold Reading.chiralProj
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    omega_mul_chirality_transpose hγ hhb hab hac hbc, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul, Complex.ofReal_neg, neg_smul, smul_neg]

/-- **The weight of a common helicity.** On the line states `γ_t Ω`, `t = h, k`, a common helicity has
the weight `(1 - n·m)/8` and opposite helicities the weight zero:
`⟨γ_t Ω, (D_σ(n) ⊗ D_τ(m)) γ_t Ω⟩ = δ_στ (1 - n·m)/8`. -/
theorem helicity_weight_states (hJ : IsPairing J) (hγ : IsFrame J γ) {h k a b c : Fin 5} (hha : h ≠ a)
    (hhb : h ≠ b) (hhc : h ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (t : Fin 5) (ht : t = h ∨ t = k) (σ τ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) (n m : Fin 5 → ℝ) :
    ((γ t * Markings.omega J)ᴴ *
        (helicityProj γ h a b c σ n * (γ t * Markings.omega J) * (helicityProj γ h a b c τ m)ᵀ)).trace =
      if σ = τ then (1 / 8 : ℂ) * ((1 - ∑ j ∈ ({a, b, c} : Finset (Fin 5)), n j * m j : ℝ) : ℂ) else 0 := by
  have hta : t ≠ a := by rcases ht with rfl | rfl <;> assumption
  have htb : t ≠ b := by rcases ht with rfl | rfl <;> assumption
  have htc : t ≠ c := by rcases ht with rfl | rfl <;> assumption
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ' : -τ = 1 ∨ -τ = -1 := by rcases hτ with rfl | rfl <;> norm_num
  have qt : ∀ Z, γ t * (γ t * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, Markings.gamma_sq hγ, Matrix.one_mul]
  -- the transfer of the second system keeps a direction of space
  have hM0 : Markings.omega J * ((1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c m))ᵀ =
      (1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c m) * Markings.omega J := by
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_one, omega_mul_spaceDir_transpose hγ a b c m, Matrix.smul_mul, Matrix.add_mul,
      Matrix.one_mul]
  have hM : ∀ Z, Markings.omega J * (((1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c m))ᵀ * Z) =
      (1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c m) * (Markings.omega J * Z) := by
    intro Z
    rw [← Matrix.mul_assoc, hM0, Matrix.mul_assoc]
  have hP : Markings.omega J * (Reading.chiralProj γ h a b c τ)ᵀ =
      Reading.chiralProj γ h a b c (-τ) * Markings.omega J :=
    omega_mul_chiralProj_transpose hγ hhb hab hac hbc τ
  have hexpr : (γ t * Markings.omega J)ᴴ *
        (helicityProj γ h a b c σ n * (γ t * Markings.omega J) * (helicityProj γ h a b c τ m)ᵀ) =
      (Markings.omega J)ᴴ * ((γ t * Reading.chiralProj γ h a b c σ *
        ((1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c n)) * γ t *
        ((1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c m)) * Reading.chiralProj γ h a b c (-τ)) *
        Markings.omega J) := by
    rw [Matrix.conjTranspose_mul, (hγ.shared t).1]
    unfold helicityProj
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, hM, hP]
  have hMn : γ t * ((1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c n)) * γ t =
      (1 / 2 : ℂ) • (1 - Reading.spaceDir γ a b c n) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
      Markings.gamma_sq hγ, Reading.conj_spaceDir (frame_of hγ) hta htb htc, sub_eq_add_neg]
  have hW : γ t * Reading.chiralProj γ h a b c σ * ((1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c n)) * γ t =
      Reading.chiralProj γ h a b c (-σ) * ((1 / 2 : ℂ) • (1 - Reading.spaceDir γ a b c n)) := by
    rw [← Reading.conj_chiralProj (frame_of hγ) hhb hta htb htc σ, ← hMn]
    simp only [Matrix.mul_assoc, qt]
  have hcomm : Reading.chiralProj γ h a b c (-τ) * Reading.chiralProj γ h a b c (-σ) =
      Reading.chiralProj γ h a b c (-σ) * Reading.chiralProj γ h a b c (-τ) := by
    rw [Reading.chiralProj_mul (frame_of hγ) hhb hab hac hbc (-τ) (-σ) hτ' hσ',
      Reading.chiralProj_mul (frame_of hγ) hhb hab hac hbc (-σ) (-τ) hσ' hτ']
    by_cases hst : σ = τ
    · subst hst
      rfl
    · rw [ite_eq_right (show ¬(-τ = -σ) from fun e => hst (by linarith)),
        ite_eq_right (show ¬(-σ = -τ) from fun e => hst (by linarith))]
  have hprod : Reading.chiralProj γ h a b c (-τ) *
      (Reading.chiralProj γ h a b c (-σ) * ((1 / 2 : ℂ) • (1 - Reading.spaceDir γ a b c n)) *
        ((1 / 2 : ℂ) • (1 + Reading.spaceDir γ a b c m))) =
      (1 / 4 : ℂ) • (Reading.chiralProj γ h a b c (-σ) * Reading.chiralProj γ h a b c (-τ) *
        ((1 - Reading.spaceDir γ a b c n) * (1 + Reading.spaceDir γ a b c m))) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm,
      Matrix.mul_assoc (Reading.chiralProj γ h a b c (-σ) * Reading.chiralProj γ h a b c (-τ))
        ((1 / 2 : ℂ) • (1 - Reading.spaceDir γ a b c n)), smul_mul_smul_comm, Matrix.mul_smul]
    norm_num
  rw [hexpr, Markings.omega_marginal hJ, hW, Matrix.trace_mul_comm, hprod, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc, show (1 / 4 : ℂ) * (1 / 4) = 1 / 16 by norm_num]
  exact Reading.trace_helicity_weight (frame_of hγ) hha hhb hhc hab hac hbc σ τ hσ hτ n m

/-! ## 11. The finer record -/

/-- **The finer record of the contact of the turn plane.** The states of the two senses of
the turn have the helicity `σ = -i ω c` from either system; each chiral part of the contact is the
projector on one of them; together they are the contact over eight and the two modes; the quarter turn of
`k` carries the two normalized readings of `h` on the pair at rest to them. -/
theorem finer_record (hJ : IsPairing J) (hγ : IsFrame J γ) {h k a b c : Fin 5} (hhk : h ≠ k)
    (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {ω : ℂ} (hω : γ h * γ k * γ a * γ b * γ c = ω • 1) :
    (∀ z : ℂ, z = Complex.I ∨ z = -Complex.I →
      Reading.chirality γ h a b c * sense J γ h k z = (-(Complex.I * ω * z)) • sense J γ h k z ∧
        sense J γ h k z * (Reading.chirality γ h a b c)ᵀ = (-(Complex.I * ω * z)) • sense J γ h k z) ∧
    (∀ (σ : ℝ) (z : ℂ), (z = Complex.I ∨ z = -Complex.I) → (σ : ℂ) = -(Complex.I * ω * z) →
      Reading.contactR γ h a b c σ = ket (sense J γ h k z)) ∧
    (ket (sense J γ h k Complex.I) + ket (sense J γ h k (-Complex.I)) =
        (1 / 8 : ℂ) • Reading.contactK γ a b c ∧
      ket (sense J γ h k Complex.I) + ket (sense J γ h k (-Complex.I)) =
        ket (mode J γ h) + ket (mode J γ k)) ∧
    (quarterTurn γ k * Markings.omega J * (quarterTurn γ k)ᵀ = mode J γ k ∧
      quarterTurn γ k * mode J γ h * (quarterTurn γ k)ᵀ = mode J γ h ∧
      ∀ z : ℂ, z = Complex.I ∨ z = -Complex.I →
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Markings.omega J + z • mode J γ h) =
            ((Real.sqrt 2 : ℝ) : ℂ) • (((1 / 2 : ℂ) • (1 + (z * Complex.I) • γ h)) * Markings.omega J) ∧
          quarterTurn γ k * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Markings.omega J + z • mode J γ h)) *
              (quarterTurn γ k)ᵀ = sense J γ h k z) :=
  ⟨sense_helicity hγ hhk hha hhb hhc hka hkb hkc hab hac hbc hω,
    fun σ z hz hσ => contactR_eq_ket hJ hγ hhk hha hhb hhc hka hkb hkc hab hac hbc hω σ z hz hσ,
    plane hJ hγ hhk hha hhb hhc hka hkb hkc hab hac hbc, quarter_turn hγ hhk⟩

end ClosedDescription.FinerRecord
