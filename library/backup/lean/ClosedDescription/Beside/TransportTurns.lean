import Mathlib
import ClosedDescription.Laws.Transport

/-!
# The sum over the two ends of every turn, the squares beyond the second degree, and the derivatives at
# rest of the signed colour response

**The turns.** A turn `x → y → z` (`y = x △ s̄`, `z = y △ t̄`, `t ≠ s`) emits the transported difference of its
ends, `B_w = ι_x - ι_z T_zy T_yx` (`iota`, `UnitaryTransport.turnB`). For a unitary transport
`Σ_w B_w B_w† = 40 - 2(A² - 5) = 2(25 - A²)` (`UnitaryTransport.sum_turnB`): every point is the first end of
twenty turns and the last end of twenty, and the cross terms are the paths of two steps without the five
reversals, that is `E` (`UnitaryTransport.sum_turn_cross`). With `(ζ - A) G = 1` and `W_B = ½ Tr(B† G B)` the
turn sum `Σ_w W_{B_w} - 2(25 - ζ²) Σ_x W_{ι_x}` is `Tr[(ζ² - A²) G] = ζ · 16 n`
(`UnitaryTransport.turnSum_eq_trace`, `UnitaryTransport.turnSum_eq`).

**The squares beyond the second degree.** For a unitary transport, `X = E/(ζ² - 5)` and every eigenvalue of
`X` of modulus at most `r < 1`, the trace series `-Σ_m Tr(X^m)/m` converges to a logarithm `L` of
`det(ζ² - A²)/(ζ² - 5)^{16 n}` (vanishing at `E = 0`), and `L = -2κ(u) Σ_□ Re Tr(1 - W) + R₃` with
`|R₃| ≤ 16 n r³/(1 - r)` (`UnitaryTransport.plaquette_series`, `UnitaryTransport.plaquette_log`). In a complete
normed algebra the four exponential series multiplied and collected by degree give
`e^{X₄} e^{X₃} e^{X₂} e^{X₁} = 1 + X_□ + V₂ + V₃ + R` with `‖R‖` at most the tail of degree four and higher of
`e^{4x}` (`exp_four_sub_le`); for anti-Hermitian generators `Re Tr(1 - U_□) = -½ Tr X_□² - Tr(X_□ Y_□)` up to
`n` times that tail, at most `(40/3) n x⁴` for `x ≤ 1/4` (`re_trace_loop`, `re_trace_loop_quartic`), and for a
transport generated so, summed over the forty squares (`GeneratedTransport.sum_squares_third`).

**The derivatives at rest.** Along the one-parameter mixings `e^{isZ}` (`mixing`; unitary for Hermitian `Z`)
the signed response has the second derivative `-(1/96) Tr Z²` at rest (`hessian_C3_of`): for
`Z = Σ_a v_a t_a`, `-(3/8) g₃² Σ_a v_a²` (`hessian_C3`), whose polarization is `C_ab = -(3/8) g₃² δ_ab`
(`hessC3_eq`). The mixed derivative of `C₃(e^{ixt_a} e^{iyt_b} e^{izt_c})` in `x, y, z` at rest is
`(1/96) Im Tr(t_a t_b t_c)` (`third_C3`), hence `C_abc - C_bac = (3/8) g₃² f_abc = -Σ_d f_abd C_dc`
(`third_C3_sub`, `third_C3_sub_hess`). For the singlet probability `(P₁)_ab = -δ_ab/3` and
`(P₁)_abc - (P₁)_bac = f_abc/3` (`hessian_singletProb`, `third_singletProb_sub`).

Thing: the turns, the squares and the colour mixings of a unitary transport on the five lines.
Unknown: the sum over the two ends of the turns; the logarithm of the paired determinant and the loop beyond
the second degree, with their remainders; the second and third derivatives at rest of the signed response.
Uses: `Transport.Eb_apply`, `Transport.E_eq_flat`, `UnitaryTransport.E_isHermitian`, `Transport.trace_table`,
`Transport.card_points`, `Transport.det_zeta_sq`, `Transport.half_trace_X_sq`, `re_trace_third`, `C3_eq`,
`singletProb_eq`, `trace_Z_sq`, `trace_comm_gen`, `structureConst_real`, `k_sq`.
Gives: `UnitaryTransport.sum_turnB`, `UnitaryTransport.turnSum_eq`, `UnitaryTransport.plaquette_log`,
`exp_four_sub_le`, `re_trace_loop`, `hessian_C3`, `hessC3_eq`, `third_C3`, `third_C3_sub`.
-/

-- Products of rectangular matrices are the products of `Matrix` (not those of the type of matrices over a
-- C⋆-algebra, which is the same type under another name).
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace ClosedDescription.Transport

open Problem.Graph Matrix Finset

noncomputable section

variable {n : ℕ}

/-! ## The embedding of the amplitudes at one point -/

/-- `ι_x`: the amplitudes at `x` embedded in `ℋ = ℂ^{16 n}`. -/
def iota (x : Vtx) : Matrix (Vtx × Fin n) (Fin n) ℂ :=
  Matrix.of fun p j => if p.1 = x ∧ p.2 = j then 1 else 0

/-- The matrix of blocks whose only nonzero block is `M`, in row `a` and column `b`. -/
def blockAt (a b : Vtx) (M : Matrix (Fin n) (Fin n) ℂ) : Matrix Vtx Vtx (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.of fun S' S => if S' = a ∧ S = b then M else 0

theorem iota_mul_apply (a : Vtx) (M : Matrix (Fin n) (Fin n) ℂ) (p : Vtx × Fin n) (k : Fin n) :
    (iota (n := n) a * M) p k = if p.1 = a then M p.2 k else 0 := by
  rw [Matrix.mul_apply]
  simp only [iota, Matrix.of_apply]
  by_cases h : p.1 = a
  · simp [h]
  · simp [h]

theorem iota_conjTranspose_apply (b : Vtx) (k : Fin n) (q : Vtx × Fin n) :
    (iota (n := n) b)ᴴ k q = if q.1 = b ∧ q.2 = k then 1 else 0 := by
  rw [Matrix.conjTranspose_apply]
  simp only [iota, Matrix.of_apply]
  split_ifs <;> simp

/-- `ι_a M ι_b†` is the matrix of order `16 n` with the single block `M` in row `a`, column `b`. -/
theorem iota_mul_conjTranspose (a b : Vtx) (M : Matrix (Fin n) (Fin n) ℂ) :
    iota (n := n) a * M * (iota (n := n) b)ᴴ = Transport.flat (blockAt a b M) := by
  ext p q
  rw [Matrix.mul_apply, Transport.flat_apply]
  simp only [iota_mul_apply, iota_conjTranspose_apply, blockAt, Matrix.of_apply]
  by_cases hp : p.1 = a <;> by_cases hq : q.1 = b <;> simp [hp, hq]

theorem iota_mul_conjTranspose_self (a b : Vtx) :
    iota (n := n) a * (iota (n := n) b)ᴴ = Transport.flat (blockAt a b 1) := by
  rw [← iota_mul_conjTranspose a b 1, Matrix.mul_one]

/-- The diagonal blocks `1`, one at every point, add up to the identity. -/
theorem sum_blockAt_self : ∑ x : Vtx, blockAt (n := n) x x 1 = 1 := by
  refine Matrix.ext fun S' S => ?_
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [blockAt, Matrix.of_apply]
  by_cases h : S' = S
  · subst h
    simp
  · have e : ∀ x : Vtx, ¬ (S' = x ∧ S = x) := fun x hx => h (hx.1.trans hx.2.symm)
    simp [e, h]

/-- **`Σ_x ι_x ι_x† = 1`.** -/
theorem sum_iota_mul_conjTranspose : ∑ x, iota (n := n) x * (iota (n := n) x)ᴴ = 1 := by
  simp only [iota_mul_conjTranspose_self]
  rw [show (∑ x, Transport.flat (blockAt (n := n) x x 1)) = Transport.flat (∑ x, blockAt x x 1) from
    (map_sum (Matrix.compRingEquiv Vtx (Fin n) ℂ) _ _).symm, sum_blockAt_self]
  exact Transport.flat_one

/-! ## The turns -/

namespace UnitaryTransport

/-- `B_w = ι_x - ι_z T_zy T_yx` for the turn `w = (x, s, t)`, `z = x △ s̄ △ t̄`. -/
def turnB (T : UnitaryTransport n) (x : Vtx) (s t : Fin 5) : Matrix (Vtx × Fin n) (Fin n) ℂ :=
  iota (n := n) x - iota (n := n) (step (step x s) t) * T.toTransport.signed.path x s t

/-- A signed step of a unitary transport is unitary. -/
theorem signed_U_mul_conjTranspose (T : UnitaryTransport n) (S : Vtx) (t : Fin 5) :
    T.toTransport.signed.U S t * (T.toTransport.signed.U S t)ᴴ = 1 := by
  have hu : T.U S t * (T.U S t)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 (T.unitary S t)
  have hs : ((sign S t : ℤ) : ℂ) * star ((sign S t : ℤ) : ℂ) = 1 := by
    rw [star_intCast, ← Int.cast_mul, sign_mul_self, Int.cast_one]
  simp only [Transport.signed, Matrix.conjTranspose_smul, smul_mul_smul_comm, hs, one_smul]
  exact hu

/-- **What a turn carries is unitary**: `P P† = 1` for `P = T_zy T_yx`. -/
theorem path_mul_conjTranspose (T : UnitaryTransport n) (x : Vtx) (s t : Fin 5) :
    T.toTransport.signed.path x s t * (T.toTransport.signed.path x s t)ᴴ = 1 := by
  unfold Transport.path
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (T.toTransport.signed.U x s), signed_U_mul_conjTranspose, Matrix.one_mul,
    signed_U_mul_conjTranspose]

/-- `B_w B_w† = ι_x ι_x† + ι_z ι_z† - ι_z P ι_x† - (ι_z P ι_x†)†`. -/
theorem turnB_mul_conjTranspose (T : UnitaryTransport n) (x : Vtx) (s t : Fin 5) :
    T.turnB x s t * (T.turnB x s t)ᴴ =
      iota (n := n) x * (iota (n := n) x)ᴴ +
        iota (n := n) (step (step x s) t) * (iota (n := n) (step (step x s) t))ᴴ -
        iota (n := n) (step (step x s) t) * T.toTransport.signed.path x s t * (iota (n := n) x)ᴴ -
        (iota (n := n) (step (step x s) t) * T.toTransport.signed.path x s t *
          (iota (n := n) x)ᴴ)ᴴ := by
  set P := T.toTransport.signed.path x s t with hPdef
  set z := step (step x s) t with hz
  have hP : P * Pᴴ = 1 := T.path_mul_conjTranspose x s t
  have e1 : iota (n := n) z * P * (Pᴴ * (iota (n := n) z)ᴴ) = iota (n := n) z * (iota (n := n) z)ᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, Matrix.one_mul]
  have e2 : (iota (n := n) z * P * (iota (n := n) x)ᴴ)ᴴ =
      iota (n := n) x * (Pᴴ * (iota (n := n) z)ᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
  unfold turnB
  rw [← hPdef, ← hz, e2, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, e1]
  abel

end UnitaryTransport

/-! ## Sums over the turns -/

/-- `Σ_{s, t} [t ≠ s] = 20`: twenty ordered pairs of different lines. -/
theorem sum_ne_one : (∑ s : Fin 5, ∑ t : Fin 5, if t ≠ s then (1 : ℂ) else 0) = 20 := by
  simp [Fin.sum_univ_five] <;> norm_num

/-- Two steps along given lines, as a permutation of the joint outcomes. -/
def stepTwo (s t : Fin 5) : Vtx ≃ Vtx where
  toFun x := step (step x s) t
  invFun x := step (step x t) s
  left_inv x := by simp only [step_step]
  right_inv x := by simp only [step_step]

/-- **Every point is the first end of twenty turns.** -/
theorem sum_turns_first {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Vtx → M) :
    (∑ x, ∑ s : Fin 5, ∑ t : Fin 5, if t ≠ s then f x else 0) = (20 : ℂ) • ∑ x, f x := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ s t : Fin 5, (if t ≠ s then f x else 0) = (if t ≠ s then (1 : ℂ) else 0) • f x := by
    intro s t
    split_ifs <;> simp
  simp only [h, ← Finset.sum_smul, sum_ne_one]

/-- **Every point is the last end of twenty turns.** -/
theorem sum_turns_last {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Vtx → M) :
    (∑ x, ∑ s : Fin 5, ∑ t : Fin 5, if t ≠ s then f (step (step x s) t) else 0) =
      (20 : ℂ) • ∑ x, f x := by
  have h1 : (∑ x, ∑ s : Fin 5, ∑ t : Fin 5, if t ≠ s then f (step (step x s) t) else 0) =
      ∑ s : Fin 5, ∑ t : Fin 5, if t ≠ s then ∑ x, f (step (step x s) t) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  have h2 : ∀ s t : Fin 5, ∑ x, f (step (step x s) t) = ∑ x, f x := fun s t =>
    Equiv.sum_comp (stepTwo s t) f
  have h3 : ∀ s t : Fin 5, (if t ≠ s then ∑ x, f x else 0) =
      (if t ≠ s then (1 : ℂ) else 0) • ∑ x, f x := by
    intro s t
    split_ifs <;> simp
  rw [h1]
  simp only [h2, h3, ← Finset.sum_smul, sum_ne_one]

/-- The blocks of the paths of two steps along two different lines, summed over the turns, are the
blocks of `E`. -/
theorem sum_blockAt_eq_Eb (T : Transport n) :
    (∑ x, ∑ s : Fin 5, ∑ t : Fin 5,
      if t ≠ s then blockAt (step (step x s) t) x (T.path x s t) else 0) = T.Eb := by
  refine Matrix.ext fun S'' S => ?_
  rw [Transport.Eb_apply]
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single S]
  · by_cases hts : t ≠ s
    · simp [hts, blockAt]
    · simp [hts]
  · intro x _ hx
    by_cases hts : t ≠ s
    · simp [hts, blockAt, Ne.symm hx]
    · simp [hts]
  · intro h
    exact absurd (Finset.mem_univ S) h

namespace UnitaryTransport

/-- **The cross terms of the turns are `E`**: `Σ_w ι_z T_zy T_yx ι_x† = A² - 5`, the paths of two steps
without the five reversals. -/
theorem sum_turn_cross (T : UnitaryTransport n) :
    (∑ x, ∑ s : Fin 5, ∑ t : Fin 5, if t ≠ s then
        iota (n := n) (step (step x s) t) * T.toTransport.signed.path x s t * (iota (n := n) x)ᴴ
        else 0) = T.toTransport.E := by
  rw [Transport.E_eq_flat, ← sum_blockAt_eq_Eb]
  simp only [map_sum, iota_mul_conjTranspose]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rfl
  · ext p q
    rfl

/-- **The sum over the two ends of every turn**: `Σ_w B_w B_w† = 40 - 2(A² - 5) = 2(25 - A²)`. -/
theorem sum_turnB (T : UnitaryTransport n) :
    ∑ x, ∑ s, ∑ t, (if t ≠ s then T.turnB x s t * (T.turnB x s t)ᴴ else 0) =
      (2 : ℂ) • ((25 : ℂ) • 1 - T.toTransport.table * T.toTransport.table) := by
  have h1 : ∀ (x : Vtx) (s t : Fin 5), (if t ≠ s then T.turnB x s t * (T.turnB x s t)ᴴ else 0) =
      (if t ≠ s then iota (n := n) x * (iota (n := n) x)ᴴ else 0) +
        (if t ≠ s then iota (n := n) (step (step x s) t) * (iota (n := n) (step (step x s) t))ᴴ
          else 0) -
        (if t ≠ s then iota (n := n) (step (step x s) t) * T.toTransport.signed.path x s t *
          (iota (n := n) x)ᴴ else 0) -
        (if t ≠ s then iota (n := n) (step (step x s) t) * T.toTransport.signed.path x s t *
          (iota (n := n) x)ᴴ else 0)ᴴ := by
    intro x s t
    split_ifs
    · exact T.turnB_mul_conjTranspose x s t
    · simp
  have hA : (∑ x, ∑ s : Fin 5, ∑ t : Fin 5,
      if t ≠ s then iota (n := n) x * (iota (n := n) x)ᴴ else 0) = (20 : ℂ) • 1 :=
    (sum_turns_first (fun x => iota (n := n) x * (iota (n := n) x)ᴴ)).trans
      (by simp only [sum_iota_mul_conjTranspose])
  have hB : (∑ x, ∑ s : Fin 5, ∑ t : Fin 5, if t ≠ s then
      iota (n := n) (step (step x s) t) * (iota (n := n) (step (step x s) t))ᴴ else 0) =
        (20 : ℂ) • 1 :=
    (sum_turns_last (fun x => iota (n := n) x * (iota (n := n) x)ᴴ)).trans
      (by simp only [sum_iota_mul_conjTranspose])
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.conjTranspose_sum]
  rw [hA, hB, sum_turn_cross, (T.E_isHermitian).eq, Transport.E]
  module

/-- **The turn sum is the trace of `(ζ² - A²) G`**: with `G (ζ - A) = (ζ - A) G = 1` and
`W_B = ½ Tr(B† G B)`, `Σ_w W_{B_w} - 2(25 - ζ²) Σ_x W_{ι_x} = Tr[(ζ² - A²) G]`. -/
theorem turnSum_eq_trace (T : UnitaryTransport n) (ζ : ℂ) (G : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) :
    (∑ x, ∑ s, ∑ t,
        (if t ≠ s then (1 / 2 : ℂ) * ((T.turnB x s t)ᴴ * G * T.turnB x s t).trace else 0)) -
      2 * (25 - ζ ^ 2) * ∑ x, (1 / 2 : ℂ) * ((iota (n := n) x)ᴴ * G * iota (n := n) x).trace =
        ((ζ ^ 2 • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) -
          T.toTransport.table * T.toTransport.table) * G).trace := by
  have hB : ∀ (x : Vtx) (s t : Fin 5),
      (if t ≠ s then (1 / 2 : ℂ) * ((T.turnB x s t)ᴴ * G * T.turnB x s t).trace else 0) =
        (1 / 2 : ℂ) * (G * (if t ≠ s then T.turnB x s t * (T.turnB x s t)ᴴ else 0)).trace := by
    intro x s t
    split_ifs
    · rw [Matrix.mul_assoc (T.turnB x s t)ᴴ G (T.turnB x s t),
        Matrix.trace_mul_comm (T.turnB x s t)ᴴ (G * T.turnB x s t),
        Matrix.mul_assoc G (T.turnB x s t) (T.turnB x s t)ᴴ]
    · simp
  have hI : ∀ x : Vtx, (1 / 2 : ℂ) * ((iota (n := n) x)ᴴ * G * iota (n := n) x).trace =
      (1 / 2 : ℂ) * (G * (iota (n := n) x * (iota (n := n) x)ᴴ)).trace := by
    intro x
    rw [Matrix.mul_assoc (iota (n := n) x)ᴴ G (iota (n := n) x),
      Matrix.trace_mul_comm (iota (n := n) x)ᴴ (G * iota (n := n) x),
      Matrix.mul_assoc G (iota (n := n) x) (iota (n := n) x)ᴴ]
  simp only [hB, hI, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
  rw [T.sum_turnB, sum_iota_mul_conjTranspose,
    Matrix.trace_mul_comm (ζ ^ 2 • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) -
      T.toTransport.table * T.toTransport.table) G]
  simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub,
    smul_eq_mul]
  ring

/-- **The turn sum**: `𝒲_ζ = Σ_w W_{B_w} - 2(25 - ζ²) Σ_x W_{ι_x} = ζ dim ℋ`, `W_B = ½ Tr(B† G B)`,
`G = (ζ - A)⁻¹`. -/
theorem turnSum_eq (T : UnitaryTransport n) (ζ : ℂ) (G : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ)
    (hG : G * (ζ • 1 - T.toTransport.table) = 1) (hG' : (ζ • 1 - T.toTransport.table) * G = 1) :
    (∑ x, ∑ s, ∑ t,
        (if t ≠ s then (1 / 2 : ℂ) * ((T.turnB x s t)ᴴ * G * T.turnB x s t).trace else 0)) -
      2 * (25 - ζ ^ 2) * ∑ x, (1 / 2 : ℂ) * ((iota (n := n) x)ᴴ * G * iota x).trace =
        ζ * (16 * n) := by
  have _hG := hG
  -- the same statement, with the dimension of the last embedding written out
  show (∑ x, ∑ s, ∑ t,
        (if t ≠ s then (1 / 2 : ℂ) * ((T.turnB x s t)ᴴ * G * T.turnB x s t).trace else 0)) -
      2 * (25 - ζ ^ 2) * ∑ x, (1 / 2 : ℂ) * ((iota (n := n) x)ᴴ * G * iota (n := n) x).trace =
        ζ * (16 * n)
  rw [T.turnSum_eq_trace ζ G]
  have e : ζ ^ 2 • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) -
      T.toTransport.table * T.toTransport.table =
        (ζ • 1 + T.toTransport.table) * (ζ • 1 - T.toTransport.table) := by
    simp only [add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul]
    module
  rw [e, Matrix.mul_assoc, hG', Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Transport.card_points, Transport.trace_table, add_zero, smul_eq_mul]
  push_cast
  ring

end UnitaryTransport

/-- The trace of a unitary conjugate. -/
theorem trace_unitary_conj {m : Type*} [Fintype m] [DecidableEq m] (V : Matrix.unitaryGroup m ℂ)
    (M : Matrix m m ℂ) : ((V : Matrix m m ℂ) * M * star (V : Matrix m m ℂ)).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- The determinant of a unitary conjugate. -/
theorem det_unitary_conj {m : Type*} [Fintype m] [DecidableEq m] (V : Matrix.unitaryGroup m ℂ)
    (M : Matrix m m ℂ) : ((V : Matrix m m ℂ) * M * star (V : Matrix m m ℂ)).det = M.det := by
  have h : (star (V : Matrix m m ℂ)).det * (V : Matrix m m ℂ).det = 1 := by
    rw [← Matrix.det_mul, Unitary.coe_star_mul_self, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul]
  calc (V : Matrix m m ℂ).det * M.det * (star (V : Matrix m m ℂ)).det
      = M.det * ((star (V : Matrix m m ℂ)).det * (V : Matrix m m ℂ).det) := by ring
    _ = M.det := by rw [h, mul_one]

/-- The remainder of the logarithmic series after two terms:
`|log(1 - z) + z + z²/2| ≤ |z|³/(3(1 - |z|))` for `|z| < 1`. -/
theorem norm_log_one_sub_add_le (z : ℂ) (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z) + z + z ^ 2 / 2‖ ≤ ‖z‖ ^ 3 * (1 - ‖z‖)⁻¹ / 3 := by
  have h := Complex.norm_log_sub_logTaylor_le 2 (z := -z) (by rwa [norm_neg])
  have e : Complex.log (1 + -z) - Complex.logTaylor (2 + 1) (-z) =
      Complex.log (1 - z) + z + z ^ 2 / 2 := by
    rw [show (1 : ℂ) + -z = 1 - z by ring]
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
      div_zero, mul_zero, zero_add, Nat.cast_one, div_one, Nat.cast_ofNat]
    ring
  rw [e, norm_neg] at h
  convert h using 2
  norm_num

/-- `a³/(3(1 - a)) ≤ r³/(1 - r)` for `0 ≤ a ≤ r < 1`. -/
theorem cube_bound (a r : ℝ) (ha : 0 ≤ a) (har : a ≤ r) (hr : r < 1) :
    a ^ 3 * (1 - a)⁻¹ / 3 ≤ r ^ 3 / (1 - r) := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 1 - a := by linarith
  have h3 : 0 ≤ a ^ 3 * (1 - a)⁻¹ := mul_nonneg (pow_nonneg ha 3) (inv_nonneg.2 h2.le)
  have h4 : a ^ 3 * (1 - a)⁻¹ ≤ r ^ 3 * (1 - r)⁻¹ :=
    mul_le_mul (pow_le_pow_left₀ ha har 3) (inv_anti₀ h1 (by linarith)) (inv_nonneg.2 h2.le)
      (pow_nonneg (ha.trans har) 3)
  rw [div_eq_mul_inv (r ^ 3)]
  linarith

namespace UnitaryTransport

/-- **The sum over the squares through the trace series of the logarithm, with its remainder.** -/
theorem plaquette_series (T : UnitaryTransport n) (c : ℂ) (hc : c ≠ 0) (r : ℝ) (hr1 : r < 1)
    (hr : ∀ i, |T.E_isHermitian.eigenvalues i| ≤ r * ‖c‖) :
    ∃ L : ℂ, HasSum (fun m : ℕ => -(((c⁻¹ • T.toTransport.E) ^ (m + 1)).trace / (m + 1))) L ∧
      Complex.exp L = (1 - c⁻¹ • T.toTransport.E).det ∧
      ‖L - (-(1 / 2) * ((c⁻¹ • T.toTransport.E) * (c⁻¹ • T.toTransport.E)).trace)‖ ≤
        16 * n * r ^ 3 / (1 - r) := by
  have hE := T.E_isHermitian
  set V := hE.eigenvectorUnitary with hV
  set d : Vtx × Fin n → ℂ := RCLike.ofReal ∘ hE.eigenvalues with hd
  set x : Vtx × Fin n → ℂ := fun i => c⁻¹ * d i with hx
  set φ := Unitary.conjStarAlgAut ℂ (Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) V with hφ
  have hφapp : ∀ M, φ M = (V : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) * M * star (V : Matrix _ _ ℂ) :=
    fun M => Unitary.conjStarAlgAut_apply V M
  have hspec : T.toTransport.E = φ (diagonal d) := hE.spectral_theorem
  have hX : c⁻¹ • T.toTransport.E = φ (diagonal x) := by
    rw [hspec, ← map_smul, ← Matrix.diagonal_smul]
    congr 2
  have hpow : ∀ m : ℕ, (c⁻¹ • T.toTransport.E) ^ m = φ (diagonal fun i => x i ^ m) := by
    intro m
    rw [hX, ← map_pow, Matrix.diagonal_pow]
    rfl
  have htrace : ∀ m : ℕ, ((c⁻¹ • T.toTransport.E) ^ m).trace = ∑ i, x i ^ m := by
    intro m
    rw [hpow, hφapp, trace_unitary_conj, Matrix.trace_diagonal]
  have hdet : (1 - c⁻¹ • T.toTransport.E).det = ∏ i, (1 - x i) := by
    rw [hX, ← map_one φ, ← map_sub, hφapp, det_unitary_conj, ← Matrix.diagonal_one, Matrix.diagonal_sub,
      Matrix.det_diagonal]
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hxn : ∀ i, ‖x i‖ ≤ r := by
    intro i
    have h := hr i
    simp only [hx, hd, Function.comp_apply, norm_mul, norm_inv, RCLike.norm_ofReal]
    rw [inv_mul_le_iff₀ hc']
    linarith
  have hx1 : ∀ i, ‖x i‖ < 1 := fun i => (hxn i).trans_lt hr1
  have hsum : HasSum (fun m : ℕ => ∑ i, x i ^ (m + 1) / (m + 1)) (∑ i, -Complex.log (1 - x i)) :=
    hasSum_sum fun i _ => Complex.hasSum_taylorSeries_neg_log' (hx1 i)
  refine ⟨∑ i, Complex.log (1 - x i), ?_, ?_, ?_⟩
  · have e : (fun m : ℕ => -(((c⁻¹ • T.toTransport.E) ^ (m + 1)).trace / (m + 1))) =
        fun m : ℕ => -∑ i, x i ^ (m + 1) / (m + 1) := by
      funext m
      rw [htrace, Finset.sum_div]
    rw [e]
    simpa only [Finset.sum_neg_distrib, neg_neg] using hsum.neg
  · rw [Complex.exp_sum, hdet]
    refine Finset.prod_congr rfl fun i _ => Complex.exp_log ?_
    intro h0
    have h1 : x i = 1 := (sub_eq_zero.1 h0).symm
    have := hx1 i
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  · have hX1 : ∑ i, x i = 0 := by
      have h := htrace 1
      simp only [pow_one] at h
      rw [← h, Matrix.trace_smul, Transport.trace_E, smul_zero]
    have hX2 : ((c⁻¹ • T.toTransport.E) * (c⁻¹ • T.toTransport.E)).trace = ∑ i, x i ^ 2 := by
      rw [← pow_two, htrace]
    rw [hX2]
    have e : ∑ i, Complex.log (1 - x i) - -(1 / 2) * ∑ i, x i ^ 2 =
        ∑ i, (Complex.log (1 - x i) + x i + x i ^ 2 / 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hX1, ← Finset.sum_div]
      ring
    rw [e]
    calc ‖∑ i, (Complex.log (1 - x i) + x i + x i ^ 2 / 2)‖
        ≤ ∑ i, ‖Complex.log (1 - x i) + x i + x i ^ 2 / 2‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Vtx × Fin n, r ^ 3 / (1 - r) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact (norm_log_one_sub_add_le (x i) (hx1 i)).trans
            (cube_bound _ r (norm_nonneg _) (hxn i) hr1)
      _ = 16 * n * r ^ 3 / (1 - r) := by
          rw [Finset.sum_const, Finset.card_univ, Transport.card_points, nsmul_eq_mul]
          push_cast
          ring

/-- **The logarithm of the paired determinant is the sum over the squares plus the remainder of its
trace series**: `log[det(ζ² - A²)/(ζ² - 5)^{16 n}] = -2κ(u) Σ_□ Re Tr(1 - W) + R₃`,
`|R₃| ≤ 16 n r³/(1 - r)`. -/
theorem plaquette_log (T : UnitaryTransport n) (u : ℂ) (hz : Transport.zeta u ^ 2 - 5 ≠ 0) (r : ℝ)
    (hr1 : r < 1) (hr : ∀ i, |T.E_isHermitian.eigenvalues i| ≤ r * ‖Transport.zeta u ^ 2 - 5‖) :
    ∃ L : ℂ, HasSum (fun m : ℕ =>
        -((((Transport.zeta u ^ 2 - 5)⁻¹ • T.toTransport.E) ^ (m + 1)).trace / (m + 1))) L ∧
      Complex.exp L * (Transport.zeta u ^ 2 - 5) ^ (16 * n) =
        (Transport.zeta u ^ 2 • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) -
          T.toTransport.table * T.toTransport.table).det ∧
      ‖L - (-2 * Transport.kappa u *
          ((∑ q : Square, (((1 : Matrix (Fin n) (Fin n) ℂ) - T.toTransport.W q).trace.re) : ℝ) : ℂ))‖ ≤
        16 * n * r ^ 3 / (1 - r) := by
  obtain ⟨L, hL, hexp, hb⟩ := T.plaquette_series _ hz r hr1 hr
  refine ⟨L, hL, ?_, ?_⟩
  · rw [hexp, Transport.det_zeta_sq T.toTransport _ hz, mul_comm]
  · rw [← Transport.half_trace_X_sq T u hz]
    exact hb

end UnitaryTransport

/-! ## Products of series, by total degree -/

/-- The sum over the antidiagonal of two sequences: the terms of total degree `N` of the product of two
series. -/
def degreeProd {R : Type*} [Semiring R] (a b : ℕ → R) (N : ℕ) : R :=
  ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, a kl.1 * b kl.2

theorem hasSum_degreeProd {R : Type*} [NormedRing R] [CompleteSpace R] {a b : ℕ → R} {A B : R}
    (ha : HasSum a A) (hb : HasSum b B) (hna : Summable fun k => ‖a k‖)
    (hnb : Summable fun k => ‖b k‖) : HasSum (degreeProd a b) (A * B) := by
  have hs : Summable (degreeProd a b) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hna hnb).of_norm
  rw [← ha.tsum_eq, ← hb.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hna hnb]
  exact hs.hasSum

theorem norm_degreeProd_le {R : Type*} [NormedRing R] {a b : ℕ → R} {α β : ℕ → ℝ}
    (haα : ∀ k, ‖a k‖ ≤ α k) (hbβ : ∀ k, ‖b k‖ ≤ β k) (N : ℕ) :
    ‖degreeProd a b N‖ ≤ degreeProd α β N := by
  unfold degreeProd
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ => ?_)
  exact (norm_mul_le _ _).trans
    (mul_le_mul (haα _) (hbβ _) (norm_nonneg _) ((norm_nonneg _).trans (haα _)))

/-- Two absolutely convergent series dominated by two convergent series of nonnegative terms: their
product is the series of the terms of each total degree, dominated term by term. -/
theorem degreeProd_majorant {𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸] {a b : ℕ → 𝔸} {α β : ℕ → ℝ}
    {A B : 𝔸} {a' b' : ℝ} (ha : HasSum a A) (hb : HasSum b B) (hα : HasSum α a') (hβ : HasSum β b')
    (haα : ∀ k, ‖a k‖ ≤ α k) (hbβ : ∀ k, ‖b k‖ ≤ β k) :
    HasSum (degreeProd a b) (A * B) ∧ HasSum (degreeProd α β) (a' * b') ∧
      ∀ N, ‖degreeProd a b N‖ ≤ degreeProd α β N := by
  have hα0 : ∀ k, 0 ≤ α k := fun k => (norm_nonneg _).trans (haα k)
  have hβ0 : ∀ k, 0 ≤ β k := fun k => (norm_nonneg _).trans (hbβ k)
  have hna : Summable fun k => ‖a k‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) haα hα.summable
  have hnb : Summable fun k => ‖b k‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbβ hβ.summable
  have hnα : Summable fun k => ‖α k‖ :=
    hα.summable.congr fun k => (Real.norm_of_nonneg (hα0 k)).symm
  have hnβ : Summable fun k => ‖β k‖ :=
    hβ.summable.congr fun k => (Real.norm_of_nonneg (hβ0 k)).symm
  exact ⟨hasSum_degreeProd ha hb hna hnb, hasSum_degreeProd hα hβ hnα hnβ, norm_degreeProd_le haα hbβ⟩

/-- The terms of the exponential series. -/
def expTerm {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (X : 𝔸) (k : ℕ) : 𝔸 := ((k.factorial : ℂ)⁻¹) • X ^ k

/-- The terms of the real exponential series. -/
def expTermR (x : ℝ) (k : ℕ) : ℝ := x ^ k / k.factorial

theorem hasSum_expTerm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (X : 𝔸) :
    HasSum (expTerm X) (NormedSpace.exp X) :=
  NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) X
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)

theorem hasSum_expTermR (x : ℝ) : HasSum (expTermR x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp_of_mem_ball ℝ x
    ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸ edist_lt_top _ _)

theorem norm_expTerm_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (X : 𝔸) (x : ℝ)
    (hX : ‖X‖ ≤ x) (h1 : ‖(1 : 𝔸)‖ ≤ 1) (k : ℕ) : ‖expTerm X k‖ ≤ expTermR x k := by
  unfold expTerm expTermR
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h1
  · exact (norm_pow_le' X hk).trans (pow_le_pow_left₀ (norm_nonneg X) hX k)

/-! ## The loop polynomials in any algebra -/

section Poly

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (X : Fin 4 → 𝔸)

/-- `X_□ = X₁ + X₂ + X₃ + X₄`. -/
def loopXg : 𝔸 := ∑ j, X j

/-- `V₂ = ½ Σ_j X_j² + Σ_{j<k} X_k X_j`. -/
def loopV2g : 𝔸 := (1 / 2 : ℂ) • ∑ j, X j * X j + ∑ p ∈ ordPairs, X p.2 * X p.1

/-- `V₃ = ⅙ Σ_j X_j³ + ½ Σ_{j<k} (X_k² X_j + X_k X_j²) + Σ_{j<l<k} X_k X_l X_j`. -/
def loopV3g : 𝔸 :=
  (1 / 6 : ℂ) • ∑ j, X j * X j * X j +
    (1 / 2 : ℂ) • ∑ p ∈ ordPairs, (X p.2 * X p.2 * X p.1 + X p.2 * X p.1 * X p.1) +
    ∑ p ∈ ordTriples, X p.2.2 * X p.2.1 * X p.1

/-- The terms of degree `N` of `e^{X₄} e^{X₃} e^{X₂} e^{X₁}`. -/
def loopTerm (N : ℕ) : 𝔸 :=
  degreeProd (degreeProd (degreeProd (expTerm (X 3)) (expTerm (X 2))) (expTerm (X 1))) (expTerm (X 0)) N

theorem factorial_two' : Nat.factorial 2 = 2 := rfl
theorem factorial_three' : Nat.factorial 3 = 6 := rfl

theorem expTerm_zero (Y : 𝔸) : expTerm Y 0 = 1 := by simp [expTerm]
theorem expTerm_one (Y : 𝔸) : expTerm Y 1 = Y := by simp [expTerm]
theorem expTerm_two (Y : 𝔸) : expTerm Y 2 = (1 / 2 : ℂ) • (Y * Y) := by
  simp only [expTerm, factorial_two', Nat.cast_ofNat, pow_two]
  norm_num
theorem expTerm_three (Y : 𝔸) : expTerm Y 3 = (1 / 6 : ℂ) • (Y * Y * Y) := by
  simp only [expTerm, factorial_three', Nat.cast_ofNat, pow_succ, pow_zero, one_mul]
  norm_num

theorem degreeProd_zero {R : Type*} [Semiring R] (a b : ℕ → R) : degreeProd a b 0 = a 0 * b 0 := by
  simp [degreeProd]

theorem degreeProd_one {R : Type*} [Semiring R] (a b : ℕ → R) :
    degreeProd a b 1 = a 0 * b 1 + a 1 * b 0 := by
  simp [degreeProd, Finset.Nat.sum_antidiagonal_succ]

theorem degreeProd_two {R : Type*} [Semiring R] (a b : ℕ → R) :
    degreeProd a b 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 := by
  simp [degreeProd, Finset.Nat.sum_antidiagonal_succ, add_assoc]

theorem degreeProd_three {R : Type*} [Semiring R] (a b : ℕ → R) :
    degreeProd a b 3 = a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 := by
  simp [degreeProd, Finset.Nat.sum_antidiagonal_succ, add_assoc]

theorem loopTerm_zero : loopTerm X 0 = 1 := by
  simp [loopTerm, degreeProd_zero, expTerm_zero]

theorem loopTerm_one : loopTerm X 1 = loopXg X := by
  simp only [loopTerm, degreeProd_one, degreeProd_zero, expTerm_zero, expTerm_one, loopXg, Fin.sum_univ_four,
    mul_one, one_mul]
  abel

theorem loopTerm_two : loopTerm X 2 = loopV2g X := by
  simp only [loopTerm, degreeProd_two, degreeProd_one, degreeProd_zero, expTerm_zero, expTerm_one, expTerm_two,
    loopV2g, Fin.sum_univ_four, sum_ordPairs, mul_one, one_mul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, ← mul_assoc]
  module

theorem loopTerm_three : loopTerm X 3 = loopV3g X := by
  simp only [loopTerm, degreeProd_three, degreeProd_two, degreeProd_one, degreeProd_zero, expTerm_zero, expTerm_one,
    expTerm_two, expTerm_three, loopV3g, Fin.sum_univ_four, sum_ordPairs, sum_ordTriples, mul_one,
    one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc]
  module

end Poly

theorem loopTermR_low (x : ℝ) :
    degreeProd (degreeProd (degreeProd (expTermR x) (expTermR x)) (expTermR x)) (expTermR x) 0 +
      degreeProd (degreeProd (degreeProd (expTermR x) (expTermR x)) (expTermR x)) (expTermR x) 1 +
      degreeProd (degreeProd (degreeProd (expTermR x) (expTermR x)) (expTermR x)) (expTermR x) 2 +
      degreeProd (degreeProd (degreeProd (expTermR x) (expTermR x)) (expTermR x)) (expTermR x) 3 =
        1 + 4 * x + (4 * x) ^ 2 / 2 + (4 * x) ^ 3 / 6 := by
  simp only [degreeProd_three, degreeProd_two, degreeProd_one, degreeProd_zero, expTermR, Nat.factorial_zero,
    Nat.factorial_one, factorial_two', factorial_three', Nat.cast_one, Nat.cast_ofNat, pow_zero,
    pow_one, div_one]
  ring

/-- **The four exponential series, multiplied and collected by degree**: in a complete normed algebra
with `‖1‖ ≤ 1`, for `‖X_j‖ ≤ x`,
`‖e^{X₄} e^{X₃} e^{X₂} e^{X₁} - (1 + X_□ + V₂ + V₃)‖ ≤ e^{4x} - (1 + 4x + (4x)²/2 + (4x)³/6)`, the tail of
degree four and higher of `e^{4x}`. -/
theorem exp_four_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (X : Fin 4 → 𝔸) (x : ℝ) (hX : ∀ j, ‖X j‖ ≤ x) (h1 : ‖(1 : 𝔸)‖ ≤ 1) :
    ‖NormedSpace.exp (X 3) * NormedSpace.exp (X 2) * NormedSpace.exp (X 1) * NormedSpace.exp (X 0) -
        (1 + loopXg X + loopV2g X + loopV3g X)‖ ≤
      Real.exp (4 * x) - (1 + 4 * x + (4 * x) ^ 2 / 2 + (4 * x) ^ 3 / 6) := by
  have hb : ∀ j k, ‖expTerm (X j) k‖ ≤ expTermR x k := fun j k => norm_expTerm_le (X j) x (hX j) h1 k
  obtain ⟨h43, g43, b43⟩ := degreeProd_majorant (hasSum_expTerm (X 3)) (hasSum_expTerm (X 2))
    (hasSum_expTermR x) (hasSum_expTermR x) (hb 3) (hb 2)
  obtain ⟨h432, g432, b432⟩ := degreeProd_majorant h43 (hasSum_expTerm (X 1)) g43 (hasSum_expTermR x)
    b43 (hb 1)
  obtain ⟨hc, gc, bc⟩ := degreeProd_majorant h432 (hasSum_expTerm (X 0)) g432 (hasSum_expTermR x)
    b432 (hb 0)
  set c := degreeProd (degreeProd (degreeProd (expTerm (X 3)) (expTerm (X 2))) (expTerm (X 1))) (expTerm (X 0))
    with hcdef
  set γ := degreeProd (degreeProd (degreeProd (expTermR x) (expTermR x)) (expTermR x)) (expTermR x) with hγdef
  have hexp : Real.exp x * Real.exp x * Real.exp x * Real.exp x = Real.exp (4 * x) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [hexp] at gc
  have hct := (hasSum_nat_add_iff' 4).2 hc
  have hγt := (hasSum_nat_add_iff' 4).2 gc
  have hlow : ∑ i ∈ Finset.range 4, c i = 1 + loopXg X + loopV2g X + loopV3g X := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show c 0 = loopTerm X 0 from rfl, show c 1 = loopTerm X 1 from rfl,
      show c 2 = loopTerm X 2 from rfl, show c 3 = loopTerm X 3 from rfl, loopTerm_zero,
      loopTerm_one, loopTerm_two, loopTerm_three]
  have hγlow : ∑ i ∈ Finset.range 4, γ i = 1 + 4 * x + (4 * x) ^ 2 / 2 + (4 * x) ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact loopTermR_low x
  rw [hlow] at hct
  rw [hγlow] at hγt
  exact hct.norm_le_of_bounded hγt fun N => bc (N + 4)

set_option backward.isDefEq.respectTransparency false in
/-- The trace of the remainder of the loop, with the generators bounded in the operator norm of
`ℓ^∞` (every row of absolute sum at most `x`): at most `n` times the tail of `e^{4x}`. -/
theorem trace_loop_sub_le {n : ℕ} (X : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (x : ℝ)
    (hrow : ∀ j i, ∑ k, ‖X j i k‖ ≤ x) :
    ‖(NormedSpace.exp (X 3) * NormedSpace.exp (X 2) * NormedSpace.exp (X 1) * NormedSpace.exp (X 0) -
        (1 + loopX X + loopV2 X + loopV3 X)).trace‖ ≤
      n * (Real.exp (4 * x) - (1 + 4 * x + (4 * x) ^ 2 / 2 + (4 * x) ^ 3 / 6)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.trace]
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hx0 : 0 ≤ x := (Finset.sum_nonneg fun k _ => norm_nonneg _).trans (hrow 0 ⟨0, hn⟩)
  have hnorm : ∀ j, ‖X j‖ ≤ x := by
    intro j
    have hs : (Finset.univ.sup fun i => ∑ k, ‖X j i k‖₊) ≤ (⟨x, hx0⟩ : NNReal) := by
      refine Finset.sup_le fun i _ => ?_
      rw [← NNReal.coe_le_coe]
      push_cast
      exact hrow j i
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast hs
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := norm_one.le
  have htail := exp_four_sub_le X x hnorm h1
  have htr : ∀ D : Matrix (Fin n) (Fin n) ℂ, ‖D.trace‖ ≤ n * ‖D‖ := by
    intro D
    have hentry : ∀ i, ‖D i i‖ ≤ ‖D‖ := by
      intro i
      rw [Matrix.linfty_opNorm_def]
      have h2 : ‖D i i‖₊ ≤ ∑ k, ‖D i k‖₊ :=
        Finset.single_le_sum (f := fun k => ‖D i k‖₊) (fun _ _ => zero_le) (Finset.mem_univ i)
      have h3 : ∑ k, ‖D i k‖₊ ≤ Finset.univ.sup fun i => ∑ k, ‖D i k‖₊ :=
        Finset.le_sup (f := fun i => ∑ k, ‖D i k‖₊) (Finset.mem_univ i)
      exact_mod_cast h2.trans h3
    calc ‖D.trace‖ = ‖∑ i, D i i‖ := rfl
      _ ≤ ∑ i, ‖D i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ‖D‖ := Finset.sum_le_sum fun i _ => hentry i
      _ = n * ‖D‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (htr _).trans (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n))

/-- **The real trace of the loop beyond the third degree**: for anti-Hermitian generators whose rows
have absolute sums at most `x`,
`|Re Tr(1 - U_□) - (-½ Tr X_□² - Tr(X_□ Y_□))| ≤ n (e^{4x} - 1 - 4x - (4x)²/2 - (4x)³/6)`. -/
theorem re_trace_loop {n : ℕ} (X : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ j, (X j)ᴴ = -X j)
    (x : ℝ) (hrow : ∀ j i, ∑ k, ‖X j i k‖ ≤ x) :
    ‖reTr (1 - NormedSpace.exp (X 3) * NormedSpace.exp (X 2) * NormedSpace.exp (X 1) *
        NormedSpace.exp (X 0)) - (-(1 / 2) * (loopX X * loopX X).trace - (loopX X * loopY X).trace)‖ ≤
      n * (Real.exp (4 * x) - (1 + 4 * x + (4 * x) ^ 2 / 2 + (4 * x) ^ 3 / 6)) := by
  rw [← re_trace_third hX]
  have e : reTr (1 - NormedSpace.exp (X 3) * NormedSpace.exp (X 2) * NormedSpace.exp (X 1) *
        NormedSpace.exp (X 0)) - reTr (1 - (1 + loopX X + loopV2 X + loopV3 X)) =
      -reTr (NormedSpace.exp (X 3) * NormedSpace.exp (X 2) * NormedSpace.exp (X 1) *
        NormedSpace.exp (X 0) - (1 + loopX X + loopV2 X + loopV3 X)) := by
    simp only [reTr, Matrix.trace_sub, Complex.sub_re, Complex.ofReal_sub]
    ring
  rw [e, norm_neg]
  refine le_trans ?_ (trace_loop_sub_le X x hrow)
  rw [reTr, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem factorial_four' : Nat.factorial 4 = 24 := rfl

/-- The tail of degree four and higher of the exponential:
`e^y - (1 + y + y²/2 + y³/6) ≤ (5/96) y⁴` for `0 ≤ y ≤ 1`. -/
theorem exp_tail_le (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ≤ y ^ 4 * (5 / 96) := by
  have h := Real.exp_bound (x := y) (by rwa [abs_of_nonneg hy0]) (n := 4) (by norm_num)
  have e : ∑ m ∈ Finset.range 4, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      factorial_two', factorial_three', Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one,
      zero_add]
  rw [e] at h
  have hc : |y| ^ 4 * (((Nat.succ 4 : ℕ) : ℝ) / (((Nat.factorial 4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ))) =
      y ^ 4 * (5 / 96) := by
    rw [abs_of_nonneg hy0, factorial_four']
    norm_num
  have h2 := (abs_le.1 h).2
  linarith

/-- **The loop through the third degree with a remainder of degree four**: for `0 ≤ x ≤ 1/4`,
`|Re Tr(1 - U_□) - (-½ Tr X_□² - Tr(X_□ Y_□))| ≤ (40/3) n x⁴`. -/
theorem re_trace_loop_quartic {n : ℕ} (X : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ j, (X j)ᴴ = -X j) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4)
    (hrow : ∀ j i, ∑ k, ‖X j i k‖ ≤ x) :
    ‖reTr (1 - NormedSpace.exp (X 3) * NormedSpace.exp (X 2) * NormedSpace.exp (X 1) *
        NormedSpace.exp (X 0)) - (-(1 / 2) * (loopX X * loopX X).trace - (loopX X * loopY X).trace)‖ ≤
      n * (40 / 3) * x ^ 4 := by
  refine (re_trace_loop X hX x hrow).trans ?_
  have h := exp_tail_le (4 * x) (by linarith) (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * (Real.exp (4 * x) - (1 + 4 * x + (4 * x) ^ 2 / 2 + (4 * x) ^ 3 / 6))
      ≤ n * ((4 * x) ^ 4 * (5 / 96)) := mul_le_mul_of_nonneg_left h hn
    _ = n * (40 / 3) * x ^ 4 := by ring

/-- An anti-Hermitian generator gives a unitary exponential. -/
theorem exp_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ)
    (hM : Mᴴ = -M) : NormedSpace.exp M ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hM,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl M)), neg_add_cancel,
    NormedSpace.exp_zero]

/-- **A transport generated by anti-Hermitian generators**: `U_{S'S} = e^{X_{S'S}}`, `X_{SS'} = -X_{S'S}`. -/
structure GeneratedTransport (n : ℕ) where
  /-- the generator along the line `t` from `S` -/
  X : Vtx → Fin 5 → Matrix (Fin n) (Fin n) ℂ
  antiHerm : ∀ S t, (X S t)ᴴ = -X S t
  back : ∀ S t, X (step S t) t = -X S t

namespace GeneratedTransport

/-- The unitary transport `U = e^X`. -/
def toUnitaryTransport (G : GeneratedTransport n) : UnitaryTransport n where
  U S t := NormedSpace.exp (G.X S t)
  back S t := by
    show NormedSpace.exp (G.X (step S t) t) * NormedSpace.exp (G.X S t) = 1
    rw [G.back, ← Matrix.exp_add_of_commute (-G.X S t) (G.X S t)
      (Commute.neg_left (Commute.refl (G.X S t))), neg_add_cancel,
      NormedSpace.exp_zero]
  unitary S t := exp_mem_unitaryGroup _ (G.antiHerm S t)

/-- The four generators around the square `q`, in the order of its sides. -/
def squareGen (G : GeneratedTransport n) (q : Square) : Fin 4 → Matrix (Fin n) (Fin n) ℂ :=
  ![G.X q.1.1 q.1.2.1, G.X (step q.1.1 q.1.2.1) q.1.2.2,
    G.X (step (step q.1.1 q.1.2.1) q.1.2.2) q.1.2.1, G.X (step q.1.1 q.1.2.2) q.1.2.2]

/-- What is carried around a square is the product of the four exponentials of its sides. -/
theorem W_eq (G : GeneratedTransport n) (q : Square) :
    G.toUnitaryTransport.toTransport.W q =
      NormedSpace.exp (G.squareGen q 3) * NormedSpace.exp (G.squareGen q 2) *
        NormedSpace.exp (G.squareGen q 1) * NormedSpace.exp (G.squareGen q 0) := rfl

theorem squareGen_antiHerm (G : GeneratedTransport n) (q : Square) (j : Fin 4) :
    (G.squareGen q j)ᴴ = -G.squareGen q j := by
  fin_cases j <;> exact G.antiHerm _ _

theorem squareGen_row (G : GeneratedTransport n) (x : ℝ) (hrow : ∀ S t i, ∑ k, ‖G.X S t i k‖ ≤ x)
    (q : Square) (j : Fin 4) (i : Fin n) : ∑ k, ‖G.squareGen q j i k‖ ≤ x := by
  fin_cases j <;> exact hrow _ _ i

/-- **The sum over the forty squares through the third degree in the generators.** -/
theorem sum_squares_third (G : GeneratedTransport n) (x : ℝ)
    (hrow : ∀ S t i, ∑ k, ‖G.X S t i k‖ ≤ x) :
    ‖∑ q : Square, reTr (1 - G.toUnitaryTransport.toTransport.W q) -
        ∑ q : Square, (-(1 / 2) * (loopX (G.squareGen q) * loopX (G.squareGen q)).trace -
          (loopX (G.squareGen q) * loopY (G.squareGen q)).trace)‖ ≤
      40 * n * (Real.exp (4 * x) - (1 + 4 * x + (4 * x) ^ 2 / 2 + (4 * x) ^ 3 / 6)) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ q : Square, ‖reTr (1 - G.toUnitaryTransport.toTransport.W q) -
        (-(1 / 2) * (loopX (G.squareGen q) * loopX (G.squareGen q)).trace -
          (loopX (G.squareGen q) * loopY (G.squareGen q)).trace)‖
      ≤ ∑ _q : Square, n * (Real.exp (4 * x) - (1 + 4 * x + (4 * x) ^ 2 / 2 + (4 * x) ^ 3 / 6)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [W_eq]
        exact re_trace_loop (G.squareGen q) (G.squareGen_antiHerm q) x (G.squareGen_row x hrow q)
    _ = 40 * n * (Real.exp (4 * x) - (1 + 4 * x + (4 * x) ^ 2 / 2 + (4 * x) ^ 3 / 6)) := by
        rw [Finset.sum_const, Finset.card_univ, card_square, nsmul_eq_mul]
        push_cast
        ring

end GeneratedTransport

set_option backward.isDefEq.respectTransparency false in
/-- `d/ds Tr(M e^{sK} N) = Tr(M e^{sK} K N)`. -/
theorem hasDerivAt_trace_exp {m : Type*} [Fintype m] [DecidableEq m] (M N K : Matrix m m ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (M * NormedSpace.exp (s • K) * N).trace)
      ((M * (NormedSpace.exp (t • K) * K) * N).trace) t := by
  let _ : NormedRing (Matrix m m ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : FiniteDimensional ℝ (Matrix m m ℂ) := inferInstanceAs (FiniteDimensional ℝ (m → m → ℂ))
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • K)) (NormedSpace.exp (t • K) * K) t :=
    hasDerivAt_exp_smul_const K t
  have h2 := (h1.const_mul M).mul_const N
  let L : Matrix m m ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap m ℝ ℂ)
  exact L.hasFDerivAt.comp_hasDerivAt t h2

/-- **The mixing** `e^{i u t}` along the Hermitian generator `t`. -/
def mixing (u : ℝ) (t : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  NormedSpace.exp (u • (Complex.I • t))

theorem mixing_zero (t : Matrix (Fin 3) (Fin 3) ℂ) : mixing 0 t = 1 := by
  simp [mixing]

/-- A mixing along a Hermitian generator is unitary. -/
theorem mixing_mem (u : ℝ) {t : Matrix (Fin 3) (Fin 3) ℂ} (ht : tᴴ = t) :
    mixing u t ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply exp_mem_unitaryGroup
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, ht, star_I', star_trivial, neg_smul,
    smul_neg]

theorem hasDerivAt_trace_mixing (M N t : Matrix (Fin 3) (Fin 3) ℂ) (u : ℝ) :
    HasDerivAt (fun s : ℝ => (M * mixing s t * N).trace)
      ((M * mixing u t * (Complex.I • t) * N).trace) u := by
  have h := hasDerivAt_trace_exp M N (Complex.I • t) u
  simp only [mixing]
  rw [Matrix.mul_assoc M (NormedSpace.exp (u • (Complex.I • t))) (Complex.I • t)]
  exact h

theorem hasDerivAt_trace_mixing' (M t : Matrix (Fin 3) (Fin 3) ℂ) (u : ℝ) :
    HasDerivAt (fun s : ℝ => (M * mixing s t).trace) ((M * mixing u t * (Complex.I • t)).trace) u := by
  simpa using hasDerivAt_trace_mixing M 1 t u

theorem hasDerivAt_trace_mixing_left (t N : Matrix (Fin 3) (Fin 3) ℂ) (u : ℝ) :
    HasDerivAt (fun s : ℝ => (mixing s t * N).trace) ((mixing u t * (Complex.I • t) * N).trace) u := by
  simpa using hasDerivAt_trace_mixing 1 N t u

theorem hasDerivAt_trace_mixing_left₂ (t N₁ N₂ : Matrix (Fin 3) (Fin 3) ℂ) (u : ℝ) :
    HasDerivAt (fun s : ℝ => (mixing s t * N₁ * N₂).trace)
      ((mixing u t * (Complex.I • t) * N₁ * N₂).trace) u := by
  have h := hasDerivAt_trace_mixing_left t (N₁ * N₂) u
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

/-- `|Tr U|²` as a complex number. -/
def traceNormSq (U : Matrix (Fin 3) (Fin 3) ℂ) : ℂ := U.trace * star U.trace

theorem C3_eq_traceNormSq (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    C3 U = (traceNormSq U - 1) / 576 := by
  have hc : U.trace * star U.trace = (Complex.normSq U.trace : ℂ) := Complex.mul_conj U.trace
  rw [C3_eq U hU, traceNormSq, hc]
  push_cast
  ring

theorem singletProb_eq_traceNormSq (U : Matrix (Fin 3) (Fin 3) ℂ) :
    ((singletProb U : ℝ) : ℂ) = traceNormSq U / 9 := by
  have hc : U.trace * star U.trace = (Complex.normSq U.trace : ℂ) := Complex.mul_conj U.trace
  rw [singletProb_eq, traceNormSq, hc]
  push_cast
  ring

/-- `Tr(Z Z)` is real for a Hermitian `Z`. -/
theorem star_trace_mul_self {Z : Matrix (Fin 3) (Fin 3) ℂ} (hZ : Zᴴ = Z) :
    star (Z * Z).trace = (Z * Z).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hZ]

theorem trace_I_smul_three (A B C : Matrix (Fin 3) (Fin 3) ℂ) :
    ((Complex.I • A) * ((Complex.I • B) * (Complex.I • C))).trace =
      -Complex.I * (A * (B * C)).trace := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  linear_combination (Complex.I * (A * (B * C)).trace) * Complex.I_sq

/-- **The second derivative at rest of `|Tr e^{isZ}|²`** for a Hermitian traceless `Z`: `-6 Tr Z²`. -/
theorem hessian_traceNormSq {Z : Matrix (Fin 3) (Fin 3) ℂ} (hZ : Zᴴ = Z) (hZ0 : Z.trace = 0) :
    deriv (deriv fun s : ℝ => traceNormSq (mixing s Z)) 0 = -6 * (Z * Z).trace := by
  have hg : ∀ u : ℝ, HasDerivAt (fun s : ℝ => (mixing s Z).trace)
      ((mixing u Z * (Complex.I • Z)).trace) u := by
    intro u
    simpa using hasDerivAt_trace_mixing 1 1 Z u
  have hg1 : ∀ u : ℝ, HasDerivAt (fun s : ℝ => (mixing s Z * (Complex.I • Z)).trace)
      ((mixing u Z * (Complex.I • Z) * (Complex.I • Z)).trace) u := fun u =>
    hasDerivAt_trace_mixing_left Z (Complex.I • Z) u
  have hd1 : ∀ u : ℝ, HasDerivAt (fun s : ℝ => traceNormSq (mixing s Z))
      ((mixing u Z * (Complex.I • Z)).trace * star (mixing u Z).trace +
        (mixing u Z).trace * star (mixing u Z * (Complex.I • Z)).trace) u := fun u =>
    (hg u).mul (hg u).star
  have hderiv : deriv (fun s : ℝ => traceNormSq (mixing s Z)) = fun u =>
      (mixing u Z * (Complex.I • Z)).trace * star (mixing u Z).trace +
        (mixing u Z).trace * star (mixing u Z * (Complex.I • Z)).trace :=
    funext fun u => (hd1 u).deriv
  have hd2 : HasDerivAt (fun u : ℝ =>
      (mixing u Z * (Complex.I • Z)).trace * star (mixing u Z).trace +
        (mixing u Z).trace * star (mixing u Z * (Complex.I • Z)).trace) _ 0 :=
    ((hg1 0).mul (hg 0).star).add ((hg 0).mul (hg1 0).star)
  rw [hderiv, hd2.deriv]
  have h1 : (mixing 0 Z * (Complex.I • Z)).trace = 0 := by
    rw [mixing_zero, Matrix.one_mul, Matrix.trace_smul, hZ0, smul_zero]
  have h2 : (mixing 0 Z * (Complex.I • Z) * (Complex.I • Z)).trace = -(Z * Z).trace := by
    rw [mixing_zero, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
    ring
  have h0 : (mixing 0 Z).trace = 3 := by
    rw [mixing_zero, Matrix.trace_one, Fintype.card_fin]
    norm_num
  simp only [h1, h2, h0, star_zero, star_neg, star_trace_mul_self hZ, star_ofNat, mul_zero]
  ring

/-- **The mixed third derivative at rest of `|Tr(e^{ixA} e^{iyB} e^{izC})|²`** for traceless `A`, `B`,
`C`: `6 Im Tr(A B C)`. -/
theorem third_traceNormSq {A B C : Matrix (Fin 3) (Fin 3) ℂ} (hA0 : A.trace = 0) (hB0 : B.trace = 0)
    (hC0 : C.trace = 0) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        traceNormSq (mixing x A * mixing y B * mixing z C)) 0) 0) 0 =
      6 * ((A * B * C).trace.im : ℂ) := by
  have hz : ∀ x y : ℝ, deriv (fun z : ℝ => traceNormSq (mixing x A * mixing y B * mixing z C)) 0 =
      (mixing x A * mixing y B * (Complex.I • C)).trace * star (mixing x A * mixing y B).trace +
        (mixing x A * mixing y B).trace *
          star (mixing x A * mixing y B * (Complex.I • C)).trace := by
    intro x y
    have hF := hasDerivAt_trace_mixing' (mixing x A * mixing y B) C 0
    have h : HasDerivAt (fun z : ℝ => traceNormSq (mixing x A * mixing y B * mixing z C)) _ 0 :=
      hF.mul hF.star
    rw [h.deriv]
    simp only [mixing_zero, Matrix.mul_one]
  simp only [hz]
  have hy : ∀ x : ℝ, deriv (fun y : ℝ =>
      (mixing x A * mixing y B * (Complex.I • C)).trace * star (mixing x A * mixing y B).trace +
        (mixing x A * mixing y B).trace *
          star (mixing x A * mixing y B * (Complex.I • C)).trace) 0 =
      ((mixing x A * (Complex.I • B) * (Complex.I • C)).trace * star (mixing x A).trace +
        (mixing x A * (Complex.I • C)).trace * star (mixing x A * (Complex.I • B)).trace) +
      ((mixing x A * (Complex.I • B)).trace * star (mixing x A * (Complex.I • C)).trace +
        (mixing x A).trace * star (mixing x A * (Complex.I • B) * (Complex.I • C)).trace) := by
    intro x
    have hP := hasDerivAt_trace_mixing (mixing x A) (Complex.I • C) B 0
    have hQ := hasDerivAt_trace_mixing' (mixing x A) B 0
    have h : HasDerivAt (fun y : ℝ =>
        (mixing x A * mixing y B * (Complex.I • C)).trace * star (mixing x A * mixing y B).trace +
          (mixing x A * mixing y B).trace *
            star (mixing x A * mixing y B * (Complex.I • C)).trace) _ 0 :=
      (hP.mul hQ.star).add (hQ.mul hP.star)
    rw [h.deriv]
    simp only [mixing_zero, Matrix.mul_one]
  simp only [hy]
  have h1 := hasDerivAt_trace_mixing_left₂ A (Complex.I • B) (Complex.I • C) 0
  have h2 : HasDerivAt (fun s : ℝ => (mixing s A).trace)
      ((mixing 0 A * (Complex.I • A)).trace) 0 := by
    simpa using hasDerivAt_trace_mixing_left A 1 0
  have h3 := hasDerivAt_trace_mixing_left A (Complex.I • C) 0
  have h4 := hasDerivAt_trace_mixing_left A (Complex.I • B) 0
  have h : HasDerivAt (fun x : ℝ =>
      ((mixing x A * (Complex.I • B) * (Complex.I • C)).trace * star (mixing x A).trace +
        (mixing x A * (Complex.I • C)).trace * star (mixing x A * (Complex.I • B)).trace) +
      ((mixing x A * (Complex.I • B)).trace * star (mixing x A * (Complex.I • C)).trace +
        (mixing x A).trace * star (mixing x A * (Complex.I • B) * (Complex.I • C)).trace)) _ 0 :=
    ((h1.mul h2.star).add (h3.mul h4.star)).add ((h4.mul h3.star).add (h2.mul h1.star))
  rw [h.deriv]
  have tA : (Complex.I • A).trace = 0 := by rw [Matrix.trace_smul, hA0, smul_zero]
  have tB : (Complex.I • B).trace = 0 := by rw [Matrix.trace_smul, hB0, smul_zero]
  have tC : (Complex.I • C).trace = 0 := by rw [Matrix.trace_smul, hC0, smul_zero]
  have t0 : (1 : Matrix (Fin 3) (Fin 3) ℂ).trace = 3 := by
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  simp only [mixing_zero, Matrix.one_mul, tA, tB, tC, t0, star_zero, mul_zero, zero_mul, add_zero,
    zero_add, star_ofNat, Matrix.mul_assoc, trace_I_smul_three]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-! ## The signed response and the singlet probability -/

/-- **The second derivative at rest of the signed response along `e^{isZ}`**: `-(1/96) Tr Z²`. -/
theorem hessian_C3_of {Z : Matrix (Fin 3) (Fin 3) ℂ} (hZ : Zᴴ = Z) (hZ0 : Z.trace = 0) :
    deriv (deriv fun s : ℝ => C3 (mixing s Z)) 0 = -(1 / 96) * (Z * Z).trace := by
  have hf : (fun s : ℝ => C3 (mixing s Z)) = fun s => (traceNormSq (mixing s Z) - 1) / 576 :=
    funext fun s => C3_eq_traceNormSq _ (mixing_mem s hZ)
  have hd : deriv (fun s : ℝ => (traceNormSq (mixing s Z) - 1) / 576) =
      fun s => deriv (fun s => traceNormSq (mixing s Z)) s / 576 := by
    funext s
    rw [deriv_div_const, deriv_sub_const]
  rw [hf, hd, deriv_div_const, hessian_traceNormSq hZ hZ0]
  ring

/-- **The mixed third derivative at rest of the signed response**:
`∂_x ∂_y ∂_z C₃(e^{ixA} e^{iyB} e^{izC}) = (1/96) Im Tr(A B C)`. -/
theorem third_C3_of {A B C : Matrix (Fin 3) (Fin 3) ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) (hC : Cᴴ = C)
    (hA0 : A.trace = 0) (hB0 : B.trace = 0) (hC0 : C.trace = 0) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        C3 (mixing x A * mixing y B * mixing z C)) 0) 0) 0 =
      (1 / 96 : ℂ) * ((A * B * C).trace.im : ℂ) := by
  have hu : ∀ x y z : ℝ, mixing x A * mixing y B * mixing z C ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    fun x y z => mul_mem (mul_mem (mixing_mem x hA) (mixing_mem y hB)) (mixing_mem z hC)
  have hz : ∀ x y : ℝ, deriv (fun z : ℝ => C3 (mixing x A * mixing y B * mixing z C)) 0 =
      deriv (fun z : ℝ => traceNormSq (mixing x A * mixing y B * mixing z C)) 0 / 576 := by
    intro x y
    rw [show (fun z : ℝ => C3 (mixing x A * mixing y B * mixing z C)) =
      fun z => (traceNormSq (mixing x A * mixing y B * mixing z C) - 1) / 576 from
        funext fun z => C3_eq_traceNormSq _ (hu x y z), deriv_div_const, deriv_sub_const]
  simp only [hz]
  have hy : ∀ x : ℝ, deriv (fun y : ℝ =>
      deriv (fun z : ℝ => traceNormSq (mixing x A * mixing y B * mixing z C)) 0 / 576) 0 =
      deriv (fun y : ℝ => deriv (fun z : ℝ => traceNormSq (mixing x A * mixing y B * mixing z C)) 0) 0 /
        576 := fun x => deriv_div_const _
  simp only [hy]
  rw [deriv_div_const, third_traceNormSq hA0 hB0 hC0]
  ring

/-! ## Along the generators of the three lines -/

/-- `Z(v) = Σ_a v_a t_a`. -/
def genSum (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ := ∑ a, ((v a : ℝ) : ℂ) • gen a

theorem genSum_conjTranspose (v : Fin 8 → ℝ) : (genSum v)ᴴ = genSum v := by
  simp only [genSum, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, gen_isHermitian,
    star_ofReal']

theorem trace_genSum (v : Fin 8 → ℝ) : (genSum v).trace = 0 := by
  simp only [genSum, Matrix.trace_sum, Matrix.trace_smul, trace_gen, smul_zero,
    Finset.sum_const_zero]

theorem trace_genSum_sq (v : Fin 8 → ℝ) :
    (genSum v * genSum v).trace = ((∑ a, v a ^ 2 : ℝ) : ℂ) / 2 := by
  rw [genSum, trace_Z_sq]
  push_cast <;> ring

/-- **The second derivative at rest of the signed response along `e^{isZ(v)}`**:
`-(3/8) g₃² Σ_a v_a²`, the quadratic form of `C_ab = -(3/8) g₃² δ_ab`. -/
theorem hessian_C3 (v : Fin 8 → ℝ) :
    deriv (deriv fun s : ℝ => C3 (mixing s (genSum v))) 0 =
      -((3 / 8 * (1 / Real.sqrt 72) ^ 2 * ∑ a, v a ^ 2 : ℝ) : ℂ) := by
  rw [hessian_C3_of (genSum_conjTranspose v) (trace_genSum v), trace_genSum_sq, k_sq]
  push_cast
  ring

/-- The second derivatives at rest of the signed response, entry `(a, b)`: the polarization of the
second derivatives along the lines `s ↦ s v`. -/
def hessC3 (a b : Fin 8) : ℂ :=
  (deriv (deriv fun s : ℝ => C3 (mixing s (genSum (Pi.single a 1 + Pi.single b 1)))) 0 -
    deriv (deriv fun s : ℝ => C3 (mixing s (genSum (Pi.single a 1)))) 0 -
    deriv (deriv fun s : ℝ => C3 (mixing s (genSum (Pi.single b 1)))) 0) / 2

theorem sum_single_mul (a b : Fin 8) :
    ∑ c, (Pi.single a (1 : ℝ) : Fin 8 → ℝ) c * (Pi.single b (1 : ℝ) : Fin 8 → ℝ) c =
      if a = b then 1 else 0 := by
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem sum_single_add_sq (a b : Fin 8) :
    ∑ c, ((Pi.single a (1 : ℝ) + Pi.single b 1 : Fin 8 → ℝ) c) ^ 2 =
      2 + 2 * (if a = b then 1 else 0) := by
  have ha := sum_single_mul a a
  have hb := sum_single_mul b b
  have hab := sum_single_mul a b
  simp only [if_true] at ha hb
  have e : ∀ c, ((Pi.single a (1 : ℝ) + Pi.single b 1 : Fin 8 → ℝ) c) ^ 2 =
      (Pi.single a (1 : ℝ) : Fin 8 → ℝ) c * (Pi.single a (1 : ℝ) : Fin 8 → ℝ) c +
        2 * ((Pi.single a (1 : ℝ) : Fin 8 → ℝ) c * (Pi.single b (1 : ℝ) : Fin 8 → ℝ) c) +
        (Pi.single b (1 : ℝ) : Fin 8 → ℝ) c * (Pi.single b (1 : ℝ) : Fin 8 → ℝ) c := by
    intro c
    simp only [Pi.add_apply]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb, hab]
  ring

theorem sum_single_sq (a : Fin 8) : ∑ c, (Pi.single a (1 : ℝ) : Fin 8 → ℝ) c ^ 2 = 1 := by
  have h := sum_single_mul a a
  simp only [if_true] at h
  simpa only [pow_two] using h

/-- **The second derivatives at rest of the signed response**: `C_ab = -(3/8) g₃² δ_ab`. -/
theorem hessC3_eq (a b : Fin 8) :
    hessC3 a b = -((3 / 8 * (1 / Real.sqrt 72) ^ 2 : ℝ) : ℂ) * (if a = b then 1 else 0) := by
  simp only [hessC3, hessian_C3, sum_single_add_sq, sum_single_sq, k_sq]
  split_ifs <;> push_cast <;> ring

/-- **The mixed third derivative at rest of the signed response along three generators**:
`C_abc = (1/96) Im Tr(t_a t_b t_c)`. -/
theorem third_C3 (a b c : Fin 8) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        C3 (mixing x (gen a) * mixing y (gen b) * mixing z (gen c))) 0) 0) 0 =
      (1 / 96 : ℂ) * ((gen a * gen b * gen c).trace.im : ℂ) :=
  third_C3_of (gen_isHermitian a) (gen_isHermitian b) (gen_isHermitian c) (trace_gen a)
    (trace_gen b) (trace_gen c)

theorem structureConst_im (a b c : Fin 8) : (structureConst a b c).im = 0 := by
  have h : (star (structureConst a b c)).im = (structureConst a b c).im := by
    rw [structureConst_real]
  simp [Complex.star_def] at h
  linarith

theorem trace_im_sub (a b c : Fin 8) :
    (gen a * gen b * gen c).trace.im - (gen b * gen a * gen c).trace.im =
      (structureConst a b c).re / 2 := by
  have htr : (gen a * gen b * gen c).trace - (gen b * gen a * gen c).trace =
      (Complex.I / 2) * structureConst a b c := by
    rw [← trace_comm_gen, Matrix.sub_mul, Matrix.trace_sub]
  rw [← Complex.sub_im, htr]
  simp [Complex.mul_im]
  ring

theorem structureConst_eq_re (a b c : Fin 8) :
    structureConst a b c = ((structureConst a b c).re : ℂ) := by
  apply Complex.ext <;> simp [structureConst_im]

/-- **The commutator of the first two mixings**: `C_abc - C_bac = (3/8) g₃² f_abc`. -/
theorem third_C3_sub (a b c : Fin 8) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        C3 (mixing x (gen a) * mixing y (gen b) * mixing z (gen c))) 0) 0) 0 -
      deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        C3 (mixing x (gen b) * mixing y (gen a) * mixing z (gen c))) 0) 0) 0 =
      ((3 / 8 * (1 / Real.sqrt 72) ^ 2 : ℝ) : ℂ) * structureConst a b c := by
  rw [third_C3, third_C3, k_sq]
  have key : (1 / 96 : ℂ) * ((gen a * gen b * gen c).trace.im : ℂ) -
      (1 / 96 : ℂ) * ((gen b * gen a * gen c).trace.im : ℂ) =
      (1 / 96 : ℂ) * (((gen a * gen b * gen c).trace.im - (gen b * gen a * gen c).trace.im : ℝ) : ℂ) := by
    push_cast
    ring
  rw [key, trace_im_sub]
  conv_rhs => rw [structureConst_eq_re a b c]
  push_cast
  ring

/-- **The same commutator through the second derivatives**: `C_abc - C_bac = -Σ_d f_abd C_dc`. -/
theorem third_C3_sub_hess (a b c : Fin 8) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        C3 (mixing x (gen a) * mixing y (gen b) * mixing z (gen c))) 0) 0) 0 -
      deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        C3 (mixing x (gen b) * mixing y (gen a) * mixing z (gen c))) 0) 0) 0 =
      -∑ d, structureConst a b d * hessC3 d c := by
  rw [third_C3_sub]
  simp only [hessC3_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-! ## The singlet probability -/

/-- **The second derivative at rest of the singlet probability along `e^{isZ}`**: `-(2/3) Tr Z²`. -/
theorem hessian_singletProb_of {Z : Matrix (Fin 3) (Fin 3) ℂ} (hZ : Zᴴ = Z) (hZ0 : Z.trace = 0) :
    deriv (deriv fun s : ℝ => ((singletProb (mixing s Z) : ℝ) : ℂ)) 0 =
      -(2 / 3) * (Z * Z).trace := by
  have hf : (fun s : ℝ => ((singletProb (mixing s Z) : ℝ) : ℂ)) =
      fun s => traceNormSq (mixing s Z) / 9 :=
    funext fun s => singletProb_eq_traceNormSq _
  have hd : deriv (fun s : ℝ => traceNormSq (mixing s Z) / 9) =
      fun s => deriv (fun s => traceNormSq (mixing s Z)) s / 9 := by
    funext s
    rw [deriv_div_const]
  rw [hf, hd, deriv_div_const, hessian_traceNormSq hZ hZ0]
  ring

/-- **`(P₁)_ab = -δ_ab/3`**, as the quadratic form `-(1/3) Σ_a v_a²`. -/
theorem hessian_singletProb (v : Fin 8 → ℝ) :
    deriv (deriv fun s : ℝ => ((singletProb (mixing s (genSum v)) : ℝ) : ℂ)) 0 =
      -((∑ a, v a ^ 2) / 3 : ℝ) := by
  rw [hessian_singletProb_of (genSum_conjTranspose v) (trace_genSum v), trace_genSum_sq]
  push_cast
  ring

theorem third_singletProb_of {A B C : Matrix (Fin 3) (Fin 3) ℂ} (hA0 : A.trace = 0)
    (hB0 : B.trace = 0) (hC0 : C.trace = 0) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        ((singletProb (mixing x A * mixing y B * mixing z C) : ℝ) : ℂ)) 0) 0) 0 =
      (2 / 3 : ℂ) * ((A * B * C).trace.im : ℂ) := by
  have hz : ∀ x y : ℝ, deriv (fun z : ℝ =>
      ((singletProb (mixing x A * mixing y B * mixing z C) : ℝ) : ℂ)) 0 =
      deriv (fun z : ℝ => traceNormSq (mixing x A * mixing y B * mixing z C)) 0 / 9 := by
    intro x y
    rw [show (fun z : ℝ => ((singletProb (mixing x A * mixing y B * mixing z C) : ℝ) : ℂ)) =
      fun z => traceNormSq (mixing x A * mixing y B * mixing z C) / 9 from
        funext fun z => singletProb_eq_traceNormSq _, deriv_div_const]
  simp only [hz]
  have hy : ∀ x : ℝ, deriv (fun y : ℝ =>
      deriv (fun z : ℝ => traceNormSq (mixing x A * mixing y B * mixing z C)) 0 / 9) 0 =
      deriv (fun y : ℝ => deriv (fun z : ℝ => traceNormSq (mixing x A * mixing y B * mixing z C)) 0) 0 /
        9 := fun x => deriv_div_const _
  simp only [hy]
  rw [deriv_div_const, third_traceNormSq hA0 hB0 hC0]
  ring

/-- **`(P₁)_abc - (P₁)_bac = f_abc/3`.** -/
theorem third_singletProb_sub (a b c : Fin 8) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        ((singletProb (mixing x (gen a) * mixing y (gen b) * mixing z (gen c)) : ℝ) : ℂ)) 0) 0) 0 -
      deriv (fun x : ℝ => deriv (fun y : ℝ => deriv (fun z : ℝ =>
        ((singletProb (mixing x (gen b) * mixing y (gen a) * mixing z (gen c)) : ℝ) : ℂ)) 0) 0) 0 =
      structureConst a b c / 3 := by
  rw [third_singletProb_of (trace_gen a) (trace_gen b) (trace_gen c),
    third_singletProb_of (trace_gen b) (trace_gen a) (trace_gen c)]
  have key : (2 / 3 : ℂ) * ((gen a * gen b * gen c).trace.im : ℂ) -
      (2 / 3 : ℂ) * ((gen b * gen a * gen c).trace.im : ℂ) =
      (2 / 3 : ℂ) * (((gen a * gen b * gen c).trace.im - (gen b * gen a * gen c).trace.im : ℝ) : ℂ) := by
    push_cast
    ring
  rw [key, trace_im_sub]
  conv_rhs => rw [structureConst_eq_re a b c]
  push_cast
  ring

end

end ClosedDescription.Transport
