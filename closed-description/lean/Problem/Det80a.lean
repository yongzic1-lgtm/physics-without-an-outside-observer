import Mathlib
import Problem.Graph

/-!
# Theorem 3, the core: the characters, the block form, Sylvester's pieces, and the zeros

Seat LC6. `B` is the first seat's matrix `Problem.Graph.B` on the eighty flags `Flag = 𝒱 × [5]`,
`B_{(S',s),(S,t)} = [s ≠ t] [S' = S △ g_s]`. Over `ℤ[u]` (`u = X`):

  `det (1 − u B) = (1 − u²)²⁴ (1 − u) (1 − 4u) (1 − u + 4u²)¹⁰ (1 + 3u + 4u²)⁵`   (`det80`).

The route (no determinant of order eighty or five is expanded):
1. the characters `χ_Q(S) = (−1)^{|Q ∩ S|}` on the points, `Fch_{(p,t),(Q,t')} = [t = t'] χ_Q(p)`,
   intertwine `B` with the block matrix `Mm_{(Q,s),(Q',t)} = [Q = Q'] [s ≠ t] δ_Q(s)`,
   `δ_Q(s) = χ_Q(g_s)` (`B_mul_Fch`; the only finite check is `χ_Q(S △ g_s) = χ_Q(S) δ_Q(s)`), and
   `Fchᵀ Fch = 16`, so `det(1 − uB) = det(1 − u Mm)` (`det_one_sub_BX`);
2. with `E = diag(1 − u δ)`: `E (1 − u Mm) = (1 − u²) − Â B̂` for a rank-sixteen product
   (`EX_mul`), and Sylvester's identity for rectangular matrices (`Matrix.charpoly_mul_comm'`)
   reduces `det((1 − u²) − Â B̂)` to `det((1 − u²) − B̂ Â)`, a diagonal matrix of order sixteen
   with entries `1 − σ_Q u + 4u²`, `σ_Q = Σ_s δ_Q(s) = 5 − 2|Q|` (`sylvester`, `det_vertex`);
3. `det E = (1 − u²)⁴⁰` and the sixteen values `σ_Q` (`5` once, `1` ten times, `−3` five times).

Then over `ℂ`: `u = 1/4` is a zero of multiplicity one (`quarter_simple`), and every zero is `1/4`
or has modulus `1/2` or `1` (`roots_modulus`); the zero of least modulus is `1/4` (`least_zero`).
Finite facts are decided by the kernel (`decide +kernel`); no `native_decide`.
-/

namespace Problem.Det80

open Problem.Graph Polynomial
open scoped Matrix

/-! ## The characters on the flags -/

/-- `δ_Q(s) = χ_Q(g_s) = (−1)^{|Q ∩ g_s|}`. -/
def delta (Q : Vtx) (s : Fin 5) : ℤ := (-1) ^ (Q.1 ∩ g s).card

/-- The characters are multiplicative along the moves: `χ_Q(S △ g_s) = χ_Q(S) δ_Q(s)`. -/
theorem chi_step : ∀ (Q q : Vtx) (s : Fin 5), chi Q (step q s) = chi Q q * delta Q s := by
  decide +kernel

theorem delta_sq (Q : Vtx) (s : Fin 5) : delta Q s * delta Q s = 1 := by
  unfold delta
  rw [← mul_pow]
  norm_num

/-- `σ_Q = Σ_s δ_Q(s)`. -/
def sig (Q : Vtx) : ℤ := ∑ s, delta Q s

theorem sig_eq_eig : ∀ Q : Vtx, sig Q = eig Q := by decide +kernel

theorem image_delta :
    (Finset.univ : Finset Flag).image (fun x => delta x.1 x.2) = {1, -1} := by decide +kernel

theorem count_plus : (Finset.univ.filter fun x : Flag => delta x.1 x.2 = 1).card = 40 := by
  decide +kernel

theorem count_minus : (Finset.univ.filter fun x : Flag => delta x.1 x.2 = -1).card = 40 := by
  decide +kernel

/-- The character matrix: row `(p, t)`, column `(Q, t')`: `[t = t'] χ_Q(p)`. -/
def Fch : Matrix Flag Flag ℤ := Matrix.of fun x y => if x.2 = y.2 then chi y.1 x.1 else 0

/-- `B` in the characters: `[Q = Q'] [s ≠ t] δ_Q(s)`. -/
def Mm : Matrix Flag Flag ℤ :=
  Matrix.of fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then delta x.1 x.2 else 0

theorem B_cond (x y : Flag) :
    (x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2)) ↔ (y.1 = step x.1 x.2 ∧ y.2 ≠ x.2) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Subtype.ext ?_, Ne.symm h1⟩
    show y.1.1 = symmDiff x.1.1 (g x.2)
    rw [h2, symmDiff_symmDiff_cancel_right]
  · rintro ⟨h1, h2⟩
    refine ⟨Ne.symm h2, ?_⟩
    rw [h1]
    show x.1.1 = symmDiff (symmDiff x.1.1 (g x.2)) (g x.2)
    rw [symmDiff_symmDiff_cancel_right]

theorem B_eq (x : Flag) (p : Vtx) (t : Fin 5) :
    B x (p, t) = if p = step x.1 x.2 ∧ t ≠ x.2 then 1 else 0 := by
  simp only [B, Matrix.of_apply]
  exact if_congr (B_cond x (p, t)) rfl rfl

/-- `(B f)(x) = Σ_{t ≠ s} f(S △ g_s, t)` for `x = (S, s)`. -/
theorem sum_B_mul {R : Type*} [CommSemiring R] (x : Flag) (f : Flag → R) :
    ∑ y, (B x y : R) * f y = ∑ t : Fin 5, if t ≠ x.2 then f (step x.1 x.2, t) else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (step x.1 x.2)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [B_eq]
    by_cases ht : t = x.2
    · simp [ht]
    · simp [ht]
  · intro p _ hp
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [B_eq]
    simp [hp]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem lhs_entry (x y : Flag) :
    (∑ t : Fin 5, if t ≠ x.2 then Fch (step x.1 x.2, t) y else 0) =
      if y.2 ≠ x.2 then chi y.1 (step x.1 x.2) else 0 := by
  rw [Finset.sum_eq_single y.2]
  · simp [Fch]
  · intro t _ ht
    simp [Fch, ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem rhs_entry (x y : Flag) :
    (∑ w, Fch x w * Mm w y) = if x.2 ≠ y.2 then chi y.1 x.1 * delta y.1 x.2 else 0 := by
  rw [Finset.sum_eq_single (y.1, x.2)]
  · by_cases h : x.2 = y.2
    · simp [Fch, Mm, h]
    · simp [Fch, Mm, h]
  · intro w _ hw
    simp only [Fch, Mm, Matrix.of_apply]
    by_cases h1 : x.2 = w.2
    · by_cases h2 : w.1 = y.1
      · exact (hw (Prod.ext_iff.2 ⟨h2, h1.symm⟩)).elim
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The characters intertwine `B` and its block form: `B Fch = Fch Mm`. -/
theorem B_mul_Fch : (B.map (Nat.cast : ℕ → ℤ)) * Fch = Fch * Mm := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply]
  rw [show (∑ j, ((B x j : ℕ) : ℤ) * Fch j y) =
      ∑ t : Fin 5, if t ≠ x.2 then Fch (step x.1 x.2, t) y else 0 from
      sum_B_mul x (fun w => Fch w y), lhs_entry, rhs_entry, chi_step]
  by_cases h : x.2 = y.2
  · simp [h]
  · simp [h, Ne.symm h]

theorem Fch_transpose_mul : Fch.transpose * Fch = (16 : ℤ) • (1 : Matrix Flag Flag ℤ) := by
  ext y y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y.2]
  · simp only [Matrix.transpose_apply, Fch, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, eq_self_iff_true, if_true]
    by_cases h2 : y.2 = y'.2
    · simp only [h2, eq_self_iff_true, if_true]
      rw [chi_orthogonal]
      by_cases h1 : y.1 = y'.1
      · have : y = y' := Prod.ext h1 h2
        simp [h1, this]
      · have : y ≠ y' := fun h => h1 (by rw [h])
        simp [h1, this]
    · have : y ≠ y' := fun h => h2 (by rw [h])
      simp [h2, this]
  · intro t _ ht
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [Matrix.transpose_apply, Fch, ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem det_Fch_ne_zero : Fch.det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det Fch_transpose_mul
  rw [Matrix.det_mul, Matrix.det_transpose, h, mul_zero, Matrix.det_smul, Matrix.det_one,
    mul_one] at h1
  exact absurd h1.symm (pow_ne_zero _ (by norm_num))

/-! ## Over `ℤ[u]` -/

noncomputable section

/-- `ℤ → ℤ[u]`. -/
abbrev iZ : ℤ →+* ℤ[X] := Int.castRingHom ℤ[X]

/-- `B` over `ℤ[u]`. -/
def BX : Matrix Flag Flag ℤ[X] := B.map (Nat.cast : ℕ → ℤ[X])

def FX : Matrix Flag Flag ℤ[X] := Fch.map iZ

def MX : Matrix Flag Flag ℤ[X] := Mm.map iZ

theorem BX_eq : BX = (B.map (Nat.cast : ℕ → ℤ)).map iZ := by
  refine Matrix.ext fun x y => ?_
  simp [BX]

theorem BX_mul_FX : BX * FX = FX * MX := by
  rw [BX_eq, FX, MX, ← Matrix.map_mul, B_mul_Fch, Matrix.map_mul]

theorem det_FX_ne_zero : FX.det ≠ 0 := by
  rw [FX, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro h0
  exact det_Fch_ne_zero ((map_eq_zero_iff iZ iZ.injective_int).1 h0)

/-- Step 1: `det(1 − uB) = det(1 − u Mm)`. -/
theorem det_one_sub_BX : (1 - (X : ℤ[X]) • BX).det = (1 - (X : ℤ[X]) • MX).det := by
  have h : (1 - (X : ℤ[X]) • BX) * FX = FX * (1 - (X : ℤ[X]) • MX) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, BX_mul_FX]
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm FX.det] at h2
  exact mul_right_cancel₀ det_FX_ne_zero h2

/-- `δ` on the flags over `ℤ[u]`. -/
def dX (x : Flag) : ℤ[X] := ((delta x.1 x.2 : ℤ) : ℤ[X])

theorem dX_sq (x : Flag) : dX x * dX x = 1 := by
  unfold dX
  rw [← Int.cast_mul, delta_sq, Int.cast_one]

/-- `c = 1 − u²`. -/
def cX : ℤ[X] := 1 - X ^ 2

theorem cX_ne_zero : cX ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp [cX] at this

/-- `E = diag(1 − u δ)`. -/
def EX : Matrix Flag Flag ℤ[X] := Matrix.diagonal fun x => 1 - X * dX x

/-- `Â_{x, Q} = [x.1 = Q] u δ_x (1 − u δ_x)`. -/
def AX : Matrix Flag Vtx ℤ[X] :=
  Matrix.of fun x Q => if x.1 = Q then X * dX x * (1 - X * dX x) else 0

/-- `B̂_{Q, y} = [y.1 = Q]`. -/
def BhX : Matrix Vtx Flag ℤ[X] := Matrix.of fun Q y => if y.1 = Q then 1 else 0

theorem MX_apply (x y : Flag) : MX x y = if x.1 = y.1 ∧ x.2 ≠ y.2 then dX x else 0 := by
  simp only [MX, Mm, Matrix.map_apply, Matrix.of_apply, dX]
  split_ifs <;> simp

theorem sum_AB (x y : Flag) :
    ∑ Q, AX x Q * BhX Q y = if x.1 = y.1 then X * dX x * (1 - X * dX x) else 0 := by
  rw [Finset.sum_eq_single x.1]
  · by_cases h : x.1 = y.1
    · simp [AX, BhX, h]
    · simp [AX, BhX, h, Ne.symm h]
  · intro Q _ hQ
    simp [AX, Ne.symm hQ]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem EX_entry (x y : Flag) :
    (EX * (1 - (X : ℤ[X]) • MX)) x y =
      (1 - X * dX x) * ((if x = y then 1 else 0) - X * (if x.1 = y.1 ∧ x.2 ≠ y.2 then dX x else 0)) := by
  rw [EX, Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, MX_apply, smul_eq_mul]

theorem rhs_entry_E (x y : Flag) :
    (Matrix.scalar Flag cX - AX * BhX) x y =
      (if x = y then cX else 0) - (if x.1 = y.1 then X * dX x * (1 - X * dX x) else 0) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [sum_AB]

/-- Step 2: `E (1 − u Mm) = (1 − u²) − Â B̂`. -/
theorem EX_mul : EX * (1 - (X : ℤ[X]) • MX) = Matrix.scalar Flag cX - AX * BhX := by
  refine Matrix.ext fun x y => ?_
  rw [EX_entry, rhs_entry_E]
  by_cases hxy : x = y
  · subst hxy
    have hn : ¬ (x.1 = x.1 ∧ x.2 ≠ x.2) := fun h => h.2 rfl
    rw [if_pos (rfl : x = x), if_pos (rfl : x = x), if_neg hn, if_pos (rfl : x.1 = x.1), cX]
    linear_combination (-(X : ℤ[X]) ^ 2) * dX_sq x
  · by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h => hxy (Prod.ext h1 h)
      have h12 : x.1 = y.1 ∧ x.2 ≠ y.2 := ⟨h1, h2⟩
      rw [if_neg hxy, if_neg hxy, if_pos h12, if_pos h1]
      ring
    · have h12 : ¬ (x.1 = y.1 ∧ x.2 ≠ y.2) := fun h => h1 h.1
      rw [if_neg hxy, if_neg hxy, if_neg h12, if_neg h1]
      ring

theorem BhX_mul_AX :
    BhX * AX = Matrix.diagonal fun Q => X * ((sig Q : ℤ) : ℤ[X]) - 5 * X ^ 2 := by
  refine Matrix.ext fun Q Q' => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single Q, Matrix.diagonal_apply]
  · by_cases h : Q = Q'
    · subst h
      simp only [BhX, AX, Matrix.of_apply, if_true, one_mul]
      have e : ∀ t : Fin 5, X * dX (Q, t) * (1 - X * dX (Q, t)) = X * dX (Q, t) - X ^ 2 := by
        intro t
        linear_combination (-(X : ℤ[X]) ^ 2) * dX_sq (Q, t)
      rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [dX, sig, Int.cast_sum]
      push_cast
      ring
    · simp [BhX, AX, h]
  · intro p _ hp
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [BhX, hp]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem det_vertex :
    (Matrix.scalar Vtx cX - BhX * AX).det =
      ∏ Q : Vtx, (1 + 4 * X ^ 2 - X * ((eig Q : ℤ) : ℤ[X])) := by
  have e : Matrix.scalar Vtx cX - BhX * AX =
      Matrix.diagonal fun Q => 1 + 4 * X ^ 2 - X * ((eig Q : ℤ) : ℤ[X]) := by
    rw [BhX_mul_AX, Matrix.scalar_apply]
    refine Matrix.ext fun Q Q' => ?_
    rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h : Q = Q'
    · subst h
      rw [if_pos (rfl : Q = Q), if_pos (rfl : Q = Q), if_pos (rfl : Q = Q), sig_eq_eig Q, cX]
      ring
    · rw [if_neg h, if_neg h, if_neg h, sub_zero]
  rw [e, Matrix.det_diagonal]

theorem det_EX : EX.det = cX ^ 40 := by
  rw [EX, Matrix.det_diagonal]
  have key : ∏ x : Flag, (1 - X * dX x) =
      ∏ b ∈ (Finset.univ : Finset Flag).image (fun x => delta x.1 x.2),
        (1 - X * ((b : ℤ) : ℤ[X])) ^ (Finset.univ.filter fun x : Flag => delta x.1 x.2 = b).card :=
    Finset.prod_comp (fun b : ℤ => 1 - X * ((b : ℤ) : ℤ[X])) (fun x : Flag => delta x.1 x.2)
  have n1 : (1 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
  rw [key, image_delta, Finset.prod_insert n1, Finset.prod_singleton, count_plus, count_minus, cX,
    show (1 - X ^ 2 : ℤ[X]) = (1 - X * ((1 : ℤ) : ℤ[X])) * (1 - X * ((-1 : ℤ) : ℤ[X])) by
      push_cast; ring, mul_pow]

theorem cancel_lemma {D V : ℤ[X]} (h : cX ^ 16 * (cX ^ 40 * D) = cX ^ 80 * V) :
    D = cX ^ 24 * V := by
  have h3 : cX ^ 56 * D = cX ^ 56 * (cX ^ 24 * V) := by
    calc cX ^ 56 * D = cX ^ 16 * (cX ^ 40 * D) := by ring
      _ = cX ^ 80 * V := h
      _ = cX ^ 56 * (cX ^ 24 * V) := by ring
  exact mul_left_cancel₀ (pow_ne_zero 56 cX_ne_zero) h3

theorem cancel_lemma' {D V : ℤ[X]}
    (h : cX ^ Fintype.card Vtx * (cX ^ 40 * D) = cX ^ Fintype.card Flag * V) :
    D = cX ^ 24 * V := by
  rw [card_vertices, card_flag] at h
  exact cancel_lemma h

theorem prod_vertex :
    ∏ Q : Vtx, (1 + 4 * X ^ 2 - X * ((eig Q : ℤ) : ℤ[X])) =
      (1 + 4 * X ^ 2 - X * ((5 : ℤ) : ℤ[X])) * (1 + 4 * X ^ 2 - X * ((1 : ℤ) : ℤ[X])) ^ 10 *
        (1 + 4 * X ^ 2 - X * ((-3 : ℤ) : ℤ[X])) ^ 5 := by
  have key : ∏ Q : Vtx, (1 + 4 * X ^ 2 - X * ((eig Q : ℤ) : ℤ[X])) =
      ∏ b ∈ (Finset.univ : Finset Vtx).image eig,
        (1 + 4 * X ^ 2 - X * ((b : ℤ) : ℤ[X])) ^ (Finset.univ.filter fun a : Vtx => eig a = b).card :=
    Finset.prod_comp (fun b : ℤ => 1 + 4 * X ^ 2 - X * ((b : ℤ) : ℤ[X])) eig
  obtain ⟨h5, h1, h3⟩ := eig_mult
  have n5 : (5 : ℤ) ∉ ({1, -3} : Finset ℤ) := by decide
  have n1 : (1 : ℤ) ∉ ({-3} : Finset ℤ) := by decide
  rw [key, image_eig, Finset.prod_insert n5, Finset.prod_insert n1, Finset.prod_singleton, h5, h1,
    h3, pow_one, mul_assoc]

/-! ## The zeros over `ℂ` -/

/-- The polynomial of Theorem 3 over `ℂ`. -/
def PC : ℂ[X] :=
  (1 - X ^ 2) ^ 24 * (1 - X) * (1 - 4 * X) * (1 - X + 4 * X ^ 2) ^ 10 * (1 + 3 * X + 4 * X ^ 2) ^ 5

theorem PC_eval (z : ℂ) :
    PC.eval z = (1 - z ^ 2) ^ 24 * (1 - z) * (1 - 4 * z) * (1 - z + 4 * z ^ 2) ^ 10 *
      (1 + 3 * z + 4 * z ^ 2) ^ 5 := by
  simp [PC]

theorem quarter_root : PC.IsRoot (1 / 4) := by
  rw [Polynomial.IsRoot.def, PC_eval]
  norm_num

/-- The cofactor of `1 − 4u`. -/
def SC : ℂ[X] := (1 - X ^ 2) ^ 24 * (1 - X) * (1 - X + 4 * X ^ 2) ^ 10 * (1 + 3 * X + 4 * X ^ 2) ^ 5

theorem SC_eval_quarter : SC.eval (1 / 4) ≠ 0 := by
  norm_num [SC]

theorem PC_factor : PC = (X - C (1 / 4)) * ((-4 : ℂ[X]) * SC) := by
  have h4 : (4 : ℂ[X]) * C (1 / 4) = 1 := by
    rw [← map_ofNat C 4, ← C_mul]
    norm_num
  have e : PC = (1 - 4 * X) * SC := by
    unfold PC SC
    ac_rfl
  rw [e]
  linear_combination (-SC) * h4

theorem PC_ne_zero : PC ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  rw [PC_eval] at this
  norm_num at this

/-- **`u = 1/4` is a simple zero** of `det(1 − uB)` (over `ℂ`). -/
theorem quarter_simple : PC.rootMultiplicity (1 / 4) = 1 := by
  have hne : (X - C (1 / 4 : ℂ)) * ((-4 : ℂ[X]) * SC) ≠ 0 := by
    rw [← PC_factor]
    exact PC_ne_zero
  rw [PC_factor, Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C_self,
    Polynomial.rootMultiplicity_eq_zero]
  intro hr
  rw [Polynomial.IsRoot.def, Polynomial.eval_mul] at hr
  rcases mul_eq_zero.1 hr with h | h
  · norm_num at h
  · exact SC_eval_quarter h

/-- A zero of `1 + b z + 4 z²` with `b² < 16` has modulus `1/2`. -/
theorem norm_of_quad (z : ℂ) (b : ℝ) (hb : b ^ 2 < 16) (h : 1 + (b : ℂ) * z + 4 * z ^ 2 = 0) :
    ‖z‖ = 1 / 2 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have hy : z.im ≠ 0 := by
    intro hy0
    have h0 : z.im * z.im = 0 := by rw [hy0, mul_zero]
    nlinarith [sq_nonneg (z.re + b / 8), h0]
  have hx : z.re = -b / 8 := by
    have h8 : z.im * (b + 8 * z.re) = 0 := by linear_combination him
    rcases mul_eq_zero.1 h8 with h0 | h0
    · exact absurd h0 hy
    · linarith
  have hsq : ‖z‖ ^ 2 = 1 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hx] at hre ⊢
    nlinarith
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

/-- **The other zeros have modulus `1/2` or `1`**: every zero of `det(1 − uB)` in `ℂ` is `1/4`, or
has modulus `1/2`, or modulus `1`. -/
theorem roots_modulus (z : ℂ) (hz : PC.IsRoot z) : z = 1 / 4 ∨ ‖z‖ = 1 / 2 ∨ ‖z‖ = 1 := by
  rw [Polynomial.IsRoot.def, PC_eval] at hz
  rcases mul_eq_zero.1 hz with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · -- 1 - z² = 0
          have h2 : z ^ 2 = 1 := by
            have := pow_eq_zero_iff (n := 24) (by norm_num) |>.1 h
            linear_combination -this
          right; right
          have hn : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, h2, norm_one]
          have hp : 0 ≤ ‖z‖ := norm_nonneg z
          nlinarith
        · -- 1 - z = 0
          right; right
          rw [show z = 1 by linear_combination -h, norm_one]
      · -- 1 - 4 z = 0
        left
        linear_combination -h / 4
    · -- 1 - z + 4 z² = 0
      right; left
      have := pow_eq_zero_iff (n := 10) (by norm_num) |>.1 h
      exact norm_of_quad z (-1) (by norm_num) (by push_cast; linear_combination this)
  · -- 1 + 3 z + 4 z² = 0
    right; left
    have := pow_eq_zero_iff (n := 5) (by norm_num) |>.1 h
    exact norm_of_quad z 3 (by norm_num) (by push_cast; linear_combination this)

/-- **The zero of least modulus is `u = 1/4`**: every other zero has modulus greater than `1/4`. -/
theorem least_zero (z : ℂ) (hz : PC.IsRoot z) (hne : z ≠ 1 / 4) : 1 / 4 < ‖z‖ := by
  rcases roots_modulus z hz with h | h | h
  · exact absurd h hne
  · rw [h]; norm_num
  · rw [h]; norm_num

end

end Problem.Det80
