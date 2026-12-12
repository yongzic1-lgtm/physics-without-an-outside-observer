import Mathlib
import ClosedDescription.Laws.Transport.Table

/-!
# The determinant on the arcs, the paired weights, and the coefficient of the sum over the squares

An arc is a joint outcome with the line by which it was reached (`Flag`). The non-reversing table of the arcs
with the transport is `B[U]` (`arcTable`, of order `80 n`). Three maps factor it (`outBlocks`, `inBlocks`,
`revBlocks`, `𝖪`, `𝖧`, `𝖱`): `𝖪 𝖧 = B[U] + 𝖱`, `𝖧 𝖪 = A_U`, `𝖱² = 1`, `𝖧 𝖱 𝖪 = 5`
(`out_mul_in`, `in_mul_out`, `rev_mul_rev`, `in_mul_rev_mul_out`). On every line `𝖱` has as many eigenvalues
`1` as `-1`: an orientation of the lines turns `𝖱` into `-𝖱` (`orient_rev_conj`), so
`det(1 - u𝖱) = (1 - u²)^{40 n}` (`det_one_sub_rev`). With Sylvester's identity this gives, for every
transport and every `u`,

  `det(1 - u B[U]) = (1 - u²)^{24 n} det[(1 + 4u²) - u A_U]`   (`bass`; over `ℂ[u]`: `bass_poly`),

the identity of Ihara and Bass with the transport. Multiplying it at `u` and `-u`:
`det(1 - uB) det(1 + uB) = (1 - u²)^{48 n} u^{32 n} det(ζ² - A²)` with `ζ = 1/u + 4u` (`bass_paired`), and
against the identity transport `det(ζ² - A_U²)/(ζ² - 5)^{16 n}` is the ratio of the paired arc determinants
(`paired_ratio`). A change of frame at every point changes neither determinant (`det_arcTable_change`).

The coefficient of the sum over the squares is `κ(u) = 2/(ζ² - 5)²` (`kappa`): `1/200` at `u = ±1/4`,
`1/98` at `u = ±i/4` (`kappa_quarter`, ...); at the weight `u_d = c^{-d}/4` of a marking (`c = ±i`) it is
`1/200` for `d` even and `1/98` for `d` odd, and `-u_d = c² u_d` (`kappa_marking`, `neg_marking`). The finite
part of the sum over squares: `det(ζ² - A²) = (ζ² - 5)^{16 n} det(1 - X)`, `X = E/(ζ² - 5)`, `Tr X = 0`,
`-Tr X²/2 = -2κ(u) Σ_□ Re Tr(1 - W)` (`det_zeta_sq`, `trace_X`, `half_trace_X_sq`).
-/

namespace ClosedDescription.Transport

open Problem.Graph Matrix Finset Polynomial

variable {n : ℕ}

/-! ## Arcs -/

/-- The arc `(S, t)` (at `S`, arrived along `t` from `S △ t̄`) reversed: `(S △ t̄, t)`. -/
def rev (x : Flag) : Flag := (step x.1 x.2, x.2)

theorem rev_rev (x : Flag) : rev (rev x) = x := Prod.ext (step_step x.1 x.2) rfl

/-- An orientation of every line: one of its two arcs `+1`, the other `-1`. -/
def orient (x : Flag) : ℤ := if (if x.2 = 0 then (1 : Fin 5) else 0) ∈ x.1.1 then 1 else -1

theorem orient_rev : ∀ x : Flag, orient (rev x) = -orient x := by
  decide +kernel

theorem orient_mul_self (x : Flag) : orient x * orient x = 1 := by
  unfold orient
  split_ifs <;> norm_num

theorem step_left_inj {S S' : Vtx} {t : Fin 5} (h : step S t = step S' t) : S = S' := by
  rw [← step_step S t, h, step_step]

/-- A rectangular matrix of blocks as one matrix. -/
abbrev flatR {I J : Type*} (M : Matrix I J (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (I × Fin n) (J × Fin n) ℂ :=
  Matrix.comp I J (Fin n) (Fin n) ℂ M

theorem flatR_mul {I J L : Type*} [Fintype J] (M : Matrix I J (Matrix (Fin n) (Fin n) ℂ))
    (N : Matrix J L (Matrix (Fin n) (Fin n) ℂ)) : flatR (M * N) = flatR M * flatR N := by
  ext x y
  simp only [flatR, Matrix.comp_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

theorem flatR_add {I J : Type*} (M N : Matrix I J (Matrix (Fin n) (Fin n) ℂ)) :
    flatR (M + N) = flatR M + flatR N := by
  ext x y
  rfl

theorem flatR_neg {I J : Type*} (M : Matrix I J (Matrix (Fin n) (Fin n) ℂ)) :
    flatR (-M) = -flatR M := by
  ext x y
  rfl

theorem flatR_smul {I J : Type*} (a : ℂ) (M : Matrix I J (Matrix (Fin n) (Fin n) ℂ)) :
    flatR (a • M) = a • flatR M := by
  ext x y
  rfl

theorem flatR_one {I : Type*} [DecidableEq I] :
    flatR (1 : Matrix I I (Matrix (Fin n) (Fin n) ℂ)) = 1 :=
  Matrix.comp_one

namespace Transport

/-- **The non-reversing table of the arcs** (`B[U]` is that of `T.signed`): the block in row
`(S', s)` and column `(S, t)` is `U S s` when `s ≠ t` and `S' = S △ s̄`. -/
def arcBlocks (T : Transport n) : Matrix Flag Flag (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.of fun x y => if x.2 ≠ y.2 ∧ x.1 = step y.1 x.2 then T.U y.1 x.2 else 0

/-- `𝖪`: a vertex amplitude carried along each line leaving it, onto the arc that arrives at the other end. -/
def outBlocks (T : Transport n) : Matrix Flag Vtx (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.of fun x S => if x.1 = step S x.2 then T.U S x.2 else 0

/-- `𝖧`: the arcs summed at the point where they arrive. -/
def inBlocks (n : ℕ) : Matrix Vtx Flag (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.of fun S x => if x.1 = S then 1 else 0

/-- `𝖱`: an arc reversed, with the same transport. -/
def revBlocks (T : Transport n) : Matrix Flag Flag (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.of fun x y => if x = rev y then T.U y.1 y.2 else 0

/-- `𝖪 𝖧 = B[U] + 𝖱`. -/
theorem out_mul_in (T : Transport n) : T.outBlocks * inBlocks n = T.arcBlocks + T.revBlocks := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_apply, Matrix.add_apply]
  simp only [inBlocks, outBlocks, arcBlocks, revBlocks, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  by_cases h : x.2 = y.2
  · have hx : x = rev y ↔ x.1 = step y.1 x.2 := by
      constructor
      · intro hx
        rw [hx]
        rfl
      · intro hx
        exact Prod.ext (by rw [hx, h]; rfl) h
    rw [if_congr hx rfl rfl,
      if_neg (show ¬ (x.2 ≠ y.2 ∧ x.1 = step y.1 x.2) from fun h' => h'.1 h), zero_add, h]
  · have hx : ¬ x = rev y := fun hx => h (by rw [hx]; rfl)
    rw [if_neg hx, add_zero]
    exact if_congr ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩ rfl rfl

/-- `𝖧 𝖪 = A_U` (without the signs: the table `blocks`). -/
theorem in_mul_out (T : Transport n) : inBlocks n * T.outBlocks = T.blocks := by
  refine Matrix.ext fun S' S => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [inBlocks, outBlocks, blocks, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- `𝖱² = 1`: reversing an arc twice carries the transport there and back. -/
theorem rev_mul_rev (T : Transport n) : T.revBlocks * T.revBlocks = 1 := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_apply, Fintype.sum_eq_single (rev y)]
  · simp only [revBlocks, Matrix.of_apply, Matrix.one_apply, eq_self_iff_true, if_true]
    by_cases hxy : x = y
    · have h1 : x = rev (rev y) := by rw [hxy, rev_rev]
      rw [if_pos h1, if_pos hxy]
      exact T.back y.1 y.2
    · have h1 : ¬ x = rev (rev y) := fun h => hxy (by rw [h, rev_rev])
      rw [if_neg h1, if_neg hxy, zero_mul]
  · intro z hz
    simp only [revBlocks, Matrix.of_apply]
    rw [if_neg hz, mul_zero]

theorem rev_mul_out (T : Transport n) :
    T.revBlocks * T.outBlocks =
      Matrix.of fun x S => if x.1 = S then (1 : Matrix (Fin n) (Fin n) ℂ) else 0 := by
  refine Matrix.ext fun x S => ?_
  rw [Matrix.mul_apply, Fintype.sum_eq_single (rev x)]
  · simp only [revBlocks, outBlocks, Matrix.of_apply]
    rw [if_pos (rev_rev x).symm]
    by_cases h : x.1 = S
    · subst h
      have h1 : (rev x).1 = step x.1 (rev x).2 := rfl
      rw [if_pos h1, if_pos rfl]
      exact T.back x.1 x.2
    · have h1 : ¬ (rev x).1 = step S (rev x).2 := fun h' => h (step_left_inj h')
      rw [if_neg h1, if_neg h, mul_zero]
  · intro z hz
    simp only [revBlocks, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    apply hz
    rw [h, rev_rev]

/-- `𝖧 𝖱 𝖪 = 5`: five lines at every point, each there and back. -/
theorem in_mul_rev_mul_out (T : Transport n) :
    inBlocks n * T.revBlocks * T.outBlocks = (5 : ℂ) • 1 := by
  rw [Matrix.mul_assoc, rev_mul_out]
  refine Matrix.ext fun S' S => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply]
  simp only [inBlocks, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : S' = S
  · rw [if_pos h, if_pos h]
    module
  · rw [if_neg h, if_neg h]

/-! ## The arc tables as matrices of order `80 n` -/

/-- **The non-reversing table of the arcs with the transport and the signs** (`B[U]`). -/
def arcTable (T : Transport n) : Matrix (Flag × Fin n) (Flag × Fin n) ℂ := flatR T.signed.arcBlocks

/-- `𝖪`, `𝖧`, `𝖱` as matrices. -/
def outMat (T : Transport n) : Matrix (Flag × Fin n) (Vtx × Fin n) ℂ := flatR T.signed.outBlocks

def inMat (n : ℕ) : Matrix (Vtx × Fin n) (Flag × Fin n) ℂ := flatR (inBlocks n)

def revMat (T : Transport n) : Matrix (Flag × Fin n) (Flag × Fin n) ℂ := flatR T.signed.revBlocks

theorem outMat_mul_inMat (T : Transport n) : T.outMat * inMat n = T.arcTable + T.revMat := by
  rw [outMat, inMat, ← flatR_mul, out_mul_in, flatR_add]
  rfl

theorem inMat_mul_outMat (T : Transport n) : inMat n * T.outMat = T.table := by
  rw [outMat, inMat, ← flatR_mul, in_mul_out]
  rfl

theorem revMat_mul_revMat (T : Transport n) : T.revMat * T.revMat = 1 := by
  rw [revMat, ← flatR_mul, rev_mul_rev, flatR_one]

theorem inMat_mul_revMat_mul_outMat (T : Transport n) :
    inMat n * T.revMat * T.outMat = (5 : ℂ) • 1 := by
  rw [revMat, outMat, inMat, ← flatR_mul, ← flatR_mul, in_mul_rev_mul_out, flatR_smul, flatR_one]

/-! ## The orientation turns `𝖱` into `-𝖱` -/

/-- The block-diagonal orientation of the arcs. -/
def orientMat (n : ℕ) : Matrix (Flag × Fin n) (Flag × Fin n) ℂ :=
  flatR (Matrix.diagonal fun x : Flag => ((orient x : ℤ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))

theorem orientMat_mul_self : orientMat n * orientMat n = 1 := by
  rw [orientMat, ← flatR_mul, Matrix.diagonal_mul_diagonal]
  have h : ∀ x : Flag, (((orient x : ℤ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (((orient x : ℤ) : ℂ) • 1) = 1 := by
    intro x
    rw [smul_mul_smul_comm, one_mul, ← Int.cast_mul, orient_mul_self, Int.cast_one, one_smul]
  simp only [h]
  rw [Matrix.diagonal_one, flatR_one]

theorem orient_rev_conj (T : Transport n) :
    orientMat n * T.revMat * orientMat n = -T.revMat := by
  rw [orientMat, revMat, ← flatR_mul, ← flatR_mul, ← flatR_neg]
  congr 1
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  simp only [revBlocks, Matrix.of_apply]
  by_cases h : x = rev y
  · have hs : ((orient y : ℤ) : ℂ) * ((orient (rev y) : ℤ) : ℂ) = -1 := by
      rw [orient_rev, Int.cast_neg, mul_neg, ← Int.cast_mul, orient_mul_self, Int.cast_one]
    rw [if_pos h, h, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul, hs,
      neg_one_smul]
  · rw [if_neg h, mul_zero, zero_mul, neg_zero]

/-! ## Over the polynomials in `u` -/

/-- A complex matrix as a matrix of constant polynomials. -/
noncomputable abbrev toPoly {p q : Type*} (M : Matrix p q ℂ) : Matrix p q ℂ[X] :=
  M.map Polynomial.C

theorem toPoly_mul {p q r : Type*} [Fintype q] (M : Matrix p q ℂ) (N : Matrix q r ℂ) :
    toPoly (M * N) = toPoly M * toPoly N :=
  Matrix.map_mul

theorem toPoly_add {p q : Type*} (M N : Matrix p q ℂ) : toPoly (M + N) = toPoly M + toPoly N := by
  ext i j
  simp [Matrix.map_apply]

theorem toPoly_neg {p q : Type*} (M : Matrix p q ℂ) : toPoly (-M) = -toPoly M := by
  ext i j
  simp [Matrix.map_apply]

theorem toPoly_one {p : Type*} [DecidableEq p] : toPoly (1 : Matrix p p ℂ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem toPoly_smul {p q : Type*} (a : ℂ) (M : Matrix p q ℂ) :
    toPoly (a • M) = (Polynomial.C a) • toPoly M := by
  ext i j
  simp [Matrix.map_apply, Polynomial.C_mul]

/-- Sylvester's identity for rectangular matrices over a commutative ring, at a scalar `c`:
`c^{|v|} det(c - P H) = c^{|a|} det(c - H P)` (from `Matrix.charpoly_mul_comm'`). -/
theorem sylvester {R : Type*} [CommRing R] {a v : Type*} [Fintype a] [Fintype v] [DecidableEq a]
    [DecidableEq v] (P : Matrix a v R) (H : Matrix v a R) (c : R) :
    c ^ Fintype.card v * (c • (1 : Matrix a a R) - P * H).det =
      c ^ Fintype.card a * (c • (1 : Matrix v v R) - H * P).det := by
  have h2 := congrArg (Polynomial.eval c) (Matrix.charpoly_mul_comm' P H)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.eval_charpoly] at h2
  rw [Matrix.smul_one_eq_diagonal, Matrix.smul_one_eq_diagonal]
  rw [Matrix.scalar_apply, Matrix.scalar_apply] at h2
  exact h2

theorem card_arcs : Fintype.card (Flag × Fin n) = 80 * n := by
  rw [Fintype.card_prod, card_flag, Fintype.card_fin]

theorem card_points : Fintype.card (Vtx × Fin n) = 16 * n := by
  rw [Fintype.card_prod, card_vertices, Fintype.card_fin]

theorem X_sq_ne : (1 - (X : ℂ[X]) ^ 2) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- The determinant at `u = 0` is one. -/
theorem eval_zero_det_one_sub {p : Type*} [Fintype p] [DecidableEq p] (M : Matrix p p ℂ) :
    Polynomial.eval 0 (1 - (X : ℂ[X]) • toPoly M).det = 1 := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  have h : (1 - (X : ℂ[X]) • toPoly M).map (Polynomial.evalRingHom 0) = 1 := by
    ext i j
    simp [Matrix.map_apply, Matrix.one_apply, apply_ite]
  rw [h, Matrix.det_one]

/-- `det(1 - u R) = (1 - u²)^k` for an involution `R` of order `2k` that an involution `J` turns into
`-R` (abstract form, over the polynomials in `u`). -/
theorem det_one_sub_of_conj {a : Type*} [Fintype a] [DecidableEq a] (Rv J : Matrix a a ℂ)
    (hRR : Rv * Rv = 1) (hJJ : J * J = 1) (hJRJ : J * Rv * J = -Rv) (k : ℕ)
    (hk : Fintype.card a = 2 * k) :
    (1 - (X : ℂ[X]) • toPoly Rv).det = (1 - (X : ℂ[X]) ^ 2) ^ k := by
  have hRR' : toPoly Rv * toPoly Rv = 1 := by rw [← toPoly_mul, hRR, toPoly_one]
  have hJJ' : toPoly J * toPoly J = 1 := by rw [← toPoly_mul, hJJ, toPoly_one]
  have hJRJ' : toPoly J * toPoly Rv * toPoly J = -toPoly Rv := by
    rw [← toPoly_mul, ← toPoly_mul, hJRJ, toPoly_neg]
  -- `det(1 + uR) = det(1 - uR)`
  have hplus : (1 + (X : ℂ[X]) • toPoly Rv).det = (1 - (X : ℂ[X]) • toPoly Rv).det := by
    have e : 1 + (X : ℂ[X]) • toPoly Rv = toPoly J * (1 - (X : ℂ[X]) • toPoly Rv) * toPoly J := by
      rw [mul_sub, sub_mul, mul_one, hJJ', Matrix.mul_smul, Matrix.smul_mul, hJRJ', smul_neg,
        sub_neg_eq_add]
    rw [e, Matrix.det_mul, Matrix.det_mul]
    have hd : (toPoly J).det * (toPoly J).det = 1 := by
      rw [← Matrix.det_mul, hJJ', Matrix.det_one]
    calc (toPoly J).det * (1 - (X : ℂ[X]) • toPoly Rv).det * (toPoly J).det
        = (1 - (X : ℂ[X]) • toPoly Rv).det * ((toPoly J).det * (toPoly J).det) := by ring
      _ = _ := by rw [hd, mul_one]
  -- `(1 - uR)(1 + uR) = 1 - u²`
  have hprod : (1 - (X : ℂ[X]) • toPoly Rv) * (1 + (X : ℂ[X]) • toPoly Rv) =
      (1 - (X : ℂ[X]) ^ 2) • (1 : Matrix a a ℂ[X]) := by
    simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRR']
    module
  have hsq : ((1 - (X : ℂ[X]) • toPoly Rv).det) ^ 2 = ((1 - (X : ℂ[X]) ^ 2) ^ k) ^ 2 := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, hplus, Matrix.det_smul, Matrix.det_one, mul_one, hk] at h
    rw [sq, h, ← pow_mul, mul_comm k 2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h
  · exfalso
    have h0 := congrArg (Polynomial.eval 0) h
    rw [eval_zero_det_one_sub] at h0
    norm_num at h0

/-- **`det(1 - u𝖱) = (1 - u²)^{40 n}`**: on every line `𝖱` has `n` eigenvalues of each sign. -/
theorem det_one_sub_rev (T : Transport n) :
    (1 - (X : ℂ[X]) • toPoly T.revMat).det = (1 - (X : ℂ[X]) ^ 2) ^ (40 * n) :=
  det_one_sub_of_conj T.revMat (orientMat n) T.revMat_mul_revMat orientMat_mul_self
    (orient_rev_conj T) (40 * n) (by rw [card_arcs]; ring)

/-- The identity of Ihara and Bass in abstract form: from `K H = B + R`, `H K = A`, `R² = 1`,
`H R K = 5` and `det(1 - uR) = c^k` with `c = 1 - u² ≠ 0` in a domain, and `|a| = |v| + k + e`:
`det(1 - uB) = c^e det[(1 + 4u²) - uA]`. -/
theorem bass_abstract {R : Type*} [CommRing R] [IsDomain R] {a v : Type*} [Fintype a] [Fintype v]
    [DecidableEq a] [DecidableEq v] (K : Matrix a v R) (H : Matrix v a R) (Rv B : Matrix a a R)
    (A : Matrix v v R) (u c : R) (hcu : c = 1 - u ^ 2) (hc : c ≠ 0)
    (hKH : K * H = B + Rv) (hHK : H * K = A) (hRR : Rv * Rv = 1)
    (hHRK : H * Rv * K = (5 : R) • 1) (k e : ℕ) (hR : (1 - u • Rv).det = c ^ k)
    (ha : Fintype.card a = Fintype.card v + k + e) :
    (1 - u • B).det = c ^ e * ((1 + 4 * u ^ 2) • (1 : Matrix v v R) - u • A).det := by
  have key1 : (1 - u • Rv) * (1 - u • B) = c • (1 : Matrix a a R) - (u • ((1 - u • Rv) * K)) * H := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, hKH, hcu]
    simp only [sub_mul, mul_sub, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hRR, smul_sub, smul_add]
    module
  have e2 : H * (u • ((1 - u • Rv) * K)) = u • A - (u * u * 5) • (1 : Matrix v v R) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.smul_mul, hHK, hHRK]
    module
  have key2 : c • (1 : Matrix v v R) - H * (u • ((1 - u • Rv) * K)) =
      (1 + 4 * u ^ 2) • 1 - u • A := by
    rw [e2, hcu]
    module
  have hsyl := sylvester (u • ((1 - u • Rv) * K)) H c
  rw [← key1, key2, Matrix.det_mul, hR, ha, pow_add, pow_add] at hsyl
  have hcv : c ^ Fintype.card v * c ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc)
  apply mul_left_cancel₀ hcv
  calc c ^ Fintype.card v * c ^ k * (1 - u • B).det
      = c ^ Fintype.card v * (c ^ k * (1 - u • B).det) := by ring
    _ = c ^ Fintype.card v * c ^ k * c ^ e * ((1 + 4 * u ^ 2) • (1 : Matrix v v R) - u • A).det :=
        hsyl
    _ = _ := by ring

/-- **The identity of Ihara and Bass with the transport**, over the polynomials in `u`:
`det(1 - u B[U]) = (1 - u²)^{24 n} det[(1 + 4u²) - u A_U]`. -/
theorem bass_poly (T : Transport n) :
    (1 - (X : ℂ[X]) • toPoly T.arcTable).det =
      (1 - (X : ℂ[X]) ^ 2) ^ (24 * n) *
        ((1 + 4 * (X : ℂ[X]) ^ 2) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ[X]) -
          (X : ℂ[X]) • toPoly T.table).det := by
  have hKH : toPoly T.outMat * toPoly (inMat n) = toPoly T.arcTable + toPoly T.revMat := by
    rw [← toPoly_mul, outMat_mul_inMat, toPoly_add]
  have hHK : toPoly (inMat n) * toPoly T.outMat = toPoly T.table := by
    rw [← toPoly_mul, inMat_mul_outMat]
  have hRR : toPoly T.revMat * toPoly T.revMat = 1 := by
    rw [← toPoly_mul, revMat_mul_revMat, toPoly_one]
  have hHRK : toPoly (inMat n) * toPoly T.revMat * toPoly T.outMat = (5 : ℂ[X]) • 1 := by
    rw [← toPoly_mul, ← toPoly_mul, inMat_mul_revMat_mul_outMat, toPoly_smul, toPoly_one,
      map_ofNat]
  exact bass_abstract (toPoly T.outMat) (toPoly (inMat n)) (toPoly T.revMat) (toPoly T.arcTable)
    (toPoly T.table) X (1 - (X : ℂ[X]) ^ 2) rfl X_sq_ne hKH hHK hRR hHRK (40 * n) (24 * n)
    (det_one_sub_rev T) (by rw [card_arcs, card_points]; ring)

/-- **The identity of Ihara and Bass with the transport, at every `u`**:
`det(1 - u B[U]) = (1 - u²)^{24 n} det[(1 + 4u²) - u A_U]`. -/
theorem bass (T : Transport n) (u : ℂ) :
    (1 - u • T.arcTable).det =
      (1 - u ^ 2) ^ (24 * n) *
        ((1 + 4 * u ^ 2) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - u • T.table).det := by
  have h := congrArg (Polynomial.evalRingHom u) (bass_poly T)
  rw [RingHom.map_det, map_mul, map_pow, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply] at h
  have e1 : (1 - (X : ℂ[X]) • toPoly T.arcTable).map (Polynomial.evalRingHom u) =
      1 - u • T.arcTable := by
    ext i j
    simp [Matrix.map_apply, Matrix.one_apply, apply_ite]
    ring
  have e2 : ((1 + 4 * (X : ℂ[X]) ^ 2) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ[X]) -
      (X : ℂ[X]) • toPoly T.table).map (Polynomial.evalRingHom u) =
        (1 + 4 * u ^ 2) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - u • T.table := by
    ext i j
    simp [Matrix.map_apply, Matrix.one_apply, apply_ite]
    ring
  rw [e1, e2] at h
  simpa using h

/-- **Multiplying at `u` and `-u`**: `det(1 - uB) det(1 + uB) = (1 - u²)^{48 n} u^{32 n} det(ζ² - A²)` with
`ζ = 1/u + 4u`, for `u ≠ 0`. -/
theorem bass_paired (T : Transport n) (u : ℂ) (hu : u ≠ 0) :
    (1 - u • T.arcTable).det * (1 + u • T.arcTable).det =
      (1 - u ^ 2) ^ (48 * n) * u ^ (32 * n) *
        ((u⁻¹ + 4 * u) ^ 2 • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) -
          T.table * T.table).det := by
  have hm : (1 + u • T.arcTable) = 1 - (-u) • T.arcTable := by rw [neg_smul, sub_neg_eq_add]
  rw [hm, bass, bass, neg_sq]
  have hprod : ((1 + 4 * u ^ 2) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - u • T.table) *
      ((1 + 4 * u ^ 2) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - (-u) • T.table) =
        (u ^ 2) • ((u⁻¹ + 4 * u) ^ 2 • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) -
          T.table * T.table) := by
    have hz : u ^ 2 * (u⁻¹ + 4 * u) ^ 2 = (1 + 4 * u ^ 2) ^ 2 := by
      rw [← mul_pow, mul_add, mul_inv_cancel₀ hu]
      ring
    rw [neg_smul, sub_neg_eq_add, smul_sub, smul_smul, hz]
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
    module
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_smul, card_points] at hdet
  calc (1 - u ^ 2) ^ (24 * n) * ((1 + 4 * u ^ 2) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) -
        u • T.table).det * ((1 - u ^ 2) ^ (24 * n) * ((1 + 4 * u ^ 2) •
          (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - (-u) • T.table).det)
      = (1 - u ^ 2) ^ (24 * n) * (1 - u ^ 2) ^ (24 * n) *
          (((1 + 4 * u ^ 2) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - u • T.table).det *
          ((1 + 4 * u ^ 2) • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - (-u) • T.table).det) := by
        ring
    _ = _ := by
        rw [hdet, ← pow_add, ← pow_mul]
        ring_nf

/-- A change of frame at every point changes no determinant on the arcs either. -/
theorem det_arcTable_change (T : Transport n) (F : FrameChange n) (u : ℂ) :
    (1 - u • (T.change F).arcTable).det = (1 - u • T.arcTable).det := by
  rw [bass, bass, det_table_change]

/-- At the identity transport the table squares to `5`. -/
theorem one_table_sq : (Transport.one n).table * (Transport.one n).table = (5 : ℂ) • 1 := by
  rw [table_mul_table, E_one, add_zero]

/-- **The paired weights against the identity transport**: for `u ≠ 0`, `u² ≠ 1`, `ζ² ≠ 5`,
`det(ζ² - A_U²)/(ζ² - 5)^{16 n} = det(1 - uB[U]) det(1 + uB[U]) / (det(1 - uB[1]) det(1 + uB[1]))`. -/
theorem paired_ratio (T : Transport n) (u : ℂ) (hu : u ≠ 0) (hu1 : 1 - u ^ 2 ≠ 0)
    (_hz : (u⁻¹ + 4 * u) ^ 2 - 5 ≠ 0) :
    ((u⁻¹ + 4 * u) ^ 2 • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - T.table * T.table).det /
        ((u⁻¹ + 4 * u) ^ 2 - 5) ^ (16 * n) =
      ((1 - u • T.arcTable).det * (1 + u • T.arcTable).det) /
        ((1 - u • (Transport.one n).arcTable).det * (1 + u • (Transport.one n).arcTable).det) := by
  rw [bass_paired T u hu, bass_paired (Transport.one n) u hu, one_table_sq, ← sub_smul,
    Matrix.det_smul, Matrix.det_one, mul_one, card_points]
  have hk : (1 - u ^ 2) ^ (48 * n) * u ^ (32 * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hu1) (pow_ne_zero _ hu)
  rw [mul_div_mul_left _ _ hk]

/-! ## The coefficient at the places of the law -/

/-- `ζ(u) = 1/u + 4u`. -/
noncomputable def zeta (u : ℂ) : ℂ := u⁻¹ + 4 * u

/-- **The coefficient of the sum over the squares**: `κ(u) = 2/(ζ(u)² - 5)²`. -/
noncomputable def kappa (u : ℂ) : ℂ := 2 / (zeta u ^ 2 - 5) ^ 2

theorem zeta_quarter : zeta (1 / 4) = 5 := by
  unfold zeta
  norm_num

theorem zeta_neg_quarter : zeta (-1 / 4) = -5 := by
  unfold zeta
  norm_num

theorem I_quarter_inv : (Complex.I / 4)⁻¹ = -4 * Complex.I := by
  apply inv_eq_of_mul_eq_one_right
  have h := Complex.I_mul_I
  linear_combination -h

theorem zeta_I_quarter : zeta (Complex.I / 4) = -3 * Complex.I := by
  unfold zeta
  rw [I_quarter_inv]
  ring

theorem zeta_neg_I_quarter : zeta (-Complex.I / 4) = 3 * Complex.I := by
  unfold zeta
  rw [neg_div, inv_neg, I_quarter_inv]
  ring

theorem kappa_quarter : kappa (1 / 4) = 1 / 200 := by
  unfold kappa
  rw [zeta_quarter]
  norm_num

theorem kappa_neg_quarter : kappa (-1 / 4) = 1 / 200 := by
  unfold kappa
  rw [zeta_neg_quarter]
  norm_num

theorem kappa_I_quarter : kappa (Complex.I / 4) = 1 / 98 := by
  unfold kappa
  rw [zeta_I_quarter]
  have h : (-3 * Complex.I) ^ 2 - 5 = -14 := by
    rw [mul_pow, Complex.I_sq]
    norm_num
  rw [h]
  norm_num

theorem kappa_neg_I_quarter : kappa (-Complex.I / 4) = 1 / 98 := by
  unfold kappa
  rw [zeta_neg_I_quarter]
  have h : (3 * Complex.I) ^ 2 - 5 = -14 := by
    rw [mul_pow, Complex.I_sq]
    norm_num
  rw [h]
  norm_num

theorem neg_one_pow_cases (k : ℕ) : (-1 : ℂ) ^ k = 1 ∨ (-1 : ℂ) ^ k = -1 := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rcases ih with h | h
    · right; rw [pow_succ, h, one_mul]
    · left; rw [pow_succ, h]; norm_num

/-- The weight of a marking: `u_d = c^{-d}/4` with `c² = -1` is `±1/4` for `d` even and `±c/4` for `d`
odd. -/
theorem marking_cases (c : ℂ) (hc : c ^ 2 = -1) (d : ℕ) :
    (d % 2 = 0 ∧ ((c ^ d)⁻¹ / 4 = 1 / 4 ∨ (c ^ d)⁻¹ / 4 = -1 / 4)) ∨
      (d % 2 = 1 ∧ ((c ^ d)⁻¹ / 4 = c / 4 ∨ (c ^ d)⁻¹ / 4 = -c / 4)) := by
  have hd : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm
  have hci : c⁻¹ = -c := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hc
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · left
    refine ⟨h, ?_⟩
    rw [hd, h, add_zero, pow_mul, hc]
    rcases neg_one_pow_cases (d / 2) with h' | h' <;> rw [h'] <;> norm_num
  · right
    refine ⟨h, ?_⟩
    rw [hd, h, pow_add, pow_mul, hc, pow_one]
    rcases neg_one_pow_cases (d / 2) with h' | h' <;> rw [h']
    · right
      rw [one_mul, hci]
    · left
      rw [neg_one_mul, inv_neg, hci, neg_neg]

/-- The paired weights differ by two quarter-turns: `-u_d = c² u_d`. -/
theorem neg_marking (c : ℂ) (hc : c ^ 2 = -1) (d : ℕ) :
    -((c ^ d)⁻¹ / 4) = c ^ 2 * ((c ^ d)⁻¹ / 4) := by
  rw [hc]
  ring

/-- `ζ(u_d) = 4 c^d + c^{-d}`. -/
theorem zeta_marking (c : ℂ) (hc0 : c ≠ 0) (d : ℕ) : zeta ((c ^ d)⁻¹ / 4) = 4 * c ^ d + (c ^ d)⁻¹ := by
  unfold zeta
  have h : c ^ d ≠ 0 := pow_ne_zero d hc0
  field_simp

/-- **The coefficient at the four places of the law**: at `u_d = c^{-d}/4` with `c = ±i`,
`κ(u_d) = 1/200` for `d` even (`ζ = ±5`) and `κ(u_d) = 1/98` for `d` odd (`ζ = ±3i`). -/
theorem kappa_marking (c : ℂ) (hc : c = Complex.I ∨ c = -Complex.I) (d : ℕ) :
    (d % 2 = 0 → kappa ((c ^ d)⁻¹ / 4) = 1 / 200) ∧ (d % 2 = 1 → kappa ((c ^ d)⁻¹ / 4) = 1 / 98) := by
  have hc2 : c ^ 2 = -1 := by
    rcases hc with rfl | rfl
    · exact Complex.I_sq
    · rw [neg_sq, Complex.I_sq]
  constructor
  · intro hd
    rcases marking_cases c hc2 d with ⟨_, h | h⟩ | ⟨h1, _⟩
    · rw [h, kappa_quarter]
    · rw [h, kappa_neg_quarter]
    · omega
  · intro hd
    rcases marking_cases c hc2 d with ⟨h1, _⟩ | ⟨_, h | h⟩
    · omega
    · rcases hc with rfl | rfl
      · rw [h, kappa_I_quarter]
      · rw [h, kappa_neg_I_quarter]
    · rcases hc with rfl | rfl
      · rw [h, kappa_neg_I_quarter]
      · rw [h, neg_neg, kappa_I_quarter]

/-! ## The finite part of the sum over the squares -/

/-- `det(z - A²) = (z - 5)^{16 n} det(1 - X)` with `X = E/(z - 5)` (`z = ζ²`). -/
theorem det_zeta_sq (T : Transport n) (z : ℂ) (hz : z - 5 ≠ 0) :
    (z • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - T.table * T.table).det =
      (z - 5) ^ (16 * n) * (1 - (z - 5)⁻¹ • T.E).det := by
  have h : z • (1 : Matrix (Vtx × Fin n) (Vtx × Fin n) ℂ) - T.table * T.table =
      (z - 5) • (1 - (z - 5)⁻¹ • T.E) := by
    rw [table_mul_table, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul, sub_smul]
    abel
  rw [h, Matrix.det_smul, card_points]

/-- `Tr X = 0`. -/
theorem trace_X (T : Transport n) (z : ℂ) : ((z - 5)⁻¹ • T.E).trace = 0 := by
  rw [Matrix.trace_smul, trace_E, smul_zero]

/-- **The second order of the sum over the squares**: `-Tr X²/2 = -2 κ(u) Σ_□ Re Tr(1 - W)`. -/
theorem half_trace_X_sq (T : UnitaryTransport n) (u : ℂ) (hz : zeta u ^ 2 - 5 ≠ 0) :
    -(1 / 2) * (((zeta u ^ 2 - 5)⁻¹ • T.toTransport.E) * ((zeta u ^ 2 - 5)⁻¹ • T.toTransport.E)).trace =
      -2 * kappa u *
        ((∑ q : Square, (((1 : Matrix (Fin n) (Fin n) ℂ) - T.toTransport.W q).trace.re) : ℝ) : ℂ) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, UnitaryTransport.trace_E_mul_E_re,
    smul_eq_mul]
  unfold kappa
  push_cast
  field_simp
  ring

end Transport

end ClosedDescription.Transport
