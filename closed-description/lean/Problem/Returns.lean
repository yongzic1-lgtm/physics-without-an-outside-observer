import Mathlib
import Problem.WordsFive

/-!
# `F` and `Φ` as the walk's own generating functions (Brief E; Theorem 3, last sentence)

Seat LC6.

**F.** The walk of the first seat's `B` on the eighty flags, from the point `Ω` of the empty word with
the first line uniform: one path at each of the five flags `(Ω, t)` (`startB`); a step takes the paths
at a flag `y` to every flag `x` with `B x y = 1` (`walkB`); the paths that arrive at `Ω` are counted and
removed (`killB`, `retB`). Of the `5 · 4^k` paths of `k` steps, `retB (k - 1)` come back to `Ω` for the
first time at the step `k`; `F = Σ_k retB (k - 1) / (5 · 4^k) ζ^k` (`F`).

**Φ.** The same walk on the words: a state is a word `x` of `U 5` with the last line `s`; the line `s`
takes the word `y` to `g_s y` (`walkW`); `Ω` is named by the four words `1, z, n, z n` of `U 5`
(`n = z^e ω`, `OmegaW e`), and a path that comes back carries the sign of its word in
`U 5 ⧸ {1, n}`: `+1` for the word `1`, `−1` for the word `z` (`sgnW`, `sretW`);
`Φ e = Σ_k sretW e (k - 1) / (5 · 4^k) ζ^k` (`Phi`).

* `F_identity`: `F(ζ) (16 − 8ζ − 3ζ² − 3ζ³) = ζ⁴ (1 + ζ)`, formal power series over `ℚ`.
* `Phi_identity`: `Φ(ζ) (16 + 3ζ²) = −ζ⁴`, for both quotients (`e = 0, 1`).

Proofs. `F`: four classes of flags away from `Ω` (`cls`) lump the killed walk exactly
(`D_lump : K E = E L`, decided), so the counts are `E L^n (4, 0, 0, 0)` (`survB_succ`), and the
recurrence comes from the four-by-four matrix `L` (`rec_vec`, `bv_rec`). `Φ`: the combination
`P w (x, t) = w(x, t) + w(n x, t) − w(z x, t) − w(z n x, t)` commutes with the walk (`PzC_kill`) and
carries the signed returns (`sretW_eq`); `K⁴ P start = −3 K² P start` (`kry`) is certified by two
tables of the 320 values of `K² P start` and `K³ P start` (`D_T2_e`, `D_T3_e`, `D_T4_e`, decided). The
decided facts use explicit formulas for the multiplications (`lmul`, `zmulC`, `nmulC`, `omC`), each
proved equal to the group's (`D_lmul`, `D_zmul`, `D_nmul`, `D_om`).
-/

namespace Problem.Returns

open Problem.Graph Problem.Words PowerSeries
open scoped Matrix

/-! ## `F`: the walk of `B` on the eighty flags -/

/-- One step of the walk of `B` on the numbers of paths: `(walkB v) x = Σ_y B x y v y`. -/
def walkB (v : Flag → ℤ) (x : Flag) : ℤ := ∑ y, (B x y : ℤ) * v y

/-- The step, with the paths that arrive at `Ω` removed. -/
def killB (v : Flag → ℤ) (x : Flag) : ℤ := if x.1 = vEmpty then 0 else walkB v x

/-- One path at each of the five flags `(Ω, t)`: the first line uniform. -/
def startB (x : Flag) : ℤ := if x.1 = vEmpty then 1 else 0

/-- The paths of `n` steps that have not come back to `Ω`. -/
def survB (n : ℕ) : Flag → ℤ := killB^[n] startB

/-- The number of paths whose first return to `Ω` is at the step `n + 1`. -/
def retB (n : ℕ) : ℤ := ∑ x, if x.1 = vEmpty then walkB (survB n) x else 0

/-- **`F`**, the generating function of the first returns to `Ω` of the walk of `B`. -/
noncomputable def F : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (retB (k - 1) : ℚ) / (5 * 4 ^ k)

/-- The classes of the flags `(S, t)` away from `Ω`: `|S| = 4, t ∉ S`; `|S| = 4, t ∈ S`;
`|S| = 2, t ∈ S`; `|S| = 2, t ∉ S`. -/
def cls (x : Flag) : ℕ :=
  if x.1.1.card = 4 then (if x.2 ∈ x.1.1 then 2 else 1)
  else if x.1.1.card = 2 then (if x.2 ∈ x.1.1 then 3 else 4) else 0

def Ecl : Matrix Flag (Fin 4) ℤ := Matrix.of fun x i => if cls x = i.1 + 1 then 1 else 0

def Lcl : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 3; 1, 3, 0, 0; 0, 0, 2, 2]

def Kmat : Matrix Flag Flag ℤ := Matrix.of fun x y => if x.1 = vEmpty then 0 else (B x y : ℤ)

def rr (y : Flag) : ℤ := ∑ x, if x.1 = vEmpty then (B x y : ℤ) else 0

theorem killB_eq (v : Flag → ℤ) : killB v = Kmat *ᵥ v := by
  funext x
  by_cases h : x.1 = vEmpty <;> simp [killB, walkB, Kmat, Matrix.mulVec, dotProduct, h]

theorem D_lump : Kmat * Ecl = Ecl * Lcl := by decide +kernel

theorem D_first : killB startB = Ecl *ᵥ ![4, 0, 0, 0] := by decide +kernel

theorem D_rr : rr ᵥ* Ecl = ![0, 20, 0, 0] := by decide +kernel

theorem D_ret0 : retB 0 = 0 := by decide +kernel

theorem killB_comb (α : Fin 4 → ℤ) : killB (Ecl *ᵥ α) = Ecl *ᵥ (Lcl *ᵥ α) := by
  rw [killB_eq, Matrix.mulVec_mulVec α Kmat Ecl, D_lump, ← Matrix.mulVec_mulVec α Ecl Lcl]

/-- The class counts after `n + 1` steps: `L^n (4, 0, 0, 0)`. -/
def bv (n : ℕ) : Fin 4 → ℤ := Lcl ^ n *ᵥ ![4, 0, 0, 0]

theorem bv_succ (n : ℕ) : bv (n + 1) = Lcl *ᵥ bv n := by
  rw [bv, bv, pow_succ', ← Matrix.mulVec_mulVec]

theorem survB_succ (n : ℕ) : survB (n + 1) = Ecl *ᵥ bv n := by
  induction n with
  | zero =>
    rw [show (0 + 1 : ℕ) = 1 from rfl, survB, Function.iterate_one, D_first, bv, pow_zero,
      Matrix.one_mulVec]
  | succ n ih =>
    rw [survB, Function.iterate_succ_apply', ← survB, ih, killB_comb, ← bv_succ]

theorem retB_eq (n : ℕ) : retB n = rr ⬝ᵥ survB n := by
  simp only [retB, walkB, rr, dotProduct, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem retB_succ (m : ℕ) : retB (m + 1) = 20 * bv m 1 := by
  rw [retB_eq, survB_succ, Matrix.dotProduct_mulVec, D_rr]
  simp [dotProduct, Fin.sum_univ_four]

theorem Lcl_mulVec (w : Fin 4 → ℤ) :
    Lcl *ᵥ w = ![0, w 2 + 3 * w 3, w 0 + 3 * w 1, 2 * w 2 + 2 * w 3] := by
  funext i
  fin_cases i <;> simp [Lcl, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem rec_vec (w : Fin 4 → ℤ) :
    (Lcl *ᵥ (Lcl *ᵥ (Lcl *ᵥ w))) 1 - 2 * (Lcl *ᵥ (Lcl *ᵥ w)) 1 - 3 * (Lcl *ᵥ w) 1 - 12 * w 1 =
      4 * w 0 := by
  simp [Lcl_mulVec] <;> ring

theorem bv_rec (m : ℕ) :
    bv (m + 3) 1 = 2 * bv (m + 2) 1 + 3 * bv (m + 1) 1 + 12 * bv m 1 + 4 * bv m 0 := by
  have e1 : bv (m + 1) = Lcl *ᵥ bv m := bv_succ m
  have e2 : bv (m + 2) = Lcl *ᵥ (Lcl *ᵥ bv m) := by
    rw [← e1]
    exact bv_succ (m + 1)
  have e3 : bv (m + 3) = Lcl *ᵥ (Lcl *ᵥ (Lcl *ᵥ bv m)) := by
    rw [← e2]
    exact bv_succ (m + 2)
  have h := rec_vec (bv m)
  rw [e1, e2, e3]
  linarith

theorem bv_zero : bv 0 = ![4, 0, 0, 0] := by rw [bv, pow_zero, Matrix.one_mulVec]

theorem D_bv : bv 0 1 = 0 ∧ bv 1 1 = 0 ∧ bv 2 1 = 4 ∧ bv 3 1 = 24 := by
  have h1 : bv 1 = Lcl *ᵥ bv 0 := bv_succ 0
  have h2 : bv 2 = Lcl *ᵥ bv 1 := bv_succ 1
  have h3 : bv 3 = Lcl *ᵥ bv 2 := bv_succ 2
  rw [h3, h2, h1, bv_zero]
  simp [Lcl_mulVec]

theorem coeff_F2 (j : ℕ) : coeff (j + 2) F = (20 * bv j 1 : ℚ) / (5 * 4 ^ (j + 2)) := by
  rw [F, coeff_mk, if_neg (by omega : j + 2 ≠ 0), show j + 2 - 1 = j + 1 by omega, retB_succ,
    Int.cast_mul]
  norm_num

theorem coeff_F_mul (G : PowerSeries ℚ) (k : ℕ) :
    coeff k (G * (16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3)) =
      16 * coeff k G - 8 * (if 1 ≤ k then coeff (k - 1) G else 0) -
        3 * (if 2 ≤ k then coeff (k - 2) G else 0) - 3 * (if 3 ≤ k then coeff (k - 3) G else 0) := by
  have h : G * (16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3) =
      C (16 : ℚ) * G - C (8 : ℚ) * (G * X ^ 1) - C (3 : ℚ) * (G * X ^ 2) -
        C (3 : ℚ) * (G * X ^ 3) := by
    simp only [map_ofNat]
    ring
  rw [h, map_sub, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_X_pow']

/-- **Theorem 3, the first returns without the signs**: `F(ζ) (16 − 8ζ − 3ζ² − 3ζ³) = ζ⁴ (1 + ζ)`. -/
theorem F_identity : F * (16 - 8 * X - 3 * X ^ 2 - 3 * X ^ 3) = X ^ 4 * (1 + X) := by
  ext k
  rw [coeff_F_mul, show (X : PowerSeries ℚ) ^ 4 * (1 + X) = X ^ 4 + X ^ 5 by ring, map_add,
    coeff_X_pow, coeff_X_pow]
  have r1 : retB 1 = 0 := by rw [retB_succ, D_bv.1]; norm_num
  have r2 : retB 2 = 0 := by rw [retB_succ, D_bv.2.1]; norm_num
  have r3 : retB 3 = 80 := by rw [retB_succ, D_bv.2.2.1]; norm_num
  have r4 : retB 4 = 480 := by rw [retB_succ, D_bv.2.2.2]; norm_num
  rcases (show k ≤ 5 ∨ 6 ≤ k by omega) with hk | hk
  · interval_cases k <;> norm_num [F, coeff_mk, D_ret0, r1, r2, r3, r4]
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 6 := ⟨k - 6, by omega⟩
    rw [if_pos (by omega : 1 ≤ n + 6), if_pos (by omega : 2 ≤ n + 6),
      if_pos (by omega : 3 ≤ n + 6), if_neg (by omega : n + 6 ≠ 4), if_neg (by omega : n + 6 ≠ 5),
      show n + 6 - 1 = n + 3 + 2 by omega, show n + 6 - 2 = n + 2 + 2 by omega,
      show n + 6 - 3 = n + 1 + 2 by omega, show n + 6 = n + 4 + 2 by omega,
      coeff_F2, coeff_F2, coeff_F2, coeff_F2]
    have hz := bv_rec (n + 1)
    have h0 : bv (n + 1) 0 = 0 := by
      rw [bv_succ, Lcl_mulVec]
      simp
    rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 1 = n + 2 by omega, h0] at hz
    have hq : (bv (n + 4) 1 : ℚ) = 2 * bv (n + 3) 1 + 3 * bv (n + 2) 1 + 12 * bv (n + 1) 1 := by
      exact_mod_cast (by linarith :
        bv (n + 4) 1 = 2 * bv (n + 3) 1 + 3 * bv (n + 2) 1 + 12 * bv (n + 1) 1)
    rw [hq]
    field_simp
    ring

/-! ## `Φ`: the walk on the words, with their signs -/

/-- The four words of `U 5` that name the point `Ω = {1, z}` of `U 5 ⧸ {1, z^e ω}`. -/
def OmegaW (e : ZMod 2) (x : U 5) : Prop := x = 1 ∨ x = zU ∨ x = nU e ∨ x = zU * nU e

instance (e : ZMod 2) : DecidablePred (OmegaW e) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = zU ∨ x = nU e ∨ x = zU * nU e))

/-- The sign of a word of `Ω`: `+1` for the word `1` of the quotient, `−1` for the word `z`. -/
def sgnW (e : ZMod 2) (x : U 5) : ℤ := if x = 1 ∨ x = nU e then 1 else -1

/-- One step on the words: the paths at `(x, s)` are the paths at `(g_s⁻¹ x, t)`, `t ≠ s`, followed by
the line `s` (which takes the word `g_s⁻¹ x` to `x`). -/
def walkW (v : U 5 × Fin 5 → ℤ) (p : U 5 × Fin 5) : ℤ :=
  ∑ t, if t = p.2 then 0 else v ((gU p.2)⁻¹ * p.1, t)

/-- The step, with the paths that arrive at `Ω` removed. -/
def killW (e : ZMod 2) (v : U 5 × Fin 5 → ℤ) (p : U 5 × Fin 5) : ℤ :=
  if OmegaW e p.1 then 0 else walkW v p

/-- One path at each state `(1, t)`: the empty word, the first line uniform. -/
def startW (p : U 5 × Fin 5) : ℤ := if p.1 = 1 then 1 else 0

def survW (e : ZMod 2) (n : ℕ) : U 5 × Fin 5 → ℤ := (killW e)^[n] startW

/-- The first returns to `Ω` at the step `n + 1`, each with the sign of its word. -/
def sretW (e : ZMod 2) (n : ℕ) : ℤ :=
  ∑ p, if OmegaW e p.1 then sgnW e p.1 * walkW (survW e n) p else 0

/-- **`Φ`**, the generating function of the first returns to `Ω` with the signs of the words. -/
noncomputable def Phi (e : ZMod 2) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (sretW e (k - 1) : ℚ) / (5 * 4 ^ k)

/-- The signed combination over the four words of one point. -/
def Pz (e : ZMod 2) (v : U 5 × Fin 5 → ℤ) (p : U 5 × Fin 5) : ℤ :=
  v p + v (nU e * p.1, p.2) - v (zU * p.1, p.2) - v (zU * (nU e * p.1), p.2)

/-! ### Explicit formulas for the decided facts -/

def lmul (s : Fin 5) (x : U 5) : U 5 :=
  ⟨x.a + ((if 0 < s.val then x.u 0 else 0) + (if 1 < s.val then x.u 1 else 0) +
    (if 2 < s.val then x.u 2 else 0) + (if 3 < s.val then x.u 3 else 0)), x.u + Pi.single s 1⟩

def zmulC (x : U 5) : U 5 := ⟨x.a + 1, x.u⟩

def nmulC (e : ZMod 2) (x : U 5) : U 5 := ⟨x.a + e + x.u 1 + x.u 3, fun i => x.u i + 1⟩

def omC (x : U 5) : Prop := x.u = 0 ∨ x.u = fun _ => 1

instance : DecidablePred omC := fun x =>
  inferInstanceAs (Decidable (x.u = 0 ∨ x.u = fun _ => 1))

theorem D_lmul : ∀ (s : Fin 5) (x : U 5), (gU s)⁻¹ * x = lmul s x := by decide +kernel

theorem D_zmul : ∀ x : U 5, zU * x = zmulC x := by decide +kernel

theorem D_nmul : ∀ (e : ZMod 2) (x : U 5), nU e * x = nmulC e x := by decide +kernel

theorem D_om : ∀ (e : ZMod 2) (x : U 5), OmegaW e x ↔ omC x := by decide +kernel

theorem D_cmn : ∀ (e : ZMod 2) (s : Fin 5) (x : U 5), lmul s (nmulC e x) = nmulC e (lmul s x) := by
  decide +kernel

theorem D_cmz : ∀ (s : Fin 5) (x : U 5), lmul s (zmulC x) = zmulC (lmul s x) := by decide +kernel

theorem D_con : ∀ (e : ZMod 2) (x : U 5), omC (nmulC e x) ↔ omC x := by decide +kernel

theorem D_coz : ∀ x : U 5, omC (zmulC x) ↔ omC x := by decide +kernel

def sum5 (f : Fin 5 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4

def walkC (v : U 5 × Fin 5 → ℤ) (p : U 5 × Fin 5) : ℤ :=
  sum5 fun t => if t = p.2 then 0 else v (lmul p.2 p.1, t)

def killC (v : U 5 × Fin 5 → ℤ) (p : U 5 × Fin 5) : ℤ := if omC p.1 then 0 else walkC v p

def PzC (e : ZMod 2) (v : U 5 × Fin 5 → ℤ) (p : U 5 × Fin 5) : ℤ :=
  v p + v (nmulC e p.1, p.2) - v (zmulC p.1, p.2) - v (zmulC (nmulC e p.1), p.2)

theorem walkW_eq : walkW = walkC := by
  funext v p
  simp only [walkW, walkC, sum5, Fin.sum_univ_five, D_lmul]

theorem killW_eq (e : ZMod 2) : killW e = killC := by
  funext v p
  simp only [killW, killC, walkW_eq, D_om]

theorem Pz_eq (e : ZMod 2) : Pz e = PzC e := by
  funext v p
  simp only [Pz, PzC, D_nmul, D_zmul]

theorem PzC_walk (e : ZMod 2) (v : U 5 × Fin 5 → ℤ) : PzC e (walkC v) = walkC (PzC e v) := by
  funext p
  obtain ⟨x, s⟩ := p
  simp only [PzC, walkC, sum5, D_cmn, D_cmz]
  split_ifs <;> ring

theorem PzC_kill (e : ZMod 2) (v : U 5 × Fin 5 → ℤ) : PzC e (killC v) = killC (PzC e v) := by
  funext p
  obtain ⟨x, s⟩ := p
  have hw := congrFun (PzC_walk e v) (x, s)
  simp only [PzC] at hw
  simp only [PzC, killC, D_con, D_coz]
  by_cases h : omC x
  · simp [h]
  · rw [if_neg h, if_neg h, if_neg h, if_neg h, if_neg h]
    exact hw

theorem PzC_iter (e : ZMod 2) (n : ℕ) (v : U 5 × Fin 5 → ℤ) :
    PzC e (killC^[n] v) = killC^[n] (PzC e v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, PzC_kill]

theorem walkC_smul (c : ℤ) (v : U 5 × Fin 5 → ℤ) : walkC (c • v) = c • walkC v := by
  funext p
  simp only [walkC, sum5, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem killC_smul (c : ℤ) (v : U 5 × Fin 5 → ℤ) : killC (c • v) = c • killC v := by
  funext p
  simp only [killC, walkC_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem killC_iter_smul (c : ℤ) (n : ℕ) (v : U 5 × Fin 5 → ℤ) :
    killC^[n] (c • v) = c • killC^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, killC_smul, ih]

/-! ### The certificate: two tables of the 320 values -/

def enc (p : U 5 × Fin 5) : ℕ :=
  (p.1.a.val * 32 + (p.1.u 0).val + 2 * (p.1.u 1).val + 4 * (p.1.u 2).val + 8 * (p.1.u 3).val +
    16 * (p.1.u 4).val) * 5 + p.2.val

def vecOf (T : List ℤ) (p : U 5 × Fin 5) : ℤ := T.getD (enc p) 0

def T2_0 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 4, 0, 0, -4, 0, 0, 4, 0, -4, 0, 0, 0, 4, 0, -4, 0, 0, 4, -4, 0, 0, -4, 0, 0, 4, 4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -4, 0, 4, 0, 0, -4, 0, 0, -4, 4, 0, 0, 0, 4, 0, -4, 0, 4, 0, -4, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 0, -4, 4, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 4, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, -4, 0, 4, 0, 0, 0, -4, 0, 4, 0, 0, -4, 4, 0, 0, 4, 0, 0, -4, -4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 4, 0, -4, 0, 0, 4, 0, 0, 4, -4, 0, 0, 0, -4, 0, 4, 0, -4, 0, 4, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 4, -4, 0, 0, -4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def T3_0 : List ℤ := [0, 0, 0, 0, 0, 0, -4, -4, -4, -4, -4, 0, -4, -4, -4, 0, 0, 0, 0, 0, -4, -4, 0, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -4, -4, 0, -4, -4, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 0, -4, -4, 0, 0, 0, 0, 0, 4, 0, 4, 4, 4, 0, -4, -4, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 0, 0, 0, 0, 0, -4, 0, -4, -4, -4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0]
def T2_1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, 4, 0, 0, -4, 0, 0, 4, 0, -4, 0, 0, 0, -4, 0, 4, 0, 0, 4, -4, 0, 0, 4, 0, 0, -4, -4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -4, 0, 4, 0, 0, -4, 0, 0, 4, -4, 0, 0, 0, 4, 0, -4, 0, -4, 0, 4, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 0, 4, -4, 0, 0, -4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 4, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, -4, 0, 4, 0, 0, 0, 4, 0, -4, 0, 0, -4, 4, 0, 0, -4, 0, 0, 4, 4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 4, 0, -4, 0, 0, 4, 0, 0, -4, 4, 0, 0, 0, -4, 0, 4, 0, 4, 0, -4, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, -4, 4, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def T3_1 : List ℤ := [0, 0, 0, 0, 0, 0, -4, -4, -4, -4, -4, 0, -4, -4, -4, 0, 0, 0, 0, 0, -4, -4, 0, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 0, -4, -4, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 0, 0, 0, 0, 0, -4, 0, -4, -4, -4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -4, -4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 0, -4, -4, 0, 0, 0, 0, 0, 4, 0, 4, 4, 4, 0, -4, -4, -4, -4, 0, 0, 0, 0, 0]

theorem D_T2_0 : vecOf T2_0 = killC^[2] (PzC 0 startW) := by decide +kernel

theorem D_T3_0 : vecOf T3_0 = killC (vecOf T2_0) := by decide +kernel

theorem D_T4_0 : killC (vecOf T3_0) = (-3 : ℤ) • vecOf T2_0 := by decide +kernel

theorem D_T2_1 : vecOf T2_1 = killC^[2] (PzC 1 startW) := by decide +kernel

theorem D_T3_1 : vecOf T3_1 = killC (vecOf T2_1) := by decide +kernel

theorem D_T4_1 : killC (vecOf T3_1) = (-3 : ℤ) • vecOf T2_1 := by decide +kernel

/-- `K⁴ P start = −3 K² P start`. -/
theorem kry (e : ZMod 2) : killC^[4] (PzC e startW) = (-3 : ℤ) • killC^[2] (PzC e startW) := by
  have h4 : killC^[4] (PzC e startW) = killC (killC (killC^[2] (PzC e startW))) := rfl
  rcases zmod2_cases e with rfl | rfl
  · rw [h4, ← D_T2_0, ← D_T3_0, D_T4_0]
  · rw [h4, ← D_T2_1, ← D_T3_1, D_T4_1]

/-! ### The signed returns -/

theorem D_filter : ∀ e : ZMod 2, Finset.univ.filter (OmegaW e) = {1, zU, nU e, zU * nU e} := by
  decide +kernel

theorem D_nm : ∀ e : ZMod 2, (1 : U 5) ∉ ({zU, nU e, zU * nU e} : Finset (U 5)) ∧
    zU ∉ ({nU e, zU * nU e} : Finset (U 5)) ∧ nU e ∉ ({zU * nU e} : Finset (U 5)) := by
  decide +kernel

theorem D_sg : ∀ e : ZMod 2, sgnW e 1 = 1 ∧ sgnW e zU = -1 ∧ sgnW e (nU e) = 1 ∧
    sgnW e (zU * nU e) = -1 := by
  decide +kernel

theorem sum_Omega (e : ZMod 2) (f : U 5 → ℤ) :
    (∑ x, if OmegaW e x then sgnW e x * f x else 0) = f 1 + f (nU e) - f zU - f (zU * nU e) := by
  rw [← Finset.sum_filter, D_filter e, Finset.sum_insert (D_nm e).1,
    Finset.sum_insert (D_nm e).2.1, Finset.sum_insert (D_nm e).2.2, Finset.sum_singleton,
    (D_sg e).1, (D_sg e).2.1, (D_sg e).2.2.1, (D_sg e).2.2.2]
  ring

theorem sretW_eq (e : ZMod 2) (n : ℕ) :
    sretW e n = sum5 fun s => walkC (killC^[n] (PzC e startW)) (1, s) := by
  have h1 : sretW e n = ∑ s, Pz e (walkW (survW e n)) (1, s) := by
    rw [sretW, Fintype.sum_prod_type]
    try dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 := sum_Omega e (fun x => walkW (survW e n) (x, s))
    try dsimp only at h2
    rw [h2]
    simp only [Pz, mul_one]
  rw [h1, Fin.sum_univ_five, sum5, Pz_eq, walkW_eq, survW, killW_eq, PzC_walk, PzC_iter]

theorem D_s : ∀ e : ZMod 2, (sum5 fun s => walkC (killC^[0] (PzC e startW)) (1, s)) = 0 ∧
    (sum5 fun s => walkC (killC^[1] (PzC e startW)) (1, s)) = 0 ∧
    (sum5 fun s => walkC (killC^[2] (PzC e startW)) (1, s)) = 0 ∧
    (sum5 fun s => walkC (killC^[3] (PzC e startW)) (1, s)) = -80 := by
  decide +kernel

theorem sretW_rec (e : ZMod 2) (n : ℕ) : sretW e (n + 4) = -3 * sretW e (n + 2) := by
  rw [sretW_eq, sretW_eq]
  have h : killC^[n + 4] (PzC e startW) = (-3 : ℤ) • killC^[n + 2] (PzC e startW) := by
    rw [Function.iterate_add_apply, kry, killC_iter_smul, ← Function.iterate_add_apply]
  rw [h]
  simp only [sum5, walkC_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem coeff_Phi_succ (e : ZMod 2) (m : ℕ) :
    coeff (m + 1) (Phi e) = (sretW e m : ℚ) / (5 * 4 ^ (m + 1)) := by
  rw [Phi, coeff_mk, if_neg (by omega : m + 1 ≠ 0), show m + 1 - 1 = m by omega]

theorem coeff_mul_Q2 (G : PowerSeries ℚ) (k : ℕ) :
    coeff k (G * (16 + 3 * X ^ 2)) = 16 * coeff k G + 3 * (if 2 ≤ k then coeff (k - 2) G else 0) := by
  have h : G * (16 + 3 * X ^ 2) = C (16 : ℚ) * G + C (3 : ℚ) * (G * X ^ 2) := by
    simp only [map_ofNat]
    ring
  rw [h, map_add, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']

/-- **Theorem 3, the first returns with the signs of the words**: `Φ(ζ) (16 + 3ζ²) = −ζ⁴`, for each of
the two quotients. -/
theorem Phi_identity (e : ZMod 2) : Phi e * (16 + 3 * X ^ 2) = -X ^ 4 := by
  ext k
  rw [coeff_mul_Q2, map_neg, coeff_X_pow]
  have v0 : sretW e 0 = 0 := by rw [sretW_eq]; exact (D_s e).1
  have v1 : sretW e 1 = 0 := by rw [sretW_eq]; exact (D_s e).2.1
  have v2 : sretW e 2 = 0 := by rw [sretW_eq]; exact (D_s e).2.2.1
  have v3 : sretW e 3 = -80 := by rw [sretW_eq]; exact (D_s e).2.2.2
  rcases (show k ≤ 4 ∨ 5 ≤ k by omega) with hk | hk
  · interval_cases k <;> norm_num [Phi, coeff_mk, v0, v1, v2, v3]
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 5 := ⟨k - 5, by omega⟩
    rw [if_pos (by omega : 2 ≤ n + 5), if_neg (by omega : n + 5 ≠ 4),
      show n + 5 - 2 = n + 2 + 1 by omega, show n + 5 = n + 4 + 1 by omega, coeff_Phi_succ,
      coeff_Phi_succ, sretW_rec]
    push_cast
    field_simp
    ring

end Problem.Returns
