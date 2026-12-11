import Mathlib
import Problem.Graph
import Problem.Det80a
import Problem.WordsFive
import Problem.Returns

/-!
# The walks with a fixed first line: lumping, symmetries and tables

Finite certificates for `ClosedDescription.RepeatedReturns`, decided by the kernel.

**Without the signs.** Fix the first line `p`. The flags `(S, t)` away from the origin fall into eleven
classes by `(|S|, p ∈ S, t = p, t ∈ S)` (`lcls`); the walk of `B` with the paths at the origin removed
maps the class vectors to class vectors, with one matrix `Lm` for every `p` (`Kmat_mul_Ep`). The path
after its first step along `p` is the class `7` alone (`D_start`), and the returns along the line `q`
read the classes through `Rd p q`, which depends only on whether `q = p` (`D_readout`). The class vectors
`Kv n = Lm^n e₇` satisfy a recurrence of order seven from `n = 1` on (`Kv_rec`).

**With the signs.** The five-cycle of the lines `s ↦ s + 1` and the transposition of the lines `3, 4` act
on the words (`phiC`, `phiT`): they intertwine the steps of the walk on the words, keep the four words of
the origin, and keep (respectively exchange) the two quotients (`D_phiC_*`, `D_phiT_*`). For the first
line `0` and the quotient `e = 0`, the signed walk combined over the four words of a point
(`PzC`, as in `Problem.Returns`) is certified by six tables of its 320 values, and it satisfies
`v (n + 7) = −5 v (n + 5) − 18 v (n + 3) − 36 v (n + 1)` (`sv_rec`).

Thing: a change of line and the next; all changes together.
Unknown: the weight of a step and the pattern that is itself again after every step.
Uses: `B`; the walks of `Problem.Returns` with the paths at the origin removed, on the flags (`killB`) and on the signed words (`killC`, `PzC`).
Gives: the finite facts used by `RepeatedReturns`, decided by the kernel: the walk with a fixed first line lumped on eleven classes (`ReturnTables.Lm`, `ReturnTables.Kv`, `ReturnTables.Rd`; `ReturnTables.Kmat_mul_Ep`, `ReturnTables.D_start`, `ReturnTables.D_readout`, `ReturnTables.Kv_rec`), the two symmetries of the signed words (`ReturnTables.phiC`, `ReturnTables.phiT`), and the combined signed walk with the first line `0` (`ReturnTables.sv`, `ReturnTables.sv_rec`, `ReturnTables.sr`, `ReturnTables.sr_ne`).
-/

namespace ClosedDescription.ReturnTables

open Problem.Graph Problem.Words Problem.Returns
open scoped Matrix

/-! ## The walk of `B` with the first line `p` on eleven classes -/

/-- The class of a flag `(S, t)` away from the origin for the first line `p`, by `|S|`, `p ∈ S`, `t = p`,
`t ∈ S`; the flags at the origin are in no class (the value `11`). -/
def lcls (p : Fin 5) (x : Flag) : ℕ :=
  if x.1 = vEmpty then 11
  else if x.1.1.card = 2 then
    if p ∈ x.1.1 then (if x.2 = p then 5 else if x.2 ∈ x.1.1 then 4 else 3)
    else (if x.2 = p then 2 else if x.2 ∈ x.1.1 then 1 else 0)
  else
    if p ∈ x.1.1 then (if x.2 = p then 10 else if x.2 ∈ x.1.1 then 9 else 8)
    else (if x.2 = p then 7 else 6)

/-- The lumped walk: row `i`, column `j` is the number of flags of class `j` that follow one flag of
class `i`. -/
def Lm : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1;
     2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0;
     0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0]

/-- The class indicators of the first line `p`. -/
def Ep (p : Fin 5) : Matrix Flag (Fin 11) ℤ :=
  Matrix.of fun x i => if lcls p x = i.val then 1 else 0

theorem D_lump_pull : ∀ (p : Fin 5) (x : Flag) (j : Fin 11),
    (if x.1 = vEmpty then 0 else ∑ t : Fin 5, if t ≠ x.2 then Ep p (step x.1 x.2, t) j else 0) =
      ∑ i, Ep p x i * Lm i j := by
  decide +kernel

/-- **The lumping.** The walk with the paths at the origin removed maps the class vectors of every first
line `p` with the one matrix `Lm`. -/
theorem Kmat_mul_Ep (p : Fin 5) : Kmat * Ep p = Ep p * Lm := by
  ext x j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← D_lump_pull p x j]
  by_cases hx : x.1 = vEmpty
  · simp [Kmat, hx]
  · rw [if_neg hx]
    have h := Problem.Det80.sum_B_mul (R := ℤ) x (fun y => Ep p y j)
    try simp only at h
    rw [← h]
    simp [Kmat, hx]

theorem killB_Ep (p : Fin 5) (a : Fin 11 → ℤ) : killB (Ep p *ᵥ a) = Ep p *ᵥ (Lm *ᵥ a) := by
  rw [killB_eq, Matrix.mulVec_mulVec, Kmat_mul_Ep, ← Matrix.mulVec_mulVec]

/-- The class vectors after `n` steps: `Lm^n e₇`. -/
def Kv : ℕ → Fin 11 → ℤ
  | 0 => fun i => if i.val = 7 then 1 else 0
  | n + 1 => Lm *ᵥ Kv n

theorem D_start : ∀ p : Fin 5,
    (fun x : Flag => if x = (step vEmpty p, p) then (1 : ℤ) else 0) = Ep p *ᵥ Kv 0 := by
  decide +kernel

theorem killB_iter_Ep (p : Fin 5) (n : ℕ) : killB^[n] (Ep p *ᵥ Kv 0) = Ep p *ᵥ Kv n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, killB_Ep]
    rfl

/-- The returns along the line `q` read on the classes of the first line `p`. -/
def Rd (p q : Fin 5) : Fin 11 → ℤ := fun i =>
  if p = q then (if i.val = 6 then 4 else 0) else (if i.val = 10 then 1 else if i.val = 9 then 3 else 0)

theorem D_readout : ∀ (p q : Fin 5) (i : Fin 11),
    (∑ t : Fin 5, if t ≠ q then Ep p (step vEmpty q, t) i else 0) = Rd p q i := by
  decide +kernel

theorem walkB_Ep (p q : Fin 5) (a : Fin 11 → ℤ) :
    walkB (Ep p *ᵥ a) (vEmpty, q) = ∑ i, Rd p q i * a i := by
  have h1 : walkB (Ep p *ᵥ a) (vEmpty, q) =
      ∑ t : Fin 5, if t ≠ q then (Ep p *ᵥ a) (step vEmpty q, t) else 0 :=
    Problem.Det80.sum_B_mul (vEmpty, q) (Ep p *ᵥ a)
  rw [h1]
  simp only [← D_readout p q, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = q
  · subst ht
    simp
  · simp [ht, Matrix.mulVec, dotProduct]

theorem Rd_congr {p q p' q' : Fin 5} (h : p = q ↔ p' = q') : Rd p q = Rd p' q' := by
  funext i
  by_cases hpq : p = q
  · have h' : p' = q' := h.1 hpq
    simp [Rd, hpq, h']
  · have h' : ¬ p' = q' := fun e => hpq (h.2 e)
    simp [Rd, hpq, h']

theorem Kv_rec (n : ℕ) :
    Kv (n + 8) = (3 : ℤ) • Kv (n + 6) + (20 : ℤ) • Kv (n + 5) + (36 : ℤ) • Kv (n + 4) +
      (90 : ℤ) • Kv (n + 3) + (108 : ℤ) • Kv (n + 2) + (144 : ℤ) • Kv (n + 1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    show Lm *ᵥ Kv (n + 8) = _
    rw [ih]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    rfl

/-- The first returns of `n + 2` steps whose last line is their first line, for one first line. -/
def ceq (n : ℕ) : ℤ := ∑ i, Rd 0 0 i * Kv n i

theorem ceq_rec (n : ℕ) :
    ceq (n + 8) = 3 * ceq (n + 6) + 20 * ceq (n + 5) + 36 * ceq (n + 4) + 90 * ceq (n + 3) +
      108 * ceq (n + 2) + 144 * ceq (n + 1) := by
  have h : ∀ i, Rd 0 0 i * Kv (n + 8) i = 3 * (Rd 0 0 i * Kv (n + 6) i) + 20 * (Rd 0 0 i * Kv (n + 5) i) +
      36 * (Rd 0 0 i * Kv (n + 4) i) + 90 * (Rd 0 0 i * Kv (n + 3) i) + 108 * (Rd 0 0 i * Kv (n + 2) i) +
      144 * (Rd 0 0 i * Kv (n + 1) i) := by
    intro i
    rw [Kv_rec n]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [ceq, h, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem D_ceq : ceq 0 = 0 ∧ ceq 1 = 0 ∧ ceq 2 = 0 ∧ ceq 3 = 0 ∧ ceq 4 = 12 ∧ ceq 5 = 72 ∧
    ceq 6 = 180 ∧ ceq 7 = 648 := by
  decide +kernel

/-! ## The start: one path at each flag `(origin, t)` -/

theorem D_killB_startB : ∀ x : Flag,
    killB startB x = 4 * ∑ p : Fin 5, (if x = (step vEmpty p, p) then (1 : ℤ) else 0) := by
  decide +kernel

/-! ## The words: two symmetries -/

/-- The five-cycle of the lines `s ↦ s + 1` on the signed words. -/
def phiC (x : U 5) : U 5 :=
  ⟨x.a + x.u 4 * (x.u 0 + x.u 1 + x.u 2 + x.u 3 + x.u 4 + 1), ![x.u 4, x.u 0, x.u 1, x.u 2, x.u 3]⟩

/-- Its inverse. -/
def psiC (x : U 5) : U 5 :=
  ⟨x.a + x.u 0 * (x.u 0 + x.u 1 + x.u 2 + x.u 3 + x.u 4 + 1), ![x.u 1, x.u 2, x.u 3, x.u 4, x.u 0]⟩

/-- The transposition of the lines `3, 4` on the signed words (its own inverse). -/
def phiT (x : U 5) : U 5 := ⟨x.a + x.u 3 * x.u 4, ![x.u 0, x.u 1, x.u 2, x.u 4, x.u 3]⟩

theorem D_phiC_lmul : ∀ (s : Fin 5) (x : U 5), phiC (lmul s x) = lmul (Equiv.addRight 1 s) (phiC x) := by
  decide +kernel

theorem D_phiC_om : ∀ x : U 5, omC (phiC x) ↔ omC x := by decide +kernel

theorem D_phiC_inv : ∀ x : U 5, psiC (phiC x) = x ∧ phiC (psiC x) = x := by decide +kernel

theorem D_phiC_g : ∀ s : Fin 5, phiC (gU s) = gU (Equiv.addRight 1 s) := by decide +kernel

theorem D_phiC_sgn : ∀ (e : ZMod 2) (x : U 5), sgnW e (phiC x) = sgnW e x := by decide +kernel

theorem D_phiT_lmul : ∀ (s : Fin 5) (x : U 5), phiT (lmul s x) = lmul (Equiv.swap 3 4 s) (phiT x) := by
  decide +kernel

theorem D_phiT_om : ∀ x : U 5, omC (phiT x) ↔ omC x := by decide +kernel

theorem D_phiT_inv : ∀ x : U 5, phiT (phiT x) = x := by decide +kernel

theorem D_phiT_g : ∀ s : Fin 5, phiT (gU s) = gU (Equiv.swap 3 4 s) := by decide +kernel

theorem D_phiT_sgn : ∀ (e : ZMod 2) (x : U 5), sgnW (e + 1) (phiT x) = sgnW e x := by decide +kernel

theorem sum5_eq (f : Fin 5 → ℤ) : sum5 f = ∑ t, f t := by
  rw [Fin.sum_univ_five]
  rfl

/-- A permutation of the lines with a map of the words that intertwines the steps carries the walk on
the words into itself. -/
theorem walkC_comp (φ : U 5 → U 5) (σ : Equiv.Perm (Fin 5))
    (hl : ∀ s x, φ (lmul s x) = lmul (σ s) (φ x)) (v : U 5 × Fin 5 → ℤ) (x : U 5)
    (s : Fin 5) : walkC v (φ x, σ s) = walkC (fun y => v (φ y.1, σ y.2)) (x, s) := by
  simp only [walkC, sum5_eq]
  conv_lhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.apply_eq_iff_eq, hl]

theorem killC_comp (φ : U 5 → U 5) (σ : Equiv.Perm (Fin 5))
    (hl : ∀ s x, φ (lmul s x) = lmul (σ s) (φ x)) (ho : ∀ x, omC (φ x) ↔ omC x)
    (v : U 5 × Fin 5 → ℤ) (x : U 5) (s : Fin 5) :
    killC v (φ x, σ s) = killC (fun y => v (φ y.1, σ y.2)) (x, s) := by
  simp only [killC]
  rw [walkC_comp φ σ hl]
  simp only [ho]

theorem killC_iter_comp (φ : U 5 → U 5) (σ : Equiv.Perm (Fin 5))
    (hl : ∀ s x, φ (lmul s x) = lmul (σ s) (φ x)) (ho : ∀ x, omC (φ x) ↔ omC x) (n : ℕ) :
    ∀ (v : U 5 × Fin 5 → ℤ) (x : U 5) (s : Fin 5),
      killC^[n] v (φ x, σ s) = killC^[n] (fun y => v (φ y.1, σ y.2)) (x, s) := by
  induction n with
  | zero => intro v x s; rfl
  | succ n ih =>
    intro v x s
    have h : (fun y : U 5 × Fin 5 => killC^[n] v (φ y.1, σ y.2)) =
        killC^[n] (fun y => v (φ y.1, σ y.2)) :=
      funext fun y => ih v y.1 y.2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', killC_comp φ σ hl ho, h]

/-! ## Linearity of the walk on the words -/

theorem walkC_add (v w : U 5 × Fin 5 → ℤ) : walkC (v + w) = walkC v + walkC w := by
  funext p
  simp only [walkC, sum5, Pi.add_apply]
  split_ifs <;> ring

theorem killC_add (v w : U 5 × Fin 5 → ℤ) : killC (v + w) = killC v + killC w := by
  funext p
  simp only [killC, walkC_add, Pi.add_apply]
  split_ifs <;> ring

theorem D_killC_startW : ∀ y : U 5 × Fin 5,
    killC startW y = 4 * ∑ p : Fin 5, (if y = (gU p, p) then (1 : ℤ) else 0) := by
  decide +kernel

/-! ## The signed walk with the first line `0`: six tables -/

/-- One path after its first step along the line `0`, on the words. -/
def st0 (y : U 5 × Fin 5) : ℤ := if y = (gU 0, 0) then 1 else 0

def S1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def S2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def S3 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, -1, 1, 0, 0, 1, 0, 0, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, -1, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, 1, -1, 0, 0, -1, 0, 0, 1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 1, 0, 0, -1, 0, 0, -1, 1, 0, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def S4 : List ℤ := [0, 0, 0, 0, 0, 0, -3, -3, -3, -3, 3, 0, 1, 1, 1, 0, 0, 0, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 2, 0, 0, 3, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, -2, 0, 2, 0, 0, 2, 0, 0, -2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 3, 1, 1, 1, 0, 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, -2, 0, 0, 2, 0, -2, 0, 2, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, -3, -1, -1, 0, -1, 0, 2, -2, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, -3, 0, -1, -1, -1, 0, -3, -3, -3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, -3, 0, -1, -1, -1, 0, 0, 0, 0, 0, -3, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 2, -2, 0, 0, -3, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 2, 0, -2, 0, 0, -2, 0, 0, 2, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, -3, -1, -1, -1, 0, -3, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 2, 0, 0, -2, 0, 2, 0, -2, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 3, 1, 1, 0, 1, 0, -2, 2, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, -3, -1, 0, -1, -1, 0, 0, 0, 0, 0, 3, 0, 1, 1, 1, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0]
def S5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, -2, -2, -2, 0, 0, 0, 0, 0, 3, -2, 9, -2, -2, 0, 5, -5, 0, 0, 0, 0, 0, -5, 5, 0, 0, 0, 0, 0, 3, -2, -2, 9, -2, 0, 5, 0, -5, 0, 0, 0, 5, 0, -5, 0, 0, 5, -5, 0, 0, -5, 0, 0, 5, 3, -2, -2, -2, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -2, -2, -2, 9, 0, 5, 0, 0, -5, 0, 0, -5, 5, 0, 0, 0, 5, 0, -5, 0, 5, 0, -5, 0, -3, 2, 2, -9, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, -5, 0, -5, 5, 0, 0, 3, -2, 9, -2, -2, 0, 0, 0, 0, 0, -3, -9, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -9, 2, 2, 2, 0, 0, 0, 0, 0, -3, 2, -9, 2, 2, 0, -5, 5, 0, 0, 0, 0, 0, 5, -5, 0, 0, 0, 0, 0, -3, 2, 2, -9, 2, 0, -5, 0, 5, 0, 0, 0, -5, 0, 5, 0, 0, -5, 5, 0, 0, 5, 0, 0, -5, -3, 2, 2, 2, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 2, 2, 2, -9, 0, -5, 0, 0, 5, 0, 0, 5, -5, 0, 0, 0, -5, 0, 5, 0, -5, 0, 5, 0, 3, -2, -2, 9, -2, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, 0, 5, -5, 0, 0, -3, 2, -9, 2, 2, 0, 0, 0, 0, 0, 3, 9, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def S6 : List ℤ := [0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, -5, -5, -5, 0, 0, 0, 0, 0, 3, -5, 0, -5, -5, 0, 0, 0, 0, 0, 0, 0, 0, 8, -8, 0, -8, 8, 0, 0, 3, -5, -5, 0, -5, 0, 0, 0, 0, 0, 0, 0, -8, 0, 8, 0, -8, 0, 8, 0, 0, 8, 0, 0, -8, 0, 0, -8, 8, 0, 0, 0, 0, 0, 0, 3, -5, -5, -5, 0, 3, -5, -5, -5, 0, 0, 0, 0, 0, 0, 0, 0, 8, -8, 0, 0, -8, 0, 0, 8, 0, -8, 0, 8, 0, 0, 0, -8, 0, 8, 0, 0, 0, 0, 0, -3, 5, 5, 0, 5, 0, 8, -8, 0, 0, 0, 0, 0, -8, 8, 0, 0, 0, 0, 0, 3, -5, 0, -5, -5, 0, 0, 0, 0, 0, -3, 0, 5, 5, 5, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -3, -3, -3, -3, 0, 5, 5, 5, 0, 0, 0, 0, 0, -3, 5, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, -8, 8, 0, 8, -8, 0, 0, -3, 5, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 8, 0, -8, 0, 8, 0, -8, 0, 0, -8, 0, 0, 8, 0, 0, 8, -8, 0, 0, 0, 0, 0, 0, -3, 5, 5, 5, 0, -3, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, -8, 8, 0, 0, 8, 0, 0, -8, 0, 8, 0, -8, 0, 0, 0, 8, 0, -8, 0, 0, 0, 0, 0, 3, -5, -5, 0, -5, 0, -8, 8, 0, 0, 0, 0, 0, 8, -8, 0, 0, 0, 0, 0, -3, 5, 0, 5, 5, 0, 0, 0, 0, 0, 3, 0, -5, -5, -5, 0, -3, -3, -3, -3, 0, 0, 0, 0, 0]

theorem D_S1 : vecOf S1 = killC (PzC 0 st0) := by decide +kernel

theorem D_S2 : vecOf S2 = killC (vecOf S1) := by decide +kernel

theorem D_S3 : vecOf S3 = killC (vecOf S2) := by decide +kernel

theorem D_S4 : vecOf S4 = killC (vecOf S3) := by decide +kernel

theorem D_S5 : vecOf S5 = killC (vecOf S4) := by decide +kernel

theorem D_S6 : vecOf S6 = killC (vecOf S5) := by decide +kernel

theorem D_S7 : killC (vecOf S6) = (-5 : ℤ) • vecOf S5 + (-18 : ℤ) • vecOf S3 + (-36 : ℤ) • vecOf S1 := by
  decide +kernel

/-- The combined signed walk with the first line `0` after `n` steps. -/
def sv (n : ℕ) : U 5 × Fin 5 → ℤ := killC^[n] (PzC 0 st0)

theorem sv_succ (n : ℕ) : sv (n + 1) = killC (sv n) :=
  Function.iterate_succ_apply' _ _ _

theorem sv_tables : sv 1 = vecOf S1 ∧ sv 2 = vecOf S2 ∧ sv 3 = vecOf S3 ∧ sv 4 = vecOf S4 ∧
    sv 5 = vecOf S5 ∧ sv 6 = vecOf S6 := by
  have h1 : sv 1 = vecOf S1 := by rw [sv_succ, D_S1]; rfl
  have h2 : sv 2 = vecOf S2 := by rw [sv_succ, h1, D_S2]
  have h3 : sv 3 = vecOf S3 := by rw [sv_succ, h2, D_S3]
  have h4 : sv 4 = vecOf S4 := by rw [sv_succ, h3, D_S4]
  have h5 : sv 5 = vecOf S5 := by rw [sv_succ, h4, D_S5]
  have h6 : sv 6 = vecOf S6 := by rw [sv_succ, h5, D_S6]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- `v (n + 7) = −5 v (n + 5) − 18 v (n + 3) − 36 v (n + 1)`. -/
theorem sv_rec (n : ℕ) :
    sv (n + 7) = (-5 : ℤ) • sv (n + 5) + (-18 : ℤ) • sv (n + 3) + (-36 : ℤ) • sv (n + 1) := by
  induction n with
  | zero =>
    obtain ⟨h1, -, h3, -, h5, h6⟩ := sv_tables
    show sv 7 = (-5 : ℤ) • sv 5 + (-18 : ℤ) • sv 3 + (-36 : ℤ) • sv 1
    rw [show sv 7 = killC (sv 6) from sv_succ 6, h6, D_S7, h5, h3, h1]
  | succ n ih =>
    show sv (n + 8) = (-5 : ℤ) • sv (n + 6) + (-18 : ℤ) • sv (n + 4) + (-36 : ℤ) • sv (n + 2)
    rw [show sv (n + 8) = killC (sv (n + 7)) from sv_succ (n + 7),
      show sv (n + 6) = killC (sv (n + 5)) from sv_succ (n + 5),
      show sv (n + 4) = killC (sv (n + 3)) from sv_succ (n + 3),
      show sv (n + 2) = killC (sv (n + 1)) from sv_succ (n + 1), ih, killC_add, killC_add,
      killC_smul, killC_smul, killC_smul]

/-- The readouts of the combined signed walk along the line `q` at the word `1`. -/
def sr (q : Fin 5) (n : ℕ) : ℤ := walkC (sv n) (1, q)

theorem sr_rec (q : Fin 5) (n : ℕ) :
    sr q (n + 7) = -5 * sr q (n + 5) - 18 * sr q (n + 3) - 36 * sr q (n + 1) := by
  simp only [sr, sv_rec n, walkC_add, walkC_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem D_sr : ∀ q : Fin 5,
    walkC (PzC 0 st0) (1, q) = 0 ∧ walkC (vecOf S1) (1, q) = 0 ∧
      walkC (vecOf S2) (1, q) = (if q = 0 then 0 else -1) ∧ walkC (vecOf S3) (1, q) = 0 ∧
      walkC (vecOf S4) (1, q) = (if q = 0 then -12 else 6) ∧ walkC (vecOf S5) (1, q) = 0 ∧
      walkC (vecOf S6) (1, q) = (if q = 0 then 12 else -12) := by
  decide +kernel

theorem sr_vals (q : Fin 5) :
    sr q 0 = 0 ∧ sr q 1 = 0 ∧ sr q 2 = (if q = 0 then 0 else -1) ∧ sr q 3 = 0 ∧
      sr q 4 = (if q = 0 then -12 else 6) ∧ sr q 5 = 0 ∧ sr q 6 = (if q = 0 then 12 else -12) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sv_tables
  obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := D_sr q
  refine ⟨d0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sr, h1]; exact d1
  · rw [sr, h2]; exact d2
  · rw [sr, h3]; exact d3
  · rw [sr, h4]; exact d4
  · rw [sr, h5]; exact d5
  · rw [sr, h6]; exact d6

/-- Every line other than the first reads the same. -/
theorem sr_ne (q : Fin 5) (hq : q ≠ 0) (n : ℕ) : sr q n = sr 1 n := by
  have key : ∀ m, sr q m = sr 1 m ∧ sr q (m + 1) = sr 1 (m + 1) ∧ sr q (m + 2) = sr 1 (m + 2) ∧
      sr q (m + 3) = sr 1 (m + 3) ∧ sr q (m + 4) = sr 1 (m + 4) ∧ sr q (m + 5) = sr 1 (m + 5) ∧
      sr q (m + 6) = sr 1 (m + 6) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := sr_vals q
      obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := sr_vals 1
      have h1 : (1 : Fin 5) ≠ 0 := by decide
      simp only [if_neg hq] at a2 a4 a6
      simp only [if_neg h1] at b2 b4 b6
      exact ⟨a0.trans b0.symm, a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm,
        a4.trans b4.symm, a5.trans b5.symm, a6.trans b6.symm⟩
    | succ m ih =>
      obtain ⟨_, e1, e2, e3, e4, e5, e6⟩ := ih
      refine ⟨e1, e2, e3, e4, e5, e6, ?_⟩
      show sr q (m + 7) = sr 1 (m + 7)
      rw [sr_rec, sr_rec, e5, e3, e1]
  exact (key n).1

end ClosedDescription.ReturnTables
