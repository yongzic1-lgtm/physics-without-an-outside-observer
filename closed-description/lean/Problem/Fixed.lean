import Mathlib
import Problem.Graph

/-!
# Problem 7 (d): the fixed vectors of the matrix of order eighty

Seat LC5. `B`, `Flag`, `step` from `Problem.Graph`. In `(Bψ)(S', s) = ∑_{(S,t)} B_{(S',s),(S,t)} ψ(S,t)`
the flags met from `x = (S', s)` are `(S' △ g_s, t)`, `t ≠ s` (`B_succ`). Every flag is reached from
every flag by exactly five such moves (`walk5`, decided; `reach_all`), so a set of flags closed under
the moves is empty or everything. With the row and column sums four (Problem 7 (a)) this gives 7 (d).
-/

namespace Problem.Fixed

open Problem.Graph

theorem B_succ (x : Flag) (t : Fin 5) (ht : t ≠ x.2) : B x (step x.1 x.2, t) = 1 := by
  have h : x.1.1 = symmDiff (step x.1 x.2).1 (g x.2) := by
    show x.1.1 = symmDiff (symmDiff x.1.1 (g x.2)) (g x.2)
    rw [symmDiff_symmDiff_cancel_right]
  simp only [B, Matrix.of_apply]
  rw [if_pos ⟨ht.symm, h⟩]

/-- Every target is reached by a walk of exactly five non-backtracking steps. -/
theorem walk5 : ∀ (s t : Fin 5) (D : Finset (Fin 5)), Even D.card →
    ∃ t1 t2 t3 t4 : Fin 5, t1 ≠ s ∧ t2 ≠ t1 ∧ t3 ≠ t2 ∧ t4 ≠ t3 ∧ t ≠ t4 ∧
      D = symmDiff (symmDiff (symmDiff (symmDiff (g s) (g t1)) (g t2)) (g t3)) (g t4) := by
  decide +kernel

theorem even_symmDiff_even :
    ∀ S T : Finset (Fin 5), Even S.card → Even T.card → Even (symmDiff S T).card := by
  decide +kernel

/-- A set of flags closed under the moves `(S, s) ↦ (S △ g_s, t)`, `t ≠ s`, and containing one flag
contains every flag. -/
theorem reach_all (C : Flag → Prop)
    (hC : ∀ (x : Flag) (t : Fin 5), t ≠ x.2 → C x → C (step x.1 x.2, t))
    (x : Flag) (hx : C x) : ∀ y, C y := by
  rintro ⟨T, t⟩
  obtain ⟨S, s⟩ := x
  obtain ⟨t1, t2, t3, t4, h1, h2, h3, h4, h5, hD⟩ :=
    walk5 s t (symmDiff S.1 T.1) (even_symmDiff_even S.1 T.1 S.2 T.2)
  have c1 : C (step S s, t1) := hC (S, s) t1 h1 hx
  have c2 : C (step (step S s) t1, t2) := hC (step S s, t1) t2 h2 c1
  have c3 : C (step (step (step S s) t1) t2, t3) := hC (step (step S s) t1, t2) t3 h3 c2
  have c4 : C (step (step (step (step S s) t1) t2) t3, t4) :=
    hC (step (step (step S s) t1) t2, t3) t4 h4 c3
  have c5 : C (step (step (step (step (step S s) t1) t2) t3) t4, t) :=
    hC (step (step (step (step S s) t1) t2) t3, t4) t h5 c4
  have hT : step (step (step (step (step S s) t1) t2) t3) t4 = T := by
    apply Subtype.ext
    show symmDiff (symmDiff (symmDiff (symmDiff (symmDiff S.1 (g s)) (g t1)) (g t2)) (g t3))
      (g t4) = T.1
    have e : symmDiff (symmDiff (symmDiff (symmDiff (symmDiff S.1 (g s)) (g t1)) (g t2)) (g t3))
        (g t4) =
        symmDiff S.1 (symmDiff (symmDiff (symmDiff (symmDiff (g s) (g t1)) (g t2)) (g t3))
          (g t4)) := by
      simp only [symmDiff_assoc]
    rw [e, ← hD, symmDiff_symmDiff_cancel_left]
  rw [hT] at c5
  exact c5

/-- **Problem 7 (d)**. "If `ψ ∈ ℝ⁸⁰`, `ψ ≥ 0`, `ψ ≠ 0` and `ψ = uBψ` with `u > 0`, then `u = 1/4` and
`ψ` is constant." (`ψ = uBψ` entrywise: `ψ x = u ∑_y B_{xy} ψ y`.) -/
theorem P7d_fixed_vectors (ψ : Flag → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (hne : ψ ≠ 0) (u : ℝ)
    (_hu : 0 < u) (h : ∀ x, ψ x = u * ∑ y, (B x y : ℝ) * ψ y) :
    u = 1 / 4 ∧ ∃ c : ℝ, ∀ x, ψ x = c := by
  have hcol : ∀ y : Flag, ∑ x, (B x y : ℝ) = 4 := fun y => by
    rw [← Nat.cast_sum, column_sums y]
    norm_num
  have hrow : ∀ x : Flag, ∑ y, (B x y : ℝ) = 4 := fun x => by
    rw [← Nat.cast_sum, row_sums x]
    norm_num
  have hpos : 0 < ∑ x, ψ x := by
    obtain ⟨x0, hx0⟩ : ∃ x, ψ x ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hne (funext hc)
    exact Finset.sum_pos' (fun x _ => hψ x)
      ⟨x0, Finset.mem_univ _, lt_of_le_of_ne (hψ x0) (Ne.symm hx0)⟩
  have hsum : ∑ x, ψ x = 4 * u * ∑ x, ψ x := by
    calc ∑ x, ψ x = ∑ x, u * ∑ y, (B x y : ℝ) * ψ y := Finset.sum_congr rfl fun x _ => h x
      _ = u * ∑ y, (∑ x, (B x y : ℝ)) * ψ y := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
      _ = 4 * u * ∑ x, ψ x := by
        simp only [hcol, ← Finset.mul_sum]
        ring
  have hu4 : u = 1 / 4 := by
    have h1 : (1 - 4 * u) * ∑ x, ψ x = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_right hpos.ne'
    linarith
  refine ⟨hu4, ?_⟩
  obtain ⟨x0, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ ψ ⟨((vEmpty, 0) : Flag), Finset.mem_univ _⟩
  have hclosed : ∀ (x : Flag) (t : Fin 5), t ≠ x.2 → ψ x = ψ x0 → ψ (step x.1 x.2, t) = ψ x0 := by
    intro x t ht hx
    have hx' := h x
    rw [hu4] at hx'
    have e1 : ∑ y, (B x y : ℝ) * (ψ x0 - ψ y) =
        ψ x0 * ∑ y, (B x y : ℝ) - ∑ y, (B x y : ℝ) * ψ y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    have hterm : ∑ y, (B x y : ℝ) * (ψ x0 - ψ y) = 0 := by
      rw [e1, hrow x]
      linarith
    have hnn : ∀ y ∈ Finset.univ, 0 ≤ (B x y : ℝ) * (ψ x0 - ψ y) := fun y _ =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hmax y (Finset.mem_univ _)))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hterm (step x.1 x.2, t)
      (Finset.mem_univ _)
    rw [B_succ x t ht, Nat.cast_one, one_mul] at hz
    linarith
  exact ⟨ψ x0, reach_all (fun x => ψ x = ψ x0) hclosed x0 rfl⟩

end Problem.Fixed
