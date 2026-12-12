import Mathlib
import Problem.Graph
import Problem.Phases

/-!
# The sixteen joint outcomes: steps, squares, and the real sign of a step

The joint outcomes are the vertices `Vtx` of `Problem.Graph`; a step along the line `t` takes `S` to
`step S t = S △ t̄` (`t̄ = g t`, the four other labels). This file collects the finite facts about the steps
that the transport between the two systems uses:

* two steps along the same line return (`step_step`), two steps along two lines commute (`step_comm`);
* two different steps from one point never end at a point one step away (`step_ne_step_step`), and two
  paths of two steps along two different lines end at the same point exactly when they use the same two
  lines (`step2_eq_iff`);
* a pair of distinct joint outcomes not joined by a step differs by two labels
  (`card_symmDiff_of_not_adj`); its two common neighbours are `S △ s̄` and `S △ t̄`
  (`common_neighbours_eq`);
* the squares: there are `2 · 80` ordered pairs of distinct joint outcomes not joined by a step
  (`card_opposite_pairs`), and forty squares (`card_square`); every such pair is a diagonal of exactly one
  square (`diagonal_unique`);
* a sum over the joint outcomes of a quantity that does not change along the two lines of a square is four
  times its sum over the corners without those two lines (`sum_of_invariant`);
* the real sign `σ(S, t)` of a step: the phase of the step in the explicit frame,
  `(γ_t ⊗ I)|S⟩ = σ(S, t)|S △ t̄⟩` (`step_sign`), equal to `1` or `-1` (`sign_eq_one_or_neg_one`), the same
  back along the line (`sign_back`), and with the product `-1` around every square (`sign_around`, from
  `Problem.Pair.P4c_square`).

Finite facts are decided by the kernel (`decide +kernel`).
-/

namespace ClosedDescription.Transport

open Problem.Graph Finset

/-! ## Steps -/

theorem step_val (S : Vtx) (t : Fin 5) : (step S t).1 = symmDiff S.1 (g t) := rfl

/-- Back along the same line: `S △ t̄ △ t̄ = S`. -/
theorem step_step (S : Vtx) (t : Fin 5) : step (step S t) t = S := by
  apply Subtype.ext
  simp only [step_val, symmDiff_symmDiff_cancel_right]

/-- Two steps along two lines commute: `S △ c̄ △ d̄ = S △ d̄ △ c̄`. -/
theorem step_comm (S : Vtx) (c d : Fin 5) : step (step S c) d = step (step S d) c := by
  apply Subtype.ext
  simp only [step_val]
  exact symmDiff_right_comm ..

theorem step_step_step (S : Vtx) (c d : Fin 5) : step (step (step S c) d) c = step S d := by
  rw [step_comm S c d, step_step]

theorem step4_self (S : Vtx) (c d : Fin 5) : step (step (step (step S c) d) c) d = S := by
  rw [step_step_step, step_step]

theorem eq_step_comm {S S' : Vtx} {t : Fin 5} : S' = step S t ↔ S = step S' t := by
  constructor
  · rintro rfl
    exact (step_step S t).symm
  · rintro rfl
    exact (step_step S' t).symm

theorem step_inj {S : Vtx} {c d : Fin 5} (h : step S c = step S d) : c = d := by
  have h1 : symmDiff S.1 (g c) = symmDiff S.1 (g d) := congrArg Subtype.val h
  exact g_inj c d (symmDiff_right_inj.1 h1)

/-- Two steps return to the start exactly when they are along the same line. -/
theorem step_step_eq_self_iff : ∀ (S : Vtx) (c d : Fin 5), step (step S c) d = S ↔ c = d := by
  decide +kernel

theorem g_ne_symmDiff : ∀ t c d : Fin 5, c ≠ d → g t ≠ symmDiff (g c) (g d) := by
  decide +kernel

/-- A step and two steps along two different lines never end at the same point. -/
theorem step_ne_step_step (S : Vtx) (t c d : Fin 5) (hcd : c ≠ d) :
    step S t ≠ step (step S c) d := by
  intro h
  have h1 : symmDiff S.1 (g t) = symmDiff S.1 (symmDiff (g c) (g d)) := by
    have h2 := congrArg Subtype.val h
    simp only [step_val] at h2
    rw [h2, symmDiff_assoc]
  exact g_ne_symmDiff t c d hcd (symmDiff_right_inj.1 h1)

theorem g_pair_key : ∀ c d a b : Fin 5, c ≠ d →
    ((b ≠ a ∧ symmDiff (g c) (g d) = symmDiff (g a) (g b)) ↔
      ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) := by
  decide +kernel

/-- Two paths of two steps along two different lines from one point end at the same point exactly when
they use the same two lines. -/
theorem step2_eq_iff (S : Vtx) (c d a b : Fin 5) (hcd : c ≠ d) :
    (b ≠ a ∧ step (step S c) d = step (step S a) b) ↔ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  have e : step (step S c) d = step (step S a) b ↔ symmDiff (g c) (g d) = symmDiff (g a) (g b) := by
    rw [Subtype.ext_iff]
    simp only [step_val, symmDiff_assoc]
    exact symmDiff_right_inj
  rw [e]
  exact g_pair_key c d a b hcd

/-! ## Pairs not joined by a step, and the squares -/

/-- Two distinct joint outcomes that are not joined by a step differ by two labels. -/
theorem card_symmDiff_of_not_adj :
    ∀ S T : Vtx, S ≠ T → ¬ G.Adj S T → (symmDiff S.1 T.1).card = 2 := by
  decide +kernel

/-- The common neighbours of `S` and `S △ s̄ △ t̄ = S △ {s, t}` (`s ≠ t`) are `S △ s̄` and `S △ t̄`. -/
theorem common_neighbours_eq : ∀ (S : Vtx) (s t : Fin 5), s ≠ t →
    univ.filter (G.Adj S) ∩ univ.filter (G.Adj (step (step S s) t)) = {step S s, step S t} := by
  decide +kernel

/-- The same corners seen from the opposite corner `S' = S △ s̄ △ t̄`: `S △ s̄ = S' △ t̄` and
`S △ t̄ = S' △ s̄`. -/
theorem common_neighbours_from_opposite (S : Vtx) (s t : Fin 5) :
    step S s = step (step (step S s) t) t ∧ step S t = step (step (step S s) t) s :=
  ⟨(step_step _ _).symm, (step_step_step S s t).symm⟩

/-- The ordered pairs of distinct joint outcomes not joined by a step: `16 · (16 - 1 - 5) = 160`, that is
eighty pairs. -/
theorem card_opposite_pairs :
    (univ.filter fun p : Vtx × Vtx => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).card = 2 * 80 := by
  decide +kernel

/-- A square, named by its corner `B` that contains neither of its two lines `c < d`. Its corners are
`B`, `B △ c̄`, `B △ c̄ △ d̄` and `B △ d̄`. -/
abbrev Square : Type := {q : Vtx × Fin 5 × Fin 5 // q.2.1 < q.2.2 ∧ q.2.1 ∉ q.1.1 ∧ q.2.2 ∉ q.1.1}

/-- **There are forty squares.** -/
theorem card_square : Fintype.card Square = 40 := by
  decide +kernel

/-- The two diagonals of a square: `{B, B △ c̄ △ d̄}` and `{B △ c̄, B △ d̄}`. -/
def IsDiagonal (q : Square) (S T : Vtx) : Prop :=
  ({S, T} : Finset Vtx) = {q.1.1, step (step q.1.1 q.1.2.1) q.1.2.2} ∨
    ({S, T} : Finset Vtx) = {step q.1.1 q.1.2.1, step q.1.1 q.1.2.2}

instance (q : Square) (S T : Vtx) : Decidable (IsDiagonal q S T) := by
  unfold IsDiagonal
  infer_instance

/-- **Each pair not joined by a step fixes a square**: every pair of distinct joint outcomes not joined by a
step is a diagonal of exactly one square (and a square has two diagonals: `2 · 40 = 80`). -/
theorem diagonal_unique : ∀ S T : Vtx, S ≠ T → ¬ G.Adj S T →
    (univ.filter fun q : Square => IsDiagonal q S T).card = 1 := by
  decide +kernel

/-! ## Sums over the corners of the squares -/

/-- The corner of the square through `S` with the lines `c` and `d` that contains neither `c` nor `d`. -/
def base (c d : Fin 5) (S : Vtx) : Vtx :=
  if c ∈ S.1 then (if d ∈ S.1 then step (step S c) d else step S d)
  else (if d ∈ S.1 then step S c else S)

theorem image_base : ∀ c d : Fin 5, c ≠ d →
    (univ : Finset Vtx).image (base c d) = univ.filter (fun B : Vtx => c ∉ B.1 ∧ d ∉ B.1) := by
  decide +kernel

theorem card_base_fiber : ∀ c d : Fin 5, c ≠ d → ∀ B : Vtx, c ∉ B.1 → d ∉ B.1 →
    (univ.filter fun S : Vtx => base c d S = B).card = 4 := by
  decide +kernel

/-- A quantity on the joint outcomes that does not change along the two lines `c ≠ d` of a square has its
sum over all sixteen equal to four times its sum over the corners without `c` and `d` (each square has four
corners). -/
theorem sum_of_invariant {M : Type*} [AddCommMonoid M] (c d : Fin 5) (hcd : c ≠ d) (F : Vtx → M)
    (hc : ∀ S, F (step S c) = F S) (hd : ∀ S, F (step S d) = F S) :
    ∑ S, F S = 4 • ∑ B ∈ univ.filter (fun B : Vtx => c ∉ B.1 ∧ d ∉ B.1), F B := by
  have hb : ∀ S, F (base c d S) = F S := by
    intro S
    unfold base
    split_ifs
    · rw [hd, hc]
    · rw [hd]
    · rw [hc]
    · rfl
  calc ∑ S, F S = ∑ S, F (base c d S) := (Finset.sum_congr rfl fun S _ => hb S).symm
    _ = ∑ B ∈ (univ : Finset Vtx).image (base c d),
          (univ.filter fun S => base c d S = B).card • F B := Finset.sum_comp F (base c d)
    _ = ∑ B ∈ univ.filter (fun B : Vtx => c ∉ B.1 ∧ d ∉ B.1), 4 • F B := by
        rw [image_base c d hcd]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Finset.mem_filter] at hB
        rw [card_base_fiber c d hcd B hB.2.1 hB.2.2]
    _ = 4 • ∑ B ∈ univ.filter (fun B : Vtx => c ∉ B.1 ∧ d ∉ B.1), F B := by
        rw [Finset.smul_sum]

/-- A sum over the forty squares, as a sum over their two lines `c < d` and their corners without them. -/
theorem sum_square {M : Type*} [AddCommMonoid M] (f : Vtx → Fin 5 → Fin 5 → M) :
    ∑ q : Square, f q.1.1 q.1.2.1 q.1.2.2 =
      ∑ c, ∑ d, if c < d then ∑ B ∈ univ.filter (fun B : Vtx => c ∉ B.1 ∧ d ∉ B.1), f B c d
        else 0 := by
  rw [← Finset.sum_subtype (univ.filter fun q : Vtx × Fin 5 × Fin 5 =>
      q.2.1 < q.2.2 ∧ q.2.1 ∉ q.1.1 ∧ q.2.2 ∉ q.1.1) (by simp)
      (fun q => f q.1 q.2.1 q.2.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hcd : c < d
  · rw [if_pos hcd, Finset.sum_filter]
    exact Finset.sum_congr rfl fun B _ => if_congr (and_iff_right hcd) rfl rfl
  · rw [if_neg hcd]
    exact Finset.sum_eq_zero fun B _ => if_neg (fun h => hcd h.1)

/-! ## The real sign of a step -/

/-- The sign of the step along the line `t` from the joint outcome `S`: the phase `ph t S` of the step
in the explicit frame, `(γ_t ⊗ I)|S⟩ = ph t S |S △ t̄⟩` (`Problem.Pair.P4c_phases`), which is
real (`ph_eq_sign`). -/
def sign (S : Vtx) (t : Fin 5) : ℤ := (Problem.Pair.ph t S.1).re

/-- The phase of every step is real: it is the integer `sign S t`. -/
theorem ph_eq_sign : ∀ (S : Vtx) (t : Fin 5),
    Problem.Pair.ph t S.1 = ((sign S t : ℤ) : GaussianInt) := by
  decide +kernel

/-- **The signed step**: `(γ_t ⊗ I)|S⟩ = σ(S, t)|S △ t̄⟩` with the real sign `σ(S, t) = sign S t`, in the
library's frame (the unnormalized vectors `u S` of `Problem.Pair`). -/
theorem step_sign (S : Vtx) (t : Fin 5) :
    Matrix.mulVec (Problem.Pair.L t) (Problem.Pair.u S.1) =
      ((sign S t : ℤ) : GaussianInt) • Problem.Pair.u (step S t).1 := by
  have h := (Problem.Pair.P4c_phases S.1 S.2 t).1
  rw [ph_eq_sign] at h
  exact h

/-- `σ(S, t) ∈ {1, -1}`. -/
theorem sign_eq_one_or_neg_one : ∀ (S : Vtx) (t : Fin 5), sign S t = 1 ∨ sign S t = -1 := by
  decide +kernel

theorem sign_mul_self (S : Vtx) (t : Fin 5) : sign S t * sign S t = 1 := by
  rcases sign_eq_one_or_neg_one S t with h | h <;> rw [h] <;> norm_num

/-- `(γ_t ⊗ I)² = I` gives the same sign back along the line: `σ(S △ t̄, t) = σ(S, t)`. -/
theorem sign_back : ∀ (S : Vtx) (t : Fin 5), sign (step S t) t = sign S t := by
  decide +kernel

/-- The phase of a step as a complex number. -/
theorem toComplex_ph (S : Vtx) (t : Fin 5) :
    GaussianInt.toComplex (Problem.Pair.ph t S.1) = ((sign S t : ℤ) : ℂ) := by
  rw [ph_eq_sign, map_intCast]

/-- **The signs around a square**: the product of the four signs along
`S → S △ c̄ → S △ c̄ △ d̄ → S △ d̄ → S` is `-1` (`c ≠ d`), from `Problem.Pair.P4c_square`. -/
theorem sign_around (S : Vtx) (c d : Fin 5) (hcd : c ≠ d) :
    ((sign S c : ℤ) : ℂ) * ((sign (step S c) d : ℤ) : ℂ) * ((sign (step (step S c) d) c : ℤ) : ℂ) *
      ((sign (step S d) d : ℤ) : ℂ) = -1 := by
  have h := congrArg GaussianInt.toComplex (Problem.Pair.P4c_square S.1 S.2 c d hcd)
  simp only [map_mul, map_neg, map_one] at h
  rw [← toComplex_ph S c, ← toComplex_ph (step S c) d, ← toComplex_ph (step (step S c) d) c,
    ← toComplex_ph (step S d) d]
  exact h

/-- **The two paths of a square carry opposite signs**:
`σ(S, s) σ(S △ s̄, t) = -σ(S, t) σ(S △ t̄, s)` for `s ≠ t`. -/
theorem sign_two_paths (S : Vtx) (s t : Fin 5) (hst : s ≠ t) :
    ((sign S s : ℤ) : ℂ) * ((sign (step S s) t : ℤ) : ℂ) =
      -(((sign S t : ℤ) : ℂ) * ((sign (step S t) s : ℤ) : ℂ)) := by
  have h := sign_around S s t hst
  have e3 : sign (step (step S s) t) s = sign (step S t) s := by
    rw [step_comm S s t, sign_back]
  have e4 : sign (step S t) t = sign S t := sign_back S t
  rw [e3, e4] at h
  have hsq : ((sign S t : ℤ) : ℂ) * ((sign (step S t) s : ℤ) : ℂ) *
      (((sign S t : ℤ) : ℂ) * ((sign (step S t) s : ℤ) : ℂ)) = 1 := by
    have h1 : ((sign S t : ℤ) : ℂ) * ((sign S t : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, sign_mul_self, Int.cast_one]
    have h2 : ((sign (step S t) s : ℤ) : ℂ) * ((sign (step S t) s : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, sign_mul_self, Int.cast_one]
    linear_combination ((sign (step S t) s : ℤ) : ℂ) * ((sign (step S t) s : ℤ) : ℂ) * h1 + h2
  linear_combination (((sign S t : ℤ) : ℂ) * ((sign (step S t) s : ℤ) : ℂ)) * h -
    ((sign S s : ℤ) : ℂ) * ((sign (step S s) t : ℤ) : ℂ) * hsq

end ClosedDescription.Transport
