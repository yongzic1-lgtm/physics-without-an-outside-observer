import Mathlib
import ClosedDescription.Ends.Markings
import ClosedDescription.History.Recurrence
import ClosedDescription.Laws.Transport.Colour

/-!
# Invariants: the joint records of several lines that every mixing keeps

No record tells the three lines that a source does not record apart, so their mixings exchange things that
are the same, and a joint record of several of these lines is a fact only if every mixing keeps it. A line
state is a vector of `V = ℂ³`, its partner a vector of the conjugate space `V̄`. A traceless matrix `X` of
order three acts on `V` by `v ↦ X v`, on `V̄` by `w ↦ -Xᵀ w`, and on a tensor with several indices on each
index in turn, the results added (`act`). A tensor is kept (`IsKept`) when every traceless `X` annihilates
it; the kept tensors with `p` indices in `V` and `q` in `V̄` form the subspace `kept p q`. This chapter shows:

* nothing is kept unless `p - q` is divisible by three (`kept_eq_bot`): not on one end, on two like ends, on
  two like ends and a partner, on four like ends, on three like ends and a partner;
* on an end and its partner exactly the multiples of the identity `δ` are kept (`kept_one_one`); on three
  like ends, and on three partners, exactly the multiples of the alternating symbol `ε` (`kept_three_zero`,
  `kept_zero_three`); on two ends and two partners exactly the combinations of `δ_ik δ_jl` and `δ_il δ_jk`
  (`kept_two_two`); the dimensions `0, 1, 1, 2` (`finrank_kept_table`);
* the same tensors are kept by the traceless anti-Hermitian matrices alone, the mixings themselves
  (`isKept_iff_mixing`); these are the eight mixings of the three lines of `Markings`, restricted to the
  three line states (`mem_R3_iff`, `isKept_iff_R3`);
* the kept `δ` spans the range of the projector on the singlet of `Recurrence`
  (`mem_range_singletProj_iff`), is the eigenspace of its colour contraction for `-4/3`
  (`colourContraction_kept_iff`), and is the line of the singlet of `Transport`, whose projector is the same
  (`kept_one_one_singlet`, `singletProj_eq_singlet`);
* doublets: with the Pauli matrices, `Σ₂ = Σ_a σ_a ⊗ σ_a` has the value `-3` on dimension one and `+1` on
  dimension three, and the tensors kept by every rotation are the first space (`doublet_types`,
  `rot2_kept_iff`); `Σ₃ = Σ_{i<j} Σ_a σ_a^{(i)} σ_a^{(j)}` has the value `+3` on dimension four and `-3` on
  dimension four, and no nonzero tensor is kept by every rotation (`rot3_kept`);
* occupations: two ends with labels, up to their exchange, are `Sym2 (Fin n)`, `n (n + 1)/2` classes
  (`card_pairs`); the states of three like ends with a multiset of labels with `d` distinct ones, unchanged by
  every exchange of two ends, have the dimension `4, 6, 8` for `d = 1, 2, 3`, and the pair sum has the value
  `+3` on dimension four and `-3` on dimension `2 (d - 1)` (`occupation_one`, `occupation_two`,
  `occupation_three`); over all multisets `56` quartets and `70` doublets of six labels, `35` and `40` of
  five (`occupation_totals`).

Thing: several lines among the three that a source does not record, each a line state or its partner; the
eight mixings of the three lines; the two states of one side of a line and their rotations.
Unknown: which joint records every mixing keeps; the types of two and of three doublets.
Uses: `Markings.R3`, `Markings.R3_eq`; `Recurrence.singletProj`, `Recurrence.singletProj_idem`,
`Recurrence.colourContraction`, `Recurrence.colourContraction_eq`; `Transport.singlet`, `Transport.pairVec`,
`Transport.sqrt3_mul_self`, `Transport.star_ofReal'`; Mathlib.
Gives: `kept_eq_bot`, `kept_one_one`, `kept_three_zero`, `kept_zero_three`, `kept_two_two`,
`finrank_kept_table`; `isKept_iff_mixing`; `mem_R3_iff`, `isKept_iff_R3`, `mem_range_singletProj_iff`,
`colourContraction_kept_iff`, `kept_one_one_singlet`; `doublet_types`, `rot2_kept_iff`, `rot3_kept`;
`card_pairs`, `occupation_one`, `occupation_two`, `occupation_three`, `occupation_totals`.
-/

noncomputable section

namespace ClosedDescription.Invariants

open Matrix

/-! ## 1. Tensors of type `(p, q)` and the action of a matrix of order three -/

/-- A joint record of `p` line states and `q` partners: a tensor with `p` indices in `V = ℂ³` and `q` in
the conjugate space `V̄`; `t I J` is its component at the indices `I` (in `V`) and `J` (in `V̄`). -/
abbrev Tensor (p q : ℕ) : Type := (Fin p → Fin 3) → (Fin q → Fin 3) → ℂ

variable {p q : ℕ}

/-- The action of a matrix `X` of order three: on every index in `V` by `X`, on every index in `V̄` by
`-Xᵀ`, the results added. -/
def act (X : Matrix (Fin 3) (Fin 3) ℂ) (t : Tensor p q) : Tensor p q :=
  fun I J => (∑ r : Fin p, ∑ a : Fin 3, X (I r) a * t (Function.update I r a) J) -
    ∑ s : Fin q, ∑ a : Fin 3, X a (J s) * t I (Function.update J s a)

/-- A tensor is kept when every traceless matrix of order three annihilates it. -/
def IsKept (t : Tensor p q) : Prop :=
  ∀ X : Matrix (Fin 3) (Fin 3) ℂ, X.trace = 0 → act X t = 0

theorem act_add (X : Matrix (Fin 3) (Fin 3) ℂ) (t u : Tensor p q) :
    act X (t + u) = act X t + act X u := by
  funext I J
  simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem act_smul (X : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) (t : Tensor p q) :
    act X (c • t) = c • act X t := by
  funext I J
  simp only [act, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_ <;> ring

theorem act_zero (X : Matrix (Fin 3) (Fin 3) ℂ) : act X (0 : Tensor p q) = 0 := by
  funext I J
  simp [act]

theorem act_add_left (X Y : Matrix (Fin 3) (Fin 3) ℂ) (t : Tensor p q) :
    act (X + Y) t = act X t + act Y t := by
  funext I J
  simp only [act, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  ring

theorem act_smul_left (c : ℂ) (X : Matrix (Fin 3) (Fin 3) ℂ) (t : Tensor p q) :
    act (c • X) t = c • act X t := by
  funext I J
  simp only [act, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, mul_sub, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_ <;> ring

/-- The kept tensors of type `(p, q)`: a complex subspace. -/
def kept (p q : ℕ) : Submodule ℂ (Tensor p q) where
  carrier := {t | IsKept t}
  add_mem' := by
    intro t u ht hu
    show IsKept (t + u)
    have ht' : IsKept t := ht
    have hu' : IsKept u := hu
    intro X hX
    rw [act_add, ht' X hX, hu' X hX, add_zero]
  zero_mem' := by
    show IsKept (0 : Tensor p q)
    intro X _
    exact act_zero X
  smul_mem' := by
    intro c t ht
    show IsKept (c • t)
    have ht' : IsKept t := ht
    intro X hX
    rw [act_smul, ht' X hX, smul_zero]

theorem mem_kept {t : Tensor p q} : t ∈ kept p q ↔ IsKept t := Iff.rfl

/-! ## 2. The weights: a kept tensor vanishes unless `p - q` is divisible by three -/

/-- A diagonal matrix multiplies every component by its weight. -/
theorem act_diagonal (h : Fin 3 → ℂ) (t : Tensor p q) (I : Fin p → Fin 3) (J : Fin q → Fin 3) :
    act (Matrix.diagonal h) t I J = ((∑ r, h (I r)) - ∑ s, h (J s)) * t I J := by
  have h1 : ∀ r : Fin p, ∑ a : Fin 3, Matrix.diagonal h (I r) a * t (Function.update I r a) J =
      h (I r) * t I J := by
    intro r
    rw [Finset.sum_eq_single (I r)]
    · rw [Matrix.diagonal_apply_eq, Function.update_eq_self]
    · intro b _ hb
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
    · intro hr
      exact absurd (Finset.mem_univ _) hr
  have h2 : ∀ s : Fin q, ∑ a : Fin 3, Matrix.diagonal h a (J s) * t I (Function.update J s a) =
      h (J s) * t I J := by
    intro s
    rw [Finset.sum_eq_single (J s)]
    · rw [Matrix.diagonal_apply_eq, Function.update_eq_self]
    · intro b _ hb
      rw [Matrix.diagonal_apply_ne _ hb, zero_mul]
    · intro hs
      exact absurd (Finset.mem_univ _) hs
  simp only [act, h1, h2]
  rw [sub_mul, Finset.sum_mul, Finset.sum_mul]

/-- **A component of nonzero weight of a kept tensor vanishes.** -/
theorem kept_weight {t : Tensor p q} (ht : IsKept t) (h : Fin 3 → ℂ) (hh : h 0 + h 1 + h 2 = 0)
    (I : Fin p → Fin 3) (J : Fin q → Fin 3) (hw : (∑ r, h (I r)) - ∑ s, h (J s) ≠ 0) : t I J = 0 := by
  have hX : (Matrix.diagonal h).trace = 0 := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_three]
    exact hh
  have h0 := congrFun (congrFun (ht _ hX) I) J
  rw [act_diagonal] at h0
  simp only [Pi.zero_apply] at h0
  exact (mul_eq_zero.1 h0).resolve_left hw

/-- The weights `(2, -1, -1)`: traceless, each one less than a multiple of three. -/
def gWeight : Fin 3 → ℤ := ![2, -1, -1]

/-- `(1, 0, 0)`. -/
def oneZero : Fin 3 → ℤ := ![1, 0, 0]

theorem gWeight_eq (a : Fin 3) : gWeight a = 3 * oneZero a - 1 := by
  fin_cases a <;> rfl

theorem weight_sum (I : Fin p → Fin 3) (J : Fin q → Fin 3) :
    (∑ r, gWeight (I r)) - ∑ s, gWeight (J s) =
      3 * ((∑ r, oneZero (I r)) - ∑ s, oneZero (J s)) - p + q := by
  simp only [gWeight_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- **A kept tensor of type `(p, q)` is zero unless `p - q` is divisible by three.** -/
theorem kept_eq_bot (hpq : ¬ (3 : ℤ) ∣ (p : ℤ) - q) : kept p q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro t ht
  have ht' : IsKept t := ht
  funext I J
  have hW : (((∑ r, gWeight (I r)) - ∑ s, gWeight (J s) : ℤ) : ℂ) ≠ 0 := by
    rw [Int.cast_ne_zero]
    intro h
    apply hpq
    have e := weight_sum I J
    rw [h] at e
    exact ⟨(∑ r, oneZero (I r)) - ∑ s, oneZero (J s), by linear_combination e⟩
  push_cast at hW
  exact kept_weight ht' (fun a => (gWeight a : ℂ)) (by norm_num [gWeight]) I J hW

/-- **One end**: nothing is kept on a line state alone, nor on a partner alone. -/
theorem kept_one_zero : kept 1 0 = ⊥ := kept_eq_bot (by omega)

theorem kept_zero_one : kept 0 1 = ⊥ := kept_eq_bot (by omega)

/-- **Two like ends**: nothing is kept on two line states, nor on two partners. -/
theorem kept_two_zero : kept 2 0 = ⊥ := kept_eq_bot (by omega)

theorem kept_zero_two : kept 0 2 = ⊥ := kept_eq_bot (by omega)

/-- **Two like ends and a partner, four like ends, three like ends and a partner**: nothing is kept. -/
theorem kept_two_one : kept 2 1 = ⊥ := kept_eq_bot (by omega)

theorem kept_four_zero : kept 4 0 = ⊥ := kept_eq_bot (by omega)

theorem kept_three_one : kept 3 1 = ⊥ := kept_eq_bot (by omega)

/-! ## 3. The matrix units and the action on tensors written by their indices -/

/-- The matrix unit `E_ab`. -/
def unit (a b : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

theorem trace_unit {a b : Fin 3} (hab : a ≠ b) : (unit a b).trace = 0 := by
  revert hab
  rw [Matrix.trace_fin_three]
  fin_cases a <;> fin_cases b <;> simp [unit]

theorem kept_unit {t : Tensor p q} (ht : IsKept t) {a b : Fin 3} (hab : a ≠ b) (I : Fin p → Fin 3)
    (J : Fin q → Fin 3) : act (unit a b) t I J = 0 := by
  have h := congrFun (congrFun (ht (unit a b) (trace_unit hab)) I) J
  simpa using h

theorem update_one (i a : Fin 3) : Function.update ![i] 0 a = ![a] := by
  funext x; fin_cases x; simp

theorem update_two_zero (i j a : Fin 3) : Function.update ![i, j] 0 a = ![a, j] := by
  funext x; fin_cases x <;> simp

theorem update_two_one (i j a : Fin 3) : Function.update ![i, j] 1 a = ![i, a] := by
  funext x; fin_cases x <;> simp

theorem update_three_zero (i j k a : Fin 3) : Function.update ![i, j, k] 0 a = ![a, j, k] := by
  funext x; fin_cases x <;> simp

theorem update_three_one (i j k a : Fin 3) : Function.update ![i, j, k] 1 a = ![i, a, k] := by
  funext x; fin_cases x <;> simp

theorem update_three_two (i j k a : Fin 3) : Function.update ![i, j, k] 2 a = ![i, j, a] := by
  funext x; fin_cases x <;> simp

/-- The action on a tensor of an end and its partner: `(X·t) i j = Σ_a X_ia t_aj - Σ_a X_aj t_ia`. -/
theorem act_one_one (X : Matrix (Fin 3) (Fin 3) ℂ) (t : Tensor 1 1) (i j : Fin 3) :
    act X t ![i] ![j] = ∑ a, X i a * t ![a] ![j] - ∑ a, X a j * t ![i] ![a] := by
  simp only [act, Fin.sum_univ_one, update_one, Matrix.cons_val_zero]

/-- The action on a tensor of three like ends. -/
theorem act_three_zero (X : Matrix (Fin 3) (Fin 3) ℂ) (t : Tensor 3 0) (i j k : Fin 3) :
    act X t ![i, j, k] ![] =
      ∑ a, X i a * t ![a, j, k] ![] + ∑ a, X j a * t ![i, a, k] ![] + ∑ a, X k a * t ![i, j, a] ![] := by
  simp only [act]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_zero, sub_zero, update_three_zero, update_three_one, update_three_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- The action on a tensor of three partners. -/
theorem act_zero_three (X : Matrix (Fin 3) (Fin 3) ℂ) (t : Tensor 0 3) (i j k : Fin 3) :
    act X t ![] ![i, j, k] =
      -(∑ a, X a i * t ![] ![a, j, k] + ∑ a, X a j * t ![] ![i, a, k] + ∑ a, X a k * t ![] ![i, j, a]) := by
  simp only [act]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_zero, zero_sub, update_three_zero, update_three_one, update_three_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- The action on a tensor of two ends and two partners. -/
theorem act_two_two (X : Matrix (Fin 3) (Fin 3) ℂ) (t : Tensor 2 2) (i j k l : Fin 3) :
    act X t ![i, j] ![k, l] =
      ∑ a, X i a * t ![a, j] ![k, l] + ∑ a, X j a * t ![i, a] ![k, l] -
        (∑ a, X a k * t ![i, j] ![a, l] + ∑ a, X a l * t ![i, j] ![k, a]) := by
  simp only [act, Fin.sum_univ_two, update_two_zero, update_two_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

theorem eq_vec_one (I : Fin 1 → Fin 3) : I = ![I 0] := by
  funext x; fin_cases x; rfl

theorem eq_vec_two (I : Fin 2 → Fin 3) : I = ![I 0, I 1] := by
  funext x; fin_cases x <;> rfl

theorem eq_vec_three (I : Fin 3 → Fin 3) : I = ![I 0, I 1, I 2] := by
  funext x; fin_cases x <;> rfl

theorem eq_vec_zero (I : Fin 0 → Fin 3) : I = ![] := by
  funext x; exact Fin.elim0 x

/-! ## 4. An end and its partner: the identity `δ` -/

/-- The identity `δ` between a line state and its partner: `δ i j = 1` if `i = j`, else `0`. -/
def delta : Tensor 1 1 := fun I J => if I 0 = J 0 then 1 else 0

theorem delta_kept : IsKept delta := by
  intro X _
  funext I J
  simp [act, delta, Fin.sum_univ_one]

theorem delta_ne_zero : delta ≠ 0 := by
  intro h
  have := congrFun (congrFun h ![0]) ![0]
  simp [delta] at this

/-- **A kept tensor of an end and its partner is a multiple of `δ`.** -/
theorem kept_one_one_eq {t : Tensor 1 1} (ht : IsKept t) : t = t ![0] ![0] • delta := by
  have r1 : t ![1] ![1] = t ![0] ![0] := by
    have h := kept_unit ht (a := 0) (b := 1) (by decide) ![0] ![1]
    rw [act_one_one] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have r2 : t ![2] ![2] = t ![0] ![0] := by
    have h := kept_unit ht (a := 0) (b := 2) (by decide) ![0] ![2]
    rw [act_one_one] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  funext I J
  rw [eq_vec_one I, eq_vec_one J]
  generalize I 0 = i
  generalize J 0 = j
  fin_cases i <;> fin_cases j <;> simp [delta, r1, r2] <;>
    exact kept_weight ht ![1, -1, 0] (by norm_num) _ _ (by norm_num [Fin.sum_univ_one]; done)

/-- **AN END AND ITS PARTNER: the kept tensors are exactly the multiples of `δ`.** -/
theorem kept_one_one : kept 1 1 = Submodule.span ℂ {delta} := by
  apply le_antisymm
  · intro t ht
    rw [kept_one_one_eq (mem_kept.1 ht)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact delta_kept

theorem finrank_kept_one_one : Module.finrank ℂ (kept 1 1) = 1 := by
  rw [kept_one_one]
  exact finrank_span_singleton delta_ne_zero

/-! ## 5. Three like ends, three partners: the alternating symbol `ε` -/

/-- The alternating symbol of order three: `ε 0 1 2 = 1`, changing sign under every exchange of two
indices. -/
def eps : Fin 3 → Fin 3 → Fin 3 → ℂ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
    ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

/-- `ε` on three line states. -/
def epsTensor : Tensor 3 0 := fun I _ => eps (I 0) (I 1) (I 2)

/-- `ε` on three partners. -/
def epsBar : Tensor 0 3 := fun _ J => eps (J 0) (J 1) (J 2)

theorem epsTensor_kept : IsKept epsTensor := by
  intro X hX
  rw [Matrix.trace_fin_three] at hX
  funext I J
  rw [eq_vec_three I, eq_vec_zero J, act_three_zero]
  generalize I 0 = i
  generalize I 1 = j
  generalize I 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [epsTensor, eps, Fin.sum_univ_three] <;>
    first | linear_combination hX | linear_combination -hX | ring1

theorem epsBar_kept : IsKept epsBar := by
  intro X hX
  rw [Matrix.trace_fin_three] at hX
  funext I J
  rw [eq_vec_zero I, eq_vec_three J, act_zero_three]
  generalize J 0 = i
  generalize J 1 = j
  generalize J 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [epsBar, eps, Fin.sum_univ_three] <;>
    first | linear_combination hX | linear_combination -hX | ring1

theorem epsTensor_ne_zero : epsTensor ≠ 0 := by
  intro h
  have := congrFun (congrFun h ![0, 1, 2]) ![]
  simp [epsTensor, eps] at this

theorem epsBar_ne_zero : epsBar ≠ 0 := by
  intro h
  have := congrFun (congrFun h ![]) ![0, 1, 2]
  simp [epsBar, eps] at this

/-- **A kept tensor of three like ends is a multiple of `ε`.** -/
theorem kept_three_zero_eq {t : Tensor 3 0} (ht : IsKept t) : t = t ![0, 1, 2] ![] • epsTensor := by
  have q1 : t ![1, 0, 2] ![] + t ![0, 1, 2] ![] = 0 := by
    have h := kept_unit ht (a := 0) (b := 1) (by decide) ![0, 0, 2] ![]
    rw [act_three_zero] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q2 : t ![0, 2, 1] ![] + t ![0, 1, 2] ![] = 0 := by
    have h := kept_unit ht (a := 1) (b := 2) (by decide) ![0, 1, 1] ![]
    rw [act_three_zero] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q3 : t ![1, 2, 0] ![] + t ![1, 0, 2] ![] = 0 := by
    have h := kept_unit ht (a := 0) (b := 2) (by decide) ![1, 0, 0] ![]
    rw [act_three_zero] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q4 : t ![2, 0, 1] ![] + t ![0, 2, 1] ![] = 0 := by
    have h := kept_unit ht (a := 0) (b := 2) (by decide) ![0, 0, 1] ![]
    rw [act_three_zero] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q5 : t ![2, 1, 0] ![] + t ![2, 0, 1] ![] = 0 := by
    have h := kept_unit ht (a := 0) (b := 1) (by decide) ![2, 0, 0] ![]
    rw [act_three_zero] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have s1 : t ![1, 0, 2] ![] = -t ![0, 1, 2] ![] := by linear_combination q1
  have s2 : t ![0, 2, 1] ![] = -t ![0, 1, 2] ![] := by linear_combination q2
  have s3 : t ![1, 2, 0] ![] = t ![0, 1, 2] ![] := by linear_combination q3 - q1
  have s4 : t ![2, 0, 1] ![] = t ![0, 1, 2] ![] := by linear_combination q4 - q2
  have s5 : t ![2, 1, 0] ![] = -t ![0, 1, 2] ![] := by linear_combination q5 - q4 + q2
  funext I J
  rw [eq_vec_three I, eq_vec_zero J]
  generalize I 0 = i
  generalize I 1 = j
  generalize I 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [epsTensor, eps, s1, s2, s3, s4, s5] <;>
    first
      | (refine kept_weight ht ![1, -1, 0] (by norm_num) _ _ ?_; norm_num [Fin.sum_univ_three]; done)
      | (refine kept_weight ht ![0, 1, -1] (by norm_num) _ _ ?_; norm_num [Fin.sum_univ_three]; done)

/-- **A kept tensor of three partners is a multiple of `ε`.** -/
theorem kept_zero_three_eq {t : Tensor 0 3} (ht : IsKept t) : t = t ![] ![0, 1, 2] • epsBar := by
  have q1 : t ![] ![1, 0, 2] + t ![] ![0, 1, 2] = 0 := by
    have h := kept_unit ht (a := 1) (b := 0) (by decide) ![] ![0, 0, 2]
    rw [act_zero_three] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q2 : t ![] ![0, 2, 1] + t ![] ![0, 1, 2] = 0 := by
    have h := kept_unit ht (a := 2) (b := 1) (by decide) ![] ![0, 1, 1]
    rw [act_zero_three] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q3 : t ![] ![1, 2, 0] + t ![] ![1, 0, 2] = 0 := by
    have h := kept_unit ht (a := 2) (b := 0) (by decide) ![] ![1, 0, 0]
    rw [act_zero_three] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q4 : t ![] ![2, 0, 1] + t ![] ![0, 2, 1] = 0 := by
    have h := kept_unit ht (a := 2) (b := 0) (by decide) ![] ![0, 0, 1]
    rw [act_zero_three] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q5 : t ![] ![2, 1, 0] + t ![] ![2, 0, 1] = 0 := by
    have h := kept_unit ht (a := 1) (b := 0) (by decide) ![] ![2, 0, 0]
    rw [act_zero_three] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have s1 : t ![] ![1, 0, 2] = -t ![] ![0, 1, 2] := by linear_combination q1
  have s2 : t ![] ![0, 2, 1] = -t ![] ![0, 1, 2] := by linear_combination q2
  have s3 : t ![] ![1, 2, 0] = t ![] ![0, 1, 2] := by linear_combination q3 - q1
  have s4 : t ![] ![2, 0, 1] = t ![] ![0, 1, 2] := by linear_combination q4 - q2
  have s5 : t ![] ![2, 1, 0] = -t ![] ![0, 1, 2] := by linear_combination q5 - q4 + q2
  funext I J
  rw [eq_vec_zero I, eq_vec_three J]
  generalize J 0 = i
  generalize J 1 = j
  generalize J 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [epsBar, eps, s1, s2, s3, s4, s5] <;>
    first
      | (refine kept_weight ht ![1, -1, 0] (by norm_num) _ _ ?_; norm_num [Fin.sum_univ_three]; done)
      | (refine kept_weight ht ![0, 1, -1] (by norm_num) _ _ ?_; norm_num [Fin.sum_univ_three]; done)

/-- **THREE LIKE ENDS: the kept tensors are exactly the multiples of `ε`.** -/
theorem kept_three_zero : kept 3 0 = Submodule.span ℂ {epsTensor} := by
  apply le_antisymm
  · intro t ht
    rw [kept_three_zero_eq (mem_kept.1 ht)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact epsTensor_kept

/-- **THREE PARTNERS: the kept tensors are exactly the multiples of `ε`.** -/
theorem kept_zero_three : kept 0 3 = Submodule.span ℂ {epsBar} := by
  apply le_antisymm
  · intro t ht
    rw [kept_zero_three_eq (mem_kept.1 ht)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact epsBar_kept

theorem finrank_kept_three_zero : Module.finrank ℂ (kept 3 0) = 1 := by
  rw [kept_three_zero]
  exact finrank_span_singleton epsTensor_ne_zero

theorem finrank_kept_zero_three : Module.finrank ℂ (kept 0 3) = 1 := by
  rw [kept_zero_three]
  exact finrank_span_singleton epsBar_ne_zero

/-! ## 6. Two ends and two partners: the two products of `δ` -/

/-- `δ_ik δ_jl` on two line states `i, j` and two partners `k, l`. -/
def dd1 : Tensor 2 2 := fun I J => (if I 0 = J 0 then 1 else 0) * (if I 1 = J 1 then 1 else 0)

/-- `δ_il δ_jk` on two line states `i, j` and two partners `k, l`. -/
def dd2 : Tensor 2 2 := fun I J => (if I 0 = J 1 then 1 else 0) * (if I 1 = J 0 then 1 else 0)

theorem dd1_kept : IsKept dd1 := by
  intro X _
  funext I J
  rw [eq_vec_two I, eq_vec_two J, act_two_two]
  generalize I 0 = i
  generalize I 1 = j
  generalize J 0 = k
  generalize J 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [dd1, Fin.sum_univ_three] <;> ring

theorem dd2_kept : IsKept dd2 := by
  intro X _
  funext I J
  rw [eq_vec_two I, eq_vec_two J, act_two_two]
  generalize I 0 = i
  generalize I 1 = j
  generalize J 0 = k
  generalize J 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [dd2, Fin.sum_univ_three] <;> ring

/-- **A kept tensor of two ends and two partners is a combination of the two products of `δ`.** -/
theorem kept_two_two_eq {t : Tensor 2 2} (ht : IsKept t) :
    t = t ![0, 1] ![0, 1] • dd1 + t ![0, 1] ![1, 0] • dd2 := by
  have q1 : t ![2, 1] ![2, 1] - t ![0, 1] ![0, 1] = 0 := by
    have h := kept_unit ht (a := 0) (b := 2) (by decide) ![0, 1] ![2, 1]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q2 : t ![2, 0] ![2, 0] - t ![2, 1] ![2, 1] = 0 := by
    have h := kept_unit ht (a := 1) (b := 0) (by decide) ![2, 1] ![2, 0]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q3 : t ![1, 0] ![1, 0] - t ![2, 0] ![2, 0] = 0 := by
    have h := kept_unit ht (a := 2) (b := 1) (by decide) ![2, 0] ![1, 0]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q4 : t ![1, 2] ![1, 2] - t ![1, 0] ![1, 0] = 0 := by
    have h := kept_unit ht (a := 0) (b := 2) (by decide) ![1, 0] ![1, 2]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q5 : t ![0, 2] ![0, 2] - t ![1, 2] ![1, 2] = 0 := by
    have h := kept_unit ht (a := 1) (b := 0) (by decide) ![1, 2] ![0, 2]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q6 : t ![2, 1] ![1, 2] - t ![0, 1] ![1, 0] = 0 := by
    have h := kept_unit ht (a := 0) (b := 2) (by decide) ![0, 1] ![1, 2]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q7 : t ![2, 0] ![0, 2] - t ![2, 1] ![1, 2] = 0 := by
    have h := kept_unit ht (a := 1) (b := 0) (by decide) ![2, 1] ![0, 2]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q8 : t ![1, 0] ![0, 1] - t ![2, 0] ![0, 2] = 0 := by
    have h := kept_unit ht (a := 2) (b := 1) (by decide) ![2, 0] ![0, 1]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q9 : t ![1, 2] ![2, 1] - t ![1, 0] ![0, 1] = 0 := by
    have h := kept_unit ht (a := 0) (b := 2) (by decide) ![1, 0] ![2, 1]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q10 : t ![0, 2] ![2, 0] - t ![1, 2] ![2, 1] = 0 := by
    have h := kept_unit ht (a := 1) (b := 0) (by decide) ![1, 2] ![2, 0]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q11 : t ![1, 0] ![0, 1] + t ![0, 1] ![0, 1] - t ![0, 0] ![0, 0] = 0 := by
    have h := kept_unit ht (a := 0) (b := 1) (by decide) ![0, 0] ![0, 1]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q12 : t ![0, 1] ![1, 0] + t ![1, 0] ![1, 0] - t ![1, 1] ![1, 1] = 0 := by
    have h := kept_unit ht (a := 1) (b := 0) (by decide) ![1, 1] ![1, 0]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have q13 : t ![0, 2] ![2, 0] + t ![2, 0] ![2, 0] - t ![2, 2] ![2, 2] = 0 := by
    have h := kept_unit ht (a := 2) (b := 0) (by decide) ![2, 2] ![2, 0]
    rw [act_two_two] at h
    simp [unit, Fin.sum_univ_three] at h
    first | linear_combination h | linear_combination -h
  have a21 : t ![2, 1] ![2, 1] = t ![0, 1] ![0, 1] := by linear_combination q1
  have a20 : t ![2, 0] ![2, 0] = t ![0, 1] ![0, 1] := by linear_combination q2 + q1
  have a10 : t ![1, 0] ![1, 0] = t ![0, 1] ![0, 1] := by linear_combination q3 + q2 + q1
  have a12 : t ![1, 2] ![1, 2] = t ![0, 1] ![0, 1] := by linear_combination q4 + q3 + q2 + q1
  have a02 : t ![0, 2] ![0, 2] = t ![0, 1] ![0, 1] := by linear_combination q5 + q4 + q3 + q2 + q1
  have b21 : t ![2, 1] ![1, 2] = t ![0, 1] ![1, 0] := by linear_combination q6
  have b20 : t ![2, 0] ![0, 2] = t ![0, 1] ![1, 0] := by linear_combination q7 + q6
  have b10 : t ![1, 0] ![0, 1] = t ![0, 1] ![1, 0] := by linear_combination q8 + q7 + q6
  have b12 : t ![1, 2] ![2, 1] = t ![0, 1] ![1, 0] := by linear_combination q9 + q8 + q7 + q6
  have b02 : t ![0, 2] ![2, 0] = t ![0, 1] ![1, 0] := by linear_combination q10 + q9 + q8 + q7 + q6
  have d0 : t ![0, 0] ![0, 0] = t ![0, 1] ![0, 1] + t ![0, 1] ![1, 0] := by
    linear_combination -q11 + b10
  have d1 : t ![1, 1] ![1, 1] = t ![0, 1] ![0, 1] + t ![0, 1] ![1, 0] := by
    linear_combination -q12 + a10
  have d2 : t ![2, 2] ![2, 2] = t ![0, 1] ![0, 1] + t ![0, 1] ![1, 0] := by
    linear_combination -q13 + b02 + a20
  funext I J
  rw [eq_vec_two I, eq_vec_two J]
  generalize I 0 = i
  generalize I 1 = j
  generalize J 0 = k
  generalize J 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [dd1, dd2, a21, a20, a10, a12, a02, b21, b20, b10, b12, b02, d0, d1, d2] <;>
    first
      | (refine kept_weight ht ![1, -1, 0] (by norm_num) _ _ ?_; norm_num [Fin.sum_univ_two]; done)
      | (refine kept_weight ht ![0, 1, -1] (by norm_num) _ _ ?_; norm_num [Fin.sum_univ_two]; done)

theorem range_pair {α : Type*} (x y : α) : Set.range ![x, y] = {x, y} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem dd_independent : LinearIndependent ℂ ![dd1, dd2] := by
  rw [LinearIndependent.pair_iff]
  intro s u h
  have h1 := congrFun (congrFun h ![0, 1]) ![0, 1]
  have h2 := congrFun (congrFun h ![0, 1]) ![1, 0]
  simp [dd1, dd2] at h1 h2
  exact ⟨h1, h2⟩

/-- **TWO ENDS AND TWO PARTNERS: the kept tensors are exactly the combinations of `δ_ik δ_jl` and
`δ_il δ_jk`.** -/
theorem kept_two_two : kept 2 2 = Submodule.span ℂ {dd1, dd2} := by
  apply le_antisymm
  · intro t ht
    rw [kept_two_two_eq (mem_kept.1 ht)]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · simp
    · simp
  · rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact dd1_kept
    · exact dd2_kept

theorem finrank_kept_two_two : Module.finrank ℂ (kept 2 2) = 2 := by
  rw [kept_two_two, ← range_pair, finrank_span_eq_card dd_independent, Fintype.card_fin]

/-- **The table of the kept tensors of up to four ends**: the dimensions `0` on one end, on two like ends,
on two like ends and a partner, on four like ends, on three like ends and a partner; `1` on an end and its
partner, on three like ends, on three partners; `2` on two ends and two partners. -/
theorem finrank_kept_table :
    Module.finrank ℂ (kept 1 0) = 0 ∧ Module.finrank ℂ (kept 0 1) = 0 ∧
      Module.finrank ℂ (kept 2 0) = 0 ∧ Module.finrank ℂ (kept 0 2) = 0 ∧
      Module.finrank ℂ (kept 1 1) = 1 ∧ Module.finrank ℂ (kept 3 0) = 1 ∧
      Module.finrank ℂ (kept 0 3) = 1 ∧ Module.finrank ℂ (kept 2 1) = 0 ∧
      Module.finrank ℂ (kept 4 0) = 0 ∧ Module.finrank ℂ (kept 3 1) = 0 ∧
      Module.finrank ℂ (kept 2 2) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, finrank_kept_one_one, finrank_kept_three_zero, finrank_kept_zero_three, ?_, ?_,
    ?_, finrank_kept_two_two⟩
  · rw [kept_one_zero]; exact finrank_bot ℂ _
  · rw [kept_zero_one]; exact finrank_bot ℂ _
  · rw [kept_two_zero]; exact finrank_bot ℂ _
  · rw [kept_zero_two]; exact finrank_bot ℂ _
  · rw [kept_two_one]; exact finrank_bot ℂ _
  · rw [kept_four_zero]; exact finrank_bot ℂ _
  · rw [kept_three_one]; exact finrank_bot ℂ _

/-! ## 7. The real form: the mixings themselves -/

/-- A mixing of the three lines: a traceless anti-Hermitian matrix of order three. -/
def IsMixing (X : Matrix (Fin 3) (Fin 3) ℂ) : Prop := Xᴴ = -X ∧ X.trace = 0

theorem mixing_re (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X.trace = 0) :
    IsMixing ((1 / 2 : ℂ) • (X - Xᴴ)) := by
  constructor
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      star_div₀, star_one, star_ofNat, ← smul_neg, neg_sub]
  · rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, hX, star_zero, sub_zero,
      smul_zero]

theorem mixing_im (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X.trace = 0) :
    IsMixing ((-Complex.I / 2) • (X + Xᴴ)) := by
  constructor
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have hs : star (-Complex.I / 2) = -(-Complex.I / 2) := by
      rw [star_div₀, star_neg, star_ofNat, Complex.star_def, Complex.conj_I]
      ring
    rw [hs, neg_smul, add_comm Xᴴ X]
  · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, hX, star_zero, add_zero,
      smul_zero]

/-- **THE REAL FORM: a tensor is kept by every traceless matrix exactly when it is kept by every
traceless anti-Hermitian one**, since these span the traceless matrices over `ℂ`:
`X = ½(X - Xᴴ) + i · (-i/2)(X + Xᴴ)`. -/
theorem isKept_iff_mixing {t : Tensor p q} :
    IsKept t ↔ ∀ X : Matrix (Fin 3) (Fin 3) ℂ, IsMixing X → act X t = 0 := by
  constructor
  · intro h X hX
    exact h X hX.2
  · intro h X hX
    have e : X = (1 / 2 : ℂ) • (X - Xᴴ) + Complex.I • ((-Complex.I / 2) • (X + Xᴴ)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination (X i j + Xᴴ i j) / 2 * Complex.I_sq
    rw [e, act_add_left, act_smul_left Complex.I, h _ (mixing_re X hX), h _ (mixing_im X hX), smul_zero,
      add_zero]

/-! ## 8. The join to the library: the eight mixings of the three lines, the projector on the singlet -/

/-- The three line states that a source does not record, among the five lines of `Markings`
(`h = 0`, `k = 1` recorded; `C = {2, 3, 4}`). -/
def lineC : Fin 3 → Fin 5 := ![2, 3, 4]

/-- A matrix of order three placed on the three line states, zero on the two recorded lines. -/
def extendC (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, X 0 0, X 0 1, X 0 2;
     0, 0, X 1 0, X 1 1, X 1 2;
     0, 0, X 2 0, X 2 1, X 2 2]

theorem submatrix_extendC (X : Matrix (Fin 3) (Fin 3) ℂ) : (extendC X).submatrix lineC lineC = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [extendC, lineC]

theorem extendC_conjTranspose (X : Matrix (Fin 3) (Fin 3) ℂ) : (extendC X)ᴴ = extendC Xᴴ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [extendC, Matrix.conjTranspose_apply]

theorem extendC_neg (X : Matrix (Fin 3) (Fin 3) ℂ) : extendC (-X) = -extendC X := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [extendC]

/-- **The eight mixings of the three lines** (`Markings.R3`, the anti-Hermitian traceless matrices on the
five line states that vanish on the two recorded lines) **are the traceless anti-Hermitian matrices of
order three, placed on the three line states.** -/
theorem mem_R3_iff (Z : Matrix (Fin 5) (Fin 5) ℂ) :
    Z ∈ Markings.R3 ↔ ∃ X : Matrix (Fin 3) (Fin 3) ℂ, IsMixing X ∧ Z = extendC X := by
  rw [← Markings.R3_eq]
  constructor
  · rintro ⟨⟨⟨hH, htr, hblk⟩, h0⟩, h1⟩
    have z02 : Z 0 2 = 0 := hblk 0 2 (by decide)
    have z03 : Z 0 3 = 0 := hblk 0 3 (by decide)
    have z04 : Z 0 4 = 0 := hblk 0 4 (by decide)
    have z12 : Z 1 2 = 0 := hblk 1 2 (by decide)
    have z13 : Z 1 3 = 0 := hblk 1 3 (by decide)
    have z14 : Z 1 4 = 0 := hblk 1 4 (by decide)
    refine ⟨Z.submatrix lineC lineC, ⟨?_, ?_⟩, ?_⟩
    · ext i j
      have e := congrFun (congrFun hH (lineC i)) (lineC j)
      simpa [Matrix.conjTranspose_apply] using e
    · have e : Z 0 0 + Z 1 1 + Z 2 2 + Z 3 3 + Z 4 4 = 0 := by
        simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_five] using htr
      rw [Matrix.trace_fin_three]
      simp only [Matrix.submatrix_apply, lineC, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [h0 0, h1 1] at e
      linear_combination e
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [extendC, lineC, h0, h1, z02, z03, z04, z12, z13, z14]
  · rintro ⟨X, ⟨hH, htr⟩, rfl⟩
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [extendC_conjTranspose, hH, extendC_neg]
    · rw [Matrix.trace_fin_three] at htr
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five]
      simp [extendC]
      linear_combination htr
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [extendC]
    · intro a
      fin_cases a <;> simp [extendC]
    · intro a
      fin_cases a <;> simp [extendC]

/-- **On the three line states a mixing acts by its block**, and it annihilates the two recorded lines. -/
theorem extendC_mulVec (X : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) (x y : ℂ) :
    extendC X *ᵥ ![x, y, v 0, v 1, v 2] = ![0, 0, (X *ᵥ v) 0, (X *ᵥ v) 1, (X *ᵥ v) 2] := by
  ext a
  fin_cases a <;> simp [extendC, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three]

/-- **Kept by the eight mixings of the library**: a tensor on the three line states is kept exactly when
the restrictions of all the mixings of `Markings.R3` annihilate it. -/
theorem isKept_iff_R3 {t : Tensor p q} :
    IsKept t ↔ ∀ Z ∈ Markings.R3, act (Z.submatrix lineC lineC) t = 0 := by
  rw [isKept_iff_mixing]
  constructor
  · intro h Z hZ
    obtain ⟨X, hX, rfl⟩ := (mem_R3_iff Z).1 hZ
    rw [submatrix_extendC]
    exact h X hX
  · intro h X hX
    have e := h (extendC X) ((mem_R3_iff _).2 ⟨X, hX, rfl⟩)
    rwa [submatrix_extendC] at e

/-- A tensor of an end and its partner read as a vector on the pairs of indices, as in `Recurrence` and
`Transport` (the first index in `V`, the second in `V̄`). -/
def ofPairVector (v : Fin 3 × Fin 3 → ℂ) : Tensor 1 1 := fun I J => v (I 0, J 0)

theorem singletProj_mulVec (v : Fin 3 × Fin 3 → ℂ) (i l : Fin 3) :
    (Recurrence.singletProj *ᵥ v) (i, l) =
      if i = l then (v (0, 0) + v (1, 1) + v (2, 2)) / 3 else 0 := by
  simp only [Matrix.mulVec, dotProduct, Recurrence.singletProj, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three]
  by_cases h : i = l
  · simp [h] <;> ring
  · simp [h]

/-- **The fixed vectors of the projector on the singlet of `Recurrence` are exactly the kept tensors of
an end and its partner.** -/
theorem singletProj_fixed_iff (v : Fin 3 × Fin 3 → ℂ) :
    Recurrence.singletProj *ᵥ v = v ↔ IsKept (ofPairVector v) := by
  constructor
  · intro hv
    have e : ofPairVector v = ((v (0, 0) + v (1, 1) + v (2, 2)) / 3) • delta := by
      funext I J
      have h := congrFun hv (I 0, J 0)
      rw [singletProj_mulVec] at h
      simp only [ofPairVector, Pi.smul_apply, smul_eq_mul, delta]
      rw [← h]
      by_cases hc : I 0 = J 0 <;> simp [hc]
    rw [e]
    exact mem_kept.1 ((kept 1 1).smul_mem _ (mem_kept.2 delta_kept))
  · intro hk
    have e := kept_one_one_eq hk
    have hv : ∀ j m, v (j, m) = v (0, 0) * (if j = m then 1 else 0) := by
      intro j m
      have h := congrFun (congrFun e ![j]) ![m]
      simpa [ofPairVector, delta] using h
    funext pr
    obtain ⟨i, l⟩ := pr
    rw [singletProj_mulVec, hv i l, hv 1 1, hv 2 2]
    by_cases hc : i = l <;> simp [hc] <;> ring

/-- **The kept `δ` spans the range of the projector on the singlet of `Recurrence`.** -/
theorem mem_range_singletProj_iff (v : Fin 3 × Fin 3 → ℂ) :
    v ∈ LinearMap.range (Matrix.mulVecLin Recurrence.singletProj) ↔ IsKept (ofPairVector v) := by
  rw [← singletProj_fixed_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Recurrence.singletProj_idem]
  · intro h
    exact ⟨v, by rw [Matrix.mulVecLin_apply, h]⟩

/-- **The kept `δ` is the eigenspace of the colour contraction `K = Σ_a t_a ⊗ (-t_aᵀ)` of `Recurrence`
for the value `-4/3`** (by `Recurrence.colourContraction_eq`, `K = (1/6) 1 - (3/2) P₁`). -/
theorem colourContraction_kept_iff (v : Fin 3 × Fin 3 → ℂ) :
    Recurrence.colourContraction *ᵥ v = (-(4 / 3) : ℂ) • v ↔ IsKept (ofPairVector v) := by
  rw [← singletProj_fixed_iff, Recurrence.colourContraction_eq, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    funext pr
    have e := congrFun h pr
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
    linear_combination (-(2 / 3) : ℂ) * e
  · intro h
    rw [h]
    funext pr
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The singlet of `Transport` is the kept `δ` divided by `√3`.** -/
theorem singlet_eq : ofPairVector Transport.singlet = ((Real.sqrt 3 : ℂ))⁻¹ • delta := by
  funext I J
  simp [ofPairVector, Transport.singlet, Transport.pairVec, delta]

/-- **The kept tensors of an end and its partner are the line of the singlet of `Transport`**, whose
return probability is `Transport.singletProb`. -/
theorem kept_one_one_singlet : kept 1 1 = Submodule.span ℂ {ofPairVector Transport.singlet} := by
  have hs : ((Real.sqrt 3 : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
  rw [kept_one_one, singlet_eq, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs)]

/-- **The projector on the singlet of `Recurrence` is `|1⟩⟨1|` with the singlet of `Transport`**: the two
chapters use the same projector, whose range is the line of the kept `δ`. -/
theorem singletProj_eq_singlet :
    Recurrence.singletProj = Matrix.vecMulVec Transport.singlet (star Transport.singlet) := by
  have h3 : ((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹ = 1 / 3 := by
    rw [← mul_inv, Transport.sqrt3_mul_self, one_div]
  have hs : star ((Real.sqrt 3 : ℂ))⁻¹ = ((Real.sqrt 3 : ℂ))⁻¹ := by
    rw [star_inv₀, Transport.star_ofReal']
  ext p q
  simp only [Recurrence.singletProj, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Transport.singlet, Transport.pairVec, Pi.smul_apply, smul_eq_mul, star_mul', hs]
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq, h3]

/-! ## 9. Doublets: the two states of one side of a line and their rotations -/

/-- The three Pauli matrices `σ_a`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- A state of two doublets. -/
abbrev Two : Type := Fin 2 → Fin 2 → ℂ

/-- A state of three doublets. -/
abbrev Three : Type := Fin 2 → Fin 2 → Fin 2 → ℂ

/-- The pair sum on two doublets, `Σ₂ = Σ_a σ_a ⊗ σ_a`. -/
def pairSum2 (ψ : Two) : Two := fun i j => ∑ a, ∑ k, ∑ l, pauli a i k * pauli a j l * ψ k l

/-- The rotation `σ_a ⊗ 1 + 1 ⊗ σ_a` of two doublets. -/
def rot2 (a : Fin 3) (ψ : Two) : Two := fun i j => ∑ k, pauli a i k * ψ k j + ∑ l, pauli a j l * ψ i l

/-- The pair sum on three doublets, `Σ₃ = Σ_{i<j} Σ_a σ_a^{(i)} σ_a^{(j)}`. -/
def pairSum3 (ψ : Three) : Three := fun i j k =>
  ∑ a, ((∑ i', ∑ j', pauli a i i' * pauli a j j' * ψ i' j' k) +
    (∑ i', ∑ k', pauli a i i' * pauli a k k' * ψ i' j k') +
    (∑ j', ∑ k', pauli a j j' * pauli a k k' * ψ i j' k'))

/-- The rotation `σ_a ⊗ 1 ⊗ 1 + 1 ⊗ σ_a ⊗ 1 + 1 ⊗ 1 ⊗ σ_a` of three doublets. -/
def rot3 (a : Fin 3) (ψ : Three) : Three := fun i j k =>
  ∑ i', pauli a i i' * ψ i' j k + ∑ j', pauli a j j' * ψ i j' k + ∑ k', pauli a k k' * ψ i j k'

/-- **`Σ₂ = 2 P - 1`**, `P` the exchange of the two doublets. -/
theorem pairSum2_eq (ψ : Two) : pairSum2 ψ = fun i j => 2 * ψ j i - ψ i j := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairSum2, pauli, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    first
      | ring1
      | (simp only [Complex.I_sq, Complex.I_mul_I]; ring1)
      | (ring_nf; simp only [Complex.I_sq]; ring1)

/-- **The spectrum of `Σ₂`**: `Σ₂² = 3 - 2 Σ₂`, that is `(Σ₂ + 3)(Σ₂ - 1) = 0`. -/
theorem pairSum2_sq (ψ : Two) :
    pairSum2 (pairSum2 ψ) = fun i j => 3 * ψ i j - 2 * pairSum2 ψ i j := by
  funext i j
  simp only [pairSum2_eq]
  ring

/-- The states of two doublets on which `Σ₂` has the value `μ`. -/
def eigen2 (μ : ℂ) : Submodule ℂ Two where
  carrier := {ψ | pairSum2 ψ = μ • ψ}
  add_mem' := by
    intro ψ φ hψ hφ
    have hψ' : pairSum2 ψ = μ • ψ := hψ
    have hφ' : pairSum2 φ = μ • φ := hφ
    show pairSum2 (ψ + φ) = μ • (ψ + φ)
    rw [pairSum2_eq] at hψ' hφ' ⊢
    funext i j
    have e1 := congrFun (congrFun hψ' i) j
    have e2 := congrFun (congrFun hφ' i) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
    linear_combination e1 + e2
  zero_mem' := by
    show pairSum2 0 = μ • (0 : Two)
    rw [pairSum2_eq]
    funext i j
    simp
  smul_mem' := by
    intro c ψ hψ
    have hψ' : pairSum2 ψ = μ • ψ := hψ
    show pairSum2 (c • ψ) = μ • (c • ψ)
    rw [pairSum2_eq] at hψ' ⊢
    funext i j
    have e1 := congrFun (congrFun hψ' i) j
    simp only [Pi.smul_apply, smul_eq_mul] at e1 ⊢
    linear_combination c * e1

/-- The singlet of two doublets, `|01⟩ - |10⟩`. -/
def singlet2 : Two := ![![0, 1], ![-1, 0]]

theorem singlet2_ne_zero : singlet2 ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [singlet2] at this

theorem mem_eigen2_neg3 (ψ : Two) : ψ ∈ eigen2 (-3) ↔ ψ = ψ 0 1 • singlet2 := by
  show pairSum2 ψ = (-3 : ℂ) • ψ ↔ _
  rw [pairSum2_eq]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    simp only [Pi.smul_apply, smul_eq_mul] at h00 h01 h11
    have f00 : ψ 0 0 = 0 := by linear_combination (1 / 4 : ℂ) * h00
    have f11 : ψ 1 1 = 0 := by linear_combination (1 / 4 : ℂ) * h11
    have f10 : ψ 1 0 = -ψ 0 1 := by linear_combination (1 / 2 : ℂ) * h01
    funext i j
    fin_cases i <;> fin_cases j <;> simp [singlet2, f00, f11, f10]
  · intro h
    rw [h]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [singlet2] <;> ring1

/-- **On two doublets `Σ₂` has the value `-3` on the line of the singlet.** -/
theorem eigen2_neg3 : eigen2 (-3) = Submodule.span ℂ {singlet2} := by
  ext ψ
  rw [mem_eigen2_neg3, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨ψ 0 1, h.symm⟩
  · rintro ⟨c, rfl⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [singlet2]

theorem finrank_eigen2_neg3 : Module.finrank ℂ (eigen2 (-3)) = 1 := by
  rw [eigen2_neg3]
  exact finrank_span_singleton singlet2_ne_zero

/-- The symmetric states of two doublets: `|00⟩`, `|11⟩`, `|01⟩ + |10⟩`. -/
def triplet2 : Fin 3 → Two := ![![![1, 0], ![0, 0]], ![![0, 0], ![0, 1]], ![![0, 1], ![1, 0]]]

theorem triplet2_independent : LinearIndependent ℂ triplet2 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h00 := congrFun (congrFun hg 0) 0
  have h11 := congrFun (congrFun hg 1) 1
  have h01 := congrFun (congrFun hg 0) 1
  simp [Finset.sum_apply, Fin.sum_univ_three, triplet2] at h00 h11 h01
  intro m
  fin_cases m
  · simpa using h00
  · simpa using h11
  · simpa using h01

/-- **On two doublets `Σ₂` has the value `+1` on the three symmetric states.** -/
theorem eigen2_one : eigen2 1 = Submodule.span ℂ (Set.range triplet2) := by
  apply le_antisymm
  · intro ψ hψ
    have h : pairSum2 ψ = (1 : ℂ) • ψ := hψ
    rw [pairSum2_eq] at h
    have h10 := congrFun (congrFun h 1) 0
    simp only [Pi.smul_apply, smul_eq_mul] at h10
    have f10 : ψ 1 0 = ψ 0 1 := by linear_combination (-1 / 2 : ℂ) * h10
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![ψ 0 0, ψ 1 1, ψ 0 1], ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [Finset.sum_apply, Fin.sum_univ_three, triplet2, f10]
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro m
    show pairSum2 (triplet2 m) = (1 : ℂ) • triplet2 m
    rw [pairSum2_eq]
    funext i j
    fin_cases m <;> fin_cases i <;> fin_cases j <;> norm_num [triplet2]

theorem finrank_eigen2_one : Module.finrank ℂ (eigen2 1) = 3 := by
  rw [eigen2_one, finrank_span_eq_card triplet2_independent, Fintype.card_fin]

/-- **TWO DOUBLETS: the tensors kept by every rotation are the singlet, the space where `Σ₂ = -3`.** -/
theorem rot2_kept_iff (ψ : Two) : (∀ a, rot2 a ψ = 0) ↔ ψ ∈ eigen2 (-3) := by
  rw [mem_eigen2_neg3]
  constructor
  · intro h
    have z00 := congrFun (congrFun (h 2) 0) 0
    have z11 := congrFun (congrFun (h 2) 1) 1
    have x00 := congrFun (congrFun (h 0) 0) 0
    simp [rot2, pauli, Fin.sum_univ_two] at z00 z11 x00
    have f00 : ψ 0 0 = 0 := by
      first
        | linear_combination z00
        | linear_combination (1 / 2 : ℂ) * z00
        | linear_combination (-1 / 2 : ℂ) * z00
    have f11 : ψ 1 1 = 0 := by
      first
        | linear_combination z11
        | linear_combination (1 / 2 : ℂ) * z11
        | linear_combination (-1 / 2 : ℂ) * z11
        | linear_combination (-1 : ℂ) * z11
    have f10 : ψ 1 0 = -ψ 0 1 := by
      first
        | linear_combination x00
        | linear_combination (-1 : ℂ) * x00
    funext i j
    fin_cases i <;> fin_cases j <;> simp [singlet2, f00, f11, f10]
  · intro h a
    rw [h]
    funext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [rot2, pauli, singlet2, Fin.sum_univ_two] <;> ring1

/-- **`Σ₃ = 2 (P₁₂ + P₁₃ + P₂₃) - 3`**, the `P` the exchanges of two of the three doublets. -/
theorem pairSum3_eq (ψ : Three) :
    pairSum3 ψ = fun i j k => 2 * (ψ j i k + ψ k j i + ψ i k j) - 3 * ψ i j k := by
  funext i j k
  have e1 := congrFun (congrFun (pairSum2_eq (fun i' j' => ψ i' j' k)) i) j
  have e2 := congrFun (congrFun (pairSum2_eq (fun i' k' => ψ i' j k')) i) k
  have e3 := congrFun (congrFun (pairSum2_eq (fun j' k' => ψ i j' k')) j) k
  simp only [pairSum2] at e1 e2 e3
  simp only [pairSum3, Finset.sum_add_distrib, e1, e2, e3]
  ring

/-- **The spectrum of `Σ₃`**: `Σ₃² = 9`. -/
theorem pairSum3_sq (ψ : Three) : pairSum3 (pairSum3 ψ) = (9 : ℂ) • ψ := by
  funext i j k
  simp only [pairSum3_eq, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> ring1

/-- The states of three doublets on which `Σ₃` has the value `μ`. -/
def eigen3 (μ : ℂ) : Submodule ℂ Three where
  carrier := {ψ | pairSum3 ψ = μ • ψ}
  add_mem' := by
    intro ψ φ hψ hφ
    have hψ' : pairSum3 ψ = μ • ψ := hψ
    have hφ' : pairSum3 φ = μ • φ := hφ
    show pairSum3 (ψ + φ) = μ • (ψ + φ)
    rw [pairSum3_eq] at hψ' hφ' ⊢
    funext i j k
    have e1 := congrFun (congrFun (congrFun hψ' i) j) k
    have e2 := congrFun (congrFun (congrFun hφ' i) j) k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
    linear_combination e1 + e2
  zero_mem' := by
    show pairSum3 0 = μ • (0 : Three)
    rw [pairSum3_eq]
    funext i j k
    simp
  smul_mem' := by
    intro c ψ hψ
    have hψ' : pairSum3 ψ = μ • ψ := hψ
    show pairSum3 (c • ψ) = μ • (c • ψ)
    rw [pairSum3_eq] at hψ' ⊢
    funext i j k
    have e1 := congrFun (congrFun (congrFun hψ' i) j) k
    simp only [Pi.smul_apply, smul_eq_mul] at e1 ⊢
    linear_combination c * e1

/-- The basis state `|x y z⟩` of three doublets. -/
def ket3 (x y z : Fin 2) : Three := fun i j k => if i = x ∧ j = y ∧ k = z then 1 else 0

/-- The quartet: the symmetric states of three doublets. -/
def quartet : Fin 4 → Three :=
  ![ket3 0 0 0, ket3 0 0 1 + ket3 0 1 0 + ket3 1 0 0, ket3 0 1 1 + ket3 1 0 1 + ket3 1 1 0, ket3 1 1 1]

/-- The two doublets among three doublets: a basis of the states on which `Σ₃ = -3`. -/
def doublets3 : Fin 4 → Three :=
  ![ket3 0 0 1 - ket3 0 1 0, ket3 0 0 1 - ket3 1 0 0, ket3 0 1 1 - ket3 1 0 1, ket3 0 1 1 - ket3 1 1 0]

theorem quartet_independent : LinearIndependent ℂ quartet := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun (congrFun (congrFun hg 0) 0) 0
  have h1 := congrFun (congrFun (congrFun hg 0) 0) 1
  have h2 := congrFun (congrFun (congrFun hg 0) 1) 1
  have h3 := congrFun (congrFun (congrFun hg 1) 1) 1
  simp [Finset.sum_apply, Fin.sum_univ_four, quartet, ket3] at h0 h1 h2 h3
  intro m
  fin_cases m
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3

theorem doublets3_independent : LinearIndependent ℂ doublets3 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun (congrFun (congrFun hg 0) 1) 0
  have h1 := congrFun (congrFun (congrFun hg 1) 0) 0
  have h2 := congrFun (congrFun (congrFun hg 1) 0) 1
  have h3 := congrFun (congrFun (congrFun hg 1) 1) 0
  simp [Finset.sum_apply, Fin.sum_univ_four, doublets3, ket3] at h0 h1 h2 h3
  intro m
  fin_cases m
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3

/-- **On three doublets `Σ₃` has the value `+3` on the quartet.** -/
theorem eigen3_three : eigen3 3 = Submodule.span ℂ (Set.range quartet) := by
  apply le_antisymm
  · intro ψ hψ
    have h : pairSum3 ψ = (3 : ℂ) • ψ := hψ
    rw [pairSum3_eq] at h
    have e001 := congrFun (congrFun (congrFun h 0) 0) 1
    have e010 := congrFun (congrFun (congrFun h 0) 1) 0
    have e100 := congrFun (congrFun (congrFun h 1) 0) 0
    have e011 := congrFun (congrFun (congrFun h 0) 1) 1
    have e101 := congrFun (congrFun (congrFun h 1) 0) 1
    have e110 := congrFun (congrFun (congrFun h 1) 1) 0
    simp only [Pi.smul_apply, smul_eq_mul] at e001 e010 e100 e011 e101 e110
    have f010 : ψ 0 1 0 = ψ 0 0 1 := by linear_combination (1 / 6 : ℂ) * (e001 - e010)
    have f100 : ψ 1 0 0 = ψ 0 0 1 := by linear_combination (1 / 6 : ℂ) * (e001 - e100)
    have f101 : ψ 1 0 1 = ψ 0 1 1 := by linear_combination (1 / 6 : ℂ) * (e011 - e101)
    have f110 : ψ 1 1 0 = ψ 0 1 1 := by linear_combination (1 / 6 : ℂ) * (e011 - e110)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![ψ 0 0 0, ψ 0 0 1, ψ 0 1 1, ψ 1 1 1], ?_⟩
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Finset.sum_apply, Fin.sum_univ_four, quartet, ket3, f010, f100, f101, f110]
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro m
    show pairSum3 (quartet m) = (3 : ℂ) • quartet m
    rw [pairSum3_eq]
    funext i j k
    fin_cases m <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [quartet, ket3]

/-- **On three doublets `Σ₃` has the value `-3` on the two doublets.** -/
theorem eigen3_neg3 : eigen3 (-3) = Submodule.span ℂ (Set.range doublets3) := by
  apply le_antisymm
  · intro ψ hψ
    have h : pairSum3 ψ = (-3 : ℂ) • ψ := hψ
    rw [pairSum3_eq] at h
    have e000 := congrFun (congrFun (congrFun h 0) 0) 0
    have e111 := congrFun (congrFun (congrFun h 1) 1) 1
    have e001 := congrFun (congrFun (congrFun h 0) 0) 1
    have e011 := congrFun (congrFun (congrFun h 0) 1) 1
    simp only [Pi.smul_apply, smul_eq_mul] at e000 e111 e001 e011
    have f000 : ψ 0 0 0 = 0 := by linear_combination (1 / 6 : ℂ) * e000
    have f111 : ψ 1 1 1 = 0 := by linear_combination (1 / 6 : ℂ) * e111
    have f001 : ψ 0 0 1 = -ψ 0 1 0 - ψ 1 0 0 := by linear_combination (1 / 2 : ℂ) * e001
    have f011 : ψ 0 1 1 = -ψ 1 0 1 - ψ 1 1 0 := by linear_combination (1 / 2 : ℂ) * e011
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![-ψ 0 1 0, -ψ 1 0 0, -ψ 1 0 1, -ψ 1 1 0], ?_⟩
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Finset.sum_apply, Fin.sum_univ_four, doublets3, ket3, f000, f111, f001, f011] <;> ring1
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro m
    show pairSum3 (doublets3 m) = (-3 : ℂ) • doublets3 m
    rw [pairSum3_eq]
    funext i j k
    fin_cases m <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [doublets3, ket3]

theorem finrank_eigen3_three : Module.finrank ℂ (eigen3 3) = 4 := by
  rw [eigen3_three, finrank_span_eq_card quartet_independent, Fintype.card_fin]

theorem finrank_eigen3_neg3 : Module.finrank ℂ (eigen3 (-3)) = 4 := by
  rw [eigen3_neg3, finrank_span_eq_card doublets3_independent, Fintype.card_fin]

/-- **THREE DOUBLETS: no nonzero tensor is kept by every rotation**; already the third rotation multiplies
`|i j k⟩` by `±1` or `±3`. -/
theorem rot3_kept (ψ : Three) (h : ∀ a, rot3 a ψ = 0) : ψ = 0 := by
  funext i j k
  have hz := congrFun (congrFun (congrFun (h 2) i) j) k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rot3, pauli, Fin.sum_univ_two] at hz ⊢ <;>
    first
      | linear_combination hz
      | linear_combination (1 / 3 : ℂ) * hz
      | linear_combination (-1 : ℂ) * hz
      | linear_combination (-1 / 3 : ℂ) * hz
      | linear_combination (1 / 2 : ℂ) * hz
      | linear_combination (-1 / 2 : ℂ) * hz

/-- **The types of two and of three doublets**: `Σ₂` has the value `-3` on dimension one and `+1` on
dimension three; `Σ₃` has the value `+3` on dimension four and `-3` on dimension four. -/
theorem doublet_types :
    Module.finrank ℂ (eigen2 (-3)) = 1 ∧ Module.finrank ℂ (eigen2 1) = 3 ∧
      Module.finrank ℂ (eigen3 3) = 4 ∧ Module.finrank ℂ (eigen3 (-3)) = 4 :=
  ⟨finrank_eigen2_neg3, finrank_eigen2_one, finrank_eigen3_three, finrank_eigen3_neg3⟩

/-! ## 10. Occupations: the labels of two and of three ends -/

/-- **Two ends, an end and its partner, each with one of `n` labels, up to the exchange of the whole with
its conjugate**: the classes of the pairs (label of the end, label of the partner) under their exchange form
`Sym2 (Fin n)`, the unordered pairs with repetition; there are `n (n + 1)/2` of them. -/
theorem card_pairs (n : ℕ) : Fintype.card (Sym2 (Fin n)) = n * (n + 1) / 2 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- `21` classes for six labels, `15` for five. -/
theorem card_pairs_six_five : Fintype.card (Sym2 (Fin 6)) = 21 ∧ Fintype.card (Sym2 (Fin 5)) = 15 := by
  rw [card_pairs, card_pairs]
  norm_num

/-- The multisets of three labels: `56` of six labels, `35` of five. -/
theorem card_multisets : Fintype.card (Sym (Fin 6) 3) = 56 ∧ Fintype.card (Sym (Fin 5) 3) = 35 := by
  rw [Sym.card_sym_eq_choose, Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fin]
  decide

/-- A configuration of three like ends: for each end the state of its doublet and its label. -/
abbrev Config (n : ℕ) : Type := Fin 3 → Fin 2 × Fin n

/-- A state of three like ends, each with a doublet and a label. -/
abbrev Ends (n : ℕ) : Type := Config n → ℂ

/-- The labels of the configuration `e` are a rearrangement of `x₀`, that is, they have the multiset of
labels of `x₀`: the ends can be ordered, by `ρ`, so that they carry the labels `x₀`. -/
def HasLabels {n : ℕ} (x₀ : Fin 3 → Fin n) (e : Config n) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 3), ∀ r, (e (ρ r)).2 = x₀ r

/-- A state with the labels of `x₀` that every exchange of two ends leaves unchanged. -/
def IsLabelled {n : ℕ} (x₀ : Fin 3 → Fin n) (ψ : Ends n) : Prop :=
  (∀ r s : Fin 3, ∀ e : Config n, ψ (e ∘ Equiv.swap r s) = ψ e) ∧ ∀ e, ¬ HasLabels x₀ e → ψ e = 0

/-- **The states of three like ends with the labels of `x₀`** (up to rearrangement) that every exchange of
two ends leaves unchanged. -/
def states {n : ℕ} (x₀ : Fin 3 → Fin n) : Submodule ℂ (Ends n) where
  carrier := {ψ | IsLabelled x₀ ψ}
  add_mem' := by
    intro ψ φ hψ hφ
    obtain ⟨hψ1, hψ2⟩ : IsLabelled x₀ ψ := hψ
    obtain ⟨hφ1, hφ2⟩ : IsLabelled x₀ φ := hφ
    show IsLabelled x₀ (ψ + φ)
    refine ⟨fun r s e => ?_, fun e he => ?_⟩
    · simp only [Pi.add_apply, hψ1 r s e, hφ1 r s e]
    · simp only [Pi.add_apply, hψ2 e he, hφ2 e he, add_zero]
  zero_mem' := by
    show IsLabelled x₀ 0
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' := by
    intro c ψ hψ
    obtain ⟨hψ1, hψ2⟩ : IsLabelled x₀ ψ := hψ
    show IsLabelled x₀ (c • ψ)
    refine ⟨fun r s e => ?_, fun e he => ?_⟩
    · simp only [Pi.smul_apply, hψ1 r s e]
    · simp only [Pi.smul_apply, hψ2 e he, smul_zero]

theorem mem_states {n : ℕ} {x₀ : Fin 3 → Fin n} {ψ : Ends n} : ψ ∈ states x₀ ↔ IsLabelled x₀ ψ :=
  Iff.rfl

/-- A state with these labels is unchanged by every rearrangement of the ends. -/
theorem states_perm {n : ℕ} {x₀ : Fin 3 → Fin n} {ψ : Ends n} (hψ : ψ ∈ states x₀)
    (σ : Equiv.Perm (Fin 3)) : ∀ e : Config n, ψ (e ∘ σ) = ψ e := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · intro e
    rfl
  · intro f x y _ ih e
    have h1 : e ∘ ⇑(Equiv.swap x y * f) = (e ∘ ⇑(Equiv.swap x y)) ∘ ⇑f := by
      funext r
      rfl
    rw [h1, ih, (mem_states.1 hψ).1 x y e]

theorem vec3_eta {α : Type*} (u : Fin 3 → α) : ![u 0, u 1, u 2] = u := by
  funext r
  fin_cases r <;> rfl

/-- The values of a state at the labels `x₀` in their order: a state of three doublets. -/
def restrict {n : ℕ} (x₀ : Fin 3 → Fin n) (ψ : Ends n) : Three :=
  fun i j k => ψ (fun r => (![i, j, k] r, x₀ r))

/-- The values at `x₀`, as a linear map. -/
def restrictL {n : ℕ} (x₀ : Fin 3 → Fin n) : Ends n →ₗ[ℂ] Three where
  toFun := restrict x₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_apply {n : ℕ} (x₀ : Fin 3 → Fin n) (ψ : Ends n) (u : Fin 3 → Fin 2) :
    restrict x₀ ψ (u 0) (u 1) (u 2) = ψ (fun r => (u r, x₀ r)) := by
  show ψ (fun r => (![u 0, u 1, u 2] r, x₀ r)) = _
  rw [vec3_eta u]

/-- The rearrangement `σ` of three doublets: `(σ·φ)(s) = φ(s ∘ σ)`. -/
def permute3 (σ : Equiv.Perm (Fin 3)) (φ : Three) : Three :=
  fun i j k => φ (![i, j, k] (σ 0)) (![i, j, k] (σ 1)) (![i, j, k] (σ 2))

theorem permute3_apply (σ : Equiv.Perm (Fin 3)) (φ : Three) (u : Fin 3 → Fin 2) :
    permute3 σ φ (u 0) (u 1) (u 2) = φ (u (σ 0)) (u (σ 1)) (u (σ 2)) := by
  show φ (![u 0, u 1, u 2] (σ 0)) (![u 0, u 1, u 2] (σ 1)) (![u 0, u 1, u 2] (σ 2)) = _
  rw [vec3_eta u]

theorem permute3_mul (τ σ : Equiv.Perm (Fin 3)) (φ : Three) :
    permute3 (τ * σ) φ = permute3 τ (permute3 σ φ) := by
  funext i j k
  exact (permute3_apply σ φ (fun r => ![i, j, k] (τ r))).symm

/-- The six rearrangements of three ends. -/
theorem perm3_cases : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨
    σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide

theorem perm_fix_two : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 → σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide

/-- **`Σ₃` commutes with every rearrangement of the three doublets.** -/
theorem pairSum3_permute3 (σ : Equiv.Perm (Fin 3)) (φ : Three) :
    pairSum3 (permute3 σ φ) = permute3 σ (pairSum3 φ) := by
  rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    funext i j k <;>
    simp [permute3, pairSum3_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;> ring1

/-- The states of three doublets that every rearrangement of the ends keeping the labels `x₀` leaves
unchanged. -/
def IsFixedBy {n : ℕ} (x₀ : Fin 3 → Fin n) (φ : Three) : Prop :=
  ∀ σ : Equiv.Perm (Fin 3), x₀ ∘ ⇑σ = x₀ → permute3 σ φ = φ

/-- The values that the states with the labels `x₀` can take at `x₀`. -/
def fixedBy {n : ℕ} (x₀ : Fin 3 → Fin n) : Submodule ℂ Three where
  carrier := {φ | IsFixedBy x₀ φ}
  add_mem' := by
    intro φ χ hφ hχ
    have hφ' : IsFixedBy x₀ φ := hφ
    have hχ' : IsFixedBy x₀ χ := hχ
    show IsFixedBy x₀ (φ + χ)
    intro σ hσ
    have h1 := hφ' σ hσ
    have h2 := hχ' σ hσ
    funext i j k
    have e1 := congrFun (congrFun (congrFun h1 i) j) k
    have e2 := congrFun (congrFun (congrFun h2 i) j) k
    simp only [permute3, Pi.add_apply] at e1 e2 ⊢
    rw [e1, e2]
  zero_mem' := by
    show IsFixedBy x₀ 0
    intro σ _
    rfl
  smul_mem' := by
    intro c φ hφ
    have hφ' : IsFixedBy x₀ φ := hφ
    show IsFixedBy x₀ (c • φ)
    intro σ hσ
    have h1 := hφ' σ hσ
    funext i j k
    have e1 := congrFun (congrFun (congrFun h1 i) j) k
    simp only [permute3, Pi.smul_apply, smul_eq_mul] at e1 ⊢
    rw [e1]

theorem mem_fixedBy {n : ℕ} {x₀ : Fin 3 → Fin n} {φ : Three} : φ ∈ fixedBy x₀ ↔ IsFixedBy x₀ φ :=
  Iff.rfl

/-- The values of a state with the labels `x₀` lie in `fixedBy x₀`. -/
theorem restrict_mem_fixedBy {n : ℕ} {x₀ : Fin 3 → Fin n} {ψ : Ends n} (hψ : ψ ∈ states x₀) :
    restrict x₀ ψ ∈ fixedBy x₀ := by
  rw [mem_fixedBy]
  intro σ hσ
  funext i j k
  have hc : (fun r => (![i, j, k] (σ r), x₀ r)) = (fun r => (![i, j, k] r, x₀ r)) ∘ ⇑σ := by
    funext r
    simp only [Function.comp_apply]
    rw [show x₀ (σ r) = x₀ r from congrFun hσ r]
  calc permute3 σ (restrict x₀ ψ) i j k
      = ψ (fun r => (![i, j, k] (σ r), x₀ r)) := restrict_apply x₀ ψ (fun r => ![i, j, k] (σ r))
    _ = ψ ((fun r => (![i, j, k] r, x₀ r)) ∘ ⇑σ) := by rw [hc]
    _ = restrict x₀ ψ i j k := states_perm hψ σ _

/-- **A state with the labels `x₀` is determined by its values at `x₀`.** -/
theorem states_eq_zero {n : ℕ} {x₀ : Fin 3 → Fin n} {ψ : Ends n} (hψ : ψ ∈ states x₀)
    (h0 : restrict x₀ ψ = 0) : ψ = 0 := by
  funext e
  by_cases he : HasLabels x₀ e
  · obtain ⟨ρ, hρ⟩ := he
    have hc : e ∘ ⇑ρ = fun r => ((e (ρ r)).1, x₀ r) := by
      funext r
      exact Prod.ext rfl (hρ r)
    calc ψ e = ψ (e ∘ ⇑ρ) := (states_perm hψ ρ e).symm
      _ = ψ (fun r => ((e (ρ r)).1, x₀ r)) := by rw [hc]
      _ = restrict x₀ ψ (e (ρ 0)).1 (e (ρ 1)).1 (e (ρ 2)).1 :=
          (restrict_apply x₀ ψ (fun r => (e (ρ r)).1)).symm
      _ = 0 := by rw [h0]; rfl
  · exact (mem_states.1 hψ).2 e he

open Classical in
/-- The state with the labels `x₀` that takes the values `φ` at `x₀`. -/
def extend {n : ℕ} (x₀ : Fin 3 → Fin n) (φ : Three) : Ends n := fun e =>
  if h : HasLabels x₀ e then
    φ (e (Classical.choose h 0)).1 (e (Classical.choose h 1)).1 (e (Classical.choose h 2)).1
  else 0

theorem extend_eq {n : ℕ} {x₀ : Fin 3 → Fin n} {φ : Three} (hφ : φ ∈ fixedBy x₀) (e : Config n)
    (ρ : Equiv.Perm (Fin 3)) (hρ : ∀ r, (e (ρ r)).2 = x₀ r) :
    extend x₀ φ e = φ (e (ρ 0)).1 (e (ρ 1)).1 (e (ρ 2)).1 := by
  have he : HasLabels x₀ e := ⟨ρ, hρ⟩
  have hτ : ∀ r, (e (Classical.choose he r)).2 = x₀ r := Classical.choose_spec he
  simp only [extend, dif_pos he]
  have hκ : x₀ ∘ ⇑((Classical.choose he).trans ρ.symm) = x₀ := by
    funext r
    simp only [Function.comp_apply, Equiv.trans_apply]
    rw [← hρ (ρ.symm (Classical.choose he r)), Equiv.apply_symm_apply, hτ r]
  have key := permute3_apply ((Classical.choose he).trans ρ.symm) φ (fun r => (e (ρ r)).1)
  rw [(mem_fixedBy.1 hφ) _ hκ] at key
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at key
  exact key.symm

theorem extend_mem {n : ℕ} {x₀ : Fin 3 → Fin n} {φ : Three} (hφ : φ ∈ fixedBy x₀) :
    extend x₀ φ ∈ states x₀ := by
  rw [mem_states]
  refine ⟨fun a b e => ?_, fun e he => ?_⟩
  · by_cases he : HasLabels x₀ e
    · obtain ⟨ρ, hρ⟩ := he
      have hρ' : ∀ r, ((e ∘ ⇑(Equiv.swap a b)) ((ρ.trans (Equiv.swap a b)) r)).2 = x₀ r := by
        intro r
        simp only [Function.comp_apply, Equiv.trans_apply, Equiv.swap_apply_self]
        exact hρ r
      rw [extend_eq hφ (e ∘ ⇑(Equiv.swap a b)) (ρ.trans (Equiv.swap a b)) hρ', extend_eq hφ e ρ hρ]
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.swap_apply_self]
    · have he' : ¬ HasLabels x₀ (e ∘ ⇑(Equiv.swap a b)) := by
        rintro ⟨ρ, hρ⟩
        apply he
        refine ⟨ρ.trans (Equiv.swap a b), fun r => ?_⟩
        have h := hρ r
        simpa [Function.comp_apply, Equiv.trans_apply] using h
      simp only [extend, dif_neg he, dif_neg he']
  · simp only [extend, dif_neg he]

theorem restrict_extend {n : ℕ} {x₀ : Fin 3 → Fin n} {φ : Three} (hφ : φ ∈ fixedBy x₀) :
    restrict x₀ (extend x₀ φ) = φ := by
  funext i j k
  show extend x₀ φ (fun r => (![i, j, k] r, x₀ r)) = φ i j k
  rw [extend_eq hφ (fun r => (![i, j, k] r, x₀ r)) 1 (fun r => rfl)]
  rfl

/-- **The states with the labels `x₀` have the dimension of their values at `x₀`**: the values are a
linear bijection onto `fixedBy x₀`. -/
theorem finrank_states {n : ℕ} (x₀ : Fin 3 → Fin n) :
    Module.finrank ℂ (states x₀) = Module.finrank ℂ (fixedBy x₀) := by
  let f : states x₀ →ₗ[ℂ] Three := (restrictL x₀).comp (states x₀).subtype
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    exact Subtype.ext (states_eq_zero ψ.2 hψ)
  have hrange : LinearMap.range f = fixedBy x₀ := by
    ext φ
    constructor
    · intro hφ
      obtain ⟨ψ, rfl⟩ := LinearMap.mem_range.1 hφ
      exact restrict_mem_fixedBy ψ.2
    · intro hφ
      exact LinearMap.mem_range.2 ⟨⟨extend x₀ φ, extend_mem hφ⟩, restrict_extend hφ⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

/-- The pair sum on the doublets of three like ends, the labels kept: `Σ₃` on the doublet indices. -/
def pairSumEnds {n : ℕ} (ψ : Ends n) : Ends n := fun e =>
  pairSum3 (restrict (fun r => (e r).2) ψ) (e 0).1 (e 1).1 (e 2).1

theorem pairSumEnds_apply {n : ℕ} (ψ : Ends n) (e : Config n) :
    pairSumEnds ψ e = 2 * (ψ (fun r => (![(e 1).1, (e 0).1, (e 2).1] r, (e r).2)) +
      ψ (fun r => (![(e 2).1, (e 1).1, (e 0).1] r, (e r).2)) +
      ψ (fun r => (![(e 0).1, (e 2).1, (e 1).1] r, (e r).2))) -
      3 * ψ (fun r => (![(e 0).1, (e 1).1, (e 2).1] r, (e r).2)) := by
  simp only [pairSumEnds, pairSum3_eq, restrict]

/-- The values at `x₀` of the pair sum are the pair sum of the values. -/
theorem restrict_pairSumEnds {n : ℕ} (x₀ : Fin 3 → Fin n) (ψ : Ends n) :
    restrict x₀ (pairSumEnds ψ) = pairSum3 (restrict x₀ ψ) := by
  funext i j k
  rfl

theorem restrict_comp {n : ℕ} {x₀ : Fin 3 → Fin n} {ψ : Ends n} (hψ : ψ ∈ states x₀)
    (x : Fin 3 → Fin n) (π : Equiv.Perm (Fin 3)) :
    restrict (x ∘ ⇑π) ψ = permute3 π.symm (restrict x ψ) := by
  funext i j k
  have hc : (fun r => (![i, j, k] r, (x ∘ ⇑π) r)) ∘ ⇑π.symm =
      fun r => (![i, j, k] (π.symm r), x r) := by
    funext r
    simp [Function.comp_apply, Equiv.apply_symm_apply]
  calc restrict (x ∘ ⇑π) ψ i j k = ψ (fun r => (![i, j, k] r, (x ∘ ⇑π) r)) := rfl
    _ = ψ ((fun r => (![i, j, k] r, (x ∘ ⇑π) r)) ∘ ⇑π.symm) := (states_perm hψ π.symm _).symm
    _ = ψ (fun r => (![i, j, k] (π.symm r), x r)) := by rw [hc]
    _ = restrict x ψ (![i, j, k] (π.symm 0)) (![i, j, k] (π.symm 1)) (![i, j, k] (π.symm 2)) :=
        (restrict_apply x ψ (fun r => ![i, j, k] (π.symm r))).symm
    _ = permute3 π.symm (restrict x ψ) i j k := rfl

theorem pairSumEnds_comp {n : ℕ} {x₀ : Fin 3 → Fin n} {ψ : Ends n} (hψ : ψ ∈ states x₀)
    (e : Config n) (π : Equiv.Perm (Fin 3)) : pairSumEnds ψ (e ∘ ⇑π) = pairSumEnds ψ e := by
  calc pairSumEnds ψ (e ∘ ⇑π)
      = pairSum3 (restrict ((fun r => (e r).2) ∘ ⇑π) ψ) (e (π 0)).1 (e (π 1)).1 (e (π 2)).1 := rfl
    _ = pairSum3 (permute3 π.symm (restrict (fun r => (e r).2) ψ)) (e (π 0)).1 (e (π 1)).1
          (e (π 2)).1 := by rw [restrict_comp hψ]
    _ = permute3 π.symm (pairSum3 (restrict (fun r => (e r).2) ψ)) (e (π 0)).1 (e (π 1)).1
          (e (π 2)).1 := by rw [pairSum3_permute3]
    _ = pairSum3 (restrict (fun r => (e r).2) ψ) (e (π (π.symm 0))).1 (e (π (π.symm 1))).1
          (e (π (π.symm 2))).1 := permute3_apply π.symm _ (fun r => (e (π r)).1)
    _ = pairSumEnds ψ e := by simp only [Equiv.apply_symm_apply]; rfl

/-- **The pair sum keeps the states with the labels `x₀`.** -/
theorem pairSumEnds_mem {n : ℕ} {x₀ : Fin 3 → Fin n} {ψ : Ends n} (hψ : ψ ∈ states x₀) :
    pairSumEnds ψ ∈ states x₀ := by
  rw [mem_states]
  refine ⟨fun a b e => pairSumEnds_comp hψ e (Equiv.swap a b), fun e he => ?_⟩
  have hz : restrict (fun r => (e r).2) ψ = 0 := by
    funext i j k
    apply (mem_states.1 hψ).2
    rintro ⟨ρ, hρ⟩
    exact he ⟨ρ, hρ⟩
  show pairSum3 (restrict (fun r => (e r).2) ψ) (e 0).1 (e 1).1 (e 2).1 = 0
  rw [hz, pairSum3_eq]
  simp

/-- The states of three like ends on which the pair sum has the value `μ`. -/
def eigenEnds {n : ℕ} (μ : ℂ) : Submodule ℂ (Ends n) where
  carrier := {ψ | pairSumEnds ψ = μ • ψ}
  add_mem' := by
    intro ψ φ hψ hφ
    have hψ' : pairSumEnds ψ = μ • ψ := hψ
    have hφ' : pairSumEnds φ = μ • φ := hφ
    show pairSumEnds (ψ + φ) = μ • (ψ + φ)
    funext e
    have e1 := congrFun hψ' e
    have e2 := congrFun hφ' e
    rw [pairSumEnds_apply] at e1 e2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
    linear_combination e1 + e2
  zero_mem' := by
    show pairSumEnds 0 = μ • (0 : Ends n)
    funext e
    rw [pairSumEnds_apply]
    simp
  smul_mem' := by
    intro c ψ hψ
    have hψ' : pairSumEnds ψ = μ • ψ := hψ
    show pairSumEnds (c • ψ) = μ • (c • ψ)
    funext e
    have e1 := congrFun hψ' e
    rw [pairSumEnds_apply] at e1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at e1 ⊢
    linear_combination c * e1

/-- **On the states with the labels `x₀` the pair sum has the value `μ` on a space of the dimension of the
values at `x₀` on which `Σ₃` has the value `μ`.** -/
theorem finrank_states_eigen {n : ℕ} (x₀ : Fin 3 → Fin n) (μ : ℂ) :
    Module.finrank ℂ (states x₀ ⊓ eigenEnds μ : Submodule ℂ (Ends n)) =
      Module.finrank ℂ (fixedBy x₀ ⊓ eigen3 μ : Submodule ℂ Three) := by
  let f : (states x₀ ⊓ eigenEnds μ : Submodule ℂ (Ends n)) →ₗ[ℂ] Three :=
    (restrictL x₀).comp (states x₀ ⊓ eigenEnds μ).subtype
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    exact Subtype.ext (states_eq_zero (Submodule.mem_inf.1 ψ.2).1 hψ)
  have hrange : LinearMap.range f = fixedBy x₀ ⊓ eigen3 μ := by
    ext φ
    constructor
    · intro hφ
      obtain ⟨ψ, rfl⟩ := LinearMap.mem_range.1 hφ
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 ψ.2
      refine Submodule.mem_inf.2 ⟨restrict_mem_fixedBy h1, ?_⟩
      have h2' : pairSumEnds ψ.1 = μ • ψ.1 := h2
      show pairSum3 (restrict x₀ ψ.1) = μ • restrict x₀ ψ.1
      rw [← restrict_pairSumEnds, h2']
      rfl
    · intro hφ
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hφ
      have h2' : pairSum3 φ = μ • φ := h2
      have hext := extend_mem h1
      have heig : pairSumEnds (extend x₀ φ) = μ • extend x₀ φ := by
        have hdiff : pairSumEnds (extend x₀ φ) - μ • extend x₀ φ ∈ states x₀ :=
          Submodule.sub_mem _ (pairSumEnds_mem hext) (Submodule.smul_mem _ _ hext)
        have hres : restrict x₀ (pairSumEnds (extend x₀ φ) - μ • extend x₀ φ) = 0 := by
          have h3 := restrict_pairSumEnds x₀ (extend x₀ φ)
          rw [restrict_extend h1, h2'] at h3
          have h4 := restrict_extend h1
          funext i j k
          have e3 := congrFun (congrFun (congrFun h3 i) j) k
          have e4 := congrFun (congrFun (congrFun h4 i) j) k
          simp only [restrict, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e3 e4 ⊢
          rw [e3, e4, sub_self]
        exact sub_eq_zero.1 (states_eq_zero hdiff hres)
      exact LinearMap.mem_range.2
        ⟨⟨extend x₀ φ, Submodule.mem_inf.2 ⟨hext, heig⟩⟩, restrict_extend h1⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

/-- `Σ₃` cannot have the values `3` and `-3` on the same nonzero state. -/
theorem eigen3_disjoint : eigen3 3 ⊓ eigen3 (-3) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hφ
  have h1' : pairSum3 φ = (3 : ℂ) • φ := h1
  have h2' : pairSum3 φ = (-3 : ℂ) • φ := h2
  funext i j k
  have e := congrFun (congrFun (congrFun (h1'.symm.trans h2') i) j) k
  simp only [Pi.smul_apply, smul_eq_mul] at e
  simp only [Pi.zero_apply]
  linear_combination (1 / 6 : ℂ) * e

/-- The quartet is symmetric under the three exchanges of two doublets. -/
theorem swaps_of_eigen3_three {φ : Three} (h : φ ∈ eigen3 3) :
    (∀ i j k, φ j i k = φ i j k) ∧ (∀ i j k, φ k j i = φ i j k) ∧ (∀ i j k, φ i k j = φ i j k) := by
  have h' : pairSum3 φ = (3 : ℂ) • φ := h
  rw [pairSum3_eq] at h'
  have e001 := congrFun (congrFun (congrFun h' 0) 0) 1
  have e010 := congrFun (congrFun (congrFun h' 0) 1) 0
  have e100 := congrFun (congrFun (congrFun h' 1) 0) 0
  have e011 := congrFun (congrFun (congrFun h' 0) 1) 1
  have e101 := congrFun (congrFun (congrFun h' 1) 0) 1
  have e110 := congrFun (congrFun (congrFun h' 1) 1) 0
  simp only [Pi.smul_apply, smul_eq_mul] at e001 e010 e100 e011 e101 e110
  have f010 : φ 0 1 0 = φ 0 0 1 := by linear_combination (1 / 6 : ℂ) * (e001 - e010)
  have f100 : φ 1 0 0 = φ 0 0 1 := by linear_combination (1 / 6 : ℂ) * (e001 - e100)
  have f101 : φ 1 0 1 = φ 0 1 1 := by linear_combination (1 / 6 : ℂ) * (e011 - e101)
  have f110 : φ 1 1 0 = φ 0 1 1 := by linear_combination (1 / 6 : ℂ) * (e011 - e110)
  refine ⟨fun i j k => ?_, fun i j k => ?_, fun i j k => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [f010, f100, f101, f110]

/-- A state of three doublets symmetric under the three exchanges is unchanged by every rearrangement. -/
theorem permute3_of_swaps (φ : Three) (h01 : ∀ i j k, φ j i k = φ i j k)
    (h02 : ∀ i j k, φ k j i = φ i j k) (h12 : ∀ i j k, φ i k j = φ i j k) (σ : Equiv.Perm (Fin 3)) :
    permute3 σ φ = φ := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · rfl
  · intro f x y hxy ih
    rw [permute3_mul, ih]
    revert hxy
    fin_cases x <;> fin_cases y <;> intro hxy <;> funext i j k <;>
      simp [permute3, Equiv.swap_apply_def] at hxy ⊢ <;>
      first | exact h01 _ _ _ | exact h02 _ _ _ | exact h12 _ _ _

/-- One label: every rearrangement keeps `(a, a, a)`, and the values are the quartet. -/
theorem fixedBy_const {n : ℕ} (a : Fin n) : fixedBy ![a, a, a] = eigen3 3 := by
  have h3 : ∀ t : Fin 3, (![a, a, a] : Fin 3 → Fin n) t = a := by
    intro t
    fin_cases t <;> rfl
  have hconst : ∀ σ : Equiv.Perm (Fin 3), ![a, a, a] ∘ ⇑σ = ![a, a, a] := by
    intro σ
    funext r
    simp only [Function.comp_apply, h3]
  ext φ
  rw [mem_fixedBy]
  constructor
  · intro h
    have hall : ∀ σ : Equiv.Perm (Fin 3), permute3 σ φ = φ := fun σ => h σ (hconst σ)
    show pairSum3 φ = (3 : ℂ) • φ
    rw [pairSum3_eq]
    funext i j k
    have t01 := congrFun (congrFun (congrFun (hall (Equiv.swap 0 1)) i) j) k
    have t02 := congrFun (congrFun (congrFun (hall (Equiv.swap 0 2)) i) j) k
    have t12 := congrFun (congrFun (congrFun (hall (Equiv.swap 1 2)) i) j) k
    simp [permute3, Equiv.swap_apply_def] at t01 t02 t12
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [t01, t02, t12]
    ring
  · intro h σ _
    obtain ⟨h01, h02, h12⟩ := swaps_of_eigen3_three h
    exact permute3_of_swaps φ h01 h02 h12 σ

theorem fix_two_of_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) {σ : Equiv.Perm (Fin 3)}
    (hσ : ![a, a, b] ∘ ⇑σ = ![a, a, b]) : σ 2 = 2 := by
  have e := congrFun hσ 2
  simp only [Function.comp_apply] at e
  revert e
  generalize σ 2 = t
  fin_cases t <;> simp [hab]

/-- The states of three doublets symmetric under the exchange of the first two. -/
def IsSym01 (φ : Three) : Prop := ∀ i j k, φ j i k = φ i j k

/-- The subspace of the states of three doublets symmetric in the first two. -/
def sym01 : Submodule ℂ Three where
  carrier := {φ | IsSym01 φ}
  add_mem' := by
    intro φ χ hφ hχ
    have hφ' : IsSym01 φ := hφ
    have hχ' : IsSym01 χ := hχ
    show IsSym01 (φ + χ)
    intro i j k
    simp only [Pi.add_apply, hφ' i j k, hχ' i j k]
  zero_mem' := by
    show IsSym01 0
    intro i j k
    rfl
  smul_mem' := by
    intro c φ hφ
    have hφ' : IsSym01 φ := hφ
    show IsSym01 (c • φ)
    intro i j k
    simp only [Pi.smul_apply, hφ' i j k]

/-- Two labels: the rearrangements keeping `(a, a, b)` are the identity and the exchange of the first two
ends, and the values are the states symmetric in the first two doublets. -/
theorem fixedBy_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) : fixedBy ![a, a, b] = sym01 := by
  ext φ
  rw [mem_fixedBy]
  constructor
  · intro h
    have hs : ![a, a, b] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![a, a, b] := by
      funext r
      fin_cases r <;> simp [Equiv.swap_apply_def]
    have h1 := h _ hs
    show IsSym01 φ
    intro i j k
    have e := congrFun (congrFun (congrFun h1 i) j) k
    simpa [permute3, Equiv.swap_apply_def] using e
  · intro h σ hσ
    have h' : IsSym01 φ := h
    rcases perm_fix_two σ (fix_two_of_pair hab hσ) with rfl | rfl
    · rfl
    · funext i j k
      simp only [permute3]
      simpa [Equiv.swap_apply_def] using h' i j k

theorem injective_vec3 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → Fin n) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all

/-- Three labels: only the identity keeps them, and every state of three doublets is a value. -/
theorem fixedBy_injective {n : ℕ} {x₀ : Fin 3 → Fin n} (hx : Function.Injective x₀) :
    fixedBy x₀ = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro φ
  rw [mem_fixedBy]
  intro σ hσ
  have h1 : σ = 1 := Equiv.ext fun r => hx (congrFun hσ r)
  subst h1
  rfl

/-- A basis of the states of three doublets symmetric in the first two. -/
def symBasis : Fin 6 → Three :=
  ![ket3 0 0 0, ket3 0 0 1, ket3 0 1 0 + ket3 1 0 0, ket3 0 1 1 + ket3 1 0 1, ket3 1 1 0, ket3 1 1 1]

theorem symBasis_independent : LinearIndependent ℂ symBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun (congrFun (congrFun hg 0) 0) 0
  have h1 := congrFun (congrFun (congrFun hg 0) 0) 1
  have h2 := congrFun (congrFun (congrFun hg 0) 1) 0
  have h3 := congrFun (congrFun (congrFun hg 0) 1) 1
  have h4 := congrFun (congrFun (congrFun hg 1) 1) 0
  have h5 := congrFun (congrFun (congrFun hg 1) 1) 1
  simp [Finset.sum_apply, Fin.sum_univ_six, symBasis, ket3] at h0 h1 h2 h3 h4 h5
  intro m
  fin_cases m
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5

theorem sym01_eq : sym01 = Submodule.span ℂ (Set.range symBasis) := by
  apply le_antisymm
  · intro φ hφ
    have h' : IsSym01 φ := hφ
    have f100 : φ 1 0 0 = φ 0 1 0 := h' 0 1 0
    have f101 : φ 1 0 1 = φ 0 1 1 := h' 0 1 1
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![φ 0 0 0, φ 0 0 1, φ 0 1 0, φ 0 1 1, φ 1 1 0, φ 1 1 1], ?_⟩
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Finset.sum_apply, Fin.sum_univ_six, symBasis, ket3, f100, f101]
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro m
    show IsSym01 (symBasis m)
    intro i j k
    fin_cases m <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [symBasis, ket3]

theorem finrank_sym01 : Module.finrank ℂ sym01 = 6 := by
  rw [sym01_eq, finrank_span_eq_card symBasis_independent, Fintype.card_fin]

theorem sym01_inf_three : sym01 ⊓ eigen3 3 = eigen3 3 :=
  inf_eq_right.2 fun _ hφ => (swaps_of_eigen3_three hφ).1

/-- The doublets among the states symmetric in the first two doublets. -/
def pairDoublets : Fin 2 → Three :=
  ![ket3 0 1 0 + ket3 1 0 0 - (2 : ℂ) • ket3 0 0 1, ket3 0 1 1 + ket3 1 0 1 - (2 : ℂ) • ket3 1 1 0]

theorem pairDoublets_independent : LinearIndependent ℂ pairDoublets := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun (congrFun (congrFun hg 0) 1) 0
  have h1 := congrFun (congrFun (congrFun hg 0) 1) 1
  simp [Finset.sum_apply, Fin.sum_univ_two, pairDoublets, ket3] at h0 h1
  intro m
  fin_cases m
  · simpa using h0
  · simpa using h1

theorem sym01_inf_neg3 : sym01 ⊓ eigen3 (-3) = Submodule.span ℂ (Set.range pairDoublets) := by
  apply le_antisymm
  · intro φ hφ
    obtain ⟨hs, he⟩ := Submodule.mem_inf.1 hφ
    have hs' : IsSym01 φ := hs
    have f100 : φ 1 0 0 = φ 0 1 0 := hs' 0 1 0
    have f101 : φ 1 0 1 = φ 0 1 1 := hs' 0 1 1
    have h : pairSum3 φ = (-3 : ℂ) • φ := he
    rw [pairSum3_eq] at h
    have e000 := congrFun (congrFun (congrFun h 0) 0) 0
    have e111 := congrFun (congrFun (congrFun h 1) 1) 1
    have e001 := congrFun (congrFun (congrFun h 0) 0) 1
    have e011 := congrFun (congrFun (congrFun h 0) 1) 1
    simp only [Pi.smul_apply, smul_eq_mul] at e000 e111 e001 e011
    have f000 : φ 0 0 0 = 0 := by linear_combination (1 / 6 : ℂ) * e000
    have f111 : φ 1 1 1 = 0 := by linear_combination (1 / 6 : ℂ) * e111
    have g001 : φ 0 0 1 = -2 * φ 0 1 0 := by linear_combination (1 / 2 : ℂ) * e001 - f100
    have g110 : φ 1 1 0 = -2 * φ 0 1 1 := by linear_combination (1 / 2 : ℂ) * e011 - f101
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![φ 0 1 0, φ 0 1 1], ?_⟩
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Finset.sum_apply, Fin.sum_univ_two, pairDoublets, ket3, f000, f111, g001, g110, f100,
        f101] <;> ring1
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro m
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · show IsSym01 (pairDoublets m)
      intro i j k
      fin_cases m <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [pairDoublets, ket3]
    · show pairSum3 (pairDoublets m) = (-3 : ℂ) • pairDoublets m
      rw [pairSum3_eq]
      funext i j k
      fin_cases m <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [pairDoublets, ket3]

/-- The eight basis states of three doublets. -/
def kets : Fin 8 → Three :=
  ![ket3 0 0 0, ket3 0 0 1, ket3 0 1 0, ket3 0 1 1, ket3 1 0 0, ket3 1 0 1, ket3 1 1 0, ket3 1 1 1]

theorem kets_independent : LinearIndependent ℂ kets := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun (congrFun (congrFun hg 0) 0) 0
  have h1 := congrFun (congrFun (congrFun hg 0) 0) 1
  have h2 := congrFun (congrFun (congrFun hg 0) 1) 0
  have h3 := congrFun (congrFun (congrFun hg 0) 1) 1
  have h4 := congrFun (congrFun (congrFun hg 1) 0) 0
  have h5 := congrFun (congrFun (congrFun hg 1) 0) 1
  have h6 := congrFun (congrFun (congrFun hg 1) 1) 0
  have h7 := congrFun (congrFun (congrFun hg 1) 1) 1
  simp [Finset.sum_apply, Fin.sum_univ_eight, kets, ket3] at h0 h1 h2 h3 h4 h5 h6 h7
  intro m
  fin_cases m
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5
  · simpa using h6
  · simpa using h7

theorem kets_span : Submodule.span ℂ (Set.range kets) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro φ
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![φ 0 0 0, φ 0 0 1, φ 0 1 0, φ 0 1 1, φ 1 0 0, φ 1 0 1, φ 1 1 0, φ 1 1 1], ?_⟩
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Finset.sum_apply, Fin.sum_univ_eight, kets, ket3]

/-- Three doublets have eight states. -/
theorem finrank_three : Module.finrank ℂ Three = 8 := by
  rw [← finrank_top ℂ Three, ← kets_span, finrank_span_eq_card kets_independent, Fintype.card_fin]

/-- **THREE LIKE ENDS WITH ONE LABEL, `(a, a, a)`**: the states have dimension `4`; the pair sum has the
value `+3` on dimension four (one quartet) and `-3` on dimension `0`. -/
theorem occupation_one {n : ℕ} (a : Fin n) :
    Module.finrank ℂ (states ![a, a, a]) = 4 ∧
      Module.finrank ℂ (states ![a, a, a] ⊓ eigenEnds 3 : Submodule ℂ (Ends n)) = 4 ∧
      Module.finrank ℂ (states ![a, a, a] ⊓ eigenEnds (-3) : Submodule ℂ (Ends n)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_states, fixedBy_const, finrank_eigen3_three]
  · rw [finrank_states_eigen, fixedBy_const, inf_idem, finrank_eigen3_three]
  · rw [finrank_states_eigen, fixedBy_const, eigen3_disjoint]
    exact finrank_bot ℂ _

/-- **THREE LIKE ENDS WITH TWO DISTINCT LABELS, `(a, a, b)`**: the states have dimension `6`; the pair sum
has the value `+3` on dimension four (one quartet) and `-3` on dimension `2` (one doublet). -/
theorem occupation_two {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Module.finrank ℂ (states ![a, a, b]) = 6 ∧
      Module.finrank ℂ (states ![a, a, b] ⊓ eigenEnds 3 : Submodule ℂ (Ends n)) = 4 ∧
      Module.finrank ℂ (states ![a, a, b] ⊓ eigenEnds (-3) : Submodule ℂ (Ends n)) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_states, fixedBy_pair hab, finrank_sym01]
  · rw [finrank_states_eigen, fixedBy_pair hab, sym01_inf_three, finrank_eigen3_three]
  · rw [finrank_states_eigen, fixedBy_pair hab, sym01_inf_neg3,
      finrank_span_eq_card pairDoublets_independent, Fintype.card_fin]

/-- **THREE LIKE ENDS WITH THREE DISTINCT LABELS, `(a, b, c)`**: the states have dimension `8`; the pair
sum has the value `+3` on dimension four (one quartet) and `-3` on dimension `4` (two doublets). -/
theorem occupation_three {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Module.finrank ℂ (states ![a, b, c]) = 8 ∧
      Module.finrank ℂ (states ![a, b, c] ⊓ eigenEnds 3 : Submodule ℂ (Ends n)) = 4 ∧
      Module.finrank ℂ (states ![a, b, c] ⊓ eigenEnds (-3) : Submodule ℂ (Ends n)) = 4 := by
  have hx := fixedBy_injective (injective_vec3 hab hac hbc)
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_states, hx, finrank_top, finrank_three]
  · rw [finrank_states_eigen, hx, top_inf_eq, finrank_eigen3_three]
  · rw [finrank_states_eigen, hx, top_inf_eq, finrank_eigen3_neg3]

/-- **The totals.** The multisets of three labels, written in order `a ≤ b ≤ c`: `56` of six labels and
`35` of five, one quartet each; the doublets, `d - 1` for a multiset with `d` distinct labels, number `70`
and `40`; with the two types of two ends, `21 + 21 + 56 + 70 = 168` and `15 + 15 + 35 + 40 = 105`. -/
theorem occupation_totals :
    ((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter
        (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2)).card = 56 ∧
      (((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter
        (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2)).sum
        fun x => (({x.1, x.2.1, x.2.2} : Finset (Fin 6)).card - 1)) = 70 ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter
        (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2)).card = 35 ∧
      (((Finset.univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter
        (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2)).sum
        fun x => (({x.1, x.2.1, x.2.2} : Finset (Fin 5)).card - 1)) = 40 ∧
      21 + 21 + 56 + 70 = 168 ∧ 15 + 15 + 35 + 40 = 105 := by
  decide

end ClosedDescription.Invariants
