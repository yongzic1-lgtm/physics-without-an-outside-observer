import Mathlib
import ClosedDescription.Ends.Markings

/-!
# The early end: a kept turn and a whole closed word

A vector of the pair is a `4 × 4` matrix `C`; an operator `X ⊗ Y` acts as `C ↦ X C Yᵀ`; the inner product
is `⟨C, C'⟩ = Tr(C† C')`. The joint state is `Ω = J / 2`, and `|S⟩ = (γ_S ⊗ 1) Ω` (`Markings.ketS`) is the
common outcome in which the two systems answer differently exactly on the lines of the even set `S`.

The squared length of what is kept between two occurrences of a detecting turn is a sum over the kept
turns and the whole closed words. A turn along `s` that starts at the outcome `S` is kept as
`K = (γ_s ⊗ 1) Π_S`; a whole closed word `w` that starts at the outcome of equal answers is kept as
`K = (γ(w) ⊗ 1) Π_∅`. No kept turn starts at the outcome of equal answers. This chapter shows that the two
kinds of terms are orthogonal, as a theorem:

* the sixteen common outcomes are orthonormal and complete (`inner_ketS`, `kets_complete`);
* the test `(1 + γ_j ⊗ γ_j)/2` that the two systems answer alike on `j` keeps `|S⟩` for `j ∉ S` and
  removes it for `j ∈ S` (`equalTest_ketS`); the four tests on the lines other than one line, in any
  order, are the projector `Π_∅`: four equal answers force the fifth (`four_tests`);
* for `S ≠ ∅`, `K_turn Π_∅ = 0` and `K_word Π_∅ = K_word` (`turnOp_proj_empty`, `wordOp_proj_empty`); on
  every outcome one of the two vanishes, so the cross term `Tr(K_turn† X K_word)` is zero for every
  continuation `X` with `X 0 = 0`, in both orders and for the word made any number of times
  (`cross_term`, `cross_term_repeat`); for a constant `X` it is not (`cross_term_constant`);
* the half turn `1 − 2 Π_∅` at the early end is an involution that keeps the inner product, keeps every
  kept turn and reverses every whole closed word (`halfTurn_facts`);
* the control: the last turn of the closed word `k h k h` starts at the outcome of the four lines other
  than `h` and ends at `∅`, as the whole word does; kept with their late ends only, the two overlap with
  modulus one (`late_end`, `late_end_overlap`);
* the squared length of the two parts together is the sum of their squared lengths (`sum_of_squares`).

Thing: the turns and the whole closed words kept between two occurrences of a detecting turn.
Unknown: the cross term of a kept turn and a whole closed word.
Uses: the pairing and a frame (`IsPairing`, `IsFrame`, `frame_product`); of `Markings`: `omega`, `gprod`,
`ketS`, `gamma_sq`, `gamma_anticomm`, `omega_mul_conjTranspose`, `pairStep_eigen`.
Gives: `inner_ketS`, `kets_complete`, `four_tests`; `turnOp_proj_empty`, `wordOp_proj_empty`,
`cross_term`; `halfTurn_facts`; `sum_of_squares`.
-/

noncomputable section

namespace ClosedDescription.EarlyEnd

open Matrix
open ClosedDescription.Markings (omega gprod ketS gamma_sq gamma_anticomm omega_mul_conjTranspose
  pairStep_eigen)

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-! ## 1. The inner product, the tests, the projectors, the kept turns and words -/

/-- The inner product of two vectors of the pair, `⟨C, C'⟩ = Tr(C† C')`. -/
def inner (C C' : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := (Cᴴ * C').trace

/-- The test that the two systems answer alike on the line `j`: `(1 + γ_j ⊗ γ_j)/2`. -/
def equalTest (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 5) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (C + γ j * C * (γ j)ᵀ)

/-- The projector on the common outcome `|S⟩`: `Π_S C = ⟨S|C⟩ |S⟩`. -/
def proj (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (S : Finset (Fin 5))
    (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  inner (ketS J γ S) C • ketS J γ S

/-- A turn along `s` kept with the outcome `S` from which it starts: `K = (γ_s ⊗ 1) Π_S`. -/
def turnOp (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (s : Fin 5)
    (S : Finset (Fin 5)) (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  γ s * proj J γ S C

/-- A whole closed word `w` kept with the outcome of equal answers from which it starts:
`K = (γ(w) ⊗ 1) Π_∅`, the first line of the word applied first. -/
def wordOp (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (w : List (Fin 5))
    (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  gprod γ w.reverse * proj J γ ∅ C

/-- The half turn at the early end: `1 − 2 Π_∅`. -/
def halfTurn (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  C - (2 : ℂ) • proj J γ ∅ C

/-- The even sets of lines: the sixteen common outcomes. -/
def evenSets : Finset (Finset (Fin 5)) := Finset.univ.filter fun S => Even S.card

theorem mem_evenSets {S : Finset (Fin 5)} : S ∈ evenSets ↔ Even S.card := by
  simp [evenSets]

theorem card_evenSets : evenSets.card = 16 := by
  decide +kernel

theorem even_card_empty : Even (∅ : Finset (Fin 5)).card := by
  simp

/-! ## 2. The inner product -/

theorem inner_add_left (C₁ C₂ C : Matrix (Fin 4) (Fin 4) ℂ) :
    inner (C₁ + C₂) C = inner C₁ C + inner C₂ C := by
  unfold inner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

theorem inner_add_right (C C₁ C₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    inner C (C₁ + C₂) = inner C C₁ + inner C C₂ := by
  unfold inner
  rw [Matrix.mul_add, Matrix.trace_add]

theorem inner_sub_left (C₁ C₂ C : Matrix (Fin 4) (Fin 4) ℂ) :
    inner (C₁ - C₂) C = inner C₁ C - inner C₂ C := by
  unfold inner
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem inner_sub_right (C C₁ C₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    inner C (C₁ - C₂) = inner C C₁ - inner C C₂ := by
  unfold inner
  rw [Matrix.mul_sub, Matrix.trace_sub]

theorem inner_smul_left (a : ℂ) (C C' : Matrix (Fin 4) (Fin 4) ℂ) :
    inner (a • C) C' = star a * inner C C' := by
  unfold inner
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem inner_smul_right (a : ℂ) (C C' : Matrix (Fin 4) (Fin 4) ℂ) :
    inner C (a • C') = a * inner C C' := by
  unfold inner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem inner_neg_right (C C' : Matrix (Fin 4) (Fin 4) ℂ) : inner C (-C') = -inner C C' := by
  unfold inner
  rw [Matrix.mul_neg, Matrix.trace_neg]

theorem inner_zero_left (C : Matrix (Fin 4) (Fin 4) ℂ) : inner 0 C = 0 := by
  unfold inner
  rw [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero]

theorem inner_zero_right (C : Matrix (Fin 4) (Fin 4) ℂ) : inner C 0 = 0 := by
  unfold inner
  rw [Matrix.mul_zero, Matrix.trace_zero]

theorem inner_sum_right {ι : Type*} (s : Finset ι) (C : Matrix (Fin 4) (Fin 4) ℂ)
    (f : ι → Matrix (Fin 4) (Fin 4) ℂ) : inner C (∑ i ∈ s, f i) = ∑ i ∈ s, inner C (f i) := by
  unfold inner
  rw [Matrix.mul_sum, Matrix.trace_sum]

/-- `⟨C', C⟩ = conj ⟨C, C'⟩`. -/
theorem inner_conj (C C' : Matrix (Fin 4) (Fin 4) ℂ) : inner C' C = star (inner C C') := by
  unfold inner
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- An operation `U ⊗ V` with `U† U = 1` and `V V† = 1` keeps the inner product. -/
theorem inner_conj_unitary {U V : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1)
    (C C' : Matrix (Fin 4) (Fin 4) ℂ) : inner (U * C * V) (U * C' * V) = inner C C' := by
  unfold inner
  have e : (U * C * V)ᴴ * (U * C' * V) = Vᴴ * (Cᴴ * C') * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc Vᴴ * (Cᴴ * Uᴴ) * (U * C' * V) = Vᴴ * Cᴴ * (Uᴴ * U) * C' * V := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * (Cᴴ * C') * V := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-! ## 3. The sixteen common outcomes are orthonormal -/

theorem gamma_herm (hγ : IsFrame J γ) (s : Fin 5) : (γ s)ᴴ = γ s := by
  obtain ⟨hh, -, -⟩ := hγ.shared s
  exact hh

theorem gprod_nil (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : gprod γ [] = 1 := by
  simp [gprod]

theorem gprod_cons (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 5) (l : List (Fin 5)) :
    gprod γ (a :: l) = γ a * gprod γ l := by
  simp [gprod]

/-- An ordered product of lines is unitary. -/
theorem gprod_conjTranspose_mul (hγ : IsFrame J γ) :
    ∀ l : List (Fin 5), (gprod γ l)ᴴ * gprod γ l = 1
  | [] => by rw [gprod_nil, Matrix.conjTranspose_one, Matrix.one_mul]
  | a :: l => by
      have ih := gprod_conjTranspose_mul hγ l
      calc (gprod γ (a :: l))ᴴ * gprod γ (a :: l)
          = (gprod γ l)ᴴ * ((γ a)ᴴ * γ a) * gprod γ l := by
            rw [gprod_cons, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [gamma_herm hγ, gamma_sq hγ, Matrix.mul_one, ih]

/-- **The outcome of equal answers is the joint state**: `|∅⟩ = Ω`. -/
theorem ketS_empty : ketS J γ ∅ = omega J := by
  simp [ketS, gprod, Finset.sort_empty]

/-- Each common outcome has length one. -/
theorem inner_ketS_self (hJ : IsPairing J) (hγ : IsFrame J γ) (S : Finset (Fin 5)) :
    inner (ketS J γ S) (ketS J γ S) = 1 := by
  unfold inner ketS
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (gprod γ _),
    gprod_conjTranspose_mul hγ, Matrix.one_mul, Matrix.trace_mul_comm, omega_mul_conjTranspose hJ,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  norm_num

/-- The step `γ_s ⊗ γ_s` keeps the inner product. -/
theorem inner_pairStep (hγ : IsFrame J γ) (s : Fin 5) (C C' : Matrix (Fin 4) (Fin 4) ℂ) :
    inner (γ s * C * (γ s)ᵀ) (γ s * C' * (γ s)ᵀ) = inner C C' := by
  have hU : (γ s)ᴴ * γ s = 1 := by rw [gamma_herm hγ, gamma_sq hγ]
  have hV : (γ s)ᵀ * ((γ s)ᵀ)ᴴ = 1 := by
    have e : ((γ s)ᵀ)ᴴ = ((γ s)ᴴ)ᵀ := rfl
    rw [e, gamma_herm hγ, ← Matrix.transpose_mul, gamma_sq hγ, Matrix.transpose_one]
  exact inner_conj_unitary hU hV C C'

/-- Two different common outcomes are orthogonal: on a line where they differ, the step `γ_s ⊗ γ_s`
gives them opposite signs. -/
theorem inner_ketS_of_ne (hγ : IsFrame J γ) {S S' : Finset (Fin 5)} (hS : Even S.card)
    (hS' : Even S'.card) (hne : S ≠ S') : inner (ketS J γ S) (ketS J γ S') = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, ¬(s ∈ S ↔ s ∈ S') := not_forall.1 fun h => hne (Finset.ext h)
  have key := inner_pairStep hγ s (ketS J γ S) (ketS J γ S')
  rw [pairStep_eigen hγ S hS s, pairStep_eigen hγ S' hS' s, inner_smul_left, inner_smul_right] at key
  by_cases h1 : s ∈ S
  · have h2 : s ∉ S' := fun h2 => hs ⟨fun _ => h2, fun _ => h1⟩
    rw [ite_eq_left h1, ite_eq_right h2] at key
    simp only [star_neg, star_one] at key
    linear_combination (-1 / 2 : ℂ) * key
  · have h2 : s ∈ S' := by
      by_contra h2
      exact hs ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    rw [ite_eq_right h1, ite_eq_left h2] at key
    simp only [star_one] at key
    linear_combination (-1 / 2 : ℂ) * key

/-- **The sixteen common outcomes are orthonormal.** -/
theorem inner_ketS (hJ : IsPairing J) (hγ : IsFrame J γ) {S S' : Finset (Fin 5)} (hS : Even S.card)
    (hS' : Even S'.card) : inner (ketS J γ S) (ketS J γ S') = if S = S' then 1 else 0 := by
  split_ifs with h
  · subst h
    exact inner_ketS_self hJ hγ S
  · exact inner_ketS_of_ne hγ hS hS' h

/-! ## 4. The test of equal answers on one line -/

/-- **The test of equal answers on `j`** keeps `|S⟩` when `j ∉ S` and removes it when `j ∈ S`. -/
theorem equalTest_ketS (hγ : IsFrame J γ) {S : Finset (Fin 5)} (hS : Even S.card) (j : Fin 5) :
    equalTest γ j (ketS J γ S) = if j ∈ S then 0 else ketS J γ S := by
  unfold equalTest
  rw [pairStep_eigen hγ S hS j]
  split_ifs <;> module

/-! ## 5. The sixteen common outcomes are complete -/

/-- The sixteen common outcomes are linearly independent. -/
theorem linearIndependent_kets (hJ : IsPairing J) (hγ : IsFrame J γ) :
    LinearIndependent ℂ (fun S : evenSets => ketS J γ S.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  have h := congrArg (inner (ketS J γ T.1)) hg
  rw [inner_sum_right, inner_zero_right, Finset.sum_eq_single T] at h
  · rwa [inner_smul_right, inner_ketS_self hJ hγ, mul_one] at h
  · intro b _ hb
    rw [inner_smul_right, inner_ketS_of_ne hγ (mem_evenSets.1 T.2) (mem_evenSets.1 b.2)
      (fun e => hb (Subtype.ext e.symm)), mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ T) h'

/-- Sixteen independent vectors in a space of dimension sixteen span it. -/
theorem span_kets (hJ : IsPairing J) (hγ : IsFrame J γ) :
    Submodule.span ℂ (Set.range fun S : evenSets => ketS J γ S.1) = ⊤ := by
  have hcard : Fintype.card evenSets = Module.finrank ℂ (Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [Fintype.card_coe, card_evenSets, Module.finrank_matrix, Module.finrank_self,
      Fintype.card_fin]
  exact (linearIndependent_kets hJ hγ).span_eq_top_of_card_eq_finrank' hcard

/-- **The sixteen common outcomes are complete**: every vector of the pair is
`C = Σ_S ⟨S|C⟩ |S⟩` over the even sets of lines. -/
theorem kets_complete (hJ : IsPairing J) (hγ : IsFrame J γ) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    C = ∑ S ∈ evenSets, inner (ketS J γ S) C • ketS J γ S := by
  have hC : C ∈ Submodule.span ℂ (Set.range fun S : evenSets => ketS J γ S.1) := by
    rw [span_kets hJ hγ]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).1 hC
  have hcoef : ∀ T : evenSets, inner (ketS J γ T.1) C = c T := by
    intro T
    rw [← hc, inner_sum_right, Finset.sum_eq_single T]
    · rw [inner_smul_right, inner_ketS_self hJ hγ, mul_one]
    · intro b _ hb
      rw [inner_smul_right, inner_ketS_of_ne hγ (mem_evenSets.1 T.2) (mem_evenSets.1 b.2)
        (fun e => hb (Subtype.ext e.symm)), mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ T) h'
  calc C = ∑ T : evenSets, c T • ketS J γ T.1 := hc.symm
    _ = ∑ T : evenSets, inner (ketS J γ T.1) C • ketS J γ T.1 :=
        Finset.sum_congr rfl fun T _ => by rw [hcoef T]
    _ = ∑ S ∈ evenSets, inner (ketS J γ S) C • ketS J γ S :=
        Finset.sum_coe_sort evenSets fun S => inner (ketS J γ S) C • ketS J γ S

/-! ## 6. Four tests of equal answers -/

theorem equalTest_add (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 5)
    (C C' : Matrix (Fin 4) (Fin 4) ℂ) :
    equalTest γ j (C + C') = equalTest γ j C + equalTest γ j C' := by
  unfold equalTest
  rw [Matrix.mul_add, Matrix.add_mul]
  module

theorem equalTest_smul (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 5) (a : ℂ)
    (C : Matrix (Fin 4) (Fin 4) ℂ) : equalTest γ j (a • C) = a • equalTest γ j C := by
  unfold equalTest
  rw [Matrix.mul_smul, Matrix.smul_mul]
  module

/-- The test of equal answers on `j` as a linear map. -/
def equalTestₗ (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 5) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun := equalTest γ j
  map_add' := equalTest_add γ j
  map_smul' a C := equalTest_smul γ j a C

theorem equalTestₗ_apply (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 5)
    (C : Matrix (Fin 4) (Fin 4) ℂ) : equalTestₗ γ j C = equalTest γ j C := rfl

/-- Tests applied one after another act on a combination term by term. -/
theorem foldr_equalTest_sum (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (f : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    ∀ l : List (Fin 5),
      l.foldr (equalTest γ) (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • l.foldr (equalTest γ) (f i)
  | [] => rfl
  | j :: l => by
      simp only [List.foldr_cons]
      rw [foldr_equalTest_sum γ s c f l]
      have e := map_sum (equalTestₗ γ j) (fun i => c i • l.foldr (equalTest γ) (f i)) s
      simp only [map_smul, equalTestₗ_apply] at e
      exact e

/-- Tests applied one after another to `|S⟩`: the outcome stays when none of the lines is in `S`,
and is removed otherwise. -/
theorem foldr_equalTest_ketS (hγ : IsFrame J γ) {S : Finset (Fin 5)} (hS : Even S.card) :
    ∀ l : List (Fin 5),
      l.foldr (equalTest γ) (ketS J γ S) = if ∀ j ∈ l, j ∉ S then ketS J γ S else 0
  | [] => by simp
  | j :: l => by
      rw [List.foldr_cons, foldr_equalTest_ketS hγ hS l]
      by_cases hl : ∀ i ∈ l, i ∉ S
      · rw [ite_eq_left hl, equalTest_ketS hγ hS j]
        by_cases hj : j ∈ S
        · rw [ite_eq_left hj, ite_eq_right]
          intro h
          exact h j (List.mem_cons.2 (Or.inl rfl)) hj
        · rw [ite_eq_right hj, ite_eq_left]
          intro i hi
          rcases List.mem_cons.1 hi with hij | hi'
          · rw [hij]
            exact hj
          · exact hl i hi'
      · rw [ite_eq_right hl, ite_eq_right]
        · unfold equalTest
          simp
        · intro h
          exact hl fun i hi => h i (List.mem_cons.2 (Or.inr hi))

/-- An even set of lines that is not empty has a line other than any given line. -/
theorem exists_mem_ne_of_even :
    ∀ d : Fin 5, ∀ S : Finset (Fin 5), Even S.card → S ≠ ∅ → ∃ j ∈ S, j ≠ d := by
  decide +kernel

/-- Tests of equal answers on a list of lines that contains every line except possibly `d` give the
projector on the outcome of equal answers. -/
theorem tests_proj_empty (hJ : IsPairing J) (hγ : IsFrame J γ) {d : Fin 5} {l : List (Fin 5)}
    (hl : ∀ j, j ≠ d → j ∈ l) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    l.foldr (equalTest γ) C = proj J γ ∅ C := by
  unfold proj
  conv_lhs => rw [kets_complete hJ hγ C]
  rw [foldr_equalTest_sum, Finset.sum_eq_single ∅]
  · rw [foldr_equalTest_ketS hγ even_card_empty l,
      ite_eq_left (show ∀ j ∈ l, j ∉ (∅ : Finset (Fin 5)) by simp)]
  · intro S hS hS0
    obtain ⟨j, hjS, hjd⟩ := exists_mem_ne_of_even d S (mem_evenSets.1 hS) hS0
    rw [foldr_equalTest_ketS hγ (mem_evenSets.1 hS) l,
      ite_eq_right (fun h => h j (hl j hjd) hjS), smul_zero]
  · intro h
    exact absurd (mem_evenSets.2 even_card_empty) h

/-- **Four equal answers force the fifth**: for every line `d` and every list `l` of the four other
lines, in any order, the tests of equal answers on the lines of `l` are the projector `Π_∅`. -/
theorem four_tests (hJ : IsPairing J) (hγ : IsFrame J γ) (d : Fin 5) (l : List (Fin 5))
    (hl : ∀ j, j ∈ l ↔ j ≠ d) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    l.foldr (equalTest γ) C = proj J γ ∅ C :=
  tests_proj_empty hJ hγ (fun j hj => (hl j).2 hj) C

/-! ## 7. The early end -/

theorem proj_add (S : Finset (Fin 5)) (C C' : Matrix (Fin 4) (Fin 4) ℂ) :
    proj J γ S (C + C') = proj J γ S C + proj J γ S C' := by
  unfold proj
  rw [inner_add_right, add_smul]

theorem proj_sub (S : Finset (Fin 5)) (C C' : Matrix (Fin 4) (Fin 4) ℂ) :
    proj J γ S (C - C') = proj J γ S C - proj J γ S C' := by
  unfold proj
  rw [inner_sub_right, sub_smul]

theorem proj_smul (S : Finset (Fin 5)) (a : ℂ) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    proj J γ S (a • C) = a • proj J γ S C := by
  unfold proj
  rw [inner_smul_right, mul_smul]

theorem proj_ketS (hJ : IsPairing J) (hγ : IsFrame J γ) {S S' : Finset (Fin 5)} (hS : Even S.card)
    (hS' : Even S'.card) : proj J γ S (ketS J γ S') = if S = S' then ketS J γ S else 0 := by
  unfold proj
  rw [inner_ketS hJ hγ hS hS']
  split_ifs
  · exact one_smul ℂ _
  · exact zero_smul ℂ _

/-- `Π_S Π_∅ = [S = ∅] Π_∅` for even `S`. -/
theorem proj_proj (hJ : IsPairing J) (hγ : IsFrame J γ) {S : Finset (Fin 5)} (hS : Even S.card)
    (C : Matrix (Fin 4) (Fin 4) ℂ) :
    proj J γ S (proj J γ ∅ C) = if S = ∅ then proj J γ ∅ C else 0 := by
  have e : proj J γ ∅ C = inner (ketS J γ ∅) C • ketS J γ ∅ := rfl
  rw [e, proj_smul, proj_ketS hJ hγ hS even_card_empty]
  split_ifs with h
  · rw [h]
  · rw [smul_zero]

/-- **A kept turn vanishes on the outcome of equal answers**: `K_turn Π_∅ = 0` for `S ≠ ∅`. -/
theorem turnOp_proj_empty (hJ : IsPairing J) (hγ : IsFrame J γ) {S : Finset (Fin 5)}
    (hS : Even S.card) (hS0 : S ≠ ∅) (s : Fin 5) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    turnOp J γ s S (proj J γ ∅ C) = 0 := by
  unfold turnOp
  rw [proj_proj hJ hγ hS, ite_eq_right hS0, Matrix.mul_zero]

/-- **A whole closed word starts at the outcome of equal answers**: `K_word Π_∅ = K_word`. -/
theorem wordOp_proj_empty (hJ : IsPairing J) (hγ : IsFrame J γ) (w : List (Fin 5))
    (C : Matrix (Fin 4) (Fin 4) ℂ) : wordOp J γ w (proj J γ ∅ C) = wordOp J γ w C := by
  unfold wordOp
  rw [proj_proj hJ hγ even_card_empty, ite_eq_left rfl]

theorem turnOp_ketS (hJ : IsPairing J) (hγ : IsFrame J γ) {S S' : Finset (Fin 5)}
    (hS : Even S.card) (hS' : Even S'.card) (s : Fin 5) :
    turnOp J γ s S (ketS J γ S') = if S = S' then γ s * ketS J γ S else 0 := by
  unfold turnOp
  rw [proj_ketS hJ hγ hS hS']
  split_ifs
  · rfl
  · exact Matrix.mul_zero _

theorem wordOp_ketS (hJ : IsPairing J) (hγ : IsFrame J γ) {S' : Finset (Fin 5)} (hS' : Even S'.card)
    (w : List (Fin 5)) :
    wordOp J γ w (ketS J γ S') = if S' = ∅ then gprod γ w.reverse * ketS J γ ∅ else 0 := by
  unfold wordOp
  by_cases h : S' = ∅
  · subst h
    rw [proj_ketS hJ hγ even_card_empty even_card_empty, ite_eq_left rfl, ite_eq_left rfl]
  · rw [proj_ketS hJ hγ even_card_empty hS', ite_eq_right (Ne.symm h), ite_eq_right h,
      Matrix.mul_zero]

/-- On every common outcome a kept turn (`S ≠ ∅`) or a whole closed word vanishes. -/
theorem cross_zero (hJ : IsPairing J) (hγ : IsFrame J γ) {S : Finset (Fin 5)} (hS : Even S.card)
    (hS0 : S ≠ ∅) (s : Fin 5) (w : List (Fin 5)) {S' : Finset (Fin 5)} (hS' : Even S'.card) :
    turnOp J γ s S (ketS J γ S') = 0 ∨ wordOp J γ w (ketS J γ S') = 0 := by
  by_cases h : S' = ∅
  · left
    rw [turnOp_ketS hJ hγ hS hS', ite_eq_right (fun e => hS0 (e.trans h))]
  · right
    rw [wordOp_ketS hJ hγ hS' w, ite_eq_right h]

/-- **The cross term vanishes for every continuation**: for `S ≠ ∅`, on every common outcome one of
`K_turn`, `K_word` vanishes, so `Tr(K_turn† X K_word) = Σ_{S'} ⟨K_turn S', X (K_word S')⟩ = 0` for every
map `X` of the vectors of the pair with `X 0 = 0`, and the same with the two exchanged. -/
theorem cross_term (hJ : IsPairing J) (hγ : IsFrame J γ) {S : Finset (Fin 5)} (hS : Even S.card)
    (hS0 : S ≠ ∅) (s : Fin 5) (w : List (Fin 5))
    (X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) (hX : X 0 = 0) :
    (∀ S' : Finset (Fin 5), Even S'.card →
        turnOp J γ s S (ketS J γ S') = 0 ∨ wordOp J γ w (ketS J γ S') = 0) ∧
      ∑ S' ∈ evenSets, inner (turnOp J γ s S (ketS J γ S')) (X (wordOp J γ w (ketS J γ S'))) = 0 ∧
      ∑ S' ∈ evenSets, inner (wordOp J γ w (ketS J γ S')) (X (turnOp J γ s S (ketS J γ S'))) = 0 := by
  refine ⟨fun S' hS' => cross_zero hJ hγ hS hS0 s w hS', ?_, ?_⟩
  · refine Finset.sum_eq_zero fun S' hS' => ?_
    rcases cross_zero hJ hγ hS hS0 s w (mem_evenSets.1 hS') with h | h
    · rw [h, inner_zero_left]
    · rw [h, hX, inner_zero_right]
  · refine Finset.sum_eq_zero fun S' hS' => ?_
    rcases cross_zero hJ hγ hS hS0 s w (mem_evenSets.1 hS') with h | h
    · rw [h, hX, inner_zero_right]
    · rw [h, inner_zero_left]

/-- The same for the closed word made `j` times. -/
theorem cross_term_repeat (hJ : IsPairing J) (hγ : IsFrame J γ) {S : Finset (Fin 5)}
    (hS : Even S.card) (hS0 : S ≠ ∅) (s : Fin 5) (w : List (Fin 5)) (j : ℕ)
    (X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) (hX : X 0 = 0) :
    (∀ S' : Finset (Fin 5), Even S'.card →
        turnOp J γ s S (ketS J γ S') = 0 ∨ wordOp J γ (List.replicate j w).flatten (ketS J γ S') = 0) ∧
      ∑ S' ∈ evenSets, inner (turnOp J γ s S (ketS J γ S'))
          (X (wordOp J γ (List.replicate j w).flatten (ketS J γ S'))) = 0 ∧
      ∑ S' ∈ evenSets, inner (wordOp J γ (List.replicate j w).flatten (ketS J γ S'))
          (X (turnOp J γ s S (ketS J γ S'))) = 0 :=
  cross_term hJ hγ hS hS0 s (List.replicate j w).flatten X hX

/-- Every linear map is a continuation. -/
theorem cross_term_linear (hJ : IsPairing J) (hγ : IsFrame J γ) {S : Finset (Fin 5)}
    (hS : Even S.card) (hS0 : S ≠ ∅) (s : Fin 5) (w : List (Fin 5))
    (X : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ S' ∈ evenSets, inner (turnOp J γ s S (ketS J γ S')) (X (wordOp J γ w (ketS J γ S'))) = 0 ∧
      ∑ S' ∈ evenSets, inner (wordOp J γ w (ketS J γ S')) (X (turnOp J γ s S (ketS J γ S'))) = 0 :=
  (cross_term hJ hγ hS hS0 s w X (map_zero X)).2

/-- `γ_s ⊗ 1` keeps the inner product. -/
theorem inner_gamma_mul (hγ : IsFrame J γ) (s : Fin 5) (C C' : Matrix (Fin 4) (Fin 4) ℂ) :
    inner (γ s * C) (γ s * C') = inner C C' := by
  unfold inner
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (γ s)ᴴ, gamma_herm hγ,
    gamma_sq hγ, Matrix.one_mul]

/-- **Without `X 0 = 0` the cross term need not vanish**: for the constant map with the value
`γ_s |S⟩` it is one. -/
theorem cross_term_constant (hJ : IsPairing J) (hγ : IsFrame J γ) {S : Finset (Fin 5)}
    (hS : Even S.card) (s : Fin 5) :
    ∑ S' ∈ evenSets, inner (turnOp J γ s S (ketS J γ S')) (γ s * ketS J γ S) = 1 := by
  rw [Finset.sum_eq_single S]
  · rw [turnOp_ketS hJ hγ hS hS s, ite_eq_left rfl, inner_gamma_mul hγ, inner_ketS_self hJ hγ]
  · intro S' hS' hne
    rw [turnOp_ketS hJ hγ hS (mem_evenSets.1 hS') s, ite_eq_right (Ne.symm hne), inner_zero_left]
  · intro h
    exact absurd (mem_evenSets.2 hS) h

/-! ## 8. The half turn at the early end -/

theorem halfTurn_halfTurn (hJ : IsPairing J) (hγ : IsFrame J γ) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    halfTurn J γ (halfTurn J γ C) = C := by
  unfold halfTurn
  rw [proj_sub, proj_smul, proj_proj hJ hγ even_card_empty, ite_eq_left rfl]
  module

theorem inner_halfTurn (hJ : IsPairing J) (hγ : IsFrame J γ) (C C' : Matrix (Fin 4) (Fin 4) ℂ) :
    inner (halfTurn J γ C) (halfTurn J γ C') = inner C C' := by
  have hee : inner (ketS J γ ∅) (ketS J γ ∅) = 1 := inner_ketS_self hJ hγ ∅
  have hCe : inner C (ketS J γ ∅) = star (inner (ketS J γ ∅) C) := inner_conj (ketS J γ ∅) C
  have h2 : star (2 : ℂ) = 2 := star_ofNat 2
  unfold halfTurn proj
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee, hCe, h2]
  ring

theorem turnOp_halfTurn (hJ : IsPairing J) (hγ : IsFrame J γ) {S : Finset (Fin 5)}
    (hS : Even S.card) (hS0 : S ≠ ∅) (s : Fin 5) (C : Matrix (Fin 4) (Fin 4) ℂ) :
    turnOp J γ s S (halfTurn J γ C) = turnOp J γ s S C := by
  unfold turnOp halfTurn
  rw [proj_sub, proj_smul, proj_proj hJ hγ hS, ite_eq_right hS0, smul_zero, sub_zero]

theorem wordOp_halfTurn (hJ : IsPairing J) (hγ : IsFrame J γ) (w : List (Fin 5))
    (C : Matrix (Fin 4) (Fin 4) ℂ) : wordOp J γ w (halfTurn J γ C) = -wordOp J γ w C := by
  unfold wordOp halfTurn
  rw [proj_sub, proj_smul, proj_proj hJ hγ even_card_empty, ite_eq_left rfl, ← Matrix.mul_neg]
  congr 1
  module

/-- **The half turn at the early end** is an involution that keeps the inner product; it keeps every
kept turn and reverses every whole closed word. -/
theorem halfTurn_facts (hJ : IsPairing J) (hγ : IsFrame J γ) (C C' : Matrix (Fin 4) (Fin 4) ℂ) :
    halfTurn J γ (halfTurn J γ C) = C ∧
      inner (halfTurn J γ C) (halfTurn J γ C') = inner C C' ∧
      (∀ (s : Fin 5) (S : Finset (Fin 5)), Even S.card → S ≠ ∅ →
        turnOp J γ s S (halfTurn J γ C) = turnOp J γ s S C) ∧
      ∀ w : List (Fin 5), wordOp J γ w (halfTurn J γ C) = -wordOp J γ w C :=
  ⟨halfTurn_halfTurn hJ hγ C, inner_halfTurn hJ hγ C C',
    fun s _ hS hS0 => turnOp_halfTurn hJ hγ hS hS0 s C, fun w => wordOp_halfTurn hJ hγ w C⟩

/-! ## 9. The control: the late end -/

/-- A sorted set of lines is the list of all lines, filtered. -/
theorem sort_eq_filter (S : Finset (Fin 5)) :
    S.sort (· ≤ ·) = (List.finRange 5).filter (fun i => decide (i ∈ S)) := by
  apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort S)
  · rw [List.sortedLT_iff_pairwise]
    exact (List.pairwise_lt_finRange 5).filter _
  · intro a
    simp [Finset.mem_sort, List.mem_filter, List.mem_finRange]

theorem sort_erase_univ :
    (Finset.univ.erase (0 : Fin 5)).sort (· ≤ ·) = [1, 2, 3, 4] ∧
      (Finset.univ.erase (1 : Fin 5)).sort (· ≤ ·) = [0, 2, 3, 4] ∧
      (Finset.univ.erase (2 : Fin 5)).sort (· ≤ ·) = [0, 1, 3, 4] ∧
      (Finset.univ.erase (3 : Fin 5)).sort (· ≤ ·) = [0, 1, 2, 4] ∧
      (Finset.univ.erase (4 : Fin 5)).sort (· ≤ ·) = [0, 1, 2, 3] := by
  simp only [sort_eq_filter]
  decide +kernel

/-- Two different lines anticommute past a vector: `γ_s γ_t X = −γ_t γ_s X`. -/
theorem gamma_swap (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    γ s * (γ t * X) = -(γ t * (γ s * X)) := by
  rw [← Matrix.mul_assoc, gamma_anticomm hγ hst, Matrix.neg_mul, Matrix.mul_assoc]

theorem gprod_five (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    gprod γ [0, 1, 2, 3, 4] = γ 0 * γ 1 * γ 2 * γ 3 * γ 4 := by
  simp [gprod, Matrix.mul_assoc]

/-- `γ_h` times the ordered product of the four other lines is `±` the product of the five. -/
theorem gamma_mul_gprod_erase (hγ : IsFrame J γ) (h : Fin 5) :
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
      γ h * gprod γ ((Finset.univ.erase h).sort (· ≤ ·)) = e • gprod γ [0, 1, 2, 3, 4] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sort_erase_univ
  have key : ∀ h : Fin 5, h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by decide
  rcases key h with rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [h0, one_smul]
    simp only [gprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [h1, neg_smul, one_smul]
    simp only [gprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      gamma_swap hγ (show (1 : Fin 5) ≠ 0 by decide)]
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [h2, one_smul]
    simp only [gprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      gamma_swap hγ (show (2 : Fin 5) ≠ 0 by decide), gamma_swap hγ (show (2 : Fin 5) ≠ 1 by decide),
      mul_neg, neg_neg]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [h3, neg_smul, one_smul]
    simp only [gprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      gamma_swap hγ (show (3 : Fin 5) ≠ 0 by decide), gamma_swap hγ (show (3 : Fin 5) ≠ 1 by decide),
      gamma_swap hγ (show (3 : Fin 5) ≠ 2 by decide), mul_neg, neg_neg]
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [h4, one_smul]
    simp only [gprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      gamma_swap hγ (show (4 : Fin 5) ≠ 0 by decide), gamma_swap hγ (show (4 : Fin 5) ≠ 1 by decide),
      gamma_swap hγ (show (4 : Fin 5) ≠ 2 by decide), gamma_swap hγ (show (4 : Fin 5) ≠ 3 by decide),
      mul_neg, neg_neg]

/-- **The last turn of a closed word ends at the outcome of equal answers**: the step along `h` from
the outcome of the four lines other than `h` gives `±|∅⟩`. -/
theorem late_end_turn (hJ : IsPairing J) (hγ : IsFrame J γ) (h : Fin 5) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ γ h * ketS J γ (Finset.univ.erase h) = c • ketS J γ ∅ := by
  obtain ⟨e, he, hmove⟩ := gamma_mul_gprod_erase hγ h
  rw [gprod_five] at hmove
  rw [ketS_empty]
  unfold ketS
  rw [← Matrix.mul_assoc, hmove, Matrix.smul_mul]
  rcases frame_product hJ hγ.shared hγ.rel with hω | hω
  · exact ⟨e, he, by rw [hω, Matrix.one_mul]⟩
  · refine ⟨-e, ?_, by rw [hω, Matrix.neg_mul, Matrix.one_mul, smul_neg, neg_smul]⟩
    rcases he with rfl | rfl
    · right
      rfl
    · left
      ring

/-- **The closed word `k h k h`**: `γ_h γ_k γ_h γ_k = −1` for two different lines. -/
theorem late_end_word (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k) : gprod γ [h, k, h, k] = -1 := by
  simp only [gprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [gamma_swap hγ hhk, ← Matrix.mul_assoc (γ h) (γ h), gamma_sq hγ, Matrix.one_mul, gamma_sq hγ]

/-- **The control with the late end only**: the last turn of the closed word `k h k h` (from the
outcome `Finset.univ.erase h`, along `h`) and the whole word (from `∅`) both end at the outcome `∅`. -/
theorem late_end (hJ : IsPairing J) (hγ : IsFrame J γ) :
    (∀ h : Fin 5, ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
        γ h * ketS J γ (Finset.univ.erase h) = c • ketS J γ ∅) ∧
      ∀ h k : Fin 5, h ≠ k → gprod γ [h, k, h, k] = -1 :=
  ⟨late_end_turn hJ hγ, fun _ _ hhk => late_end_word hγ hhk⟩

/-- Kept with their late ends only, the last turn of `k h k h` and the whole word overlap with modulus
one: they are not orthogonal. -/
theorem late_end_overlap (hJ : IsPairing J) (hγ : IsFrame J γ) {h k : Fin 5} (hhk : h ≠ k) :
    ‖inner (γ h * ketS J γ (Finset.univ.erase h)) (gprod γ [h, k, h, k] * ketS J γ ∅)‖ = 1 := by
  obtain ⟨c, hc, hturn⟩ := late_end_turn hJ hγ h
  rw [hturn, late_end_word hγ hhk, Matrix.neg_mul, Matrix.one_mul, inner_neg_right, inner_smul_left,
    inner_ketS_self hJ hγ, mul_one, norm_neg]
  rcases hc with rfl | rfl <;> simp

/-! ## 10. The squared length of the two parts -/

/-- **The squared length of the two parts together is the sum**: a part with `Π_∅ C₁ = 0` and a part
with `Π_∅ C₂ = C₂` are orthogonal. -/
theorem sum_of_squares {C₁ C₂ : Matrix (Fin 4) (Fin 4) ℂ} (h₁ : proj J γ ∅ C₁ = 0)
    (h₂ : proj J γ ∅ C₂ = C₂) : inner (C₁ + C₂) (C₁ + C₂) = inner C₁ C₁ + inner C₂ C₂ := by
  unfold proj at h₁ h₂
  have hcross : inner C₁ C₂ = 0 ∧ inner C₂ C₁ = 0 := by
    rcases smul_eq_zero.1 h₁ with ha | he
    · constructor
      · rw [← h₂, inner_smul_right, inner_conj (ketS J γ ∅) C₁, ha, star_zero, mul_zero]
      · rw [← h₂, inner_smul_left, ha, mul_zero]
    · rw [he, smul_zero] at h₂
      rw [← h₂, inner_zero_right, inner_zero_left]
      exact ⟨rfl, rfl⟩
  rw [inner_add_left, inner_add_right, inner_add_right, hcross.1, hcross.2]
  ring

end ClosedDescription.EarlyEnd

end
