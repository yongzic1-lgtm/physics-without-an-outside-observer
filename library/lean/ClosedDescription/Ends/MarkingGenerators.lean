import Mathlib
import ClosedDescription.Ends.EndpointWeights.Frames
import ClosedDescription.Ends.Markings

/-!
# The generators of the four markings are one family

A turn enters an outcome along the line `k` and leaves along the line `h`; `C` is the set of its three other
lines. Each of the four markings of a turn (no line, `{h}`, `{h, k}`, `C`) has a real space of generators, and
the turns that a marking leaves unchanged are counted with these spaces (`EndpointWeights.leaves_R0` to
`EndpointWeights.leaves_R3`). The four spaces stand twice in the library.

* Written by their definitions, for any two lines (`EndpointWeights.R0` to `EndpointWeights.R3`):
  `R₀ = 𝔰𝔬(5)`, spanned by `E_st − E_ts`; `R₁`, spanned by `E_kh − E_hk`, `i(E_hk + E_kh)` and
  `i(4E_hh − Σ_{t≠h} E_tt)`; `R₂ = ℝ i(E_kk − ⅓ Σ_{a∈C} E_aa)`; `R₃`, the traceless anti-Hermitian matrices that
  vanish on `ε_h` and `ε_k` and keep `V_C`.
* Derived for the lines `h = 0`, `k = 1` (`Markings.R1`, `Markings.R2`, `Markings.R3`): the traceless relative
  rotations that keep the plane `V_hk` form a space of dimension twelve, which splits orthogonally into the
  three rotations that move the line of departure, the charge, and the eight mixings of the three other lines.

This chapter shows that they are the same spaces.

* At the lines `0, 1` the spaces given by their definitions are the derived ones (`R1_zero_one`,
  `R2_zero_one`, `R3_zero_one`).
* A renaming `σ` of the five lines reads a matrix in its names, `(X.submatrix σ σ) i j = X (σ i) (σ j)`; it
  carries every generator at the lines `σ h, σ k` to the same generator at `h, k`, so `X` lies in a space at
  `(σ 0, σ 1)` exactly when `X.submatrix σ σ` lies in the space at `(0, 1)` (`R1_rename`, `R2_rename`,
  `R3_rename`).
* For every two lines `h ≠ k` there is a renaming with `σ 0 = h` and `σ 1 = k`, and for every such renaming the
  spaces at `(h, k)` are the derived spaces read in the names of `σ` (`generators_derived`).
* `R₀` is the space of real antisymmetric matrices, of dimension ten, and every renaming keeps it (`R0_eq`).
* The three derived spaces are orthogonal for `⟨X, Y⟩ = Re Tr(X† Y)` (`derived_orthogonal`, which is
  `Markings.R_orthogonal` read on the elements of the spaces).
* The two lines of a turn are not interchangeable: the spaces `R₁`, `R₂` at `(1, 0)` are not the derived
  ones, while `R₃` does not depend on the order of the two lines (`order_matters`).

Hence the count of the turns that a marking leaves unchanged rests on the derived generators.

Thing: the four spaces of generators of the markings of a turn, written for any two lines and derived for the
lines `0, 1`.
Unknown: whether the spaces given by their definitions are the derived ones, for every pair of lines.
Uses: `EndpointWeights.R0` to `EndpointWeights.R3` and their generators, `EndpointWeights.mem_lineC`,
`EndpointWeights.genR1c_apply`, `EndpointWeights.genR2_apply`; `Markings.R1`, `Markings.R2`, `Markings.R3`,
`Markings.R3_eq`, `Markings.R_orthogonal`, `Markings.ip_eq_sum`, `Markings.finrank_antiSupp`.
Gives: `marking_generators` (the spaces at `0, 1` and `generators_derived` in one statement); `R0_eq`;
`derived_orthogonal`; `order_matters`.
-/

namespace ClosedDescription.MarkingGenerators

open Matrix

noncomputable section

/-! ## 1. At the lines `0` and `1` -/

/-- The derived element of `R₁` with coordinates `w` is
`w₀ (E_kh − E_hk) + w₁ i(E_hk + E_kh) + w₂ i(4E_hh − Σ_{t≠h} E_tt)` at `h = 0`, `k = 1`. -/
theorem lComb_emb1 (w : Fin 3 → ℝ) :
    Markings.lComb (Markings.emb1 w) =
      w 0 • EndpointWeights.genR1a 0 1 + w 1 • EndpointWeights.genR1b 0 1 +
        w 2 • EndpointWeights.genR1c 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Markings.lComb, Markings.emb1, EndpointWeights.genR1a, EndpointWeights.genR1b,
      EndpointWeights.genR1c_apply, mul_comm]

/-- The derived element of `R₂` with coordinate `t` is `t₀ i(E_kk − ⅓ Σ_{a∈C} E_aa)` at `h = 0`,
`k = 1`. -/
theorem lComb_emb2 (t : Fin 1 → ℝ) :
    Markings.lComb (Markings.emb2 t) = t 0 • EndpointWeights.genR2 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Markings.lComb, Markings.emb2, EndpointWeights.genR2_apply] <;> ring

/-- **`R₁` at the lines `0, 1` is the derived `R₁`.** -/
theorem R1_zero_one : EndpointWeights.R1 0 1 = Markings.R1 := by
  apply le_antisymm
  · rw [EndpointWeights.R1, Submodule.span_le]
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by rw [LinearMap.comp_apply, Markings.lCombₗ_apply, lComb_emb1]; simp⟩
    · exact ⟨![0, 1, 0], by rw [LinearMap.comp_apply, Markings.lCombₗ_apply, lComb_emb1]; simp⟩
    · exact ⟨![0, 0, 1], by rw [LinearMap.comp_apply, Markings.lCombₗ_apply, lComb_emb1]; simp⟩
  · rintro X ⟨w, rfl⟩
    rw [LinearMap.comp_apply, Markings.lCombₗ_apply, lComb_emb1, EndpointWeights.R1]
    refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
      (Submodule.smul_mem _ _ ?_) <;>
      exact Submodule.subset_span (by simp)

/-- **`R₂` at the lines `0, 1` is the derived `R₂`.** -/
theorem R2_zero_one : EndpointWeights.R2 0 1 = Markings.R2 := by
  apply le_antisymm
  · rw [EndpointWeights.R2, Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨![1], by rw [LinearMap.comp_apply, Markings.lCombₗ_apply, lComb_emb2]; simp⟩
  · rintro X ⟨t, rfl⟩
    rw [LinearMap.comp_apply, Markings.lCombₗ_apply, lComb_emb2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- The entries that vanish in a relative rotation keeping `V_hk`, at `h = 0`, `k = 1`: those of the
columns `0`, `1` and those between `C` and `{0, 1}`. -/
theorem block_cases : ∀ a b : Fin 5, ((a : ℕ) < 2 ↔ ¬(b : ℕ) < 2) →
    (b ∈ EndpointWeights.lineC 0 1 ∧ a ∉ EndpointWeights.lineC 0 1) ∨ b = 0 ∨ b = 1 := by
  decide +kernel

theorem block_of_lineC : ∀ a r : Fin 5, a ∈ EndpointWeights.lineC 0 1 →
    r ∉ EndpointWeights.lineC 0 1 → ((r : ℕ) < 2 ↔ ¬(a : ℕ) < 2) := by
  decide +kernel

/-- **`R₃` at the lines `0, 1` is the derived `R₃`** (the first is a set given by conditions, the second a
real subspace). -/
theorem R3_zero_one :
    EndpointWeights.R3 0 1 = (Markings.R3 : Set (Matrix (Fin 5) (Fin 5) ℂ)) := by
  ext X
  rw [SetLike.mem_coe, ← Markings.R3_eq]
  constructor
  · rintro ⟨hH, htr, h0, h1, hC⟩
    refine ⟨⟨⟨hH, htr, fun a b hab => ?_⟩, h0⟩, h1⟩
    rcases block_cases a b hab with ⟨hb, ha⟩ | rfl | rfl
    · exact hC b hb a ha
    · exact h0 a
    · exact h1 a
  · rintro ⟨⟨⟨hH, htr, hab⟩, h0⟩, h1⟩
    exact ⟨hH, htr, h0, h1, fun a ha r hr => hab r a (block_of_lineC a r ha hr)⟩

/-! ## 2. In the names of the lines -/

/-- A matrix read in the names of a renaming `σ` of the lines: the entry at `i j` is `X (σ i) (σ j)`. -/
def rename (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℂ where
  toFun X := X.submatrix σ σ
  map_add' X Y := by
    ext i j
    simp
  map_smul' c X := by
    ext i j
    simp

theorem rename_apply (σ : Equiv.Perm (Fin 5)) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    rename σ X = X.submatrix σ σ := rfl

/-- Reading back in the names of the inverse renaming. -/
theorem submatrix_symm (σ : Equiv.Perm (Fin 5)) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    (X.submatrix σ σ).submatrix σ.symm σ.symm = X := by
  ext i j
  simp

theorem genR1a_rename (σ : Equiv.Perm (Fin 5)) (h k : Fin 5) :
    (EndpointWeights.genR1a (σ h) (σ k)).submatrix σ σ = EndpointWeights.genR1a h k := by
  ext i j
  simp [EndpointWeights.genR1a, Matrix.single_apply]

theorem genR1b_rename (σ : Equiv.Perm (Fin 5)) (h k : Fin 5) :
    (EndpointWeights.genR1b (σ h) (σ k)).submatrix σ σ = EndpointWeights.genR1b h k := by
  ext i j
  simp [EndpointWeights.genR1b, Matrix.single_apply, mul_add, mul_ite]

theorem genR1c_rename (σ : Equiv.Perm (Fin 5)) (h : Fin 5) :
    (EndpointWeights.genR1c (σ h)).submatrix σ σ = EndpointWeights.genR1c h := by
  ext i j
  simp [EndpointWeights.genR1c_apply]

theorem genR2_rename (σ : Equiv.Perm (Fin 5)) (h k : Fin 5) :
    (EndpointWeights.genR2 (σ h) (σ k)).submatrix σ σ = EndpointWeights.genR2 h k := by
  ext i j
  simp [EndpointWeights.genR2_apply]

/-- A renaming carries `R₁` at the lines `σ h, σ k` onto `R₁` at `h, k`. -/
theorem R1_map_rename (σ : Equiv.Perm (Fin 5)) (h k : Fin 5) :
    (EndpointWeights.R1 (σ h) (σ k)).map (rename σ) = EndpointWeights.R1 h k := by
  simp only [EndpointWeights.R1, Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
    rename_apply, genR1a_rename, genR1b_rename, genR1c_rename]

/-- A renaming carries `R₂` at the lines `σ h, σ k` onto `R₂` at `h, k`. -/
theorem R2_map_rename (σ : Equiv.Perm (Fin 5)) (h k : Fin 5) :
    (EndpointWeights.R2 (σ h) (σ k)).map (rename σ) = EndpointWeights.R2 h k := by
  simp only [EndpointWeights.R2, Submodule.map_span, Set.image_singleton, rename_apply, genR2_rename]

/-- For a family of spaces carried onto itself by every renaming, membership at `σ h, σ k` is membership
at `h, k` in the names of `σ`. -/
theorem mem_of_map_rename {P : Fin 5 → Fin 5 → Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hP : ∀ (σ : Equiv.Perm (Fin 5)) (h k : Fin 5), (P (σ h) (σ k)).map (rename σ) = P h k)
    (σ : Equiv.Perm (Fin 5)) (h k : Fin 5) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    X ∈ P (σ h) (σ k) ↔ X.submatrix σ σ ∈ P h k := by
  constructor
  · intro hX
    rw [← hP σ h k, ← rename_apply]
    exact Submodule.mem_map_of_mem hX
  · intro hX
    have h1 : X.submatrix σ σ ∈ P (σ.symm (σ h)) (σ.symm (σ k)) := by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hX
    have h2 := Submodule.mem_map_of_mem (f := rename σ.symm) h1
    rwa [hP σ.symm (σ h) (σ k), rename_apply, submatrix_symm] at h2

/-- **`R₁` in the names of the lines.** -/
theorem R1_rename (σ : Equiv.Perm (Fin 5)) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    X ∈ EndpointWeights.R1 (σ 0) (σ 1) ↔ X.submatrix σ σ ∈ EndpointWeights.R1 0 1 :=
  mem_of_map_rename (P := EndpointWeights.R1) R1_map_rename σ 0 1 X

/-- **`R₂` in the names of the lines.** -/
theorem R2_rename (σ : Equiv.Perm (Fin 5)) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    X ∈ EndpointWeights.R2 (σ 0) (σ 1) ↔ X.submatrix σ σ ∈ EndpointWeights.R2 0 1 :=
  mem_of_map_rename (P := EndpointWeights.R2) R2_map_rename σ 0 1 X

theorem forall_rename (σ : Equiv.Perm (Fin 5)) (P : Fin 5 → Fin 5 → Prop) :
    (∀ i j, P i j) ↔ ∀ i j, P (σ i) (σ j) :=
  ⟨fun H _ _ => H _ _, fun H i j => by simpa using H (σ.symm i) (σ.symm j)⟩

theorem antiHermitian_rename (σ : Equiv.Perm (Fin 5)) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    Xᴴ = -X ↔ (X.submatrix σ σ)ᴴ = -(X.submatrix σ σ) := by
  constructor
  · intro H
    ext i j
    have := congrFun (congrFun H (σ i)) (σ j)
    simpa [Matrix.conjTranspose_apply] using this
  · intro H
    ext i j
    have := congrFun (congrFun H (σ.symm i)) (σ.symm j)
    simpa [Matrix.conjTranspose_apply] using this

theorem trace_rename (σ : Equiv.Perm (Fin 5)) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    (X.submatrix σ σ).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp σ (fun i => X i i)

theorem col_rename (σ : Equiv.Perm (Fin 5)) (h : Fin 5) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    (∀ i, X i (σ h) = 0) ↔ ∀ i, X.submatrix σ σ i h = 0 :=
  σ.surjective.forall

theorem mem_lineC_rename (σ : Equiv.Perm (Fin 5)) (h k a : Fin 5) :
    σ a ∈ EndpointWeights.lineC (σ h) (σ k) ↔ a ∈ EndpointWeights.lineC h k := by
  simp [EndpointWeights.mem_lineC]

theorem block_rename (σ : Equiv.Perm (Fin 5)) (h k : Fin 5) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    (∀ a ∈ EndpointWeights.lineC (σ h) (σ k), ∀ r ∉ EndpointWeights.lineC (σ h) (σ k), X r a = 0) ↔
      ∀ a ∈ EndpointWeights.lineC h k, ∀ r ∉ EndpointWeights.lineC h k, X.submatrix σ σ r a = 0 := by
  constructor
  · intro H a ha r hr
    exact H (σ a) ((mem_lineC_rename σ h k a).2 ha) (σ r)
      (fun e => hr ((mem_lineC_rename σ h k r).1 e))
  · intro H a ha r hr
    obtain ⟨a', rfl⟩ := σ.surjective a
    obtain ⟨r', rfl⟩ := σ.surjective r
    exact H a' ((mem_lineC_rename σ h k a').1 ha) r'
      (fun e => hr ((mem_lineC_rename σ h k r').2 e))

/-- `R₃` in the names of the lines, for any two lines. -/
theorem R3_rename_lines (σ : Equiv.Perm (Fin 5)) (h k : Fin 5) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    X ∈ EndpointWeights.R3 (σ h) (σ k) ↔ X.submatrix σ σ ∈ EndpointWeights.R3 h k := by
  simp only [EndpointWeights.R3, Set.mem_ofPred_eq]
  rw [← antiHermitian_rename, trace_rename]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (col_rename σ h X)
    (and_congr (col_rename σ k X) (block_rename σ h k X))))

/-- **`R₃` in the names of the lines.** -/
theorem R3_rename (σ : Equiv.Perm (Fin 5)) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    X ∈ EndpointWeights.R3 (σ 0) (σ 1) ↔ X.submatrix σ σ ∈ EndpointWeights.R3 0 1 :=
  R3_rename_lines σ 0 1 X

/-- For two lines `h ≠ k` there is a renaming with `σ 0 = h` and `σ 1 = k`. -/
theorem exists_renaming {h k : Fin 5} (hk : h ≠ k) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0 = h ∧ σ 1 = k := by
  have hm : Equiv.swap 0 h k ≠ 0 := by
    intro e
    apply hk
    have h1 := congrArg (Equiv.swap 0 h) e
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
    exact h1.symm
  refine ⟨Equiv.swap 0 h * Equiv.swap 1 (Equiv.swap 0 h k), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 5) ≠ 1 by decide) (Ne.symm hm),
      Equiv.swap_apply_left 0 h]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left 1 (Equiv.swap 0 h k),
      Equiv.swap_apply_self 0 h k]

/-- **The spaces defined at any two lines are the derived ones, in the names of the lines.** -/
theorem generators_derived {h k : Fin 5} (hk : h ≠ k) :
    (∃ σ : Equiv.Perm (Fin 5), σ 0 = h ∧ σ 1 = k) ∧
      ∀ σ : Equiv.Perm (Fin 5), σ 0 = h → σ 1 = k → ∀ X : Matrix (Fin 5) (Fin 5) ℂ,
        (X ∈ EndpointWeights.R1 h k ↔ X.submatrix σ σ ∈ Markings.R1) ∧
          (X ∈ EndpointWeights.R2 h k ↔ X.submatrix σ σ ∈ Markings.R2) ∧
          (X ∈ EndpointWeights.R3 h k ↔ X.submatrix σ σ ∈ Markings.R3) := by
  refine ⟨exists_renaming hk, ?_⟩
  rintro σ rfl rfl X
  refine ⟨?_, ?_, ?_⟩
  · rw [R1_rename, R1_zero_one]
  · rw [R2_rename, R2_zero_one]
  · rw [R3_rename, R3_zero_one, SetLike.mem_coe]

/-! ### The common rotations `R₀` -/

/-- The real antisymmetric matrices. -/
def realAnti : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) where
  carrier := {X | (∀ i j, (X i j).im = 0) ∧ Xᵀ = -X}
  add_mem' := by
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    exact ⟨fun i j => by simp [hX1 i j, hY1 i j], by rw [Matrix.transpose_add, hX2, hY2, neg_add]⟩
  zero_mem' := ⟨fun i j => by simp, by simp⟩
  smul_mem' := by
    rintro c X ⟨hX1, hX2⟩
    exact ⟨fun i j => by simp [hX1 i j], by rw [Matrix.transpose_smul, hX2, smul_neg]⟩

theorem mem_realAnti (X : Matrix (Fin 5) (Fin 5) ℂ) :
    X ∈ realAnti ↔ (∀ i j, (X i j).im = 0) ∧ Xᵀ = -X := Iff.rfl

theorem genR0_mem_realAnti (s t : Fin 5) : EndpointWeights.genR0 s t ∈ realAnti := by
  refine ⟨fun i j => ?_, ?_⟩
  · simp only [EndpointWeights.genR0, Matrix.sub_apply, Matrix.single_apply]
    split_ifs <;> simp
  · rw [EndpointWeights.genR0, Matrix.transpose_sub, Matrix.transpose_single,
      Matrix.transpose_single, neg_sub]

theorem R0_le_realAnti : EndpointWeights.R0 ≤ realAnti := by
  rw [EndpointWeights.R0, Submodule.span_le]
  rintro X ⟨s, t, rfl⟩
  exact genR0_mem_realAnti s t

/-- A real antisymmetric matrix is `Σ_{s<t} X_st (E_st − E_ts)`. -/
theorem realAnti_le_R0 : realAnti ≤ EndpointWeights.R0 := by
  rintro X ⟨hre, hX⟩
  have hanti : ∀ i j, X j i = -X i j := fun i j => by
    have := congrFun (congrFun hX i) j
    simpa [Matrix.transpose_apply] using this
  have hreal : ∀ i j, ((X i j).re : ℂ) = X i j := fun i j =>
    Complex.ext (by simp) (by simp [hre i j])
  have hdiag : ∀ i, X i i = 0 := fun i => by linear_combination hanti i i / 2
  have hg : ∀ s t, EndpointWeights.genR0 s t ∈ EndpointWeights.R0 := fun s t =>
    Submodule.subset_span ⟨s, t, rfl⟩
  have key : X = (X 0 1).re • EndpointWeights.genR0 0 1 + (X 0 2).re • EndpointWeights.genR0 0 2 +
      (X 0 3).re • EndpointWeights.genR0 0 3 + (X 0 4).re • EndpointWeights.genR0 0 4 +
      (X 1 2).re • EndpointWeights.genR0 1 2 + (X 1 3).re • EndpointWeights.genR0 1 3 +
      (X 1 4).re • EndpointWeights.genR0 1 4 + (X 2 3).re • EndpointWeights.genR0 2 3 +
      (X 2 4).re • EndpointWeights.genR0 2 4 + (X 3 4).re • EndpointWeights.genR0 3 4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [EndpointWeights.genR0, Complex.real_smul, hreal, hdiag,
        hanti 0 1, hanti 0 2, hanti 0 3, hanti 0 4, hanti 1 2, hanti 1 3, hanti 1 4, hanti 2 3,
        hanti 2 4, hanti 3 4]
  have hs : ∀ (c : ℝ) (s t : Fin 5), c • EndpointWeights.genR0 s t ∈ EndpointWeights.R0 :=
    fun c s t => Submodule.smul_mem _ c (hg s t)
  rw [key]
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (add_mem (hs _ 0 1) (hs _ 0 2)) (hs _ 0 3)) (hs _ 0 4)) (hs _ 1 2)) (hs _ 1 3))
    (hs _ 1 4)) (hs _ 2 3)) (hs _ 2 4)) (hs _ 3 4)

theorem R0_eq_realAnti : EndpointWeights.R0 = realAnti :=
  le_antisymm R0_le_realAnti realAnti_le_R0

/-- **`R₀` is the space of real antisymmetric matrices.** -/
theorem mem_R0_iff (X : Matrix (Fin 5) (Fin 5) ℂ) :
    X ∈ EndpointWeights.R0 ↔ (∀ i j, (X i j).im = 0) ∧ Xᵀ = -X := by
  rw [R0_eq_realAnti, mem_realAnti]

/-- Real matrices as complex matrices. -/
def ofRealMat : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℂ where
  toFun A := A.map (fun x => (x : ℂ))
  map_add' A B := by
    ext i j
    simp
  map_smul' c A := by
    ext i j
    simp [Complex.real_smul]

theorem ofRealMat_apply (A : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    ofRealMat A i j = (A i j : ℂ) := rfl

theorem ofRealMat_injective : Function.Injective ofRealMat := by
  intro A B h
  ext i j
  have := congrFun (congrFun h i) j
  rwa [ofRealMat_apply, ofRealMat_apply, Complex.ofReal_inj] at this

/-- The real antisymmetric complex matrices are the real antisymmetric real matrices. -/
theorem realAnti_eq_map :
    realAnti = (Markings.antiSupp (n := 5) fun _ _ => True).map ofRealMat := by
  ext X
  constructor
  · rintro ⟨hre, hX⟩
    refine ⟨Matrix.of fun i j => (X i j).re, ⟨?_, fun a b h => absurd trivial h⟩, ?_⟩
    · ext i j
      have := congrFun (congrFun hX i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] at this ⊢
      rw [this, Complex.neg_re]
    · ext i j
      rw [ofRealMat_apply, Matrix.of_apply]
      exact Complex.ext (by simp) (by simp [hre i j])
  · rintro ⟨A, ⟨hA, -⟩, rfl⟩
    refine ⟨fun i j => by rw [ofRealMat_apply, Complex.ofReal_im], ?_⟩
    ext i j
    have := congrFun (congrFun hA i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    simp only [Matrix.transpose_apply, Matrix.neg_apply, ofRealMat_apply, this, Complex.ofReal_neg]

/-- **`dim R₀ = 10`.** -/
theorem finrank_R0 : Module.finrank ℝ EndpointWeights.R0 = 10 := by
  have e : EndpointWeights.R0 ≃ₗ[ℝ] Markings.antiSupp (n := 5) fun _ _ => True :=
    (LinearEquiv.ofEq _ _ (R0_eq_realAnti.trans realAnti_eq_map)).trans
      (Submodule.equivMapOfInjective ofRealMat ofRealMat_injective _).symm
  have h10 : Module.finrank ℝ (Markings.antiSupp (n := 5) fun _ _ => True) = 10 := by
    rw [Markings.finrank_antiSupp _ (fun _ _ => Iff.rfl)]
    decide +kernel
  exact e.finrank_eq.trans h10

/-- Every renaming keeps `R₀`. -/
theorem R0_rename (σ : Equiv.Perm (Fin 5)) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    X ∈ EndpointWeights.R0 ↔ X.submatrix σ σ ∈ EndpointWeights.R0 := by
  rw [mem_R0_iff, mem_R0_iff]
  refine and_congr (forall_rename σ fun i j => (X i j).im = 0) ⟨fun H => ?_, fun H => ?_⟩
  · ext i j
    have := congrFun (congrFun H (σ i)) (σ j)
    simpa using this
  · ext i j
    have := congrFun (congrFun H (σ.symm i)) (σ.symm j)
    simpa using this

/-- **`R₀` is the real antisymmetric matrices, of dimension ten, kept by every renaming.** -/
theorem R0_eq :
    (∀ X : Matrix (Fin 5) (Fin 5) ℂ, X ∈ EndpointWeights.R0 ↔ (∀ i j, (X i j).im = 0) ∧ Xᵀ = -X) ∧
      Module.finrank ℝ EndpointWeights.R0 = 10 ∧
      ∀ (σ : Equiv.Perm (Fin 5)) (X : Matrix (Fin 5) (Fin 5) ℂ),
        X ∈ EndpointWeights.R0 ↔ X.submatrix σ σ ∈ EndpointWeights.R0 :=
  ⟨mem_R0_iff, finrank_R0, R0_rename⟩

/-! ## 3. The three parts together, and the order of the two lines -/

/-- The three derived spaces, numbered `0, 1, 2`. -/
def derivedPart : Fin 3 → Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) :=
  ![Markings.R1, Markings.R2, Markings.R3]

theorem ip_comm (X Y : Matrix (Fin 5) (Fin 5) ℂ) : Markings.ip X Y = Markings.ip Y X := by
  rw [Markings.ip_eq_sum, Markings.ip_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem ip_R1_R2 {X Y : Matrix (Fin 5) (Fin 5) ℂ} (hX : X ∈ Markings.R1) (hY : Y ∈ Markings.R2) :
    Markings.ip X Y = 0 := by
  obtain ⟨u, rfl⟩ := hX
  obtain ⟨t, rfl⟩ := hY
  simp only [LinearMap.comp_apply, Markings.lCombₗ_apply]
  exact (Markings.R_orthogonal u t 0).1

theorem ip_R1_R3 {X Y : Matrix (Fin 5) (Fin 5) ℂ} (hX : X ∈ Markings.R1) (hY : Y ∈ Markings.R3) :
    Markings.ip X Y = 0 := by
  obtain ⟨u, rfl⟩ := hX
  obtain ⟨w, rfl⟩ := hY
  simp only [LinearMap.comp_apply, Markings.lCombₗ_apply]
  exact (Markings.R_orthogonal u 0 w).2.1

theorem ip_R2_R3 {X Y : Matrix (Fin 5) (Fin 5) ℂ} (hX : X ∈ Markings.R2) (hY : Y ∈ Markings.R3) :
    Markings.ip X Y = 0 := by
  obtain ⟨t, rfl⟩ := hX
  obtain ⟨w, rfl⟩ := hY
  simp only [LinearMap.comp_apply, Markings.lCombₗ_apply]
  exact (Markings.R_orthogonal 0 t w).2.2

/-- **The derived spaces are orthogonal**: for `X` in one of `R₁`, `R₂`, `R₃` and `Y` in another,
`Re Tr(X† Y) = 0`. -/
theorem derived_orthogonal (i j : Fin 3) (hij : i ≠ j) {X Y : Matrix (Fin 5) (Fin 5) ℂ}
    (hX : X ∈ derivedPart i) (hY : Y ∈ derivedPart j) : Markings.ip X Y = 0 := by
  fin_cases i <;> fin_cases j <;> simp [derivedPart] at hij hX hY <;>
    first
    | exact ip_R1_R2 hX hY
    | exact ip_R1_R3 hX hY
    | exact ip_R2_R3 hX hY
    | exact (ip_comm X Y).trans (ip_R1_R2 hY hX)
    | exact (ip_comm X Y).trans (ip_R1_R3 hY hX)
    | exact (ip_comm X Y).trans (ip_R2_R3 hY hX)

/-- `R₃` does not depend on the order of the two lines. -/
theorem R3_comm (h k : Fin 5) : EndpointWeights.R3 h k = EndpointWeights.R3 k h := by
  have hC : EndpointWeights.lineC h k = EndpointWeights.lineC k h := by
    unfold EndpointWeights.lineC
    rw [Finset.pair_comm]
  ext X
  simp only [EndpointWeights.R3, Set.mem_ofPred_eq, hC]
  constructor
  · rintro ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e4, e3, e5⟩
  · rintro ⟨e1, e2, e3, e4, e5⟩
    exact ⟨e1, e2, e4, e3, e5⟩

/-- **The two lines of a turn are not interchangeable** in `R₁` and `R₂`: the spaces at `(1, 0)` are not
the derived ones; `R₃` is the same at `(1, 0)` and at `(0, 1)`. -/
theorem order_matters :
    EndpointWeights.R1 1 0 ≠ Markings.R1 ∧ EndpointWeights.R2 1 0 ≠ Markings.R2 ∧
      EndpointWeights.R3 1 0 = EndpointWeights.R3 0 1 := by
  refine ⟨fun heq => ?_, fun heq => ?_, R3_comm 1 0⟩
  · have hmem : EndpointWeights.genR1c 1 ∈ Markings.R1 := by
      rw [← heq]
      exact Submodule.subset_span (by simp)
    obtain ⟨w, hw⟩ := hmem
    rw [LinearMap.comp_apply, Markings.lCombₗ_apply] at hw
    have e00 := congrArg Complex.im (congrFun (congrFun hw 0) 0)
    have e11 := congrArg Complex.im (congrFun (congrFun hw 1) 1)
    simp [Markings.lComb, Markings.emb1, EndpointWeights.genR1c_apply] at e00 e11
    linarith
  · have hmem : EndpointWeights.genR2 1 0 ∈ Markings.R2 := by
      rw [← heq]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨t, ht⟩ := hmem
    rw [LinearMap.comp_apply, Markings.lCombₗ_apply] at ht
    have e00 := congrArg Complex.im (congrFun (congrFun ht 0) 0)
    simp [Markings.lComb, Markings.emb2, EndpointWeights.genR2_apply] at e00

/-- **The generators of the four markings are one family**: at the lines `0, 1` the spaces given by
their definitions are the derived ones, and at any two lines `h ≠ k` they are the derived ones read in the
names of every renaming that takes `0, 1` to `h, k`, of which there is one. -/
theorem marking_generators :
    EndpointWeights.R1 0 1 = Markings.R1 ∧ EndpointWeights.R2 0 1 = Markings.R2 ∧
      EndpointWeights.R3 0 1 = (Markings.R3 : Set (Matrix (Fin 5) (Fin 5) ℂ)) ∧
      ∀ h k : Fin 5, h ≠ k →
        (∃ σ : Equiv.Perm (Fin 5), σ 0 = h ∧ σ 1 = k) ∧
          ∀ σ : Equiv.Perm (Fin 5), σ 0 = h → σ 1 = k → ∀ X : Matrix (Fin 5) (Fin 5) ℂ,
            (X ∈ EndpointWeights.R1 h k ↔ X.submatrix σ σ ∈ Markings.R1) ∧
              (X ∈ EndpointWeights.R2 h k ↔ X.submatrix σ σ ∈ Markings.R2) ∧
              (X ∈ EndpointWeights.R3 h k ↔ X.submatrix σ σ ∈ Markings.R3) :=
  ⟨R1_zero_one, R2_zero_one, R3_zero_one, fun _ _ hk => generators_derived hk⟩

end

end ClosedDescription.MarkingGenerators
