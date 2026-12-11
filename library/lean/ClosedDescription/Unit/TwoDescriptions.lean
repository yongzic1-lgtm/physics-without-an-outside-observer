import Mathlib
import Problem.WordsMain
import ClosedDescription.Unit.Uniqueness

/-!
# The two descriptions are descriptions of the same things

The description by words (`Problem.Words`) names the distinctions of one system by letters with four
relations, and derives five letters, thirty-two words and sixteen points. The description by amplitudes
(`ClosedDescription.SharedMeasurement`, `ClosedDescription.Observables`) derives four amplitudes, a
pairing and a real space of five dimensions of shared observables. This module proves that the second
is the first written in other names.

* A *frame* of a pairing is five anticommuting shared observables of square one (`IsFrame`). Its
  matrices satisfy the relations of the words with the sign `-1` (`IsFrame.rel_words`), so every signed
  word has a matrix (`IsFrame.words`); two signed words have the same matrix exactly when they are the
  same word of one of the two quotients (`IsFrame.exists_unique_quotient`, `IsFrame.words_eq_one_iff`).
* **The result of a word**: a quarter of the trace of its matrix is `1` for the word `1`, `-1` for the
  sign and `0` for every other word (`IsFrame.trace_words`). The result is a function of the word alone.
* Everything that holds for five letters with the four relations holds for the matrices of a frame
  (`IsFrame.fiveFacts`): thirty-two matrices, sixteen points with their answers, the graph of the points
  and lines, the sign around every square.
* **One system is one distinction**: two shared observables of square one that commute are equal or
  opposite (`IsSharedObservable.eq_or_neg_of_commute`).
* **The names are unique**: two frames with the same product differ by one unitary change of basis,
  which carries the one pairing to the other (`IsFrame.exists_unitary`); reversing the five letters
  exchanges the two products (`IsFrame.neg`, `IsFrame.omega_neg`).
* **Sixteen**: the table of the results of the words has the rank sixteen (`IsFrame.rank_resultTable`),
  and so has the table of one system alone in the description by amplitudes (`PairState.rank_single`).

The proofs use three facts about the matrices of a frame. The sixteen matrices of the words with the
sign `0` and support in the first four letters (`rep`) are orthogonal for the trace form
(`IsFrame.trace_words_rep`), hence a basis of the four by four matrices (`IsFrame.exists_expansion`);
so a matrix that commutes with the five letters is a multiple of `1` (`IsFrame.eq_smul_one_of_commute`).
In particular the product of the five letters, which commutes with every letter and has the square `1`,
is `1` or `-1` (`IsFrame.omega_eq`). The average of `ρ' x M ρ (x⁻¹)` over the sixty-four signed words intertwines two frames (`twirl`), and
the sum of the products of the traces shows that it is not zero for some matrix unit
(`twirl_sum_diag`).

For one system alone, the row of a record is the response to the hermitian matrix `K B Bᴴ Kᴴ`
(`row_single`). Every hermitian matrix is a real combination of the sixteen hermitian matrices
`i^c ρ (rep k)` of a frame of the pairing (`IsFrame.exists_real_expansion`), which bounds the rank by
sixteen; the records of the tests with the projectors `(1 + H_k)/2` give sixteen independent rows
(`IsFrame.linearIndependent_rows`).

Thing: a pair of systems, each the other's detector, in which every pure state has a binary shared test with both answers indivisible and one certain.
Unknown: the number of amplitudes and the pairing.
Uses: a frame; `Problem.Words`.
Gives: `IsFrame`, `IsFrame.words`, `IsFrame.trace_words` (the result of a word); `IsFrame.exists_unitary`. The module `Paths`, built on this one, gives the description by signed paths and its equivalence with this one: `pathResult`, `PathAmp.matrix_rev`, `PairState.description_equivalent_paths`.
-/

namespace ClosedDescription

open Matrix Problem.Words
open scoped ComplexOrder

/-- A frame of a pairing: five anticommuting shared observables of square one. -/
structure IsFrame (J : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  shared : ∀ s, IsSharedObservable J (γ s)
  rel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0

/-- Every pairing has a frame. -/
theorem IsPairing.exists_isFrame {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) :
    ∃ γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ, IsFrame J γ := by
  obtain ⟨γ, h1, h2⟩ := exists_frame hJ
  exact ⟨γ, ⟨h1, h2⟩⟩

/-- **One system is one distinction.** Two shared observables of square one that commute are equal or
opposite: a system has no two compatible distinctions, a distinction and its opposite apart. -/
theorem IsSharedObservable.eq_or_neg_of_commute {J X Y : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J)
    (hX : IsSharedObservable J X) (hY : IsSharedObservable J Y) (hX1 : X * X = 1) (hY1 : Y * Y = 1)
    (hXY : X * Y = Y * X) : Y = X ∨ Y = -X := by
  have h1 := IsSharedObservable.anticomm hJ hX hY
  generalize (X * Y).trace / 2 = c at h1
  rw [← hXY] at h1
  have h2 : X * Y = (c / 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    calc X * Y = (1 / 2 : ℂ) • (X * Y + X * Y) := by
          rw [← two_smul ℂ (X * Y), smul_smul]; norm_num
      _ = (1 / 2 : ℂ) • (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [h1]
      _ = (c / 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rw [smul_smul]; congr 1; ring
  have hYX : Y = (c / 2) • X := by
    calc Y = X * (X * Y) := by rw [← mul_assoc, hX1, one_mul]
      _ = X * ((c / 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [h2]
      _ = (c / 2) • X := by rw [Matrix.mul_smul, mul_one]
  have hsq : (c / 2) * (c / 2) = 1 := by
    have h4 : Y * Y = ((c / 2) * (c / 2)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [hYX, Matrix.smul_mul, Matrix.mul_smul, hX1, smul_smul]
    rw [hY1] at h4
    have h5 := congrFun (congrFun h4 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h5
    exact h5.symm
  rcases mul_self_eq_one_iff.1 hsq with h6 | h6
  · left
    rw [hYX, h6, one_smul]
  · right
    rw [hYX, h6, neg_one_smul]

/-! ## Facts about the sixty-four signed words, decided by the kernel -/

/-- The product of five letters, written out. -/
theorem omega_five {M : Type*} [Monoid M] (g : Fin 5 → M) :
    omega g = g 0 * g 1 * g 2 * g 3 * g 4 := by
  simp only [omega, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    mul_assoc]
  rfl

/-- Every signed word is its own sorted word: `z^a g_1^{u_1} ⋯ g_5^{u_5}`. -/
theorem phiHom_rel_U_apply : ∀ y : U 5, phiHom (rel_U (m := 5)) y = y := by
  decide +kernel

/-- The letters generate the signed words. -/
theorem closure_gU : Subgroup.closure (Set.range (gU : Fin 5 → U 5)) = ⊤ := by
  have hz : (zU : U 5) ∈ Subgroup.closure (Set.range (gU : Fin 5 → U 5)) := by
    rw [z_eq_word rel_U.sq rel_U.anti (show (0 : Fin 5) ≠ 1 by decide)]
    have hmem : ∀ i, gU i ∈ Subgroup.closure (Set.range (gU : Fin 5 → U 5)) := fun i =>
      Subgroup.subset_closure ⟨i, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmem 0) (hmem 1))
      (Subgroup.mul_mem _ (hmem 0) (hmem 1))
  rw [← range_phiHom rel_U hz, eq_top_iff]
  intro y _
  exact MonoidHom.mem_range.2 ⟨y, phiHom_rel_U_apply y⟩

/-- Sixteen signed words, one in each class of the signed words up to the sign and the product of
the five letters: the sign `0` and the support given by the binary digits of `k` on the first four
letters. -/
def rep (k : Fin 16) : U 5 :=
  ⟨0, fun i => if i.val < 4 ∧ (k.val / 2 ^ i.val) % 2 = 1 then 1 else 0⟩

theorem rep_zero : rep 0 = 1 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Two different words `rep l`, `rep k` are different words of each quotient, also up to the sign. -/
theorem rep_inv_mul : ∀ (e : ZMod 2) (k l : Fin 16), l ≠ k →
    ¬((rep l)⁻¹ * rep k = 1 ∨ (rep l)⁻¹ * rep k = nU e) ∧
      ¬((rep l)⁻¹ * rep k = zU ∨ (rep l)⁻¹ * rep k = zU * nU e) := by
  decide +kernel

/-- The result of a word in the quotient `e`, as an integer. -/
def rZ (e : ZMod 2) (y : U 5) : ℤ :=
  if y = 1 ∨ y = nU e then 1 else if y = zU ∨ y = zU * nU e then -1 else 0

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The sum over the signed words of the result of a word times the result of its inverse. -/
theorem sum_rZ_mul_rZ_inv : ∀ e : ZMod 2, ∑ x : U 5, rZ e x * rZ e x⁻¹ = 4 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The inverse of a word `rep k` is the word itself or the word with the sign. -/
theorem rep_inv_cases : ∀ k : Fin 16, (rep k)⁻¹ = rep k ∨ (rep k)⁻¹ = zU * rep k := by
  decide +kernel

/-! ## Matrices -/

theorem neg_one_ne_one_mat : (-1 : Matrix (Fin 4) (Fin 4) ℂ) ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun h 0) 0
  rw [Matrix.neg_apply, Matrix.one_apply_eq] at h1
  norm_num at h1

/-- The matrix unit `E_ij`. -/
noncomputable def unitMat (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun k l => if k = i ∧ l = j then 1 else 0

theorem mul_unitMat_mul_apply (A B : Matrix (Fin 4) (Fin 4) ℂ) (i j k l : Fin 4) :
    (A * unitMat i j * B) k l = A k i * B j l := by
  simp only [Matrix.mul_apply, unitMat, Matrix.of_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun hj => absurd (Finset.mem_univ j) hj)]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun hi => absurd (Finset.mem_univ i) hi)]
  simp

theorem sum_diag_unitMat (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ i, ∑ j, (A * unitMat i j * B) i j = A.trace * B.trace := by
  simp only [mul_unitMat_mul_apply, Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]

theorem map_star_conjTranspose (M : Matrix (Fin 4) (Fin 4) ℂ) : (Mᴴ).map star = Mᵀ := by
  ext i j
  simp

theorem map_star_one : (1 : Matrix (Fin 4) (Fin 4) ℂ).map star = 1 :=
  Matrix.map_one star (by simp) (by simp)

theorem map_star_neg (X : Matrix (Fin 4) (Fin 4) ℂ) : (-X).map star = -(X.map star) := by
  ext i j
  simp

theorem conjTranspose_map_star_of_herm {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : Xᴴ = X) :
    (X.map star)ᴴ = X.map star := by
  ext i j
  have h1 := congrFun (congrFun hX j) i
  rw [Matrix.conjTranspose_apply] at h1
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
  exact h1.symm

/-- A matrix whose square of the modulus is `s²` times `1`, divided by `s`, is unitary. -/
theorem smul_mem_unitaryGroup {V₀ : Matrix (Fin 4) (Fin 4) ℂ} {s : ℝ} (hs : s ≠ 0)
    (h : V₀ᴴ * V₀ = ((s * s : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    ((s⁻¹ : ℝ) : ℂ) • V₀ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hscal : star ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * ((s * s : ℝ) : ℂ) = 1 := by
    rw [← starRingEnd_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_eq_one, mul_mul_mul_comm, inv_mul_cancel₀ hs, one_mul]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul, hscal, one_smul]

/-- The average of `ρ' x M ρ (x⁻¹)` over the signed words (without the factor `1/64`). -/
noncomputable def twirl (ρ' ρ : U 5 →* Matrix (Fin 4) (Fin 4) ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ x : U 5, ρ' x * M * ρ x⁻¹

/-- The average intertwines the two representations. -/
theorem twirl_intertwines (ρ' ρ : U 5 →* Matrix (Fin 4) (Fin 4) ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (y : U 5) : ρ' y * twirl ρ' ρ M = twirl ρ' ρ M * ρ y := by
  unfold twirl
  calc ρ' y * ∑ x, ρ' x * M * ρ x⁻¹ = ∑ x, ρ' (y * x) * M * ρ x⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul]
        simp only [mul_assoc]
    _ = ∑ x, ρ' x * M * ρ (x⁻¹ * y) :=
        Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun x => by
          simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one])
    _ = (∑ x, ρ' x * M * ρ x⁻¹) * ρ y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul]
        simp only [mul_assoc]

/-- The trace of the average, as a linear map on the matrices, is the sum of the products of the
traces. -/
theorem twirl_sum_diag (ρ' ρ : U 5 →* Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ i, ∑ j, (twirl ρ' ρ (unitMat i j)) i j = ∑ x, (ρ' x).trace * (ρ x⁻¹).trace := by
  unfold twirl
  calc ∑ i, ∑ j, (∑ x, ρ' x * unitMat i j * ρ x⁻¹) i j
      = ∑ i, ∑ j, ∑ x, (ρ' x * unitMat i j * ρ x⁻¹) i j := by simp only [Matrix.sum_apply]
    _ = ∑ i, ∑ x, ∑ j, (ρ' x * unitMat i j * ρ x⁻¹) i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ x, ∑ i, ∑ j, (ρ' x * unitMat i j * ρ x⁻¹) i j := Finset.sum_comm
    _ = ∑ x, (ρ' x).trace * (ρ x⁻¹).trace :=
        Finset.sum_congr rfl fun x _ => sum_diag_unitMat _ _

/-- The selection of the sixteen words `rep k` among the signed words. -/
noncomputable def selRep : Matrix (Fin 16) (U 5) ℂ :=
  Matrix.of fun k x => if x = rep k then 1 else 0

namespace IsFrame

variable {J J' : Matrix (Fin 4) (Fin 4) ℂ} {γ γ' : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The matrices of a frame satisfy the relations (E1), (E2) of the words with the sign `-1`. -/
theorem rel_words (h : IsFrame J γ) : Rel (-1 : Matrix (Fin 4) (Fin 4) ℂ) γ := by
  refine ⟨fun s => ?_, fun s t hst => ?_, by rw [neg_one_mul, neg_neg],
    fun s => by rw [neg_one_mul, mul_neg_one]⟩
  · have h1 := h.rel s s
    rw [if_pos rfl] at h1
    have h2 : (2 : ℂ) • (γ s * γ s) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [two_smul, two_smul, h1, one_add_one_eq_two]
    exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2
  · have h1 := h.rel s t
    rw [if_neg hst] at h1
    rw [neg_one_mul]
    exact eq_neg_of_add_eq_zero_left h1

/-- The words in the names of a frame: `z ↦ -1`, `g_s ↦ γ_s`. -/
noncomputable def words (h : IsFrame J γ) : U 5 →* Matrix (Fin 4) (Fin 4) ℂ :=
  phiHom h.rel_words

theorem words_z (h : IsFrame J γ) : h.words zU = -1 :=
  phi_zU h.rel_words

theorem words_g (h : IsFrame J γ) (s : Fin 5) : h.words (gU s) = γ s :=
  phi_gU h.rel_words s

theorem words_omega (h : IsFrame J γ) : h.words (omega gU) = omega γ :=
  phi_omega h.rel_words

theorem words_zp (h : IsFrame J γ) (e : ZMod 2) : h.words (zp zU e) = zp (-1) e := by
  rcases zmod2_cases e with rfl | rfl
  · rw [zp_zero, zp_zero, map_one]
  · rw [zp_one, zp_one, h.words_z]

theorem words_nU (h : IsFrame J γ) (e : ZMod 2) : h.words (nU e) = zp (-1) e * omega γ := by
  rw [nU, map_mul, h.words_zp, h.words_omega]

/-! ### The matrices of the words are a basis; a frame is irreducible -/

/-- A letter whose answer on a word is the sign reverses the matrix of the word. -/
theorem conj_words_of_ans (h : IsFrame J γ) (y : U 5) (s : Fin 5) (hs : ansU s y = zU) :
    γ s * h.words y * γ s = -h.words y := by
  have h3 := congrArg h.words hs
  rw [ansU, map_mul, map_mul, map_mul, h.words_g, h.words_z] at h3
  have h4 : h.words y⁻¹ * h.words y = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  calc γ s * h.words y * γ s = γ s * h.words y * γ s * (h.words y⁻¹ * h.words y) := by
        rw [h4, mul_one]
    _ = (γ s * h.words y * γ s * h.words y⁻¹) * h.words y := by simp only [mul_assoc]
    _ = -h.words y := by rw [h3, neg_one_mul]

/-- A word that a letter reverses has a matrix of trace zero. -/
theorem trace_eq_zero_of_ans (h : IsFrame J γ) (y : U 5) (s : Fin 5) (hs : ansU s y = zU) :
    (h.words y).trace = 0 := by
  have hW := h.conj_words_of_ans y s hs
  have h5 : (γ s * h.words y * γ s).trace = (h.words y).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, h.rel_words.sq s, one_mul]
  rw [hW, Matrix.trace_neg] at h5
  linear_combination (-1 / 2 : ℂ) * h5

/-- A word outside `{1, z, n e, z n e}` has a matrix of trace zero (for either `e`). -/
theorem trace_eq_zero (h : IsFrame J γ) {e : ZMod 2} (y : U 5) (h1 : ¬(y = 1 ∨ y = nU e))
    (h2 : ¬(y = zU ∨ y = zU * nU e)) : (h.words y).trace = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, ansU s y = zU := by
    rcases D_ker e y h1 with hs | hs | hs
    · exact hs
    · exact absurd (Or.inl hs) h2
    · exact absurd (Or.inr hs) h2
  exact h.trace_eq_zero_of_ans y s hs

/-- The sixteen matrices `ρ (rep k)` are orthogonal for the trace form. -/
theorem trace_words_rep (h : IsFrame J γ) (k l : Fin 16) :
    (h.words (rep l)⁻¹ * h.words (rep k)).trace = if l = k then 4 else 0 := by
  rw [← map_mul]
  split_ifs with hlk
  · rw [hlk, inv_mul_cancel, map_one, Matrix.trace_one]
    norm_num
  · obtain ⟨h2, h3⟩ := rep_inv_mul 0 k l hlk
    exact h.trace_eq_zero _ h2 h3

/-- The coefficients of an expansion in the sixteen matrices are traces. -/
theorem trace_mul_expansion (h : IsFrame J γ) {M : Matrix (Fin 4) (Fin 4) ℂ} {c : Fin 16 → ℂ}
    (hM : M = ∑ k, c k • h.words (rep k)) (l : Fin 16) :
    (h.words (rep l)⁻¹ * M).trace = 4 * c l := by
  rw [hM]
  simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    h.trace_words_rep, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem linearIndependent_rep (h : IsFrame J γ) :
    LinearIndependent ℂ (fun k : Fin 16 => h.words (rep k)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  have h1 := h.trace_mul_expansion hg.symm l
  rw [Matrix.mul_zero, Matrix.trace_zero] at h1
  have h2 : (4 : ℂ) * g l = 0 := h1.symm
  rcases mul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact h3

/-- Every matrix is a combination of the sixteen matrices `ρ (rep k)`. -/
theorem exists_expansion (h : IsFrame J γ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ c : Fin 16 → ℂ, M = ∑ k, c k • h.words (rep k) := by
  have hli := h.linearIndependent_rep
  have hcard : Fintype.card (Fin 16) = Module.finrank ℂ (Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [Module.finrank_matrix]
    simp
  have hspan : Submodule.span ℂ (Set.range fun k : Fin 16 => h.words (rep k)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  have hM : M ∈ Submodule.span ℂ (Set.range fun k : Fin 16 => h.words (rep k)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hM
  exact ⟨c, hc.symm⟩

/-- A matrix that commutes with the five letters has no component along a word outside the four
central words. -/
theorem trace_mul_eq_zero_of_commute (h : IsFrame J γ) {e : ZMod 2} {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ s, A * γ s = γ s * A) (y : U 5) (hy : ¬(y = 1 ∨ y = nU e))
    (hy' : ¬(y = zU ∨ y = zU * nU e)) : (h.words y * A).trace = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, ansU s y = zU := by
    rcases D_ker e y hy with hs | hs | hs
    · exact hs
    · exact absurd (Or.inl hs) hy'
    · exact absurd (Or.inr hs) hy'
  have hW := h.conj_words_of_ans y s hs
  have hAs : γ s * A * γ s = A := by rw [← hA s, mul_assoc, h.rel_words.sq s, mul_one]
  have h2 : (γ s * h.words y * γ s * A).trace = (h.words y * A).trace := by
    rw [show γ s * h.words y * γ s * A = γ s * (h.words y * γ s * A) by simp only [mul_assoc],
      Matrix.trace_mul_comm,
      show h.words y * γ s * A * γ s = h.words y * (γ s * A * γ s) by simp only [mul_assoc], hAs]
  rw [hW, neg_mul, Matrix.trace_neg] at h2
  linear_combination (-1 / 2 : ℂ) * h2

/-- **A frame is irreducible.** A matrix that commutes with the five letters is a multiple of `1`. -/
theorem eq_smul_one_of_commute (h : IsFrame J γ) {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ s, A * γ s = γ s * A) : A = (A.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  obtain ⟨c, hc⟩ := h.exists_expansion A
  have hcoef := h.trace_mul_expansion hc
  have hzero : ∀ l : Fin 16, l ≠ 0 → c l = 0 := by
    intro l hl
    have h1 := hcoef l
    obtain ⟨h2, h3⟩ := rep_inv_mul 0 0 l hl
    rw [rep_zero, mul_one] at h2 h3
    rw [h.trace_mul_eq_zero_of_commute hA _ h2 h3] at h1
    have h4 : (4 : ℂ) * c l = 0 := h1.symm
    rcases mul_eq_zero.1 h4 with h5 | h5
    · norm_num at h5
    · exact h5
  have h0 : c 0 = A.trace / 4 := by
    have h1 := hcoef 0
    rw [rep_zero, inv_one, map_one, one_mul] at h1
    rw [h1]
    ring
  calc A = ∑ k, c k • h.words (rep k) := hc
    _ = c 0 • h.words (rep 0) :=
        Finset.sum_eq_single 0 (fun k _ hk => by rw [hzero k hk, zero_smul])
          (fun h0 => absurd (Finset.mem_univ 0) h0)
    _ = (A.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rw [h0, rep_zero, map_one]

/-! ### The quotient that a frame names -/

/-- (E3): the product of the five is `1` or the sign. It commutes with every letter and its square
is `1`, so it is a multiple of `1` whose square is `1`. -/
theorem omega_eq (hJ : IsPairing J) (h : IsFrame J γ) : omega γ = 1 ∨ omega γ = -1 := by
  have hc : ∀ s, omega γ * γ s = γ s * omega γ := by
    intro s
    rw [letter_omega h.rel_words s, zpow_mod2 h.rel_words.zz, show (5 + 1) % 2 = 0 by decide,
      pow_zero, one_mul]
  have hsq : omega γ * omega γ = 1 := by
    rw [omega_sq h.rel_words, zpow_mod2 h.rel_words.zz, show Nat.choose 5 2 % 2 = 0 by decide,
      pow_zero]
  have h1 := h.eq_smul_one_of_commute hc
  generalize (omega γ).trace / 4 = c at h1
  have h2 : c * c = 1 := by
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul] at hsq
    have h3 := congrFun (congrFun hsq 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
    exact h3
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3
  · left
    rw [h1, h3, one_smul]
  · right
    rw [h1, h3, neg_one_smul]

/-- The frame names exactly one of the two quotients of the signed words: the one in which the product
of the five letters, with the sign `z^e`, is the empty word. -/
theorem exists_unique_quotient (hJ : IsPairing J) (h : IsFrame J γ) :
    ∃! e : ZMod 2, h.words (nU e) = 1 := by
  rcases h.omega_eq hJ with hω | hω
  · refine ⟨0, ?_, fun e (he : h.words (nU e) = 1) => ?_⟩
    · show h.words (nU 0) = 1
      rw [h.words_nU, zp_zero, hω, one_mul]
    · rcases zmod2_cases e with rfl | rfl
      · rfl
      · rw [h.words_nU, zp_one, hω, mul_one] at he
        exact absurd he neg_one_ne_one_mat
  · refine ⟨1, ?_, fun e (he : h.words (nU e) = 1) => ?_⟩
    · show h.words (nU 1) = 1
      rw [h.words_nU, zp_one, hω, neg_one_mul, neg_neg]
    · rcases zmod2_cases e with rfl | rfl
      · rw [h.words_nU, zp_zero, hω, one_mul] at he
        exact absurd he neg_one_ne_one_mat
      · rfl

/-- The words in the names of a frame, as invertible matrices. -/
noncomputable def wordsU (h : IsFrame J γ) : U 5 →* (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
  h.words.toHomUnits

theorem wordsU_val (h : IsFrame J γ) (y : U 5) :
    ((h.wordsU y : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ) = h.words y :=
  rfl

/-- In the quotient that the frame names, the kernel of the words is exactly `{1, n e}`. -/
theorem isModel (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1) : IsModel h.wordsU e := by
  refine isModel_of h.wordsU e ?_ ?_
  · intro h1
    have h2 := congrArg Units.val h1
    rw [wordsU_val, h.words_z, Units.val_one] at h2
    exact neg_one_ne_one_mat h2
  · apply Units.ext
    rw [wordsU_val, he, Units.val_one]

/-- Two signed words have the same matrix exactly when they are the same word of that quotient. -/
theorem words_eq_one_iff (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1) (y : U 5) :
    h.words y = 1 ↔ (y = 1 ∨ y = nU e) := by
  constructor
  · intro h1
    have h2 : h.wordsU y = 1 := Units.ext (by rw [wordsU_val, h1, Units.val_one])
    exact ((h.isModel he).ker y).1 h2
  · intro h1
    have h2 := congrArg Units.val (((h.isModel he).ker y).2 h1)
    rwa [wordsU_val, Units.val_one] at h2

/-- **The result of a word.** A quarter of the trace of the matrix of a word is `1` for the word `1`,
`-1` for the sign, and `0` for every other word. -/
theorem trace_words (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1) (y : U 5) :
    (h.words y).trace / 4 =
      if y = 1 ∨ y = nU e then 1 else if y = zU ∨ y = zU * nU e then -1 else 0 := by
  by_cases h1 : y = 1 ∨ y = nU e
  · rw [if_pos h1, (h.words_eq_one_iff he y).2 h1, Matrix.trace_one]
    norm_num
  · rw [if_neg h1]
    by_cases h2 : y = zU ∨ y = zU * nU e
    · rw [if_pos h2]
      have h3 : h.words y = -1 := by
        rcases h2 with rfl | rfl
        · exact h.words_z
        · rw [map_mul, h.words_z, he, mul_one]
      rw [h3, Matrix.trace_neg, Matrix.trace_one]
      norm_num
    · rw [if_neg h2, h.trace_eq_zero y h1 h2, zero_div]

/-- The matrices of a frame as invertible matrices. -/
def unit (h : IsFrame J γ) (s : Fin 5) : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
  ⟨γ s, γ s, h.rel_words.sq s, h.rel_words.sq s⟩

/-- The image of the words is the group generated by the letters. -/
theorem range_wordsU (h : IsFrame J γ) :
    h.wordsU.range = Subgroup.closure (Set.range fun s => h.wordsU (gU s)) := by
  rw [MonoidHom.range_eq_map, ← closure_gU, MonoidHom.map_closure, ← Set.range_comp]
  rfl

/-- **A frame is a set of names for the words.** Everything that holds for five letters with the four
relations holds for the matrices of a frame, with the sign `-1`: thirty-two matrices; sixteen points,
each given by its five answers; the answers that occur are those with an even number of signs; the
lines move the points as in the graph of the joint outcomes; the sign around every square is `-1`. -/
theorem fiveFacts (hJ : IsPairing J) (h : IsFrame J γ) :
    FiveFacts (-1 : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) h.unit := by
  obtain ⟨e, he, -⟩ := h.exists_unique_quotient hJ
  have key := (h.isModel he).fiveFacts h.range_wordsU
  have hz : h.wordsU zU = -1 :=
    Units.ext (by rw [wordsU_val, h.words_z, Units.val_neg, Units.val_one])
  have hg : h.unit = fun s => h.wordsU (gU s) := by
    funext s
    apply Units.ext
    show γ s = h.words (gU s)
    rw [h.words_g]
  rw [hg, ← hz]
  exact key

/-- Reversing the five letters gives a frame of the same pairing. -/
theorem neg (h : IsFrame J γ) : IsFrame J (fun s => -γ s) := by
  refine ⟨fun s => ?_, fun s t => ?_⟩
  · show IsSharedObservable J (-γ s)
    obtain ⟨h1, h2, h3⟩ := h.shared s
    exact ⟨by rw [Matrix.conjTranspose_neg, h1], by rw [Matrix.trace_neg, h2, neg_zero],
      by rw [neg_mul, h3, map_star_neg, mul_neg]⟩
  · show -γ s * -γ t + -γ t * -γ s = if s = t then 2 else 0
    rw [neg_mul_neg, neg_mul_neg]
    exact h.rel s t

/-- It has the opposite product. -/
theorem omega_neg (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : omega (fun s => -γ s) = -omega γ := by
  rw [omega_five, omega_five]
  simp only [neg_mul, mul_neg, neg_neg]

/-! ### The matrices of the words are unitary -/

theorem words_mem_unitary (h : IsFrame J γ) (y : U 5) :
    h.words y ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hg : ∀ s, γ s ∈ Matrix.unitaryGroup (Fin 4) ℂ := fun s => by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, (h.shared s).1]
    exact h.rel_words.sq s
  have hneg : (-1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_neg, star_one, neg_mul_neg, one_mul]
  rw [show h.words y = zp (-1) y.a * W γ y.u from phiHom_apply h.rel_words y]
  refine Submonoid.mul_mem _ ?_ ?_
  · rcases zmod2_cases y.a with h0 | h0
    · rw [h0, zp_zero]
      exact Submonoid.one_mem _
    · rw [h0, zp_one]
      exact hneg
  · refine list_prod_mem (fun x hx => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rcases zmod2_cases (y.u i) with h0 | h0
    · rw [h0, lp_zero]
      exact Submonoid.one_mem _
    · rw [h0, lp_one]
      exact hg i

theorem words_conjTranspose (h : IsFrame J γ) (y : U 5) : (h.words y)ᴴ = h.words y⁻¹ := by
  have hu := Matrix.mem_unitaryGroup_iff'.1 (h.words_mem_unitary y)
  rw [Matrix.star_eq_conjTranspose] at hu
  calc (h.words y)ᴴ = (h.words y)ᴴ * (h.words y * h.words y⁻¹) := by
        rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = h.words y⁻¹ := by rw [← mul_assoc, hu, one_mul]

theorem trace_words_rZ (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1) (y : U 5) :
    (h.words y).trace = 4 * ((rZ e y : ℤ) : ℂ) := by
  have h1 := h.trace_words he y
  have h2 : (h.words y).trace = 4 * ((h.words y).trace / 4) := by ring
  rw [h2, h1]
  congr 1
  unfold rZ
  split_ifs <;> simp

/-! ### The names are unique -/

/-- Two frames with the same product differ by a unitary change of basis. -/
theorem exists_unitary_frame (hJ : IsPairing J) (h : IsFrame J γ) (h' : IsFrame J' γ')
    (hω : omega γ = omega γ') :
    ∃ V ∈ Matrix.unitaryGroup (Fin 4) ℂ, ∀ s, γ' s = V * γ s * Vᴴ := by
  obtain ⟨e, he0, -⟩ := h.exists_unique_quotient hJ
  have he : h.words (nU e) = 1 := he0
  have he' : h'.words (nU e) = 1 := by
    rw [h'.words_nU, ← hω, ← h.words_nU]
    exact he
  have h64 : ∑ x : U 5, (h'.words x).trace * (h.words x⁻¹).trace = 64 := by
    rw [show (∑ x : U 5, (h'.words x).trace * (h.words x⁻¹).trace) =
        ∑ x : U 5, (16 : ℂ) * ((rZ e x * rZ e x⁻¹ : ℤ) : ℂ) from
      Finset.sum_congr rfl fun x _ => by
        rw [h'.trace_words_rZ he', h.trace_words_rZ he]
        push_cast
        ring]
    rw [← Finset.mul_sum, ← Int.cast_sum, sum_rZ_mul_rZ_inv e]
    norm_num
  obtain ⟨i, j, hij⟩ : ∃ i j, twirl h'.words h.words (unitMat i j) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := twirl_sum_diag h'.words h.words
    rw [h64] at h1
    simp only [hcon, Matrix.zero_apply, Finset.sum_const_zero] at h1
    norm_num at h1
  have hint : ∀ y, h'.words y * twirl h'.words h.words (unitMat i j) =
      twirl h'.words h.words (unitMat i j) * h.words y :=
    fun y => twirl_intertwines h'.words h.words _ y
  generalize twirl h'.words h.words (unitMat i j) = V₀ at hij hint
  have hint' : ∀ y, V₀ᴴ * h'.words y = h.words y * V₀ᴴ := by
    intro y
    have h1 := congrArg Matrix.conjTranspose (hint y⁻¹)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h'.words_conjTranspose,
      h.words_conjTranspose, inv_inv] at h1
    exact h1
  have hcomm : ∀ s, V₀ᴴ * V₀ * γ s = γ s * (V₀ᴴ * V₀) := by
    intro s
    rw [← h.words_g s, mul_assoc, ← hint, ← mul_assoc, hint', mul_assoc]
  have hc := h.eq_smul_one_of_commute hcomm
  obtain ⟨k, l, hkl⟩ : ∃ k l, V₀ k l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hij (Matrix.ext hcon)
  have hdiag : (V₀ᴴ * V₀) l l = ((∑ k', Complex.normSq (V₀ k' l) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  have hr0 : 0 < ∑ k', Complex.normSq (V₀ k' l) :=
    lt_of_lt_of_le (Complex.normSq_pos.2 hkl)
      (Finset.single_le_sum (fun k' _ => Complex.normSq_nonneg (V₀ k' l)) (Finset.mem_univ k))
  generalize ∑ k', Complex.normSq (V₀ k' l) = r at hdiag hr0
  have hcr : V₀ᴴ * V₀ = (r : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have h1 := congrFun (congrFun hc l) l
    rw [hdiag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    rw [hc, ← h1]
  have hs0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
  have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
  rw [← hss] at hcr
  have hVu := smul_mem_unitaryGroup hs0 hcr
  refine ⟨_, hVu, fun s => ?_⟩
  have hVV := Matrix.mem_unitaryGroup_iff.1 hVu
  rw [Matrix.star_eq_conjTranspose] at hVV
  have hγV : γ' s * ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • V₀) =
      ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • V₀) * γ s := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← h'.words_g, ← h.words_g, hint]
  calc γ' s = γ' s * (((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • V₀) * ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • V₀)ᴴ) := by
        rw [hVV, mul_one]
    _ = _ := by rw [← mul_assoc, hγV]

/-- A unitary change of basis that carries one frame to the other carries the pairing to a matrix
with the same relation to the second frame. -/
theorem intertwines_conj {V : Matrix (Fin 4) (Fin 4) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (h : IsFrame J γ) (hγ' : ∀ s, γ' s = V * γ s * Vᴴ) (s : Fin 5) :
    γ' s * (V * J * Vᵀ) = V * J * Vᵀ * (γ' s).map star := by
  have hVV : Vᴴ * V = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff'.1 hV
    rwa [Matrix.star_eq_conjTranspose] at h1
  have hT : Vᵀ * V.map star = 1 := by
    have h1 : (Vᴴ * V).map star = (1 : Matrix (Fin 4) (Fin 4) ℂ).map star := by rw [hVV]
    rwa [map_star_mul, map_star_conjTranspose, map_star_one] at h1
  have hint : γ' s * V = V * γ s := by rw [hγ' s, mul_assoc, hVV, mul_one]
  have hbar : (γ' s).map star = V.map star * (γ s).map star * Vᵀ := by
    rw [hγ' s, map_star_mul, map_star_mul, map_star_conjTranspose]
  rw [hbar]
  calc γ' s * (V * J * Vᵀ) = γ' s * V * J * Vᵀ := by simp only [mul_assoc]
    _ = V * (γ s * J) * Vᵀ := by rw [hint]; simp only [mul_assoc]
    _ = V * (J * (γ s).map star) * Vᵀ := by rw [(h.shared s).2.2]
    _ = V * J * (Vᵀ * V.map star) * (γ s).map star * Vᵀ := by
        rw [hT, mul_one]; simp only [mul_assoc]
    _ = V * J * Vᵀ * (V.map star * (γ s).map star * Vᵀ) := by simp only [mul_assoc]

/-- A unitary matrix with the relation of a pairing to a frame is that pairing up to a phase. -/
theorem eq_smul_of_intertwines (hJ' : IsPairing J') (h' : IsFrame J' γ')
    {P : Matrix (Fin 4) (Fin 4) ℂ} (hP : P ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (hPγ : ∀ s, γ' s * P = P * (γ' s).map star) :
    ∃ a : ℂ, star a * a = 1 ∧ J' = a • P := by
  have hPP : Pᴴ * P = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff'.1 hP
    rwa [Matrix.star_eq_conjTranspose] at h1
  have hA : ∀ s, J' * Pᴴ * γ' s = γ' s * (J' * Pᴴ) := by
    intro s
    have h1 := congrArg Matrix.conjTranspose (hPγ s)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (h'.shared s).1,
      conjTranspose_map_star_of_herm (h'.shared s).1] at h1
    rw [mul_assoc, h1, ← mul_assoc, ← (h'.shared s).2.2, mul_assoc]
  have hAeq := h'.eq_smul_one_of_commute hA
  generalize (J' * Pᴴ).trace / 4 = a at hAeq
  have hJa : J' = a • P := by
    calc J' = J' * Pᴴ * P := by rw [mul_assoc, hPP, mul_one]
      _ = a • P := by rw [hAeq, Matrix.smul_mul, one_mul]
  refine ⟨a, ?_, hJa⟩
  have hJJ : J'ᴴ * J' = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff'.1 hJ'.unitary
    rwa [Matrix.star_eq_conjTranspose] at h1
  rw [hJa, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul] at hJJ
  have h2 := congrFun (congrFun hJJ 0) 0
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  exact h2

/-- **The names are unique.** Two frames with the same product differ by one unitary change of basis,
and it carries the one pairing to the other. -/
theorem exists_unitary (hJ : IsPairing J) (hJ' : IsPairing J') (h : IsFrame J γ) (h' : IsFrame J' γ')
    (hω : omega γ = omega γ') :
    ∃ V ∈ Matrix.unitaryGroup (Fin 4) ℂ, (∀ s, γ' s = V * γ s * Vᴴ) ∧ J' = V * J * Vᵀ := by
  obtain ⟨V, hV, hγ'⟩ := exists_unitary_frame hJ h h' hω
  have hVT : Vᵀ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    have h1 : V * Vᴴ = 1 := by
      have h3 := Matrix.mem_unitaryGroup_iff.1 hV
      rwa [Matrix.star_eq_conjTranspose] at h3
    have h2 : (V * Vᴴ).map star = (1 : Matrix (Fin 4) (Fin 4) ℂ).map star := by rw [h1]
    rw [map_star_mul, map_star_conjTranspose, map_star_one] at h2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      show Vᵀᴴ = V.map star by ext i j; simp]
    exact h2
  have hP : V * J * Vᵀ ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hV hJ.unitary) hVT
  obtain ⟨a, ha, hJa⟩ := eq_smul_of_intertwines hJ' h' hP (intertwines_conj hV h hγ')
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)
  have hna : Complex.normSq a = 1 := by
    have h1 : ((Complex.normSq a : ℝ) : ℂ) = star a * a := by
      rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    rw [ha] at h1
    exact_mod_cast h1
  have hnb : Complex.normSq b = 1 := by
    have h1 : Complex.normSq b * Complex.normSq b = 1 := by
      rw [← Complex.normSq_mul, ← sq, hb, hna]
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2
    · exact h2
    · have h3 := Complex.normSq_nonneg b
      linarith
  have hbb : star b * b = 1 := by
    have h1 : ((Complex.normSq b : ℝ) : ℂ) = star b * b := by
      rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    rw [← h1, hnb, Complex.ofReal_one]
  refine ⟨b • V, ?_, fun s => ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mem_unitaryGroup_iff'.1 hV, hbb, one_smul]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm, hbb, one_smul]
    exact hγ' s
  · rw [hJa, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_two, hb]

/-- The table of the results of the words, by pairs of signed words: the result of `x⁻¹ y`. -/
noncomputable def resultTable (h : IsFrame J γ) : Matrix (U 5) (U 5) ℂ :=
  Matrix.of fun x y => (h.words (x⁻¹ * y)).trace / 4

/-- **Sixteen, by words.** The table of the results of the words has the rank sixteen. -/
theorem rank_resultTable (hJ : IsPairing J) (h : IsFrame J γ) : (resultTable h).rank = 16 := by
  apply le_antisymm
  · have hfac : resultTable h =
        (Matrix.of fun (x : U 5) (p : Fin 4 × Fin 4) => (h.words x⁻¹) p.1 p.2 / 4) *
          (Matrix.of fun (p : Fin 4 × Fin 4) (y : U 5) => (h.words y) p.2 p.1) := by
      ext x y
      simp only [resultTable, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, map_mul,
        Matrix.trace, Matrix.diag_apply, Finset.sum_div, div_mul_eq_mul_div]
    rw [hfac]
    refine le_trans (Matrix.rank_mul_le_right _ _) (le_trans (Matrix.rank_le_card_height _) ?_)
    simp
  · have hsel : selRep * resultTable h * selRepᵀ = 1 := by
      ext k l
      simp only [selRep, resultTable, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.one_apply]
      rw [map_mul, h.trace_words_rep l k]
      split_ifs <;> norm_num
    have h16 : (selRep * resultTable h * selRepᵀ).rank = 16 := by
      rw [hsel, Matrix.rank_one, Fintype.card_fin]
    rw [← h16]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

/-! ### Sixteen hermitian matrices and their projectors -/

/-- The sixteen hermitian matrices `i^c ρ (rep k)`. -/
noncomputable def herm (h : IsFrame J γ) (k : Fin 16) : Matrix (Fin 4) (Fin 4) ℂ :=
  if (rep k)⁻¹ = rep k then h.words (rep k) else Complex.I • h.words (rep k)

theorem herm_conjTranspose (h : IsFrame J γ) (k : Fin 16) : (h.herm k)ᴴ = h.herm k := by
  unfold herm
  split_ifs with hk
  · rw [h.words_conjTranspose, hk]
  · have h2 : (rep k)⁻¹ = zU * rep k := (rep_inv_cases k).resolve_left hk
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    rw [Matrix.conjTranspose_smul, h.words_conjTranspose, h2, map_mul, h.words_z, hI, neg_one_mul,
      smul_neg, neg_smul, neg_neg]

theorem herm_conjTranspose_mul_self (h : IsFrame J γ) (k : Fin 16) :
    (h.herm k)ᴴ * h.herm k = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff'.1 (h.words_mem_unitary (rep k))
  rw [Matrix.star_eq_conjTranspose] at hu
  unfold herm
  split_ifs with hk
  · exact hu
  · have hII : star Complex.I * Complex.I = 1 := by
      rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hu, smul_smul, hII, one_smul]

theorem herm_mul_self (h : IsFrame J γ) (k : Fin 16) : h.herm k * h.herm k = 1 := by
  have h1 := h.herm_conjTranspose_mul_self k
  rwa [h.herm_conjTranspose] at h1

theorem herm_zero (h : IsFrame J γ) : h.herm 0 = 1 := by
  unfold herm
  rw [rep_zero, inv_one, if_pos rfl, map_one]

theorem trace_herm_mul (h : IsFrame J γ) (j k : Fin 16) :
    (h.herm j * h.herm k).trace = if j = k then 4 else 0 := by
  split_ifs with hjk
  · subst hjk
    rw [h.herm_mul_self, Matrix.trace_one]
    norm_num
  · have h0 : (h.words (rep j)⁻¹ * h.words (rep k)).trace = 0 := by
      rw [h.trace_words_rep k j, if_neg hjk]
    rw [← h.herm_conjTranspose j]
    unfold herm
    split_ifs <;> simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, h.words_conjTranspose, h0, smul_zero]

theorem trace_herm (h : IsFrame J γ) (k : Fin 16) :
    (h.herm k).trace = if 0 = k then 4 else 0 := by
  have h1 := h.trace_herm_mul 0 k
  rwa [h.herm_zero, one_mul] at h1

/-- Every matrix is a combination of the sixteen hermitian matrices. -/
theorem exists_herm_expansion (h : IsFrame J γ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ d : Fin 16 → ℂ, M = ∑ k, d k • h.herm k := by
  obtain ⟨c, hc⟩ := h.exists_expansion M
  refine ⟨fun k => if (rep k)⁻¹ = rep k then c k else -Complex.I * c k, ?_⟩
  rw [hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  show c k • h.words (rep k) =
    (if (rep k)⁻¹ = rep k then c k else -Complex.I * c k) • h.herm k
  unfold herm
  split_ifs with hk
  · rfl
  · rw [smul_smul]
    congr 1
    linear_combination (c k) * Complex.I_mul_I

theorem trace_herm_mul_expansion (h : IsFrame J γ) {M : Matrix (Fin 4) (Fin 4) ℂ}
    {d : Fin 16 → ℂ} (hM : M = ∑ k, d k • h.herm k) (l : Fin 16) :
    (h.herm l * M).trace = 4 * d l := by
  rw [hM]
  simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    h.trace_herm_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

/-- Every hermitian matrix is a real combination of the sixteen hermitian matrices. -/
theorem exists_real_expansion (h : IsFrame J γ) {σ : Matrix (Fin 4) (Fin 4) ℂ} (hσ : σᴴ = σ) :
    ∃ r : Fin 16 → ℝ, σ = ∑ k, r k • h.herm k := by
  obtain ⟨d, hd⟩ := h.exists_herm_expansion σ
  have hreal : ∀ k, (d k).im = 0 := by
    intro k
    have h1 := h.trace_herm_mul_expansion hd k
    have h2 : star ((h.herm k * σ).trace) = (h.herm k * σ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hσ, h.herm_conjTranspose,
        Matrix.trace_mul_comm]
    rw [← starRingEnd_apply] at h2
    have h3 := Complex.conj_eq_iff_im.1 h2
    rw [h1, Complex.mul_im] at h3
    norm_num at h3
    linarith
  refine ⟨fun k => (d k).re, ?_⟩
  rw [hd]
  refine Finset.sum_congr rfl fun k _ => ?_
  show d k • h.herm k = (d k).re • h.herm k
  rw [← ofReal_smul_matrix]
  congr 1
  exact Complex.ext rfl (by simp [hreal k])

/-- The projector `(1 + H_k)/2` of the hermitian matrix `H_k` of square one. -/
noncomputable def proj (h : IsFrame J γ) (k : Fin 16) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 + h.herm k)

theorem proj_conjTranspose (h : IsFrame J γ) (k : Fin 16) : (h.proj k)ᴴ = h.proj k := by
  unfold proj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    h.herm_conjTranspose]
  congr 1
  simp

theorem proj_mul_self (h : IsFrame J γ) (k : Fin 16) : h.proj k * h.proj k = h.proj k := by
  have h1 : (1 + h.herm k) * (1 + h.herm k) = 1 + h.herm k + (h.herm k + 1) := by
    simp only [add_mul, mul_add, one_mul, mul_one, h.herm_mul_self]
  unfold proj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- The trace of a product of two of the projectors. -/
noncomputable def tpq (j k : Fin 16) : ℝ :=
  1 + (if 0 = k then 1 else 0) + (if 0 = j then 1 else 0) + (if j = k then 1 else 0)

theorem trace_proj_mul (h : IsFrame J γ) (j k : Fin 16) :
    (h.proj j * h.proj k).trace = (tpq j k : ℂ) := by
  unfold proj tpq
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.trace_add, Matrix.trace_one,
    h.trace_herm, h.trace_herm_mul, Fintype.card_fin, smul_eq_mul]
  split_ifs <;> norm_num

end IsFrame

/-- The description of one participant alone. -/
def Description.single {ι : Type} {S : Type} {O : Type} [Fintype O] (D : Description ι S O) (p : ι) :
    Description Unit S O where
  prob h := D.prob (h.map fun x => (p, x.2))
  prob_nonneg := fun _ => D.prob_nonneg _
  prob_nil := by simpa using D.prob_nil
  prob_exhaust := by
    intro h q s
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact D.prob_exhaust _ p s

/-! ## One system alone, in the description by amplitudes -/

theorem operationOf_append' {O : Type} [Fintype O] (p : Participant)
    (l₁ l₂ : List (Participant × Instrument 4 O × O)) :
    operationOf p (l₁ ++ l₂) = operationOf p l₂ * operationOf p l₁ := by
  induction l₁ with
  | nil => simp [operationOf]
  | cons x l ih => simp only [List.cons_append, operationOf, ih, mul_assoc]

theorem operationOf_map_second {O : Type} [Fintype O] (l : List (Unit × Instrument 4 O × O)) :
    operationOf Participant.second (l.map fun x => (Participant.first, x.2)) = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [operationOf, ih]

/-- The ordered product of the operations of a record of one system alone. -/
noncomputable def opF (l : List (Unit × Instrument 4 Bool × Bool)) : Matrix (Fin 4) (Fin 4) ℂ :=
  operationOf Participant.first (l.map fun x => (Participant.first, x.2))

theorem opF_append (h w : List (Unit × Instrument 4 Bool × Bool)) :
    opF (h ++ w) = opF w * opF h := by
  unfold opF
  rw [List.map_append, operationOf_append']

theorem opF_single (K : Instrument 4 Bool) (b : Bool) : opF [((), K, b)] = K.1 b := by
  simp [opF, operationOf]

theorem after_single (Ω : PairState 4) (l : List (Unit × Instrument 4 Bool × Bool)) :
    Ω.after (l.map fun x => (Participant.first, x.2)) = opF l * Ω.B := by
  unfold PairState.after opF
  rw [operationOf_map_second, Matrix.transpose_one, mul_one]

/-- The response of one system to a continuation, as a real-linear function of a matrix: the
probability of the continuation `w` after a record whose state of the system is `σ`. -/
noncomputable def respΦ :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℝ] (List (Unit × Instrument 4 Bool × Bool) → ℝ) where
  toFun σ w := (opF w * σ * (opF w)ᴴ).trace.re
  map_add' σ τ := by
    funext w
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Pi.add_apply]
  map_smul' r σ := by
    funext w
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
      RingHom.id_apply, Pi.smul_apply]

/-- The row of a record of one system alone is the response to the hermitian matrix
`K B Bᴴ Kᴴ`. -/
theorem row_single (Ω : PairState 4) (h : List (Unit × Instrument 4 Bool × Bool)) :
    ((Ω.description Bool).single Participant.first).row h =
      respΦ (opF h * Ω.B * Ω.Bᴴ * (opF h)ᴴ) := by
  funext w
  show (Ω.after ((h ++ w).map fun x => (Participant.first, x.2)) *
      (Ω.after ((h ++ w).map fun x => (Participant.first, x.2)))ᴴ).trace.re =
    (opF w * (opF h * Ω.B * Ω.Bᴴ * (opF h)ᴴ) * (opF w)ᴴ).trace.re
  rw [after_single, opF_append, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [mul_assoc]

theorem sigma_herm (Ω : PairState 4) (h : List (Unit × Instrument 4 Bool × Bool)) :
    (opF h * Ω.B * Ω.Bᴴ * (opF h)ᴴ)ᴴ = opF h * Ω.B * Ω.Bᴴ * (opF h)ᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

/-- A binary test with a projector `P`: the matrices `P` and `1 - P`. -/
noncomputable def projInst (P : Matrix (Fin 4) (Fin 4) ℂ) (hP : Pᴴ = P) (hPP : P * P = P) :
    Instrument 4 Bool :=
  ⟨fun b => bif b then P else 1 - P, by
    rw [Fintype.sum_bool]
    simp only [cond_true, cond_false, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP,
      sub_mul, mul_sub, one_mul, mul_one, hPP]
    abel⟩

namespace IsFrame

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The record of one test with the projector `(1 + H_k)/2` and the reading `true`. -/
noncomputable def recK (h : IsFrame J γ) (k : Fin 16) : List (Unit × Instrument 4 Bool × Bool) :=
  [((), projInst (h.proj k) (h.proj_conjTranspose k) (h.proj_mul_self k), true)]

theorem opF_recK (h : IsFrame J γ) (k : Fin 16) : opF (h.recK k) = h.proj k := by
  unfold recK
  rw [opF_single]
  rfl

theorem sigma_recK (Ω : PairState 4)
    (hBB : Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (h : IsFrame J γ)
    (k : Fin 16) :
    opF (h.recK k) * Ω.B * Ω.Bᴴ * (opF (h.recK k))ᴴ = (1 / 4 : ℂ) • h.proj k := by
  rw [h.opF_recK, mul_assoc (h.proj k), hBB, h.proj_conjTranspose, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, h.proj_mul_self]

theorem respΦ_recK (h : IsFrame J γ) (X : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 16) :
    respΦ X (h.recK j) = (h.proj j * X).trace.re := by
  show (opF (h.recK j) * X * (opF (h.recK j))ᴴ).trace.re = _
  rw [h.opF_recK, h.proj_conjTranspose, Matrix.trace_mul_comm, ← mul_assoc, h.proj_mul_self]

theorem row_recK_apply (Ω : PairState 4)
    (hBB : Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (h : IsFrame J γ)
    (j k : Fin 16) :
    ((Ω.description Bool).single Participant.first).row (h.recK k) (h.recK j) = tpq j k / 4 := by
  rw [row_single, sigma_recK Ω hBB h k, respΦ_recK, Matrix.mul_smul, Matrix.trace_smul,
    h.trace_proj_mul, smul_eq_mul,
    show (1 / 4 : ℂ) * (tpq j k : ℂ) = ((tpq j k / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

theorem sum_mul_tpq (c : Fin 16 → ℝ) (j : Fin 16) :
    ∑ k, c k * tpq j k = (∑ k, c k) + c 0 + (if 0 = j then ∑ k, c k else 0) + c j := by
  simp only [tpq, mul_add, mul_one, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> simp

/-- The rows of the sixteen records `recK k` are linearly independent. -/
theorem linearIndependent_rows (Ω : PairState 4)
    (hBB : Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (h : IsFrame J γ) :
    LinearIndependent ℝ
      (fun k : Fin 16 => ((Ω.description Bool).single Participant.first).row (h.recK k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ j, (∑ k, c k) + c 0 + (if 0 = j then ∑ k, c k else 0) + c j = 0 := by
    intro j
    have h1 := congrFun hc (h.recK j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      row_recK_apply Ω hBB h] at h1
    have h2 : ∑ k, c k * tpq j k = 0 := by
      have h3 : ∑ k, c k * (tpq j k / 4) = (∑ k, c k * tpq j k) / 4 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h3] at h1
      linarith
    rw [sum_mul_tpq] at h2
    exact h2
  have hS : (∑ k, c k) + c 0 = 0 := by
    have h1 := key 0
    rw [if_pos rfl] at h1
    linarith
  have hj : ∀ j, j ≠ 0 → c j = 0 := by
    intro j hj
    have h1 := key j
    rw [if_neg (Ne.symm hj)] at h1
    linarith
  have hsum : ∑ k, c k = c 0 :=
    Finset.sum_eq_single 0 (fun k _ hk => hj k hk) (fun h0 => absurd (Finset.mem_univ 0) h0)
  have h0 : c 0 = 0 := by linarith
  intro k
  by_cases hk : k = 0
  · rw [hk]
    exact h0
  · exact hj k hk

end IsFrame

namespace PairState

/-- **Sixteen, by amplitudes.** For a pair that is reciprocal and has the smallest shared measurement,
the table of one system alone has the rank sixteen. -/
theorem rank_single (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) :
    ((Ω.description Bool).single Participant.first).rank = 16 := by
  obtain ⟨-, hBB, -⟩ := Ω.four_amplitudes hrec hmin
  obtain ⟨γ, hγ⟩ := (Ω.isPairing_of_solution hrec hmin).exists_isFrame
  show Module.rank ℝ
    (Submodule.span ℝ (Set.range ((Ω.description Bool).single Participant.first).row)) = 16
  apply le_antisymm
  · have hle : Submodule.span ℝ (Set.range ((Ω.description Bool).single Participant.first).row) ≤
        Submodule.span ℝ (Set.range fun k => respΦ (hγ.herm k)) := by
      rw [Submodule.span_le]
      rintro _ ⟨hh, rfl⟩
      obtain ⟨r, hr⟩ := hγ.exists_real_expansion (sigma_herm Ω hh)
      rw [row_single, hr, map_sum]
      exact Submodule.sum_mem _ fun k _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    calc Module.rank ℝ
          (Submodule.span ℝ (Set.range ((Ω.description Bool).single Participant.first).row))
        ≤ Module.rank ℝ (Submodule.span ℝ (Set.range fun k => respΦ (hγ.herm k))) :=
          Submodule.rank_mono hle
      _ ≤ Cardinal.mk (Set.range fun k => respΦ (hγ.herm k)) := rank_span_le _
      _ ≤ Cardinal.mk (Fin 16) := Cardinal.mk_range_le
      _ = 16 := by simp
  · have hli := IsFrame.linearIndependent_rows Ω hBB hγ
    calc (16 : Cardinal) = Cardinal.mk (Fin 16) := by simp
      _ = Cardinal.mk (Set.range fun k : Fin 16 =>
            ((Ω.description Bool).single Participant.first).row (hγ.recK k)) :=
          (Cardinal.mk_range_eq _ hli.injective).symm
      _ = Module.rank ℝ (Submodule.span ℝ (Set.range fun k : Fin 16 =>
            ((Ω.description Bool).single Participant.first).row (hγ.recK k))) :=
          (rank_span hli).symm
      _ ≤ Module.rank ℝ
            (Submodule.span ℝ (Set.range ((Ω.description Bool).single Participant.first).row)) :=
          Submodule.rank_mono (Submodule.span_mono (Set.range_subset_iff.2 fun k =>
            (⟨hγ.recK k, rfl⟩ : ((Ω.description Bool).single Participant.first).row (hγ.recK k) ∈
              Set.range ((Ω.description Bool).single Participant.first).row)))

/-- **The two descriptions are descriptions of the same things.** For a pair of systems that is
reciprocal and has the smallest shared measurement there are five shared observables whose matrices are
names for the words: with the sign `-1` they satisfy everything that five letters with the four
relations satisfy. -/
theorem exists_words (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) :
    ∃ (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h : IsFrame ((2 : ℂ) • Ω.B) γ),
      FiveFacts (-1 : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) h.unit := by
  have hJ := Ω.isPairing_of_solution hrec hmin
  obtain ⟨γ, h⟩ := hJ.exists_isFrame
  exact ⟨γ, h, h.fiveFacts hJ⟩

end PairState

end ClosedDescription
