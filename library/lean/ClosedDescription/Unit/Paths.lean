import Mathlib
import Problem.Returns
import ClosedDescription.Unit.TwoDescriptions

/-!
# The description by signed paths, and its equivalence with the description by matrices

A pair of systems is described twice.

* **By matrices** (`PairState.description`): a setting of one system is an instrument on four amplitudes,
  the pair is a matrix of coefficients, and the probability of a record is a squared norm.
* **By signed paths** (`pathDescription`): a path is a sequence of the five lines; its *result* is read
  off its signed word alone, `1` when the word is the empty word, `-1` when it is the sign, `0` otherwise
  (`pathResult`); an operation is an amplitude on paths (`PathAmp`); a later operation of the first system
  continues every path, an operation of the second system stands before every path, read backwards
  (`pathAfter`); and the probability of a record is the result of going out along the paths and back
  (`pathDescription`). Nothing in this description refers to a matrix.

The two are equivalent closed descriptions: every operation of the one is translated into an operation
of the other, and every recorded sequence keeps its probability (`PairState.description_equivalent_paths`).
So a later computation can be done in either, and gives the same physical quantity.

The rules of the translation, in the names of a frame `γ` of the pairing:

* the matrix of a path is the ordered product of the matrices of its lines (`PathAmp.matrix`);
* first the paths of `a`, then those of `b`: `matrix (a.mul b) = matrix b * matrix a`
  (`PathAmp.matrix_mul`);
* every path backwards with the conjugate amplitude: the conjugate transpose (`PathAmp.matrix_adj`);
* the second system is the first read backwards: `J (matrix a)ᵀ = matrix a.rev J` (`PathAmp.matrix_rev`);
* the result of an amplitude on paths is a quarter of the trace of its matrix (`PathAmp.result_eq_trace`);
* every matrix is the matrix of an amplitude on paths (`PathAmp.exists_matrix_eq`), and an amplitude on
  paths has the matrix zero exactly when no continuation gives it a result
  (`PathAmp.matrix_eq_zero_iff`).

Thing: a pair of systems, each the other's detector, in which every pure state has a binary shared test with both answers indivisible and one certain.
Unknown: the number of amplitudes and the pairing.
Uses: a frame; `Problem.Words`.
Gives: `pathResult`, `PathAmp.matrix_rev` (the second system is the first read backwards), `PairState.description_equivalent_paths` (compute in either description).
-/

namespace ClosedDescription

open Matrix Problem.Words Problem.Returns

/-- A path: the lines taken, the earliest first. -/
abbrev Path : Type := List (Fin 5)

/-- The signed word of a path (the latest letter stands leftmost). -/
def Path.word (u : Path) : U 5 := P gU u.reverse

/-- The result of a path, read off its signed word alone: `1` for the empty word, `-1` for the sign, `0`
for every other word. (`e` names the quotient of the signed words: the product of the five letters is
the sign to the power `e`.) -/
def pathResult (e : ZMod 2) (u : Path) : ℂ :=
  if OmegaW e u.word then (sgnW e u.word : ℂ) else 0

/-! ## The signed words of paths -/

/-- The result of a signed word, as an integer: `1` for the words `1` and `n e`, `-1` for the words `z`
and `z n e`, `0` for every other word. -/
def wordResult (e : ZMod 2) (x : U 5) : ℤ :=
  if OmegaW e x then sgnW e x else 0

theorem pathResult_eq (e : ZMod 2) (u : Path) : pathResult e u = (wordResult e u.word : ℂ) := by
  unfold pathResult wordResult
  split_ifs <;> simp

theorem P_append {G : Type*} [Monoid G] {m : ℕ} (g : Fin m → G) (l l' : List (Fin m)) :
    P g (l ++ l') = P g l * P g l' := by
  unfold P
  rw [List.map_append, List.prod_append]

/-- First the path `u`, then the path `v`: the word of `v` stands to the left. -/
theorem word_append (u v : Path) : Path.word (u ++ v) = Path.word v * Path.word u := by
  unfold Path.word
  rw [List.reverse_append, P_append]

theorem word_pair (s t : Fin 5) : Path.word [s, t] = gU t * gU s := by
  simp [Path.word]

/-- Each letter is its own inverse, so a word read backwards is the inverse word. -/
theorem P_reverse_gU (l : List (Fin 5)) : P gU l.reverse = (P gU l)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, P_append, ih, P_cons (g := gU) a l, _root_.mul_inv_rev]
    congr 1
    rw [P_cons, P_nil, mul_one]
    exact (inv_eq_of_mul_eq_one_right (rel_U.sq a)).symm

theorem word_reverse (u : Path) : Path.word u.reverse = (Path.word u)⁻¹ := by
  unfold Path.word
  rw [List.reverse_reverse, P_reverse_gU, inv_inv]

/-! ### Finite facts on the 64 signed words, decided by the kernel -/

theorem D_zc : ∀ y : U 5, zU * y = y * zU := by decide +kernel

theorem D_res_z : ∀ (e : ZMod 2) (y : U 5), wordResult e (zU * y) = -wordResult e y := by
  decide +kernel

theorem D_res_inv : ∀ (e : ZMod 2) (y : U 5), wordResult e y⁻¹ = wordResult e y := by
  decide +kernel

theorem D_res_rot : ∀ (e : ZMod 2) (y : U 5) (s : Fin 5),
    wordResult e (y * gU s) = wordResult e (gU s * y) := by
  decide +kernel

theorem D_five : Path.word [0, 1, 2, 3, 4] = omega gU := by decide +kernel

theorem D_res_omega0 : ∀ y : U 5, wordResult 0 (omega gU * y) = wordResult 0 y := by decide +kernel

theorem D_res_omega1 : ∀ y : U 5, wordResult 1 (omega gU * y) = -wordResult 1 y := by decide +kernel

/-- The words of the result `1` and `-1`; every other word anticommutes with one of the letters and has
the result `0`. -/
theorem D_word_cases : ∀ (e : ZMod 2) (y : U 5), y = 1 ∨ y = zU ∨ y = nU e ∨ y = zU * nU e ∨
    (wordResult e y = 0 ∧ ∃ s : Fin 5, gU s * y * gU s = zU * y) := by
  decide +kernel

theorem D_wr_vals : ∀ e : ZMod 2, wordResult e 1 = 1 ∧ wordResult e zU = -1 ∧
    wordResult e (nU e) = 1 ∧ wordResult e (zU * nU e) = -1 := by
  decide +kernel

theorem wordResult_mul_z (e : ZMod 2) (x y : U 5) :
    wordResult e (x * (zU * y)) = -wordResult e (x * y) := by
  rw [← mul_assoc, ← D_zc x, mul_assoc, D_res_z]

/-- The result does not change when a word is begun at another of its letters. -/
theorem wordResult_comm_P (e : ZMod 2) (l : List (Fin 5)) (y : U 5) :
    wordResult e (y * P gU l) = wordResult e (P gU l * y) := by
  induction l generalizing y with
  | nil => rw [P_nil, mul_one, one_mul]
  | cons a l ih =>
    rw [P_cons, ← mul_assoc, ih, ← mul_assoc, D_res_rot]
    simp only [mul_assoc]

/-! ## The result is a function of the word -/

/-- A line taken twice at once changes nothing. -/
theorem pathResult_cancel (e : ZMod 2) (u v : Path) (s : Fin 5) :
    pathResult e (u ++ [s, s] ++ v) = pathResult e (u ++ v) := by
  rw [pathResult_eq, pathResult_eq, word_append (u ++ [s, s]) v, word_append u [s, s], word_pair,
    word_append u v, rel_U.sq, one_mul]

/-- Two different lines exchanged change the sign. -/
theorem pathResult_swap (e : ZMod 2) (u v : Path) {s t : Fin 5} (hst : s ≠ t) :
    pathResult e (u ++ [s, t] ++ v) = -pathResult e (u ++ [t, s] ++ v) := by
  rw [pathResult_eq, pathResult_eq, word_append (u ++ [s, t]) v, word_append u [s, t],
    word_append (u ++ [t, s]) v, word_append u [t, s], word_pair, word_pair,
    rel_U.anti t s (Ne.symm hst), mul_assoc zU, wordResult_mul_z, Int.cast_neg]

/-- The five lines in a row give the sign to the power `e`. -/
theorem pathResult_five (e : ZMod 2) (u v : Path) :
    pathResult e (u ++ [0, 1, 2, 3, 4] ++ v) = (-1 : ℂ) ^ e.val * pathResult e (u ++ v) := by
  rw [pathResult_eq, pathResult_eq, word_append (u ++ [0, 1, 2, 3, 4]) v,
    word_append u [0, 1, 2, 3, 4], D_five, ← mul_assoc,
    omegaU_central (by norm_num) (Path.word v), mul_assoc, word_append u v]
  rcases zmod2_cases e with rfl | rfl
  · rw [D_res_omega0, ZMod.val_zero, pow_zero, one_mul]
  · rw [D_res_omega1, show (1 : ZMod 2).val = 1 from rfl, pow_one, Int.cast_neg, neg_one_mul]

/-- A path read backwards has the same result. -/
theorem pathResult_reverse (e : ZMod 2) (u : Path) : pathResult e u.reverse = pathResult e u := by
  rw [pathResult_eq, pathResult_eq, word_reverse, D_res_inv]

/-- A closed path begun at another of its places has the same result. -/
theorem pathResult_rotate (e : ZMod 2) (u v : Path) : pathResult e (u ++ v) = pathResult e (v ++ u) := by
  rw [pathResult_eq, pathResult_eq, word_append u v, word_append v u]
  exact congrArg (fun z : ℤ => (z : ℂ)) (wordResult_comm_P e u.reverse (Path.word v))

/-! ## Amplitudes on paths -/

/-- An amplitude on paths: a formal sum of paths with complex coefficients. -/
abbrev PathAmp : Type := List (ℂ × Path)

namespace PathAmp

/-- First the paths of `a`, then those of `b`. -/
def mul (a b : PathAmp) : PathAmp :=
  a.flatMap fun x => b.map fun y => (x.1 * y.1, x.2 ++ y.2)

/-- Every path backwards. -/
def rev (a : PathAmp) : PathAmp := a.map fun x => (x.1, x.2.reverse)

/-- Every path backwards, with the conjugate amplitude. -/
def adj (a : PathAmp) : PathAmp := a.map fun x => (star x.1, x.2.reverse)

/-- The empty path with the amplitude one. -/
def one : PathAmp := [(1, [])]

/-- One path with the amplitude one. -/
def single (u : Path) : PathAmp := [(1, u)]

/-- The result of an amplitude on paths: the sum of the results of its paths. -/
def result (e : ZMod 2) (a : PathAmp) : ℂ := (a.map fun x => x.1 * pathResult e x.2).sum

/-- In the names of a frame: the matrix of an amplitude on paths (the latest line stands leftmost). -/
def matrix (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a : PathAmp) : Matrix (Fin 4) (Fin 4) ℂ :=
  (a.map fun x => x.1 • P γ x.2.reverse).sum

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-! ### The matrix of a formal sum is the sum of the matrices -/

theorem matrix_nil (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : matrix γ [] = 0 := by
  simp [matrix]

theorem matrix_cons (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (x : ℂ × Path) (a : PathAmp) :
    matrix γ (x :: a) = x.1 • P γ x.2.reverse + matrix γ a := by
  simp only [matrix, List.map_cons, List.sum_cons]

theorem matrix_append (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a b : PathAmp) :
    matrix γ (a ++ b) = matrix γ a + matrix γ b := by
  simp only [matrix, List.map_append, List.sum_append]

theorem matrix_single (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (u : Path) :
    matrix γ (single u) = P γ u.reverse := by
  simp only [single, matrix_cons, matrix_nil, one_smul, add_zero]

theorem matrix_one (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : matrix γ one = 1 := by
  simp only [one, matrix_cons, matrix_nil, one_smul, add_zero, List.reverse_nil, P_nil]

theorem matrix_ofFn (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) {n : ℕ} (F : Fin n → ℂ × Path) :
    matrix γ (List.ofFn F) = ∑ i, (F i).1 • P γ (F i).2.reverse := by
  rw [matrix, List.map_ofFn, List.sum_ofFn]
  rfl

theorem matrix_map_mul (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (x : ℂ × Path) (b : PathAmp) :
    matrix γ (b.map fun y => (x.1 * y.1, x.2 ++ y.2)) = x.1 • (matrix γ b * P γ x.2.reverse) := by
  induction b with
  | nil => simp [matrix]
  | cons y b ih =>
    simp only [List.map_cons, matrix_cons, ih, List.reverse_append, P_append]
    rw [add_mul, smul_add, smul_mul_assoc, mul_smul]

theorem matrix_mul (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a b : PathAmp) :
    matrix γ (a.mul b) = matrix γ b * matrix γ a := by
  induction a with
  | nil => simp [mul, matrix]
  | cons x a ih =>
    simp only [mul, List.flatMap_cons, matrix_append, matrix_cons] at ih ⊢
    rw [ih, matrix_map_mul, mul_add, mul_smul_comm]

/-! ### The lines of a frame -/

theorem frame_herm (h : IsFrame J γ) (s : Fin 5) : (γ s)ᴴ = γ s := (h.shared s).1

theorem map_star_eq_transpose {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : Mᴴ = M) : M.map star = Mᵀ := by
  ext i j
  have h := congrFun (congrFun hM j) i
  rw [Matrix.conjTranspose_apply] at h
  rw [Matrix.map_apply, Matrix.transpose_apply]
  exact h

/-- (R): `J γ_sᵀ = γ_s J`. -/
theorem frame_transpose (h : IsFrame J γ) (s : Fin 5) : J * (γ s)ᵀ = γ s * J := by
  rw [← map_star_eq_transpose (frame_herm h s)]
  exact ((h.shared s).2.2).symm

/-- The matrices of a frame are Hermitian, so the conjugate transpose of an ordered product is the
product in the reverse order. -/
theorem P_conjTranspose (hH : ∀ s, (γ s)ᴴ = γ s) (l : List (Fin 5)) :
    (P γ l)ᴴ = P γ l.reverse := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [P_cons, Matrix.conjTranspose_mul, ih, hH, List.reverse_cons, P_append, P_cons, P_nil, mul_one]

theorem J_P_transpose (hT : ∀ s, J * (γ s)ᵀ = γ s * J) (l : List (Fin 5)) :
    J * (P γ l)ᵀ = P γ l.reverse * J := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [P_cons, Matrix.transpose_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hT, ← Matrix.mul_assoc,
      List.reverse_cons, P_append, P_cons, P_nil, Matrix.mul_one]

theorem matrix_adj (h : IsFrame J γ) (a : PathAmp) : matrix γ a.adj = (matrix γ a)ᴴ := by
  induction a with
  | nil => simp [adj, matrix]
  | cons x a ih =>
    simp only [adj, List.map_cons, matrix_cons] at ih ⊢
    rw [ih, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, P_conjTranspose (frame_herm h)]

/-- **The second system is the first read backwards.** -/
theorem matrix_rev (h : IsFrame J γ) (a : PathAmp) : J * (matrix γ a)ᵀ = matrix γ a.rev * J := by
  induction a with
  | nil => simp [rev, matrix]
  | cons x a ih =>
    simp only [rev, List.map_cons, matrix_cons] at ih ⊢
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, mul_smul_comm,
      J_P_transpose (frame_transpose h), ih, Matrix.add_mul, smul_mul_assoc]

/-! ### The words in the names of a frame -/

/-- The matrices of a frame satisfy the relations of the words with the sign `-1`. -/
theorem rel_of_frame (h : IsFrame J γ) : Problem.Words.Rel (-1 : Matrix (Fin 4) (Fin 4) ℂ) γ where
  sq s := by
    have h1 : γ s * γ s + γ s * γ s = 1 + 1 := by
      rw [h.rel s s, if_pos rfl]
      norm_num
    calc γ s * γ s = (1 / 2 : ℂ) • (γ s * γ s + γ s * γ s) := by
          rw [← two_smul ℂ (γ s * γ s), smul_smul]
          norm_num
      _ = (1 / 2 : ℂ) • (1 + 1) := by rw [h1]
      _ = 1 := by
          rw [← two_smul ℂ (1 : Matrix (Fin 4) (Fin 4) ℂ), smul_smul]
          norm_num
  anti s t hst := by
    have h1 := h.rel s t
    rw [if_neg hst] at h1
    rw [neg_one_mul]
    exact eq_neg_of_add_eq_zero_left h1
  zz := by rw [neg_one_mul, neg_neg]
  zc s := by rw [neg_one_mul, mul_neg_one]

/-- The matrix of a path is the matrix of its signed word. -/
theorem P_eq_phi (h : IsFrame J γ) (l : List (Fin 5)) :
    P γ l = phiHom (rel_of_frame h) (P gU l) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [P_cons, P_cons, map_mul, phi_gU, ih]

/-- A signed word that anticommutes with one of the letters has a matrix of trace zero. -/
theorem trace_phi_eq_zero (h : IsFrame J γ) {y : U 5} {s : Fin 5}
    (hs : gU s * y * gU s = zU * y) : (phiHom (rel_of_frame h) y).trace = 0 := by
  have h1 : γ s * phiHom (rel_of_frame h) y * γ s = -phiHom (rel_of_frame h) y := by
    have h2 := congrArg (phiHom (rel_of_frame h)) hs
    rwa [map_mul, map_mul, map_mul, phi_gU, phi_zU, neg_one_mul] at h2
  have h3 : (γ s * phiHom (rel_of_frame h) y * γ s).trace = (phiHom (rel_of_frame h) y).trace := by
    rw [Matrix.trace_mul_cycle, (rel_of_frame h).sq s, Matrix.one_mul]
  rw [h1, Matrix.trace_neg] at h3
  linear_combination (-1 / 2 : ℂ) * h3

/-- (T): a quarter of the trace of the matrix of a word is its result. -/
theorem wordResult_trace (h : IsFrame J γ) {e : ZMod 2} (hω : phiHom (rel_of_frame h) (nU e) = 1)
    (y : U 5) : (wordResult e y : ℂ) = (phiHom (rel_of_frame h) y).trace / 4 := by
  rcases D_word_cases e y with hy | hy | hy | hy | ⟨h0, s, hs⟩
  · rw [hy, (D_wr_vals e).1, map_one, Matrix.trace_one]
    norm_num
  · rw [hy, (D_wr_vals e).2.1, phi_zU, Matrix.trace_neg, Matrix.trace_one]
    norm_num
  · rw [hy, (D_wr_vals e).2.2.1, hω, Matrix.trace_one]
    norm_num
  · rw [hy, (D_wr_vals e).2.2.2, map_mul, phi_zU, hω, Matrix.mul_one, Matrix.trace_neg,
      Matrix.trace_one]
    norm_num
  · rw [h0, trace_phi_eq_zero h hs]
    norm_num

theorem pathResult_eq_trace (h : IsFrame J γ) {e : ZMod 2}
    (hω : phiHom (rel_of_frame h) (nU e) = 1) (u : Path) :
    pathResult e u = (P γ u.reverse).trace / 4 := by
  rw [pathResult_eq, P_eq_phi h]
  exact wordResult_trace h hω (Path.word u)

theorem result_cons (e : ZMod 2) (x : ℂ × Path) (a : PathAmp) :
    result e (x :: a) = x.1 * pathResult e x.2 + result e a := by
  simp only [result, List.map_cons, List.sum_cons]

theorem result_eq_trace' (h : IsFrame J γ) {e : ZMod 2} (hω : phiHom (rel_of_frame h) (nU e) = 1)
    (a : PathAmp) : a.result e = (matrix γ a).trace / 4 := by
  induction a with
  | nil => simp [result, matrix]
  | cons x a ih =>
    rw [result_cons, matrix_cons, Matrix.trace_add, Matrix.trace_smul, ih,
      pathResult_eq_trace h hω, smul_eq_mul]
    ring

/-- **The result of an amplitude on paths is a quarter of the trace of its matrix.** -/
theorem result_eq_trace (hJ : IsPairing J) (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1)
    (a : PathAmp) : a.result e = (matrix γ a).trace / 4 :=
  result_eq_trace' h he a

/-! ### Sixteen paths -/

/-- The sixteen subsets of the first four lines, each as a path in ascending order. -/
def basisPath : Fin 16 → Path :=
  ![[], [0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3],
    [0, 2, 3], [1, 2, 3], [0, 1, 2, 3]]

/-- The word of `x_S` followed by `x_T` backwards is `1` for `S = T`; otherwise it anticommutes with
one of the letters. -/
theorem D_basis : ∀ S T : Fin 16,
    (S = T ∧ P gU (basisPath S ++ (basisPath T).reverse) = 1) ∨
    (S ≠ T ∧ ∃ s : Fin 5, gU s * P gU (basisPath S ++ (basisPath T).reverse) * gU s =
      zU * P gU (basisPath S ++ (basisPath T).reverse)) := by
  decide +kernel

/-- The matrices of the sixteen paths are orthonormal for `(X, Y) ↦ Tr (Xᴴ Y) / 4`. -/
theorem basis_orth (h : IsFrame J γ) (S T : Fin 16) :
    ((P γ (basisPath S).reverse)ᴴ * P γ (basisPath T).reverse).trace = if S = T then 4 else 0 := by
  rw [P_conjTranspose (frame_herm h), List.reverse_reverse, ← P_append, P_eq_phi h]
  rcases D_basis S T with ⟨rfl, h1⟩ | ⟨hne, s, hs⟩
  · rw [h1, map_one, Matrix.trace_one, if_pos rfl]
    simp
  · rw [trace_phi_eq_zero h hs, if_neg hne]

theorem basis_linearIndependent (h : IsFrame J γ) :
    LinearIndependent ℂ (fun S : Fin 16 => P γ (basisPath S).reverse) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  have h1 := congrArg (fun M => ((P γ (basisPath T).reverse)ᴴ * M).trace) hg
  simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, basis_orth h,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.mul_zero, Matrix.trace_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_right (by norm_num)

theorem basis_span (h : IsFrame J γ) :
    Submodule.span ℂ (Set.range fun S : Fin 16 => P γ (basisPath S).reverse) = ⊤ := by
  apply (basis_linearIndependent h).span_eq_top_of_card_eq_finrank
  rw [Fintype.card_fin, Module.finrank_matrix]
  simp

/-- Every matrix is the sum of the matrices of the sixteen paths with the coefficients
`Tr (X_Sᴴ K) / 4`. -/
theorem basis_expand (h : IsFrame J γ) (K : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ S : Fin 16, (((P γ (basisPath S).reverse)ᴴ * K).trace / 4) • P γ (basisPath S).reverse = K := by
  have hK : K ∈ Submodule.span ℂ (Set.range fun S : Fin 16 => P γ (basisPath S).reverse) := by
    rw [basis_span h]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hK
  have hcoef : ∀ T, ((P γ (basisPath T).reverse)ᴴ * K).trace / 4 = c T := by
    intro T
    rw [← hc, Finset.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, basis_orth h, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  simp only [hcoef]
  exact hc

theorem exists_matrix_eq' (h : IsFrame J γ) (K : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ a : PathAmp, matrix γ a = K := by
  refine ⟨List.ofFn fun S : Fin 16 =>
    (((P γ (basisPath S).reverse)ᴴ * K).trace / 4, basisPath S), ?_⟩
  rw [matrix_ofFn]
  exact basis_expand h K

/-- Every matrix is the matrix of an amplitude on paths. -/
theorem exists_matrix_eq (hJ : IsPairing J) (h : IsFrame J γ) (K : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ a : PathAmp, matrix γ a = K :=
  exists_matrix_eq' h K

/-- A matrix `D` with `Tr (P γ (reverse u) D) = 0` for every path `u` is zero. -/
theorem eq_zero_of_trace (h : IsFrame J γ) {D : Matrix (Fin 4) (Fin 4) ℂ}
    (hD : ∀ u : Path, (P γ u.reverse * D).trace = 0) : D = 0 := by
  rw [← basis_expand h D]
  apply Finset.sum_eq_zero
  intro S _
  have h1 := hD (basisPath S).reverse
  rw [List.reverse_reverse] at h1
  rw [P_conjTranspose (frame_herm h), List.reverse_reverse, h1, zero_div, zero_smul]

/-- The result of an amplitude followed by one path. -/
theorem result_mul_single (h : IsFrame J γ) {e : ZMod 2} (hω : phiHom (rel_of_frame h) (nU e) = 1)
    (a : PathAmp) (u : Path) : (a.mul (single u)).result e = (P γ u.reverse * matrix γ a).trace / 4 := by
  rw [result_eq_trace' h hω, matrix_mul, matrix_single]

/-- An amplitude on paths has the matrix zero exactly when no continuation gives it a result: what no
record tells apart from nothing is nothing. -/
theorem matrix_eq_zero_iff (hJ : IsPairing J) (h : IsFrame J γ) {e : ZMod 2} (he : h.words (nU e) = 1)
    (a : PathAmp) : matrix γ a = 0 ↔ ∀ u : Path, (a.mul (single u)).result e = 0 := by
  constructor
  · intro h0 u
    rw [result_mul_single h he, h0, Matrix.mul_zero, Matrix.trace_zero, zero_div]
  · intro hu
    apply eq_zero_of_trace h
    intro u
    have h1 := hu u
    rw [result_mul_single h he] at h1
    linear_combination 4 * h1

/-! ### A frame names one of the two quotients -/

/-- The word of `x_S` times the product of the five letters anticommutes with one of the letters, for
every nonempty `S`. -/
theorem D_omega_basis : ∀ S : Fin 16, S ≠ 0 → ∃ s : Fin 5,
    gU s * (P gU (basisPath S) * omega gU) * gU s = zU * (P gU (basisPath S) * omega gU) := by
  decide +kernel

/-- The product of the five lines of a frame is a multiple of the identity. -/
theorem omega_eq_smul (h : IsFrame J γ) :
    omega γ = ((omega γ).trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hexp := basis_expand h (omega γ)
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero] at hexp
  · have h0 : P γ (basisPath 0).reverse = 1 := rfl
    rw [h0, Matrix.conjTranspose_one, Matrix.one_mul] at hexp
    exact hexp.symm
  · intro i _
    obtain ⟨s, hs⟩ := D_omega_basis i.succ (Fin.succ_ne_zero i)
    rw [P_conjTranspose (frame_herm h), List.reverse_reverse, ← phi_omega (rel_of_frame h),
      P_eq_phi h, ← map_mul, trace_phi_eq_zero h hs, zero_div, zero_smul]

/-- Every frame names one of the two quotients: the product of its five lines is `1` or `-1`. -/
theorem exists_quotient' (h : IsFrame J γ) : ∃ e : ZMod 2, phiHom (rel_of_frame h) (nU e) = 1 := by
  have hsq : omega γ * omega γ = 1 := by
    rw [← phi_omega (rel_of_frame h), ← map_mul, omegaU_sq_one (m := 5) (by norm_num), map_one]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, omega γ = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := ⟨_, omega_eq_smul h⟩
  have hc1 : (c * c) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
    calc (c * c) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = (c • 1) * (c • 1) := by
          rw [smul_mul_smul_comm, Matrix.one_mul]
      _ = omega γ * omega γ := by rw [hc]
      _ = 1 := hsq
  have hc2 : c * c = 1 := by
    have h2 := congrFun (congrFun hc1 0) 0
    simpa using h2
  rcases mul_self_eq_one_iff.1 hc2 with h1 | h1
  · refine ⟨0, ?_⟩
    rw [nU, zp_zero, one_mul, phi_omega, hc, h1, one_smul]
  · refine ⟨1, ?_⟩
    rw [nU, zp_one, map_mul, phi_zU, phi_omega, hc, h1, neg_one_smul, neg_one_mul, neg_neg]

end PathAmp

/-! ## The description by signed paths -/

/-- A setting in the description by paths: for each reading an amplitude on paths, such that nothing is
lost: whatever path is taken afterwards, the results of the readings add up to its result. -/
structure PathInstrument (e : ZMod 2) (O : Type) [Fintype O] where
  /-- the amplitude on paths of each reading -/
  amp : O → PathAmp
  /-- nothing is lost -/
  complete : ∀ u : Path,
    ∑ o, (((amp o).mul (amp o).adj).mul (PathAmp.single u)).result e = pathResult e u

/-- The amplitude on paths of the pair after a recorded sequence. An operation of the first system
continues every path; an operation of the second system stands before every path, read backwards. -/
def pathAfter {e : ZMod 2} {O : Type} [Fintype O] (h : List (Participant × PathInstrument e O × O)) :
    PathAmp :=
  h.foldl
    (fun ψ x =>
      if x.1 = Participant.first then ψ.mul (x.2.1.amp x.2.2) else ((x.2.1.amp x.2.2).rev).mul ψ)
    PathAmp.one

/-- The probability of a recorded sequence in the names of paths: the result of going out along the
paths and back. -/
def pathProb {e : ZMod 2} {O : Type} [Fintype O] (h : List (Participant × PathInstrument e O × O)) : ℝ :=
  (((pathAfter h).mul (pathAfter h).adj).result e).re

theorem sum_matrix' {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsFrame J γ) {e : ZMod 2} (hω : phiHom (PathAmp.rel_of_frame h) (nU e) = 1)
    {O : Type} [Fintype O] (a : PathInstrument e O) :
    ∑ o, (PathAmp.matrix γ (a.amp o))ᴴ * PathAmp.matrix γ (a.amp o) = 1 := by
  rw [← sub_eq_zero]
  apply PathAmp.eq_zero_of_trace h
  intro u
  have hc := a.complete u
  simp only [PathAmp.result_mul_single h hω, PathAmp.matrix_mul, PathAmp.matrix_adj h,
    PathAmp.pathResult_eq_trace h hω] at hc
  rw [← Finset.sum_div, ← Matrix.trace_sum, ← Finset.mul_sum] at hc
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  linear_combination 4 * hc

theorem exists_pathInstrument' {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsFrame J γ) {e : ZMod 2} (hω : phiHom (PathAmp.rel_of_frame h) (nU e) = 1)
    {O : Type} [Fintype O] (K : Instrument 4 O) :
    ∃ a : PathInstrument e O, ∀ o, PathAmp.matrix γ (a.amp o) = K.1 o := by
  choose amp hamp using fun o => PathAmp.exists_matrix_eq' h (K.1 o)
  refine ⟨⟨amp, fun u => ?_⟩, hamp⟩
  simp only [PathAmp.result_mul_single h hω, PathAmp.matrix_mul, PathAmp.matrix_adj h,
    PathAmp.pathResult_eq_trace h hω, hamp]
  rw [← Finset.sum_div, ← Matrix.trace_sum, ← Finset.mul_sum, K.2, Matrix.mul_one]

section

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- A setting of the description by matrices in the names of paths, and conversely. -/
theorem exists_pathInstrument (hJ : IsPairing J) (h : IsFrame J γ) {e : ZMod 2}
    (he : h.words (nU e) = 1) {O : Type} [Fintype O] (K : Instrument 4 O) :
    ∃ a : PathInstrument e O, ∀ o, PathAmp.matrix γ (a.amp o) = K.1 o :=
  exists_pathInstrument' h he K

theorem PathInstrument.sum_matrix (hJ : IsPairing J) (h : IsFrame J γ) {e : ZMod 2}
    (he : h.words (nU e) = 1) {O : Type} [Fintype O] (a : PathInstrument e O) :
    ∑ o, (PathAmp.matrix γ (a.amp o))ᴴ * PathAmp.matrix γ (a.amp o) = 1 :=
  sum_matrix' h he a

end

/-- The instrument of a setting in the names of paths, in the names of a frame. -/
noncomputable def toInstrument {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsFrame J γ) {e : ZMod 2} (hω : phiHom (PathAmp.rel_of_frame h) (nU e) = 1)
    {O : Type} [Fintype O] (a : PathInstrument e O) : Instrument 4 O :=
  ⟨fun o => PathAmp.matrix γ (a.amp o), sum_matrix' h hω a⟩

theorem pathAfter_nil {e : ZMod 2} {O : Type} [Fintype O] :
    pathAfter ([] : List (Participant × PathInstrument e O × O)) = PathAmp.one :=
  rfl

theorem pathAfter_append_first {e : ZMod 2} {O : Type} [Fintype O]
    (l : List (Participant × PathInstrument e O × O)) (a : PathInstrument e O) (o : O) :
    pathAfter (l ++ [(Participant.first, a, o)]) = (pathAfter l).mul (a.amp o) := by
  simp [pathAfter, List.foldl_append]

theorem pathAfter_append_second {e : ZMod 2} {O : Type} [Fintype O]
    (l : List (Participant × PathInstrument e O × O)) (a : PathInstrument e O) (o : O) :
    pathAfter (l ++ [(Participant.second, a, o)]) = ((a.amp o).rev).mul (pathAfter l) := by
  simp [pathAfter, List.foldl_append]

namespace PairState

/-- The second system read backwards, in the names of a frame of `2 B`: `B (matrix a)ᵀ = matrix a.rev B`. -/
theorem B_mul_matrix_transpose (Ω : PairState 4) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) (a : PathAmp) :
    Ω.B * (PathAmp.matrix γ a)ᵀ = PathAmp.matrix γ a.rev * Ω.B := by
  have h1 := PathAmp.matrix_rev h a
  rw [Matrix.smul_mul, Matrix.mul_smul] at h1
  calc Ω.B * (PathAmp.matrix γ a)ᵀ = (1 / 2 : ℂ) • ((2 : ℂ) • (Ω.B * (PathAmp.matrix γ a)ᵀ)) := by
        rw [smul_smul]
        norm_num
    _ = (1 / 2 : ℂ) • ((2 : ℂ) • (PathAmp.matrix γ a.rev * Ω.B)) := by rw [h1]
    _ = PathAmp.matrix γ a.rev * Ω.B := by
        rw [smul_smul]
        norm_num

/-- In the names of a frame of the pairing `2 B`, the matrix of coefficients after a record is the
matrix of the amplitude on paths after its translation, times `B`. -/
theorem after_eq_matrix (Ω : PairState 4) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) {e : ZMod 2} {O : Type} [Fintype O]
    (l : List (Participant × PathInstrument e O × O)) (K : PathInstrument e O → Instrument 4 O)
    (hK : ∀ a o, (K a).1 o = PathAmp.matrix γ (a.amp o)) :
    Ω.after (l.map fun x => (x.1, K x.2.1, x.2.2)) = PathAmp.matrix γ (pathAfter l) * Ω.B := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, pathAfter_nil, PathAmp.matrix_one, Matrix.one_mul]
    simp [PairState.after, operationOf_nil]
  | append_singleton l x ih =>
    obtain ⟨p, a, o⟩ := x
    simp only [List.map_append, List.map_cons, List.map_nil]
    cases p with
    | first =>
      rw [Ω.after_append_first, pathAfter_append_first, ih, hK, PathAmp.matrix_mul, Matrix.mul_assoc]
    | second =>
      rw [Ω.after_append_second, pathAfter_append_second, ih, hK, PathAmp.matrix_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, B_mul_matrix_transpose Ω h]

end PairState

/-! ### The probability -/

theorem half_sq {B : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing ((2 : ℂ) • B)) :
    B * Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 := hJ.unitary
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_ofNat] at h1
  rw [← h1, smul_smul]
  norm_num

theorem trace_half {B : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing ((2 : ℂ) • B))
    (M : Matrix (Fin 4) (Fin 4) ℂ) : ((M * B) * (M * B)ᴴ).trace = (Mᴴ * M).trace / 4 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, half_sq hJ, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm M, smul_eq_mul]
  ring

/-- (P): the probability of a record in the names of paths is the probability of its translation in
the names of matrices. -/
theorem pathProb_eq (Ω : PairState 4) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hJ : IsPairing ((2 : ℂ) • Ω.B)) (h : IsFrame ((2 : ℂ) • Ω.B) γ) {e : ZMod 2}
    (hω : phiHom (PathAmp.rel_of_frame h) (nU e) = 1) {O : Type} [Fintype O]
    (l : List (Participant × PathInstrument e O × O)) (K : PathInstrument e O → Instrument 4 O)
    (hK : ∀ a o, (K a).1 o = PathAmp.matrix γ (a.amp o)) :
    pathProb l = (Ω.description O).prob (l.map fun x => (x.1, K x.2.1, x.2.2)) := by
  show (((pathAfter l).mul (pathAfter l).adj).result e).re =
    (Ω.after (l.map fun x => (x.1, K x.2.1, x.2.2)) *
      (Ω.after (l.map fun x => (x.1, K x.2.1, x.2.2)))ᴴ).trace.re
  rw [PairState.after_eq_matrix Ω h l K hK, trace_half hJ, PathAmp.result_eq_trace' h hω,
    PathAmp.matrix_mul, PathAmp.matrix_adj h]

/-! ### An explicit frame: the matrices over the Gaussian integers -/

/-- The standard pairing, from the matrices over the Gaussian integers. -/
noncomputable def J0 : Matrix (Fin 4) (Fin 4) ℂ := GaussianInt.toComplex.mapMatrix Problem.Pair.J

/-- An explicit frame of the standard pairing, from the matrices over the Gaussian integers. -/
noncomputable def γ0 (s : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  GaussianInt.toComplex.mapMatrix (Problem.Pair.γ s)

theorem mapMatrix_toComplex_apply (M : Matrix (Fin 4) (Fin 4) GaussianInt) :
    GaussianInt.toComplex.mapMatrix M = M.map GaussianInt.toComplex :=
  rfl

theorem conjTranspose_toComplex (M : Matrix (Fin 4) (Fin 4) GaussianInt) :
    (GaussianInt.toComplex.mapMatrix M)ᴴ = GaussianInt.toComplex.mapMatrix Mᴴ := by
  rw [mapMatrix_toComplex_apply, mapMatrix_toComplex_apply,
    Matrix.conjTranspose_map _ Problem.Pair.semiconj_toComplex]

theorem map_star_toComplex (M : Matrix (Fin 4) (Fin 4) GaussianInt) :
    (GaussianInt.toComplex.mapMatrix M).map star = GaussianInt.toComplex.mapMatrix (M.map star) := by
  ext i j
  simp only [mapMatrix_toComplex_apply, Matrix.map_apply]
  exact (Problem.Pair.semiconj_toComplex (M i j)).symm

theorem trace_toComplex (M : Matrix (Fin 4) (Fin 4) GaussianInt) :
    (GaussianInt.toComplex.mapMatrix M).trace = GaussianInt.toComplex M.trace := by
  rw [mapMatrix_toComplex_apply]
  exact (AddMonoidHom.map_trace GaussianInt.toComplex M).symm

theorem isPairing_J0 : IsPairing J0 where
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    show GaussianInt.toComplex.mapMatrix Problem.Pair.J *
      (GaussianInt.toComplex.mapMatrix Problem.Pair.J)ᴴ = 1
    rw [conjTranspose_toComplex, ← map_mul, Problem.Pair.J_facts.2.1, map_one]
  antisymm := by
    show (GaussianInt.toComplex.mapMatrix Problem.Pair.J)ᵀ =
      -GaussianInt.toComplex.mapMatrix Problem.Pair.J
    rw [← map_neg, ← Problem.Pair.J_facts.1, mapMatrix_toComplex_apply, mapMatrix_toComplex_apply,
      Matrix.transpose_map]

theorem isFrame_γ0 : IsFrame J0 γ0 where
  shared s := by
    obtain ⟨hh, hj, ht⟩ := Problem.Pair.P3c_frame_in_V4 s
    refine ⟨?_, ?_, ?_⟩
    · show (GaussianInt.toComplex.mapMatrix (Problem.Pair.γ s))ᴴ =
        GaussianInt.toComplex.mapMatrix (Problem.Pair.γ s)
      rw [conjTranspose_toComplex, hh]
    · show (GaussianInt.toComplex.mapMatrix (Problem.Pair.γ s)).trace = 0
      rw [trace_toComplex, ht, map_zero]
    · show GaussianInt.toComplex.mapMatrix (Problem.Pair.γ s) *
          GaussianInt.toComplex.mapMatrix Problem.Pair.J =
        GaussianInt.toComplex.mapMatrix Problem.Pair.J *
          (GaussianInt.toComplex.mapMatrix (Problem.Pair.γ s)).map star
      rw [map_star_toComplex, ← map_mul, ← map_mul, hj]
  rel s t := by
    show GaussianInt.toComplex.mapMatrix (Problem.Pair.γ s) *
          GaussianInt.toComplex.mapMatrix (Problem.Pair.γ t) +
        GaussianInt.toComplex.mapMatrix (Problem.Pair.γ t) *
          GaussianInt.toComplex.mapMatrix (Problem.Pair.γ s) =
      if s = t then 2 else 0
    rw [← map_mul, ← map_mul, ← map_add, Problem.Pair.P3c_relations s t]
    split_ifs
    · exact map_ofNat _ 2
    · exact map_zero _

/-- The five lines with the opposite signs are a frame of the same pairing. -/
theorem isFrame_neg {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsFrame J γ) : IsFrame J (fun s => -γ s) where
  shared s := by
    obtain ⟨hh, ht, hj⟩ := h.shared s
    have hm : (-γ s).map star = -(γ s).map star := by
      ext i j
      simp
    refine ⟨?_, ?_, ?_⟩
    · show (-γ s)ᴴ = -γ s
      rw [Matrix.conjTranspose_neg, hh]
    · show (-γ s).trace = 0
      rw [Matrix.trace_neg, ht, neg_zero]
    · show -γ s * J = J * (-γ s).map star
      rw [Matrix.neg_mul, hj, hm, Matrix.mul_neg]
  rel s t := by
    show -γ s * -γ t + -γ t * -γ s = if s = t then 2 else 0
    rw [neg_mul_neg, neg_mul_neg]
    exact h.rel s t

/-- With the opposite signs the product of the five lines changes sign. -/
theorem omega_neg_frame (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    omega (fun s => -γ s) = -omega γ := by
  simp only [omega, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, neg_mul, mul_neg,
    neg_neg, mul_one]

theorem omega_γ0 : omega γ0 = -1 := by
  have h1 : omega γ0 = GaussianInt.toComplex.mapMatrix (omega Problem.Pair.γ) := by
    rw [omega, omega, map_list_prod, List.map_ofFn]
    rfl
  rw [h1, omega_gamma, map_neg, map_one]

/-- A frame names one quotient; with the opposite signs it names the other. -/
theorem quotient_neg {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsFrame J γ) {e0 e : ZMod 2} (hne : e0 ≠ e)
    (h0 : phiHom (PathAmp.rel_of_frame h) (nU e0) = 1) :
    phiHom (PathAmp.rel_of_frame (isFrame_neg h)) (nU e) = 1 := by
  rcases zmod2_cases e0 with rfl | rfl <;> rcases zmod2_cases e with rfl | rfl
  · exact absurd rfl hne
  · rw [nU, zp_zero, one_mul, phi_omega] at h0
    rw [nU, zp_one, map_mul, phi_zU, phi_omega, omega_neg_frame, h0, neg_one_mul, neg_neg]
  · rw [nU, zp_one, map_mul, phi_zU, phi_omega, neg_one_mul] at h0
    rw [nU, zp_zero, one_mul, phi_omega, omega_neg_frame, h0]
  · exact absurd rfl hne

theorem two_smul_half (M : Matrix (Fin 4) (Fin 4) ℂ) : (2 : ℂ) • ((1 / 2 : ℂ) • M) = M := by
  rw [smul_smul]
  norm_num

/-- The pair whose matrix of coefficients is half the standard pairing. -/
noncomputable def pair0 : PairState 4 where
  B := (1 / 2 : ℂ) • J0
  normalized := by
    have hB : IsPairing ((2 : ℂ) • ((1 / 2 : ℂ) • J0)) := by
      rw [two_smul_half]
      exact isPairing_J0
    rw [half_sq hB, Matrix.trace_smul, Matrix.trace_one]
    norm_num

theorem pair0_two : (2 : ℂ) • pair0.B = J0 := two_smul_half J0

theorem pair0_isPairing : IsPairing ((2 : ℂ) • pair0.B) := by
  rw [pair0_two]
  exact isPairing_J0

theorem pair0_antisymm : pair0.Bᵀ = -pair0.B := by
  show ((1 / 2 : ℂ) • J0)ᵀ = -((1 / 2 : ℂ) • J0)
  rw [Matrix.transpose_smul, isPairing_J0.antisymm, smul_neg]

/-- For each of the two quotients a frame of the pairing `2 B` of this pair. -/
theorem exists_frame0 (e : ZMod 2) : ∃ (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    (h : IsFrame ((2 : ℂ) • pair0.B) γ), phiHom (PathAmp.rel_of_frame h) (nU e) = 1 := by
  rw [pair0_two]
  rcases zmod2_cases e with rfl | rfl
  · refine ⟨fun s => -γ0 s, isFrame_neg isFrame_γ0, ?_⟩
    rw [nU, zp_zero, one_mul, phi_omega, omega_neg_frame, omega_γ0, neg_neg]
  · refine ⟨γ0, isFrame_γ0, ?_⟩
    rw [nU, zp_one, map_mul, phi_zU, phi_omega, omega_γ0, neg_one_mul, neg_neg]

/-- **The closed description of a pair by signed paths.** -/
noncomputable def pathDescription (e : ZMod 2) (O : Type) [Fintype O] :
    Description Participant (PathInstrument e O) O where
  prob := pathProb
  prob_nonneg := by
    intro l
    obtain ⟨γ, h, hω⟩ := exists_frame0 e
    rw [pathProb_eq pair0 pair0_isPairing h hω l (toInstrument h hω) (fun _ _ => rfl)]
    exact (pair0.description O).prob_nonneg _
  prob_nil := by
    obtain ⟨γ, h, hω⟩ := exists_frame0 e
    rw [pathProb_eq pair0 pair0_isPairing h hω [] (toInstrument h hω) (fun _ _ => rfl), List.map_nil]
    exact (pair0.description O).prob_nil
  prob_exhaust := by
    intro l p s
    obtain ⟨γ, h, hω⟩ := exists_frame0 e
    have hP : ∀ l' : List (Participant × PathInstrument e O × O), pathProb l' =
        (pair0.description O).prob (l'.map fun x => (x.1, toInstrument h hω x.2.1, x.2.2)) :=
      fun l' => pathProb_eq pair0 pair0_isPairing h hω l' (toInstrument h hω) (fun _ _ => rfl)
    simp only [hP, List.map_append, List.map_cons, List.map_nil]
    exact (pair0.description O).prob_exhaust _ p (toInstrument h hω s)

/-- After one operation of each system: the paths of the second, read backwards, stand before those of
the first. -/
theorem pathAfter_pair {e : ZMod 2} {O : Type} [Fintype O] (a b : PathInstrument e O) (o o' : O) :
    pathAfter [(Participant.first, a, o), (Participant.second, b, o')] =
      ((b.amp o').rev).mul (PathAmp.one.mul (a.amp o)) := by
  rfl

theorem translate_single {S S' O : Type} [Fintype O] (g : S → S') (l : List (Participant × S × O)) :
    Description.translate (fun x : S × O => [(g x.1, x.2)]) l =
      l.map fun x => (x.1, g x.2.1, x.2.2) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [Description.translate_cons, ih]
    rfl

/-- In the names of a frame of the pairing `2 B` that names the quotient `e`, the two descriptions are
equivalent. -/
theorem equivalent_of_frame (Ω : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B))
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsFrame ((2 : ℂ) • Ω.B) γ) {e : ZMod 2}
    (hω : phiHom (PathAmp.rel_of_frame h) (nU e) = 1) (O : Type) [Fintype O] :
    (Ω.description O).Equivalent (pathDescription e O) := by
  refine ⟨?_, ?_⟩
  · choose A hA using fun K : Instrument 4 O => exists_pathInstrument' h hω K
    have hAK : ∀ K, toInstrument h hω (A K) = K := fun K => Subtype.ext (funext fun o => hA K o)
    refine ⟨fun x => [(A x.1, x.2)], fun l => ?_⟩
    show (Ω.description O).prob l = pathProb (Description.translate (fun x => [(A x.1, x.2)]) l)
    rw [pathProb_eq Ω hJ h hω _ (toInstrument h hω) (fun _ _ => rfl), translate_single, List.map_map]
    simp [Function.comp_def, hAK]
  · refine ⟨fun x => [(toInstrument h hω x.1, x.2)], fun l => ?_⟩
    show pathProb l =
      (Ω.description O).prob (Description.translate (fun x => [(toInstrument h hω x.1, x.2)]) l)
    rw [pathProb_eq Ω hJ h hω l (toInstrument h hω) (fun _ _ => rfl), translate_single]

namespace PairState

/-- **The two descriptions are equivalent.** For a pair that is reciprocal and has the smallest shared
measurement, the description by matrices and the description by signed paths are equivalent closed
descriptions, for each of the two quotients of the signed words: every operation of the one is
translated into one operation of the other, and every recorded sequence keeps its probability. -/
theorem description_equivalent_paths (Ω : PairState 4) (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) (e : ZMod 2) (O : Type) [Fintype O] :
    (Ω.description O).Equivalent (pathDescription e O) := by
  have hJ := isPairing_of_solution Ω hrec hmin
  obtain ⟨γ, h⟩ := hJ.exists_isFrame
  obtain ⟨e0, he0⟩ := PathAmp.exists_quotient' h
  by_cases hee : e0 = e
  · subst hee
    exact equivalent_of_frame Ω hJ h he0 O
  · exact equivalent_of_frame Ω hJ (isFrame_neg h) (quotient_neg h hee he0) O

end PairState

/-- The two quotients of the signed words give equivalent descriptions: reversing the five letters is a
change of names. -/
theorem pathDescription_equivalent (O : Type) [Fintype O] :
    (pathDescription 0 O).Equivalent (pathDescription 1 O) := by
  obtain ⟨γ, h, hω⟩ := exists_frame0 0
  obtain ⟨γ', h', hω'⟩ := exists_frame0 1
  exact (equivalent_of_frame pair0 pair0_isPairing h hω O).symm.trans
    (equivalent_of_frame pair0 pair0_isPairing h' hω' O)

/-! ### The exchange of the two systems -/

theorem operationOf_exchange {n : ℕ} {O : Type} [Fintype O] (p : Participant)
    (l : List (Participant × Instrument n O × O)) :
    operationOf p (Description.exchange Participant.first Participant.second l) =
      operationOf (Equiv.swap Participant.first Participant.second p) l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨q, K, o⟩ := x
    show operationOf p (Description.exchange Participant.first Participant.second t) *
        (if Equiv.swap Participant.first Participant.second q = p then K.1 o else 1) =
      operationOf (Equiv.swap Participant.first Participant.second p) t *
        (if q = Equiv.swap Participant.first Participant.second p then K.1 o else 1)
    rw [ih]
    cases q <;> cases p <;> rfl

/-- For an antisymmetric matrix of coefficients the exchange of the two systems keeps the probability of
every record. -/
theorem description_exchange {n : ℕ} (Ω : PairState n) (hB : Ω.Bᵀ = -Ω.B) (O : Type) [Fintype O]
    (l : List (Participant × Instrument n O × O)) :
    (Ω.description O).prob (Description.exchange Participant.first Participant.second l) =
      (Ω.description O).prob l := by
  have e1 : Ω.after (Description.exchange Participant.first Participant.second l) =
      -(Ω.after l)ᵀ := by
    unfold PairState.after
    rw [operationOf_exchange, operationOf_exchange, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hB]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, neg_mul, mul_neg, neg_neg,
      Matrix.mul_assoc]
  show (Ω.after (Description.exchange Participant.first Participant.second l) *
      (Ω.after (Description.exchange Participant.first Participant.second l))ᴴ).trace.re =
    (Ω.after l * (Ω.after l)ᴴ).trace.re
  rw [e1, Matrix.conjTranspose_neg, neg_mul_neg, transpose_conjTranspose_swap, ← Matrix.transpose_mul,
    Matrix.trace_transpose, Matrix.trace_mul_comm]

theorem exchangeInvariant_of_antisymm {n : ℕ} (Ω : PairState n) (hB : Ω.Bᵀ = -Ω.B) (O : Type)
    [Fintype O] (a b : Participant) : (Ω.description O).ExchangeInvariant a b := by
  intro l
  have key : Description.exchange a b l = l ∨
      Description.exchange a b l = Description.exchange Participant.first Participant.second l := by
    cases a <;> cases b
    · left
      simp [Description.exchange]
    · right
      rfl
    · right
      unfold Description.exchange
      rw [Equiv.swap_comm]
    · left
      simp [Description.exchange]
  rcases key with h1 | h1
  · rw [h1]
  · rw [h1, description_exchange Ω hB O l]

theorem map_exchange {e : ZMod 2} {O : Type} [Fintype O] (K : PathInstrument e O → Instrument 4 O)
    (a b : Participant) (l : List (Participant × PathInstrument e O × O)) :
    (Description.exchange a b l).map (fun x => (x.1, K x.2.1, x.2.2)) =
      Description.exchange a b (l.map fun x => (x.1, K x.2.1, x.2.2)) := by
  simp [Description.exchange, Function.comp_def]

/-- In the names of paths the exchange of the two systems reads every path backwards, and a path read
backwards has the same result: the description by signed paths satisfies A2. -/
theorem pathDescription_A2 (e : ZMod 2) (O : Type) [Fintype O] : (pathDescription e O).A2 := by
  intro a b _ l
  obtain ⟨γ, h, hω⟩ := exists_frame0 e
  have hP : ∀ l' : List (Participant × PathInstrument e O × O), pathProb l' =
      (pair0.description O).prob (l'.map fun x => (x.1, toInstrument h hω x.2.1, x.2.2)) :=
    fun l' => pathProb_eq pair0 pair0_isPairing h hω l' (toInstrument h hω) (fun _ _ => rfl)
  show pathProb (Description.exchange a b l) = pathProb l
  rw [hP, hP, map_exchange]
  exact exchangeInvariant_of_antisymm pair0 pair0_antisymm O a b _

end ClosedDescription
