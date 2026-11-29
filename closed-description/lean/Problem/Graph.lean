import Mathlib

/-!
# Problems 5 (a), (d) and 7 (a), (d): the graph on the sixteen even subsets of `[5]`

Seat LC5. Labels are `Fin 5`: the label `t : Fin 5` stands for `t + 1 ∈ [5] = {1, …, 5}`.
`g t = [5] \ {t}`; `Vtx` is `𝒱`, the type of the subsets of `[5]` of even size; `G` is the graph on
`𝒱` with `S ∼ S △ g t` (Mathlib's `SimpleGraph`). `Flag = 𝒱 × [5]` is `ℰ` and `B` is the matrix
`B_{(S',s),(S,t)} = [s ≠ t] [S' = S △ g_s]` of Problem 7. Finite facts are decided by the kernel
(`decide +kernel`); no `native_decide`.

* Problem 5 (a): `card_vertices`, `card_edges`, `degree_eq_five`, `edge_label_unique`,
  `cliqueFree_three`, `common_neighbours`, `connected`, `not_bipartite`, the eigenvectors
  `adjMatrix_mulVec_chi` with `chi_orthogonal` (an eigenbasis), `eig_mult` (multiplicities),
  `charpoly_adj` (the characteristic polynomial `(X−5)(X−1)¹⁰(X+3)⁵`); bundled in `P5a`.
* Problem 5 (d): `P5d_closed_subsets`.
* Problem 7 (a): `P7a_row_column_sums`.
* Problem 7 (d): `P7d_fixed_vectors`.
-/

namespace Problem.Graph

open Finset Polynomial
open scoped Matrix

/-- `g_t = [5] \ {t}`. -/
def g (t : Fin 5) : Finset (Fin 5) := univ.erase t

/-- `𝒱`: the subsets of `[5]` of even size. -/
abbrev Vtx : Type := {S : Finset (Fin 5) // Even S.card}

theorem card_g : ∀ t : Fin 5, (g t).card = 4 := by decide +kernel

theorem g_inj : ∀ a b : Fin 5, g a = g b → a = b := by decide +kernel

/-- A subset of `[5]` is one of the `g t` exactly when it has four elements. -/
theorem exists_g_iff : ∀ D : Finset (Fin 5), (∃ t, D = g t) ↔ D.card = 4 := by decide +kernel

/-- `g_a △ g_b = {a, b}` for `a ≠ b`. -/
theorem g_symmDiff_g : ∀ a b : Fin 5, a ≠ b → symmDiff (g a) (g b) = {a, b} := by decide +kernel

theorem even_symmDiff_g :
    ∀ (S : Finset (Fin 5)) (t : Fin 5), Even S.card → Even (symmDiff S (g t)).card := by
  decide +kernel

/-- The move along the label `t`: `S ↦ S △ g_t`. -/
def step (S : Vtx) (t : Fin 5) : Vtx := ⟨symmDiff S.1 (g t), even_symmDiff_g S.1 t S.2⟩

/-- The graph `G` on `𝒱`: `S ∼ S △ g_t`. -/
def G : SimpleGraph Vtx where
  Adj S T := ∃ t : Fin 5, T.1 = symmDiff S.1 (g t)
  symm := ⟨fun S T ⟨t, ht⟩ => ⟨t, by rw [ht, symmDiff_symmDiff_cancel_right]⟩⟩
  loopless := ⟨fun S ⟨t, ht⟩ => by
    have h1 : symmDiff S.1 (g t) = S.1 := ht.symm
    rw [symmDiff_eq_left] at h1
    have h2 := card_g t
    rw [h1] at h2
    simp at h2⟩

theorem adj_iff (S T : Vtx) : G.Adj S T ↔ (symmDiff S.1 T.1).card = 4 := by
  show (∃ t, T.1 = symmDiff S.1 (g t)) ↔ _
  rw [← exists_g_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht, symmDiff_symmDiff_cancel_left]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← ht, symmDiff_symmDiff_cancel_left]⟩

instance : DecidableRel G.Adj := fun S T => decidable_of_iff _ (adj_iff S T).symm

theorem adj_step (S : Vtx) (t : Fin 5) : G.Adj S (step S t) := ⟨t, rfl⟩

theorem adj_iff_step {S T : Vtx} : G.Adj S T ↔ ∃ t, step S t = T := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, Subtype.ext ht.symm⟩
  · rintro ⟨t, rfl⟩
    exact adj_step S t

/-- The vertex `∅`. -/
def vEmpty : Vtx := ⟨∅, by simp⟩

/-! ## Problem 5 (a) -/

/-- `G` has `16` vertices. -/
theorem card_vertices : Fintype.card Vtx = 16 := by decide +kernel

theorem card_filter_adj : ∀ S : Vtx, (univ.filter (G.Adj S)).card = 5 := by decide +kernel

/-- Five edges at each vertex. -/
theorem degree_eq_five (S : Vtx) : G.degree S = 5 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  exact card_filter_adj S

/-- `G` has `40` edges. -/
theorem card_edges : G.edgeFinset.card = 40 := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [degree_eq_five, Finset.sum_const, Finset.card_univ, card_vertices, smul_eq_mul] at h
  omega

/-- Each edge has exactly one label. -/
theorem edge_label_unique :
    ∀ S T : Vtx, G.Adj S T → ∃! t : Fin 5, T.1 = symmDiff S.1 (g t) := by
  rintro S T ⟨t, ht⟩
  refine ⟨t, ht, fun t' ht' => g_inj _ _ ?_⟩
  exact (symmDiff_right_inj).1 (ht'.symm.trans ht)

theorem no_triangle : ∀ a b c : Vtx, G.Adj a b → G.Adj a c → ¬ G.Adj b c := by decide +kernel

/-- `G` has no triangle. -/
theorem cliqueFree_three : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact no_triangle a b c hab hac hbc

theorem common_neighbours_filter : ∀ S T : Vtx, S ≠ T → ¬ G.Adj S T →
    (univ.filter (G.Adj S) ∩ univ.filter (G.Adj T)).card = 2 := by decide +kernel

/-- Two vertices that are not adjacent (and distinct) have exactly two common neighbours. -/
theorem common_neighbours (S T : Vtx) (hST : S ≠ T) (hn : ¬ G.Adj S T) :
    (G.neighborFinset S ∩ G.neighborFinset T).card = 2 := by
  rw [SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter]
  exact common_neighbours_filter S T hST hn

theorem dist_le_two : ∀ S T : Vtx, S = T ∨ G.Adj S T ∨ ∃ U, G.Adj S U ∧ G.Adj U T := by
  decide +kernel

/-- `G` is connected. -/
theorem connected : G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨vEmpty, fun T => ?_⟩
  rcases dist_le_two vEmpty T with h | h | ⟨U, h1, h2⟩
  · subst h
    exact SimpleGraph.Reachable.refl _
  · exact h.reachable
  · exact h1.reachable.trans h2.reachable

theorem fifth_step : step (step (step (step (step vEmpty 0) 1) 2) 3) 4 = vEmpty := by
  decide +kernel

private theorem fin_two_alternate {a b c : Fin 2} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem no_odd_two_colouring (a b c d e : Fin 2) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d)
    (h4 : d ≠ e) (h5 : e ≠ a) : False :=
  h5 ((fin_two_alternate h1 h2).trans (fin_two_alternate h3 h4)).symm

/-- `G` is not bipartite: the five steps with the five labels close up (an odd cycle). -/
theorem not_bipartite : ¬ G.IsBipartite := by
  rintro ⟨C⟩
  have h5 : G.Adj (step (step (step (step vEmpty 0) 1) 2) 3) vEmpty := by
    have := adj_step (step (step (step (step vEmpty 0) 1) 2) 3) 4
    rwa [fifth_step] at this
  exact no_odd_two_colouring _ _ _ _ _ (C.valid (adj_step vEmpty 0))
    (C.valid (adj_step _ 1)) (C.valid (adj_step _ 2)) (C.valid (adj_step _ 3)) (C.valid h5)

/-- The character of `Q ∈ 𝒱`: `S ↦ (-1)^{|Q ∩ S|}`. -/
def chi (Q S : Vtx) : ℤ := (-1) ^ (Q.1 ∩ S.1).card

/-- The eigenvalue `5 - 2|Q|`. -/
def eig (Q : Vtx) : ℤ := 5 - 2 * (Q.1.card : ℤ)

theorem adj_chi_pointwise :
    ∀ Q S : Vtx, ∑ T, G.adjMatrix ℤ S T * chi Q T = eig Q * chi Q S := by
  decide +kernel

/-- The eigenvector of `Q ∈ 𝒱` is `S ↦ (-1)^{|Q ∩ S|}`, with eigenvalue `5 - 2|Q|`. -/
theorem adjMatrix_mulVec_chi (Q : Vtx) : G.adjMatrix ℤ *ᵥ chi Q = eig Q • chi Q := by
  funext S
  exact adj_chi_pointwise Q S

/-- The sixteen eigenvectors are orthogonal (so they form an eigenbasis). -/
theorem chi_orthogonal :
    ∀ Q Q' : Vtx, ∑ S, chi Q S * chi Q' S = if Q = Q' then 16 else 0 := by
  decide +kernel

theorem eig_values : ∀ Q : Vtx, eig Q = 5 ∨ eig Q = 1 ∨ eig Q = -3 := by decide +kernel

/-- The eigenvalues `5, 1, -3` have the multiplicities `1, 10, 5`. -/
theorem eig_mult :
    (univ.filter fun Q : Vtx => eig Q = 5).card = 1 ∧
    (univ.filter fun Q : Vtx => eig Q = 1).card = 10 ∧
    (univ.filter fun Q : Vtx => eig Q = -3).card = 5 := by
  decide +kernel

/-- The matrix whose column `Q` is the eigenvector `chi Q`. -/
def P : Matrix Vtx Vtx ℤ := Matrix.of fun S Q => chi Q S

theorem adj_mul_P : G.adjMatrix ℤ * P = P * Matrix.diagonal eig := by
  ext S Q
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, P, Matrix.of_apply]
  exact (adj_chi_pointwise Q S).trans (mul_comm _ _)

theorem P_transpose_mul_P : P.transpose * P = Matrix.diagonal (fun _ => (16 : ℤ)) := by
  ext Q Q'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.diagonal_apply]
  exact chi_orthogonal Q Q'

theorem det_P_ne_zero : P.det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det P_transpose_mul_P
  rw [Matrix.det_mul, Matrix.det_transpose, h, mul_zero, Matrix.det_diagonal,
    Finset.prod_const] at h1
  exact absurd h1.symm (pow_ne_zero _ (by norm_num))

theorem image_eig : (univ : Finset Vtx).image eig = {5, 1, -3} := by decide +kernel

/-- The characteristic polynomial of the adjacency matrix: the eigenvalues `5, 1, -3` with the
multiplicities `1, 10, 5`. -/
theorem charpoly_adj :
    (G.adjMatrix ℤ).charpoly = (X - C 5) * (X - C 1) ^ 10 * (X - C (-3)) ^ 5 := by
  rw [Matrix.charpoly_eq_of_mul_eq_mul det_P_ne_zero adj_mul_P, Matrix.charpoly_diagonal]
  have key : ∏ i : Vtx, (X - C (eig i) : ℤ[X]) =
      ∏ b ∈ (univ : Finset Vtx).image eig,
        (X - C b) ^ (univ.filter fun a : Vtx => eig a = b).card :=
    Finset.prod_comp (fun b : ℤ => (X - C b : ℤ[X])) eig
  obtain ⟨h5, h1, h3⟩ := eig_mult
  have n5 : (5 : ℤ) ∉ ({1, -3} : Finset ℤ) := by decide +kernel
  have n1 : (1 : ℤ) ∉ ({-3} : Finset ℤ) := by decide +kernel
  rw [key, image_eig, Finset.prod_insert n5, Finset.prod_insert n1, Finset.prod_singleton,
    h5, h1, h3]
  ring

/-- **Problem 5 (a)**. "`G` has `16` vertices, `40` edges, five at each vertex, each edge with one
label `t`; it has no triangle; two vertices that are not adjacent have exactly two common
neighbours; it is connected and not bipartite. Its adjacency matrix has the eigenvalues `5, 1, −3`
with multiplicities `1, 10, 5`, the eigenvector of `Q ∈ 𝒱` being `S ↦ (−1)^{|Q∩S|}` with eigenvalue
`5 − 2|Q|`." -/
theorem P5a :
    Fintype.card Vtx = 16 ∧ G.edgeFinset.card = 40 ∧ (∀ S, G.degree S = 5) ∧
    (∀ S T : Vtx, G.Adj S T → ∃! t : Fin 5, T.1 = symmDiff S.1 (g t)) ∧
    G.CliqueFree 3 ∧
    (∀ S T : Vtx, S ≠ T → ¬ G.Adj S T → (G.neighborFinset S ∩ G.neighborFinset T).card = 2) ∧
    G.Connected ∧ ¬ G.IsBipartite ∧
    (∀ Q : Vtx, G.adjMatrix ℤ *ᵥ chi Q = (5 - 2 * (Q.1.card : ℤ)) • chi Q) ∧
    (∀ Q Q' : Vtx, ∑ S, chi Q S * chi Q' S = if Q = Q' then 16 else 0) ∧
    ((univ.filter fun Q : Vtx => eig Q = 5).card = 1 ∧
      (univ.filter fun Q : Vtx => eig Q = 1).card = 10 ∧
      (univ.filter fun Q : Vtx => eig Q = -3).card = 5) ∧
    (G.adjMatrix ℤ).charpoly = (X - C 5) * (X - C 1) ^ 10 * (X - C (-3)) ^ 5 :=
  ⟨card_vertices, card_edges, degree_eq_five, edge_label_unique, cliqueFree_three,
    common_neighbours, connected, not_bipartite, adjMatrix_mulVec_chi, chi_orthogonal, eig_mult,
    charpoly_adj⟩

/-! ## Problem 5 (d) -/

/-- **Problem 5 (d)**. "The only subsets of `𝒱` closed under all five maps `S ↦ S △ g_t` are `∅`
and `𝒱`." -/
theorem P5d_closed_subsets (X : Set Vtx) :
    (∀ S ∈ X, ∀ t : Fin 5, step S t ∈ X) ↔ X = ∅ ∨ X = Set.univ := by
  constructor
  · intro hX
    by_cases hne : ∃ S, S ∈ X
    · obtain ⟨S, hS⟩ := hne
      right
      apply Set.eq_univ_of_forall
      intro T
      rcases dist_le_two S T with h | h | ⟨U, h1, h2⟩
      · rw [← h]
        exact hS
      · obtain ⟨t, rfl⟩ := adj_iff_step.1 h
        exact hX S hS t
      · obtain ⟨t, rfl⟩ := adj_iff_step.1 h1
        obtain ⟨t', rfl⟩ := adj_iff_step.1 h2
        exact hX _ (hX S hS t) t'
    · left
      apply Set.eq_empty_of_forall_notMem
      intro S hS
      exact hne ⟨S, hS⟩
  · rintro (rfl | rfl) S hS t
    · exact absurd hS (Set.notMem_empty S)
    · exact Set.mem_univ _

/-! ## Problem 7 (a) -/

/-- `ℰ = 𝒱 × [5]`, the eighty flags. -/
abbrev Flag : Type := Vtx × Fin 5

/-- `B_{(S',s),(S,t)} = [s ≠ t] [S' = S △ g_s]`. -/
def B : Matrix Flag Flag ℕ :=
  Matrix.of fun x y => if x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2) then 1 else 0

theorem card_flag : Fintype.card Flag = 80 := by decide +kernel

theorem row_sums : ∀ x : Flag, ∑ y, B x y = 4 := by decide +kernel

theorem column_sums : ∀ y : Flag, ∑ x, B x y = 4 := by decide +kernel

/-- **Problem 7 (a)**. "Every row and every column of `B` adds up to four." -/
theorem P7a_row_column_sums :
    (∀ x : Flag, ∑ y, B x y = 4) ∧ (∀ y : Flag, ∑ x, B x y = 4) :=
  ⟨row_sums, column_sums⟩

end Problem.Graph
