import Mathlib
import Problem.PairDefs

/-!
# Problem 4 for the explicit frame: the sixteen points

Seat LC5. Definitions in `Problem.PairDefs` (the frame `γ` over `ℤ[i]`, `T s = γ_s ⊗ γ_s`, the swap `F`,
the sixteen unnormalized joint eigenvectors `u S`, `⟨u S, u S⟩ = 4`, `|S⟩ = u S / 2`, `Om = u ∅`).
Finite statements are decided by the kernel over `ℤ[i]`; the dimension statements of 4 (b) are proved
over `ℂ` through `GaussianInt.toComplex`.

* 4 (b): `P4b_eigen`, `P4b_orthogonal`, `P4b_complete`, `P4b_odd_zero`, `P4b_even_line`,
  `uC_ne_zero`.  4 (e): `P4e_partial_traces`.  4 (g): `P4g`.
-/

namespace Problem.Pair

open Matrix
open scoped Kronecker

/-- **Problem 4 (b)**, the eigenvectors: `T_s |S⟩ = ε_s |S⟩`, `ε_s = -1` exactly for `s ∈ S`. -/
theorem P4b_eigen :
    ∀ S : Finset (Fin 5), Even S.card → ∀ s : Fin 5, T s *ᵥ u S = sgn s S • u S := by
  decide +kernel

/-- **Problem 4 (b)**, orthogonality: `⟨u S, u S'⟩ = 4 δ_{SS'}` (so the `|S⟩ = u S / 2` are
orthonormal). -/
theorem P4b_orthogonal :
    ∀ S S' : Finset (Fin 5), Even S.card → Even S'.card →
      star (u S) ⬝ᵥ u S' = if S = S' then 4 else 0 := by
  decide +kernel

/-- **Problem 4 (b)**, completeness: `∑_S |S⟩⟨S| = I`, entrywise and unnormalized:
`∑_S u S p · conj (u S q) = 4 δ_{pq}`. -/
theorem P4b_complete :
    ∀ p q : Fin 4 × Fin 4, ∑ S ∈ evens, u S p * star (u S q) = if p = q then 4 else 0 := by
  decide +kernel


/-- **Problem 4 (e)**. "The partial trace of `|S⟩⟨S|` over either factor is `¼ I`": unnormalized,
`∑_k u S (i,k) conj (u S (j,k)) = δ_{ij}` and `∑_k u S (k,i) conj (u S (k,j)) = δ_{ij}`
(with `|S⟩ = u S / 2` these are `¼ δ_{ij}`). -/
theorem P4e_partial_traces :
    ∀ S : Finset (Fin 5), Even S.card → ∀ i j : Fin 4,
      (∑ k, u S (i, k) * star (u S (j, k)) = if i = j then 1 else 0) ∧
      (∑ k, u S (k, i) * star (u S (k, j)) = if i = j then 1 else 0) := by
  decide +kernel


/-- **Problem 4 (g)**. "`F|S⟩ = -|S⟩` exactly for `S = ∅` and `S = g_1, …, g_5`;
`I + ∑_s T_s = 2(F + 4|Ω⟩⟨Ω|)` has the eigenvalue `6 - 2|S|` on `|S⟩`: `6` once, `2` ten times,
`-2` five times." (Unnormalized: `4|Ω⟩⟨Ω| = Om Om†`.) -/
theorem P4g_swap :
    ∀ S : Finset (Fin 5), Even S.card →
      (F *ᵥ u S = -u S ↔ (S = ∅ ∨ S.card = 4)) ∧ (F *ᵥ u S = u S ∨ F *ᵥ u S = -u S) := by
  decide +kernel

theorem P4g_sum : 1 + ∑ s, T s = (2 : GaussianInt) • (F + vecMulVec Om (star Om)) := by
  decide +kernel

theorem P4g_eigen :
    ∀ S : Finset (Fin 5), Even S.card →
      (1 + ∑ s, T s) *ᵥ u S = ((6 - 2 * S.card : ℤ) : GaussianInt) • u S := by
  decide +kernel

theorem P4g_counts :
    (evens.filter fun S => S.card = 0).card = 1 ∧ (evens.filter fun S => S.card = 2).card = 10 ∧
    (evens.filter fun S => S.card = 4).card = 5 := by
  decide +kernel

theorem P4g :
    (∀ S : Finset (Fin 5), Even S.card →
      (F *ᵥ u S = -u S ↔ (S = ∅ ∨ S.card = 4)) ∧ (F *ᵥ u S = u S ∨ F *ᵥ u S = -u S)) ∧
    (1 + ∑ s, T s = (2 : GaussianInt) • (F + vecMulVec Om (star Om))) ∧
    (∀ S : Finset (Fin 5), Even S.card →
      (1 + ∑ s, T s) *ᵥ u S = ((6 - 2 * S.card : ℤ) : GaussianInt) • u S) ∧
    (evens.filter fun S => S.card = 0).card = 1 ∧ (evens.filter fun S => S.card = 2).card = 10 ∧
    (evens.filter fun S => S.card = 4).card = 5 :=
  ⟨P4g_swap, P4g_sum, P4g_eigen, P4g_counts⟩


/-! ## Problem 4 (b) over `ℂ`: the joint eigenspaces have dimension one (`S` even) and zero (odd) -/

noncomputable section

/-- `T_s` over `ℂ`. -/
def TC (s : Fin 5) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := (T s).map GaussianInt.toComplex

/-- `u S` over `ℂ`. -/
def uC (S : Finset (Fin 5)) : Fin 4 × Fin 4 → ℂ := fun p => GaussianInt.toComplex (u S p)

/-- The eigenvalue over `ℂ`. -/
def sgnC (s : Fin 5) (S : Finset (Fin 5)) : ℂ := if s ∈ S then -1 else 1

theorem toComplex_sgn (s : Fin 5) (S : Finset (Fin 5)) :
    GaussianInt.toComplex (sgn s S) = sgnC s S := by
  unfold sgn sgnC
  split_ifs <;> simp

theorem star_sgnC (s : Fin 5) (S : Finset (Fin 5)) : star (sgnC s S) = sgnC s S := by
  unfold sgnC
  split_ifs <;> simp

theorem semiconj_toComplex : Function.Semiconj GaussianInt.toComplex star star :=
  fun x => GaussianInt.toComplex_star x

theorem TC_herm (s : Fin 5) : (TC s).conjTranspose = TC s := by
  unfold TC
  rw [← Matrix.conjTranspose_map _ semiconj_toComplex, P4a.2.1 s]

theorem TC_eigen (S : Finset (Fin 5)) (hS : Even S.card) (s : Fin 5) :
    TC s *ᵥ uC S = sgnC s S • uC S := by
  funext p
  have h := congrArg GaussianInt.toComplex (congrFun (P4b_eigen S hS s) p)
  rw [RingHom.map_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, toComplex_sgn] at h
  exact h

theorem TC_prod : TC 0 * TC 1 * TC 2 * TC 3 * TC 4 = 1 := by
  have h := congrArg (fun M => M.map GaussianInt.toComplex) P4a.2.2.2
  simp only [Matrix.map_mul] at h
  unfold TC
  rw [h]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem complete_C :
    (∑ S ∈ evens, vecMulVec (uC S) (star (uC S))) = (4 : ℂ) • (1 : Matrix (Fin 4 × Fin 4) _ ℂ) := by
  ext p q
  have h := congrArg GaussianInt.toComplex (P4b_complete p q)
  rw [map_sum] at h
  simp only [map_mul, GaussianInt.toComplex_star] at h
  have h' : ∑ S ∈ evens, GaussianInt.toComplex (u S p) * star (GaussianInt.toComplex (u S q)) =
      GaussianInt.toComplex (if p = q then 4 else 0) := h
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, uC]
  rw [h']
  have h4 : GaussianInt.toComplex 4 = 4 := by
    have h5 : (4 : GaussianInt) = 1 + 1 + 1 + 1 := by decide +kernel
    rw [h5]
    simp only [map_add, map_one]
    norm_num
  split_ifs <;> simp [h4]

private lemma vecMulVec_mulVec' (a b x : Fin 4 × Fin 4 → ℂ) :
    vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The joint eigenspace `{Φ : T_s Φ = ε_s Φ for all s}` of `S`. -/
abbrev JointEigen (S : Finset (Fin 5)) (Φ : Fin 4 × Fin 4 → ℂ) : Prop :=
  ∀ s : Fin 5, TC s *ᵥ Φ = sgnC s S • Φ

theorem coeff_eq (S S' : Finset (Fin 5)) (hS' : Even S'.card) (Φ : Fin 4 × Fin 4 → ℂ)
    (hΦ : JointEigen S Φ) (s : Fin 5) :
    sgnC s S * (star (uC S') ⬝ᵥ Φ) = sgnC s S' * (star (uC S') ⬝ᵥ Φ) := by
  have hv : star (uC S') ᵥ* TC s = star (TC s *ᵥ uC S') := by
    rw [Matrix.star_mulVec, TC_herm]
  have h1 : star (uC S') ⬝ᵥ (TC s *ᵥ Φ) = sgnC s S * (star (uC S') ⬝ᵥ Φ) := by
    rw [hΦ s, dotProduct_smul, smul_eq_mul]
  have h2 : star (uC S') ⬝ᵥ (TC s *ᵥ Φ) = sgnC s S' * (star (uC S') ⬝ᵥ Φ) := by
    rw [Matrix.dotProduct_mulVec, hv, TC_eigen S' hS' s, star_smul, smul_dotProduct, star_sgnC,
      smul_eq_mul]
  rw [← h1, h2]

theorem sgnC_ne (s : Fin 5) (S S' : Finset (Fin 5)) (h : ¬ (s ∈ S ↔ s ∈ S')) :
    sgnC s S ≠ sgnC s S' := by
  unfold sgnC
  by_cases h1 : s ∈ S <;> by_cases h2 : s ∈ S' <;> simp_all <;> norm_num

theorem coeff_zero (S S' : Finset (Fin 5)) (hS' : Even S'.card) (hne : S' ≠ S)
    (Φ : Fin 4 × Fin 4 → ℂ) (hΦ : JointEigen S Φ) : star (uC S') ⬝ᵥ Φ = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, ¬ (s ∈ S ↔ s ∈ S') := by
    by_contra h
    push_neg at h
    exact hne (Finset.ext fun x => (h x).symm)
  have h1 := coeff_eq S S' hS' Φ hΦ s
  have h2 : (sgnC s S - sgnC s S') * (star (uC S') ⬝ᵥ Φ) = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (sgnC_ne s S S' hs))

theorem sign_product_odd :
    ∀ S : Finset (Fin 5), Odd S.card →
      sgn 4 S * (sgn 3 S * (sgn 2 S * (sgn 1 S * sgn 0 S))) = -1 := by
  decide +kernel

/-- **Problem 4 (b)**, odd `S`: the joint eigenspace is zero. -/
theorem P4b_odd_zero (S : Finset (Fin 5)) (hS : Odd S.card) (Φ : Fin 4 × Fin 4 → ℂ)
    (hΦ : JointEigen S Φ) : Φ = 0 := by
  have hΦ' : ∀ s : Fin 5, TC s *ᵥ Φ = sgnC s S • Φ := hΦ
  have h1 : Φ = (TC 0 * TC 1 * TC 2 * TC 3 * TC 4) *ᵥ Φ := by rw [TC_prod, Matrix.one_mulVec]
  simp only [← Matrix.mulVec_mulVec, hΦ', Matrix.mulVec_smul, smul_smul] at h1
  have h2 := congrArg GaussianInt.toComplex (sign_product_odd S hS)
  simp only [map_mul, map_neg, map_one, toComplex_sgn] at h2
  rw [h2, neg_one_smul] at h1
  have h3 : (2 : ℂ) • Φ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel Φ
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- **Problem 4 (b)**, even `S`: the joint eigenspace is the line `ℂ u S` (`u S ≠ 0`), so it has
dimension one. -/
theorem P4b_even_line (S : Finset (Fin 5)) (hS : Even S.card) (Φ : Fin 4 × Fin 4 → ℂ) :
    JointEigen S Φ ↔ ∃ c : ℂ, Φ = c • uC S := by
  constructor
  · intro hΦ
    have hmem : S ∈ evens := by simp [evens, hS]
    have h1 : (4 : ℂ) • Φ = (star (uC S) ⬝ᵥ Φ) • uC S := by
      have h2 := congrArg (fun M => M *ᵥ Φ) complete_C
      simp only [Matrix.sum_mulVec, vecMulVec_mulVec', Matrix.smul_mulVec,
        Matrix.one_mulVec] at h2
      rw [← h2, Finset.sum_eq_single S]
      · intro S' hS' hne
        have hS'e : Even S'.card := by simpa [evens] using hS'
        rw [coeff_zero S S' hS'e hne Φ hΦ, zero_smul]
      · intro h
        exact absurd hmem h
    refine ⟨(star (uC S) ⬝ᵥ Φ) / 4, ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul]
    norm_num
  · rintro ⟨c, rfl⟩ s
    rw [Matrix.mulVec_smul, TC_eigen S hS s, smul_comm]

theorem uC_ne_zero (S : Finset (Fin 5)) (hS : Even S.card) : uC S ≠ 0 := by
  intro h
  have h1 := P4b_orthogonal S S hS hS
  rw [if_pos rfl] at h1
  have h2 : u S = 0 := by
    funext p
    have := congrFun h p
    simp only [uC, Pi.zero_apply] at this
    exact GaussianInt.toComplex_eq_zero.1 this
  rw [h2, dotProduct_zero] at h1
  exact absurd h1 (by decide)

end

end Problem.Pair
