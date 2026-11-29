import Mathlib
import Problem.WordsFive
import Problem.PairDefs

/-!
# The representation (Brief C, Theorem 6 first sentence)

Seat LC6. The five matrices `γ_s` of the first seat's module `Problem.Pair` (over `ℤ[i]`) with
`z ↦ −1` satisfy the relations of (E1), (E2) (`rel_gamma`), so the sorting homomorphism
`ρ = phiHom rel_gamma : U 5 →* M₄(ℤ[i])` sends `z ↦ −1`, `g_s ↦ γ_s` (`rho_z`, `rho_g`). Its kernel is
exactly `{1, z ω}` (`model_rho`, through the group of units), so it factors through the quotient
`U 5 ⧸ {1, z ω}` of order 32 by an injective homomorphism (`rep_lift_injective`); the matrices satisfy
(E1)–(E4) (`rep_E1`, `rep_E2`, `rep_E3`, `rep_E4`).

`isModel_of` (a homomorphism with `φ z ≠ 1` and `φ (n e) = 1` has kernel exactly `{1, n e}`) is used
again for the main theorem.
-/

namespace Problem.Words

open Matrix

/-- A homomorphism from `U 5` with `φ z ≠ 1` and `φ (n e) = 1` has kernel exactly `{1, n e}`. -/
theorem isModel_of {H : Type*} [Group H] (φ : U 5 →* H) (e : ZMod 2) (hz : φ zU ≠ 1)
    (hn : φ (nU e) = 1) : IsModel φ e := by
  refine ⟨fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hy
    rcases D_ker e y hy with ⟨s, hs⟩ | hs | hs
    · apply hz
      rw [← hs, ansU, map_mul, map_mul, map_mul, map_inv, h, mul_one, inv_one, mul_one, ← map_mul,
        rel_U.sq, map_one]
    · apply hz
      rw [← hs]
      exact h
    · apply hz
      have h2 : φ y = φ zU * φ (nU e) := by rw [hs, map_mul]
      rw [hn, mul_one, h] at h2
      exact h2.symm
  · rcases h with h | h
    · rw [h, map_one]
    · rw [h, hn]

/-- The matrices `γ_s` with `z ↦ −1` satisfy the relations of (E1), (E2). -/
theorem rel_gamma : Rel (-1 : Matrix (Fin 4) (Fin 4) GaussianInt) Pair.γ where
  sq := Pair.gamma_sq
  anti s t h := by rw [Pair.gamma_anticomm s t h, neg_one_mul]
  zz := by rw [neg_one_mul, neg_neg]
  zc s := by rw [neg_one_mul, mul_neg_one]

/-- The representation of the words: `z ↦ −1`, `g_s ↦ γ_s`. -/
noncomputable abbrev rho : U 5 →* Matrix (Fin 4) (Fin 4) GaussianInt := phiHom rel_gamma

theorem rho_z : rho zU = -1 := phi_zU rel_gamma

theorem rho_g (s : Fin 5) : rho (gU s) = Pair.γ s := phi_gU rel_gamma s

theorem omega_gamma : omega Pair.γ = -1 := by decide +kernel

theorem neg_one_ne_one : (-1 : Matrix (Fin 4) (Fin 4) GaussianInt) ≠ 1 := by decide +kernel

theorem rho_n1 : rho (nU 1) = 1 := by
  rw [nU, zp_one, map_mul, rho_z, phi_omega, omega_gamma, neg_one_mul, neg_neg]

/-- `ρ` with values in the group of units. -/
noncomputable def rhoU : U 5 →* (Matrix (Fin 4) (Fin 4) GaussianInt)ˣ := rho.toHomUnits

theorem rhoU_val (y : U 5) : (rhoU y : Matrix (Fin 4) (Fin 4) GaussianInt) = rho y := rfl

theorem model_rho : IsModel rhoU 1 := by
  refine isModel_of rhoU 1 ?_ ?_
  · intro h
    have h2 := congrArg Units.val h
    rw [rhoU_val, rho_z, Units.val_one] at h2
    exact neg_one_ne_one h2
  · apply Units.ext
    rw [rhoU_val, rho_n1, Units.val_one]

theorem rho_eq_iff (x y : U 5) : rho x = rho y ↔ rhoU x = rhoU y := by
  rw [Units.ext_iff, rhoU_val, rhoU_val]

/-- **C, (E1)**. -/
theorem rep_E1 : ∀ s, Pair.γ s * Pair.γ s = 1 := Pair.gamma_sq

/-- **C, (E2)**: `γ_s γ_t = (−1) γ_t γ_s` for `s ≠ t`, and `−1 ≠ 1`. -/
theorem rep_E2 : (∀ s t, s ≠ t → Pair.γ s * Pair.γ t = (-1) * (Pair.γ t * Pair.γ s)) ∧
    (-1 : Matrix (Fin 4) (Fin 4) GaussianInt) ≠ 1 :=
  ⟨rel_gamma.anti, neg_one_ne_one⟩

/-- **C, (E3)**: `γ_1 ⋯ γ_5 = −1 ∈ {1, −1}`. -/
theorem rep_E3 : omega Pair.γ = 1 ∨ omega Pair.γ = -1 := Or.inr omega_gamma

/-- **C, (E4)**: among the 32 matrices of the words, `x x = 1` and `x γ_s = γ_s x` imply
`x ∈ {1, −1, γ_s, −γ_s}`. -/
theorem rep_E4 (y : U 5) (s : Fin 5) (h1 : rho y * rho y = 1)
    (h2 : rho y * Pair.γ s = Pair.γ s * rho y) :
    rho y = 1 ∨ rho y = -1 ∨ rho y = Pair.γ s ∨ rho y = (-1) * Pair.γ s := by
  have h1' : rhoU y * rhoU y = 1 := by
    apply Units.ext
    rw [Units.val_mul, rhoU_val, h1, Units.val_one]
  have h2' : rhoU y * rhoU (gU s) = rhoU (gU s) * rhoU y := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, rhoU_val, rhoU_val, rho_g, h2]
  rcases model_rho.E4 y s h1' h2' with h | h | h | h
  · left
    have h3 := congrArg Units.val h
    rwa [rhoU_val, Units.val_one] at h3
  · right; left
    have h3 := congrArg Units.val h
    rwa [rhoU_val, rhoU_val, rho_z] at h3
  · right; right; left
    have h3 := congrArg Units.val h
    rwa [rhoU_val, rhoU_val, rho_g] at h3
  · right; right; right
    have h3 := congrArg Units.val h
    rwa [Units.val_mul, rhoU_val, rhoU_val, rhoU_val, rho_z, rho_g] at h3

/-- **C**: the map from the words to the matrices identifies exactly the words that are equal in
`U 5 ⧸ {1, z ω}`. -/
theorem rep_eq_iff (x y : U 5) : rho x = rho y ↔ mkQ 1 x = mkQ 1 y := by
  rw [rho_eq_iff, model_rho.eq_iff, (model_mk 1).eq_iff]

theorem NU_le_ker : NU 1 ≤ rho.ker := by
  intro w hw
  rw [MonoidHom.mem_ker]
  rcases mem_NU.1 hw with h | h
  · rw [h, map_one]
  · rw [h, rho_n1]

/-- The representation of the 32 words: `U 5 ⧸ {1, z ω} →* M₄(ℤ[i])`. -/
noncomputable def repQ : U 5 ⧸ NU 1 →* Matrix (Fin 4) (Fin 4) GaussianInt :=
  QuotientGroup.lift (NU 1) rho NU_le_ker

theorem repQ_mk (y : U 5) : repQ (mkQ 1 y) = rho y := QuotientGroup.lift_mk' (NU 1) NU_le_ker y

/-- **C**: the map from the 32 words to the matrices is an injective homomorphism. -/
theorem rep_lift_injective : Function.Injective repQ := by
  intro a b h
  obtain ⟨x, rfl⟩ := mkQ_surjective 1 a
  obtain ⟨y, rfl⟩ := mkQ_surjective 1 b
  rw [repQ_mk, repQ_mk] at h
  exact (rep_eq_iff x y).1 h

end Problem.Words
