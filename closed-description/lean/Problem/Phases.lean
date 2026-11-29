import Mathlib
import Problem.PairDefs

/-!
# Problem 4 (c) for the explicit frame: the phases of the labels

Seat LC5. `L_t = γ_t ⊗ I`; `L_t |S⟩ = a_t(S) |S △ g_t⟩` with `a_t(S) = ph t S`, read at the first
nonzero entry of `u (S △ g_t)` (`key`; all entries of the `u S` are `0` or units of `ℤ[i]`).
-/

namespace Problem.Pair

open Matrix
open scoped Kronecker

/-- The index `(k / 4, k % 4)` of `ℂ⁴ ⊗ ℂ⁴`. -/
def idx (k : Fin 16) : Fin 4 × Fin 4 :=
  (⟨k.val / 4, by have := k.isLt; omega⟩, ⟨k.val % 4, by omega⟩)

/-- The first index where `v` is nonzero. -/
def key (v : Fin 4 × Fin 4 → GaussianInt) : Fin 4 × Fin 4 :=
  (((List.finRange 16).find? fun k => decide (v (idx k) ≠ 0)).map idx).getD (0, 0)

/-- The phase `a_t(S)`, read at one nonzero entry of `u (S △ g_t)`. -/
def ph (t : Fin 5) (S : Finset (Fin 5)) : GaussianInt :=
  (L t *ᵥ u S) (key (u (symmDiff S (g t)))) *
    star (u (symmDiff S (g t)) (key (u (symmDiff S (g t)))))

/-- **Problem 4 (c)**. "`L_t|S⟩ = a_t(S)|S △ g_t⟩` with `|a_t(S)| = 1`." -/
theorem P4c_phases :
    ∀ S : Finset (Fin 5), Even S.card → ∀ t : Fin 5,
      L t *ᵥ u S = ph t S • u (symmDiff S (g t)) ∧ ph t S * star (ph t S) = 1 := by
  decide +kernel

/-- **Problem 4 (c)**. "For `s ≠ t` the product of these phases around
`S → S △ g_s → S △ g_s △ g_t → S △ g_t → S` is `−1`." -/
theorem P4c_square :
    ∀ S : Finset (Fin 5), Even S.card → ∀ s t : Fin 5, s ≠ t →
      ph s S * ph t (symmDiff S (g s)) * ph s (symmDiff (symmDiff S (g s)) (g t)) *
        ph t (symmDiff S (g t)) = -1 := by
  decide +kernel

end Problem.Pair
