import Mathlib
import Problem.PairDefs

/-!
# Problem 4 (f) on the line states, for the explicit frame

Seat LC5. The line states are `ρ_v = ¼ (I + v_s γ_s)` for `v = ±e_s` (the ten unit vectors along the
five lines); with `R_v = 4 ρ_v = I ± γ_s` and the unnormalized `Om = 2 Ω` (`⟨Om, Om⟩ = 4`), the claim
`⟨Ω|ρ_v ⊗ ρ_w|Ω⟩ = ¼ Tr(ρ_v ρ_w) = (1 + v·w)/16` reads
`⟨Om| R_v ⊗ R_w |Om⟩ = 4 (1 + v·w)` and `Tr(R_v R_w) = 4 (1 + v·w)`.
-/

namespace Problem.Pair

open Matrix
open scoped Kronecker

/-- **Problem 4 (f)** on the line states `v, w ∈ {±e_s}`: `⟨Ω|ρ_v ⊗ ρ_w|Ω⟩ = ¼ Tr(ρ_v ρ_w) =
(1 + v·w)/16`, unnormalized as above (`pm a = ±1` is the sign of `v`, `pm b` the sign of `w`). -/
theorem P4f_line_states :
    ∀ s t : Fin 5, ∀ a b : Fin 2,
      star Om ⬝ᵥ (((1 + pm a • γ s) ⊗ₖ (1 + pm b • γ t)) *ᵥ Om) =
        4 * (1 + pm a * pm b * if s = t then 1 else 0) ∧
      ((1 + pm a • γ s) * (1 + pm b • γ t)).trace =
        4 * (1 + pm a * pm b * if s = t then 1 else 0) := by
  decide +kernel

/-- `⟨Om, Om⟩ = 4`: `Ω = Om / 2` is a unit vector. -/
theorem Om_norm : star Om ⬝ᵥ Om = 4 := by decide +kernel

end Problem.Pair
