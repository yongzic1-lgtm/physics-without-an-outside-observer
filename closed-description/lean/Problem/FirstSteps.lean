import Mathlib
import Problem.Graph

/-!
# Problem 12 (a), the counts of the first steps

Seat LC5. For a label `h`, `K h` is the set of the flags other than the six `(∅, t)` and `(g_h, h)`; a
first step is a pair `((p, t), s)` with `(p, t) ∈ K h` and `s ≠ t`. Proved: `|K h| = 74`, there are
`74 × 4 = 296` first steps, `60` of them with the label `h` and `59` with each other label. (The
doubly-stochastic Schur complement of the same item is not formalized.)
-/

namespace Problem.FirstSteps

open Problem.Graph

/-- The seventy-four flags that remain after eliminating `(∅, t)`, `t ∈ [5]`, and `(g_h, h)`. -/
def K (h : Fin 5) : Finset Flag :=
  Finset.univ.filter fun x => x.1.1 ≠ ∅ ∧ ¬ (x.1.1 = g h ∧ x.2 = h)

/-- The first steps `((p, t), s)`: `(p, t) ∈ K h`, `s ≠ t`. -/
def firstSteps (h : Fin 5) : Finset (Flag × Fin 5) :=
  (K h ×ˢ Finset.univ).filter fun q => q.2 ≠ q.1.2

/-- **Problem 12 (a)**, the counts: `74` flags, `74 × 4 = 296` first steps, `60` with the label `h`
and `59` with each other label. -/
theorem P12a_counts :
    ∀ h : Fin 5, (K h).card = 74 ∧ (firstSteps h).card = 296 ∧
      ∀ s : Fin 5, ((firstSteps h).filter fun q => q.2 = s).card = if s = h then 60 else 59 := by
  decide +kernel

end Problem.FirstSteps
