# A closed quantum description of a system and its detector

Manuscript by Yongzi CHEN (29 November 2026, not yet published), with its supplement, its programs and outputs, and the Lean 4 proofs of the steps listed in its Methods.

In the Born rule the measured system has a state and the detector has none: its effects, the time at which they are applied, the frame to which they refer and the coupling strength come from outside. The manuscript applies two rules to the detector, **A1** (elements of the description that no outcome probability distinguishes are identical, and an element on which no probability depends is not part of the description) and **A2** (the description is the same for every observer), with one hypothesis: the detector is a system of the same kind as the system it detects, a second such system or the system itself. The Born rule becomes the overlap of two states, and the state space, the step that stands in place of time, the frame and the couplings become unknowns of finitely many constraints with one solution: a four-dimensional state space with five anticommuting observables, sixteen pair states joined in a closed network, stationarity of the step at u = 1/4, four frame sectors and one coupling in each.

| Sector | Solved | Measured | Difference / σ |
|---|---|---|---|
| d = 3 | g₃ = 72^(−1/2) = 0.1178511302 | α_s(M_Z) = 0.1180(9) | −0.17 |
| d = 2 | 1/g₂ = 137.0359991771 | 1/α = 137.035999177(21) | +0.004 |
| d = 1 | ℰ = 0.93827214(24) GeV, from g₁ = 1.02682685872 × 10⁻⁵ and the measured G_F | m_p c² = 0.93827208943(29) GeV | +0.20 |
| d = 0 | g₀/g₁ = 5.7518485 × 10⁻³⁴ | G ħ²/(G_F c²) = 5.751846(130) × 10⁻³⁴ | +0.02 |

Measured values: CODATA 2022 and the Particle Data Group. ℰ = ħ/Δt is the energy of one step, the only dimensional quantity.

## The text

| File | Contents |
|---|---|
| `ARTICLE.pdf`, `ARTICLE.tex` | The manuscript, five pages |
| `SUPPLEMENT.pdf`, `SUPPLEMENT.tex`, `SI_S1.tex` … `SI_S11.tex` | The Supplementary Information and its sections |
| `REFS.bib`, `naturemagdoi.bst` | Bibliography and style |

## The programs

| File | What it does | Run time, one thread | Output |
|---|---|---|---|
| `CONSTRAINTS.py` | Solves the constraint problem with general-purpose numerical routines. A1 and A2 enter as two functions; no closed form and no measured value is given. Dimensions 2 to 6 are tried, with a solution for 4 only; the 68 unknowns and 75 equations of two systems are solved jointly from random starts. | about 2 min | `CONSTRAINTS.out`, 34 statements |
| `CHECK.py` | Recomputes every statement and number of the manuscript from five explicit 4 × 4 matrices and the closed forms, evaluates the four couplings to fifty digits, and tests that each description has no surplus (rank of its table of outcome probabilities equal to its dimension). | about 1 min | `CHECK.out`, 67 statements |
| `DIRECT.py` | Estimates the couplings from counted fractions and returns of two sampled walks of 4 × 10⁷ steps, independently of the solver and of the closed forms. | about 90 s | `DIRECT.out`, 52 statements |

```sh
python -m pip install -r requirements.txt
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python CHECK.py
python CONSTRAINTS.py
python DIRECT.py
```

Each program writes its `.out` file beside itself and no other file. Measured values enter only the final comparison. The outputs here were produced with Python 3.11.5, NumPy 2.4.6, SciPy 1.17.1, SymPy 1.11.1 and mpmath 1.3.0.

## The Lean proofs

`lean/` holds the Lean 4 development cited in Methods ("Formal verification") and listed in Supplementary Section S10: the module `Problem` with its parts (the role map and the dimension, the five matrices, the pair states and the graph, the scattering matrix, the stationarity condition and the secular equation, the first returns, the frame factor, the numbers M, M_h, M_k, f, s and x, the selection of the pairs (n', n), the independent test, and the second description with its words). `lean-toolchain` and `lake-manifest.json` pin Lean and Mathlib; build with `lake exe cache get` and `lake build`. `Audit.lean` and `AuditLC6.lean` print the axioms of every theorem; their output, `axioms.txt`, shows only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, and no `sorry`.

## Cite

Y. Chen, *A closed quantum description of a system and its detector*, manuscript (2026); programs at https://github.com/yongzic1-lgtm/physics-without-an-outside-observer, folder `closed-description`.

The programs and the Lean development are under the MIT License, the text and the outputs under CC BY 4.0, as for the rest of this repository.
