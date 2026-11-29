# Born's Rule With State-Valued Effects and the Coupling Constants of the Four Interactions

Yongzi CHEN. Posted on alphaXiv on 11 November 2026: https://www.alphaxiv.org/abs/2611.state-valued-effects-coupling-constants

In Born's rule a measured system is described by a state and the measuring system by an effect. The paper adds one requirement, that every effect be proportional to the state of a system of the same kind as the measured one, the measured system at an earlier time included, and that nothing else be given. It selects a four-component system with five anticommuting observables, a non-backtracking walk on the sixteen states of a pair whose zeta function has a single critical pole, a frame with the real form SU(2,2), and one generation of quarks and leptons; with the Fermi constant fixing the unit of energy, the four normalized strengths reproduce the fine-structure constant, the strong coupling and Newton's constant within 0.2 standard uncertainties.

| File | Contents |
|---|---|
| `PAPER.pdf`, `PAPER.tex`, `REFS.bib`, `naturemagdoi.bst` | The paper and its source |
| `EQUATIONS.py`, `EQUATIONS.out` | Methods 8: the identities and numbers from five explicit matrices, the constants at 100 digits (67 of 67 checks pass) |
| `DIRECT.py`, `DIRECT.out` | Methods 9: the requirement solved numerically and the factors counted in generated histories (58 of 58 checks pass; about 3 min) |
| `SOLVE.py`, `SOLVE.out`, `INTRINSIC_1532.json` | The exact solution with rational arithmetic (56 checks pass) and its data |

Run any of them with `python EQUATIONS.py` (NumPy, SciPy, SymPy, mpmath); each writes its `.out` beside itself.
