# EPR Paradox and Bell's Inequality: when the detector is a system of the same kind

Course paper for AP 40025, Topic 14, by Yongzi CHEN (November 2026).

The paper reviews the Einstein–Podolsky–Rosen argument, Bell's inequality in the CHSH form, Tsirelson's bound and the proofs without inequalities; the experiments from 1972 to the loophole-free tests; and the applications to device-independent cryptography and randomness. It then treats measurement in the closed description of the folder [`closed-description`](../closed-description), in which the detector is a system of the same kind as the system it detects: every detection is the projection of system and detector onto a maximally entangled pair state, the sixteen pair states of two four-level systems are products of Bell states, the agreement state reaches Tsirelson's bound with the description's own observables, and its fifteen perfectly correlated or anticorrelated observables give the two-observer Bell theorem without inequalities.

| File | Contents |
|---|---|
| `PAPER.pdf` | The paper, ten pages |
| `SI.pdf` | Supplementary Information: the derivations, five pages |
| `PAPER.tex`, `S1_HISTORY.tex` … `S6_REFERENCES.tex`, `SI.tex` | Sources |
| `CHECK_BELL.py`, `CHECK_BELL.out` | The 20 statements of the paper on two systems, computed from five explicit 4 × 4 matrices (seconds; NumPy) |

Build with XeLaTeX (Times New Roman as a system font, TeX Gyre Termes Math): `xelatex PAPER.tex` and `xelatex SI.tex`, each twice.
