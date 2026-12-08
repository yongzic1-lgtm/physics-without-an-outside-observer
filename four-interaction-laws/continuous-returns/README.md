# Continuous first returns

This directory contains the numerical constraint solver, the path sampler, the source data for Fig. 3 and the eight calculation outputs for *Fundamental interactions in a closed description of quantum measurement*.

A first-return word may be followed immediately by another copy of itself only if the first and last lines differ. The solver and sampler retain the arriving line at this join. With this condition the repeated-word sum is 0.07708116811146853 and the inverse electric coupling is 137.035999177079398. The mass ratio is 1836.152673412074. The CSV reports each experimental determination with its source and standard uncertainty.

Run `python CONSTRAINTS.py` and `python DIRECT.py` in this directory with NumPy, SciPy and SymPy installed. The programs write their logs beside the scripts. Reference outputs are in `outputs/`. The manuscript's Supplementary Software contains all eight programs, the driver and the Lean sources.
