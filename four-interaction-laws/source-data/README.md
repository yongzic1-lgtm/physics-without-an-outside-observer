# Source data for *Interaction laws from a closed quantum description of system and detector*

Yongzi Chen

[Source_Data_Fig3.csv](Source_Data_Fig3.csv) contains every point, horizontal uncertainty bar and vertical calculated line in Figure 3. Values are given before the plotting offsets and scale factors are applied. The same CSV accompanies the manuscript.

| Panel | Quantity | Unit | Published values | Calculated lines |
| --- | --- | --- | ---: | ---: |
| a | Inverse fine-structure constant | Dimensionless | 4 | 1 |
| b | Proton–electron mass ratio | Dimensionless | 4 | 1 |
| c | Newtonian constant of gravitation | 10⁻¹¹ m³ kg⁻¹ s⁻² | 17 | 1 |

The `determination` column identifies the measurement, adjustment or calculation. For rows marked `published` in `record_type`, `value` and `standard_uncertainty` give the published central value and one standard uncertainty in the stated unit. The `data_source` link identifies the publication from which the figure takes the values. [CODATA 2022 adjustment](https://doi.org/10.1103/RevModPhys.97.025002) · [Molecular hydrogen-ion spectroscopy](https://doi.org/10.1038/s41586-025-09306-2)

For rows marked `calculated`, `value` is the position of a vertical line. The uncertainty cell is empty because the figure draws no error bar for these lines. Panels a and b use the inverse electromagnetic coupling and the calculated rest-energy ratio. Panel c converts the calculated dimensionless gravitational coupling to SI units using the CODATA 2022 proton mass of 1.67262192595 × 10⁻²⁷ kg. The convention in the plotting script is `G = g0 * hbar * c / mp**2`, expressed in the units of panel c.

The [outputs directory](outputs) contains the eight text outputs distributed with the manuscript. Each filename matches a Python program in the Supplementary Software. `CONSTRAINTS.out` gives the interaction strengths, `SELF.out` gives the rest-energy ratio and `DIRECT.out` gives the sampling results. The submitted figure source is `figures/FIG3.py` in the manuscript source archive.

The compilation and numerical outputs use the repository’s [CC BY 4.0 licence](../../LICENSE-CC-BY-4.0.md). Please credit the original publications when reusing their determinations.
