# 3D Ising Critical Exponents Match Across the Phase Transition, as Widom and Kadanoff Predicted

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 18, 2026 UTC; This version: December 18, 2026 UTC)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25393373](https://doi.org/10.5281/zenodo.25393373) · [Zenodo (`v2`): 10.5281/zenodo.25376206](https://doi.org/10.5281/zenodo.25376206) · [Zenodo (`v1`): 10.5281/zenodo.25373680](https://doi.org/10.5281/zenodo.25373680) · [latest version: 10.5281/zenodo.25373679](https://doi.org/10.5281/zenodo.25373679)  
**Lean 4 formalization (`v3`):** https://github.com/david44hello/paper_3d-ising-widom-kadanoff-exponents/tree/v3/lean

[Read the v3 paper](paper/3d_ising_widom_kadanoff_exponents_v3.pdf) · [v3 LaTeX source](paper/3d_ising_widom_kadanoff_exponents_v3.tex)

## Abstract

We prove that the critical exponents of the nearest-neighbour Ising ferromagnet on the cubic lattice are determined, on both sides of the Curie point, by the two leading scaling dimensions Δ and E of the critical three-dimensional Ising conformal field theory. In the low-temperature phase the truncated correlation length and the susceptibility diverge with the high-temperature exponents ν = 1/(3 − E) and γ = (3 − 2Δ)ν, and the surface tension vanishes with exponent 2ν, which is Widom's interfacial law μ = (d − 1)ν. The specific heat above the critical temperature and the energy fluctuations below it are governed by the same exponent α = (2 − 3ν)₊, which equals Josephson's 2 − dν whenever E ≤ 3/2; when E > 3/2 both stay bounded. Together with the known magnetization and critical-isotherm exponents, this establishes the equality of the exponents above and below the critical temperature and the Fisher, Widom and magnetic hyperscaling relations, and, whenever E ≤ 3/2, the Rushbrooke, Griffiths and Josephson relations: the critical-exponent form of the Widom–Kadanoff scaling hypothesis for the three-dimensional Ising model, with the specific-heat relations conditional on E ≤ 3/2. To the extent permitted by Mathlib, these results are verified in Lean.

## Lean 4 Formalization

To the extent permitted by Mathlib, these results are verified in [`lean/`](lean/) in Lean 4 (7 unconditional and 18 conditional theorems across 25 compared statements, zero custom axioms; checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`): Theorems 1.1, 1.2, and 4.1, the identities and inequalities of Corollary 1.3 after substitution, and the bounds of Remarks 1.4 and 4.2 are verified from the Ising-model estimates of Sections 2–4, which enter as explicit hypotheses together with the cited results of the paper; the Ising model itself is outside Lean's library. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
