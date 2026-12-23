# 3D Ising Critical Exponents Match Across the Phase Transition, as Widom and Kadanoff Predicted

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** `v4` (2026-12-23, 01:36 UTC). First version 2026-12-18, 08:45 UTC.
**Preprint:** [Zenodo (`v4`)](https://doi.org/10.5281/zenodo.25548470) · [latest version (Zenodo)](https://doi.org/10.5281/zenodo.25373679) · [Hexagon 2612.04100](https://hexagonmath.org/2612.04100) · [MathPreprints UCFDU.BRJWM](https://mathpreprints.org/UCFDU.BRJWM)
**GitHub release tag:** [`v4`](https://github.com/david44hello/paper_3d-ising-widom-kadanoff-exponents/tree/v4) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_3d-ising-widom-kadanoff-exponents/tree/main/timestamps)

[Read the `v4` paper](paper/3d_ising_widom_kadanoff_exponents_v4.pdf) · [`v4` LaTeX source](paper/3d_ising_widom_kadanoff_exponents_v4.tex)

## Abstract

In the 1960s Widom and Kadanoff predicted that a magnet has the same critical exponents just below its critical temperature as just above it, and that two numbers determine all of them. On a logarithmic scale, we prove this for the correlation length and the susceptibility of the nearest-neighbor Ising model on the cubic lattice, and we find the exponent of the specific heat, which is also the same on both sides. We also prove Widom's law for the surface tension between the two ordered phases, which vanishes with twice the exponent of the correlation length. From these results and the known exponents of the magnetization we deduce the scaling relations of Fisher and Widom and magnetic hyperscaling for the exponents below the critical temperature. The relations of Rushbrooke, Griffiths and Josephson hold as equalities if the exponent of the correlation length is at most 2/3, as numerical work indicates, and as strict inequalities otherwise.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-ising-widom-kadanoff-exponents/tree/v4/lean (checked with `lake comparator` using `nanoda` 0.4.32). 5 of 25 checked statements are proved unconditionally (five hypothesis-consistency checks), and 20 (Corollary 1.3, the Remark 1.4 bound E ≤ 3-2Δ, and conditional exponent steps for Theorems 1.1, 1.2, and 4.1 and Remark 4.2) are proved from the known range of Δ and E, cited results, and (for the exponent steps) Ising-model estimates proved by hand in this paper passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The Ising model, random currents, the paper's hand-proved Ising estimates, and Theorems 1.1, 1.2, and 4.1 are not formalized as stated.

## Contents

- `paper/3d_ising_widom_kadanoff_exponents_v4.pdf` — the paper, version `v4` (60 pages; MD5 `29f3489a5c125db03d198b238d9a0a02`)
- `paper/3d_ising_widom_kadanoff_exponents_v4.tex` — LaTeX source, one file (MD5 `a466434690feb4e8505f63649e6a2767`)
- `lean/` — Lean 4 formalization, unchanged from `v3`; see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv). The column `paper_lines` of `CLAIM_MAP.tsv` counts lines of the [`v3` LaTeX source](https://github.com/david44hello/paper_3d-ising-widom-kadanoff-exponents/blob/v3/paper/3d_ising_widom_kadanoff_exponents_v3.tex). The theorem, equation and section numbers there are the same in `v4`.
- `comparator/` — `lake comparator` challenge, unchanged from `v3`; see [`comparator/README.md`](comparator/README.md)
- `SHA256SUMS` — checksums of the files in this repository (without `timestamps/`)

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:36:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
