# Yau's Nodal Conjecture Holds on Smooth Surfaces with Boundary

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 23, 2026)  
**Permanent record:** https://mathpreprints.org/DVBHF.NXZUU  
**Zenodo, latest version:** https://doi.org/10.5281/zenodo.25323553  
**Zenodo, version 2:** https://doi.org/10.5281/zenodo.25548351  
**Zenodo, version 1 (December 17, 2026):** https://doi.org/10.5281/zenodo.25323554

This repository contains the paper (version 2), its LaTeX source with figures, and the Lean 4 files for part of the proof (`lean/` and `comparator/`, unchanged since version 1).

## Abstract

In 1982 Yau asked whether the zero set of a Laplace eigenfunction with eigenvalue λ has size comparable to √λ. For smooth metrics the lower bound is known in all dimensions, but the upper bound can fail from dimension three on. We prove that the upper bound, length at most C√λ, holds on every compact smooth Riemannian surface with C^{1,1} boundary. One constant, which depends only on the surface, covers Dirichlet, Neumann, and nonnegative Robin conditions, even when the condition changes from one boundary component to the next. Earlier sharp upper bounds are for real-analytic metrics, flat domains, or surfaces without boundary. In the proof we add one variable to make the eigenfunction harmonic. A three-dimensional frequency function then controls its growth near the boundary, and inside the surface we convert that growth into length. Our argument also handles variable Robin weights, smooth Schrödinger operators, and fixed Robin coefficients of either sign on C^{2,1} boundaries.

## Contents

| Path | Description |
| --- | --- |
| `paper/yau_nodal_conjecture_surfaces_boundary_v2.pdf` | The paper, version 2 (37 pages) |
| `paper/yau_nodal_conjecture_surfaces_boundary.tex` | LaTeX source of version 2 |
| `paper/figures/` | Figures 1 and 2 |
| `lean/` | Lean 4 files, the same as in version 1 |
| `comparator/` | Challenge file and configuration for `lake comparator`, the same as in version 1 |
| `SHA256SUMS` | SHA-256 checksums |

## Lean 4 Verification

Lean 4 source: [`lean/`](lean/) (checked with `lake comparator` using `nanoda` 0.4.32). Of 7 checked statements (using only Lean's three standard axioms), 3 (Theorem 3.3, Theorem 1.2(a), and Corollary 3.4) are proved from Proposition 3.2, which is passed as a hypothesis. Appendix B of the paper derives that proposition by hand from the cited papers, and this step is not formalized. The other 4 are auxiliary statements proved unconditionally: the inequality (3.3), the bound E(Q, b) ≥ 0 of Lemma 3.1, the admissibility of the subdivision squares in Section 3.1, and the packing lemma of OpenAI (2026, Lemma 5.4). The rest of the paper, including the main Theorem 1.1 and Theorems 1.2(b), 1.3, and 1.4, is not formalized.

The Lean files were written for version 1 and are unchanged. The statements that they name have the same numbers in version 2. One equation number is different: the files cite Corollary 3.4 by its version 1 equation number (3.19). In version 2 this is inequality (1.6). The line numbers and the entry on Section 7 in `lean/CLAIM_MAP.tsv` also refer to version 1.

To verify, run from the root of the repository:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Paper and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 files, comparator configuration, and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:22:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
