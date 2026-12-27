# Yau's Nodal Conjecture Holds on Smooth Surfaces with Boundary

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/DVBHF.NXZUU  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25578934  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25323553  
**Hexagon Math:** https://hexagonmath.org/2612.03673

## Abstract

In 1982 Yau asked whether the zero set of a Laplace eigenfunction with eigenvalue λ has size comparable to √λ. For smooth metrics the lower bound is known in all dimensions, but the upper bound can fail from dimension three on. We prove that the upper bound, length at most C√λ, holds on every compact smooth Riemannian surface with C^{1,1} boundary. One constant, which depends only on the surface, covers Dirichlet, Neumann, and nonnegative Robin conditions, even when the condition changes from one boundary component to the next. Earlier sharp upper bounds are for real-analytic metrics, flat domains, or surfaces without boundary. In the proof we add one variable to make the eigenfunction harmonic. A three-dimensional frequency function then controls its growth near the boundary, and inside the surface we convert that growth into length. Our argument also handles variable Robin weights, smooth Schrödinger operators, and fixed Robin coefficients of either sign on C^{2,1} boundaries.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/tree/main/lean (checked with lake comparator and nanoda 0.4.32). All 12 checked statements (Theorems 1.1, 1.2, 1.3, 1.4 and 3.3, Corollaries 1.5 and 3.4, the inequality (3.3) and the bound E(Q, b) ≥ 0 of Lemma 3.1, and a common form of Theorems 1.3 and 1.4) are proved in Lean without assuming any result from the literature. Six take one short step of the paper's own proof as given. For Theorems 1.1, 1.3, 1.4(a) and 1.4(b), Corollary 1.5 and the common form of Theorems 1.3 and 1.4, the domain already lies in a larger smooth Riemannian surface. The paper extends the metric across the boundary in Lemma 2.1. The other six statements do not need this extension. The proofs concern classical eigenfunctions, smooth inside and C^1 up to the boundary. The passage from weak to classical eigenfunctions and Lemma 2.1 are not formalized. Theorem 1.4(b) is proved for C^(1,1) boundaries and Lipschitz τ, and the lower bound of Corollary 1.5 is proved directly, without [Log18b]. The Lean proofs take another way than Sections 3 to 6: Lemma 2.2, Proposition 3.2, the results of Section 4, Lemma 5.1, Proposition 5.2 and Lemma 6.1 are not checked. Remark 1.6, the doubling bound and the bound for the vanishing order after Theorem 1.3, and Proposition 7.1 are not formalized.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000179&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_yau-nodal-conjecture-surfaces-boundary/

## Contents

- `paper/yau_nodal_conjecture_surfaces_boundary_v3.pdf`: the paper (v3, 37 pages).
- `paper/yau_nodal_conjecture_surfaces_boundary_v3.tex`: its LaTeX source.
- `paper/figures/fig1_robin_parameter.pdf, paper/figures/fig2_boundary_cubes.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:22:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)
- **`v3.07`** — [`timestamps/v3.07/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/blob/main/timestamps/v3.07/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3.07/SHA256SUMS.txt`](https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/blob/main/timestamps/v3.07/SHA256SUMS.txt) (164 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 23:30:41 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 23:30 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:42:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
