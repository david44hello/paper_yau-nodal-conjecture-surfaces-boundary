# Yau's Nodal Conjecture Holds on Smooth Surfaces with Boundary

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Yau's Nodal Conjecture Holds on Smooth Surfaces with Boundary*.

## Summary

We prove Yau's sharp nodal length upper bound `H¹_g(Z_u) ≤ C(M, g)√λ` on every compact connected smooth Riemannian surface `(M, g)` with nonempty `C^{1,1}` boundary. A single geometric constant `C(M, g)` holds uniformly across all Dirichlet, Neumann, nonnegative Robin, and mixed componentwise boundary conditions, combining with Logunov's interior lower bound to give sharp two-sided high-frequency asymptotics. Our proof builds a multiscale bridge uniting interior tilted-Carleman excursion packing with curved-collar three-dimensional harmonic reflection. On any ambient smooth isothermal patch, a root-excursion split gives a standalone scale-invariant nodal-growth inequality scaling linearly in the local doubling index, without real-analyticity. Exact 3D-to-2D Moser transfer and disjoint Fubini slice summation then pass boundary doubling bounds directly into interior patches. The same method covers uniform variable-impedance Robin conditions, smooth Schrödinger operators `−Δ_g + V`, and arbitrary fixed signed Robin coefficients on `C^{2,1}` boundaries via a zero-drift conformal gauge.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/yau_nodal_conjecture_surfaces_boundary_v1.pdf` | Frozen `v1` manuscript PDF (34 pages) |
| `paper/yau_nodal_conjecture_surfaces_boundary.tex` | Public LaTeX source for `v1` |
| `paper/figures/` | Figure 1 and Figure 2 vector PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`YauNodal`, `4` unconditional `PROVED` + `3` conditional `PROVED GIVEN` = `7` mapped declarations across `14` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`4` unconditional `PROVED` + `3` conditional `PROVED GIVEN` = `7` mapped declarations, `0` custom axioms; Theorems 1.1, 1.2(b), 1.3, 1.4, and Proposition 3.2 kept in paper):** The multiscale argument of Section 3 is verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`: Theorems 3.3 and 1.2(a) (and Corollary 3.4) are derived from Proposition 3.2, which enters as an explicit hypothesis; the packing lemma, the tilt inequality and nonnegativity of Lemma 3.1, and the admissibility of the subdivision squares are proved with no cited input. Theorems 1.1, 1.2(b), 1.3, and 1.4 and Proposition 3.2 remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
