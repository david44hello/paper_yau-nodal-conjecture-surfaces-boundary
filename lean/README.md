<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. The earlier proof is registered on Palomar as [PALOMAR-2026-12-24-000179](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000179&version=1).**

All 12 compared statements are proved with zero custom Lean axioms and no results from the literature assumed: six are proved directly, and six take one short step of this paper's own proof as given (smooth metric extension across the boundary, Lemma 2.1). This folder updates the earlier [v3.06 proof](https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/tree/v3.06/lean) by removing the supplied constant `B` in Theorem 1.2(b).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the 12 proved Lean declarations match the statements in `RegistryChallenge.lean` | passed |
| Palomar | the earlier proof at the v3.06 tag was registered and independently re-checked there | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_yau-nodal-conjecture-surfaces-boundary/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 3 of the paper.

# Lean 4 formalization: Yau's Nodal Conjecture Holds on Smooth Surfaces with Boundary

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary).

This folder proves the main theorems of the paper in Lean 4: Theorems 1.1, 1.2, 1.3 and 1.4, and Corollary 1.5 with both bounds. It also proves Theorem 3.3, Corollary 3.4 and two statements of Lemma 3.1. With the common form of Theorems 1.3 and 1.4 they are twelve theorems in Lean.

- **Nothing from the literature is assumed.** All hypotheses are conditions on the surface, the coefficients and the solution. All proofs use only Lean's three standard axioms.
- **The surface and the eigenfunctions.** The surface is a part of a larger smooth surface, and eigenfunctions are smooth inside and C¹ up to the boundary. The [guide](WHAT_TO_READ.md) says what this means for the paper.
- **The proofs are not the printed ones.** Near the boundary Lean takes another way than Section 4 of the paper. In the plane the proof rests on the public Lean library https://github.com/openai/math. The part that is needed is included in the folder `OAI`. The guide lists the results of the paper that are not checked.
- The one file with open proofs is `RegistryChallenge.lean`. It states the twelve compared theorems for an independent check with `lake comparator`.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` has one line on each claim of the paper, and [AUDIT_NOTES.md](AUDIT_NOTES.md) has further notes.

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the files, builds the library, the challenge and the solution, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. Its last line begins with `PASS`. The comparator checks that the library proves exactly the statements of the challenge. It ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`. The files in `OAI` come from https://github.com/openai/math, see `../NOTICE`.
