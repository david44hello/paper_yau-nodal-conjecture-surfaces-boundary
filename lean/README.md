# Lean proofs: a planar multiscale nodal-growth inequality for Schrödinger equations

After posting, the paper's link will be on the [front page of this repository](https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary).

This folder proves in Lean 4 the paper's universal planar multiscale nodal-growth inequality (Theorem 3.3) and its Schrödinger form (Theorem 1.2(a), also Corollary 3.4), for every connected open planar domain, every root square of side at most 1 whose concentric disk of radius 2R times the side lies in the domain (R = 1000), and every initial growth. Both take one explicit input: Proposition 3.2 of the paper, whose proof uses Carleman and elliptic methods that Lean's mathematical library (Mathlib) does not have. The folder also proves, with no input, the packing lemma that the paper cites from OpenAI (2026, Lemma 5.4), the tilt inequality and nonnegativity of Lemma 3.1, and the admissibility of the subdivision squares. The boundary results, Theorems 1.1, 1.3 and 1.4, and Theorem 1.2(b) are not formalized: Mathlib has no Laplace–Beltrami operator. The Lean files contain no axioms of their own.

What is proved, what is taken as given, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 7 distinct declarations across 7 mapped rows (16 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
