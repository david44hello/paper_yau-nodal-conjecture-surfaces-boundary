# Yau's Nodal Conjecture Holds on Smooth Surfaces with Boundary

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25323553](https://doi.org/10.5281/zenodo.25323553)).

In 1982 Yau asked whether the zero set of a Laplace eigenfunction with eigenvalue $\lambda$ has size comparable to $\sqrt{\lambda}$. The paper proves the upper bound on every compact connected smooth surface with nonempty $C^{1,1}$ boundary: the zero set inside the surface has length at most $C\sqrt{\lambda}$. This repository has a Lean proof of this theorem and of the other main theorems of the paper.

## What is proved

Let $M$ be a compact connected surface with a smooth Riemannian metric and a nonempty $C^{1,1}$ boundary.

1. **The upper bound** (Theorem 1.1). There is a constant $C$ that depends only on $M$ and its metric. For every eigenfunction $u$ with eigenvalue $\lambda > 0$, the set of all points inside $M$ where $u = 0$ has length at most $C\sqrt{\lambda}$. The same $C$ serves the Dirichlet condition, the Neumann condition and all Robin conditions $`\partial_\nu u + \mu u = 0`$ with constant $\mu \ge 0$. The condition may change from one boundary component to the next.
2. **Length and growth inside a surface** (Theorem 1.2). Let K be a nonempty compact subset of a connected open set U with compact closure, in any connected smooth Riemannian surface without boundary, for example the interior of $M$. Let $V$ be a smooth potential on U, and let $u$ be a smooth solution of $-\Delta u + Vu = \lambda u$ on U that is not zero everywhere. Then the logarithmic growth of $u$ at the points of K is bounded above, and the length of the zero set in K is at most C times the sum of $`\sqrt{|\lambda| + 1 + V_0 + V_1}`$ and the supremum of that logarithmic growth over K. The growth at a point compares $u$ on two balls around it, with the radii $`1000\Lambda\ell_0`$ and $`\ell_0/\Lambda`$. The number $\Lambda$ depends only on K, U and the metric, and $`\ell_0 > 0`$ has to be small enough for them. Here $`V_0`$ and $`V_1`$ are bounds of $|V|$ and $|\nabla V|$ on U, and C depends on $`\ell_0`$ but not on $\lambda$, $V$ and $u$. This is part (b). Part (a) is the exact form on squares in the plane.
3. **Variable Robin weights** (Theorem 1.3). The bound $C\sqrt{\lambda}$ holds with $\mu = \alpha\sigma(x)$, for a fixed positive Lipschitz function $\sigma$ on the boundary. One constant serves all $\alpha$ from 0 to ∞ that are constant on each boundary component. Here $C$ depends on $\sigma$, too.
4. **The lower bound** (Corollary 1.5). For large $\lambda$ the length is also at least $c\sqrt{\lambda}$, with a constant $c > 0$ that depends only on $M$ and its metric. The paper takes this from a theorem of Logunov. Lean has its own proof for surfaces.
5. **Potentials, and Robin coefficients of either sign** (Theorem 1.4). For $-\Delta u + Vu = \lambda u$ with a smooth potential $V$ and the boundary conditions of point 3 the length is at most $C(1 + \sqrt{\max(\lambda, 0)})$, for every real $\lambda$. This also holds with a Robin coefficient $\tau(x)$ of any sign. Here $C$ depends on $M$, its metric, $V$ and $\sigma$ or $\tau$, but not on $\lambda$. For $\tau$ the Lean theorem is stronger than the printed one: the boundary is only $C^{1,1}$ and $\tau$ only Lipschitz.

Theorem 3.3, Corollary 3.4 and two statements of Lemma 3.1 are proved too. **No theorem takes a result from the literature as a hypothesis**, and all proofs use only Lean's three standard axioms.

## What the statements mean

- Eigenfunctions are real-valued and classical: smooth inside and C¹ up to the boundary. That every weak eigenfunction (1.2) is of this kind is elliptic regularity. The paper cites it as known, and it is not in Lean.
- The surface M is given as a part of a larger smooth surface S with a smooth metric, as in Section 2 of the paper. That every compact surface of Theorem 1.1 lies in such an S is Lemma 2.1, and it is not in Lean.

## What is not covered

Remark 1.6, the vanishing order and the doubling bound for the lift after Theorem 1.3, Lemmas 2.1 and 2.2, Proposition 3.2, Section 4, Lemma 5.1, Proposition 5.2, Lemma 6.1 and Proposition 7.1. The Lean proofs of the theorems take another way than Sections 3 to 6 of the paper. So the results in this list are not checked.

In the plane the proof rests on the public Lean proof of *Sharp nodal length on smooth surfaces* at https://github.com/openai/math. The part that is needed is included in `lean/OAI`. Near the boundary the proof uses weighted volume integrals in three dimensions and no reflection.

## What is compared

A program, `lake comparator`, checks that the library proves exactly the statements in `lean/RegistryChallenge.lean`. This file has the definitions and twelve theorems, and it imports Mathlib only. The library `lean/YauNodal` proves the theorems, and `lean/RegistrySolution.lean` collects them.

Start with the [README of the `lean` folder](lean/README.md). It links to a guide that explains the definitions, the files, and where the proofs differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
lake comparator --config comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. The files in `lean/OAI` come from https://github.com/openai/math, see `NOTICE`.
