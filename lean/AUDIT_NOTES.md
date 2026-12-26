# Notes on scope

## Hypotheses

No theorem has a hypothesis that stands for a published result, and there are no axioms besides Lean's three. In Theorem 1.2(b), Lean proves the length bound for any supplied finite upper bound `B` on the logarithmic growth and does not establish finiteness of the supremum uniformly on `K` (the global eigenfunction theorems 1.1, 1.3, 1.4 and Corollary 1.5 are unaffected). All other hypotheses are conditions on the objects.

- **The surface.** The conditions in square brackets say that `S` is a smooth surface with a smooth Riemannian metric, and that its distance is the distance of this metric. `IsC11Domain M` says that `M` is a compact connected C^{1,1} domain with nonempty boundary.
- **The weight.** `σ` is Lipschitz and positive at each boundary point. The boundary is compact, so `σ` then has a positive minimum, as in Theorem 1.3.
- **The potential.** `V` is smooth on `M` up to the boundary.

## Status words

- `PROVED`: proved in Lean from the three standard axioms, with only the hypotheses named above.
- `NOT STATED`: not a theorem in Lean. The note says why, or what the library has in its place.

## Reading the main theorems

- **The order of the constants.** In Theorem 1.1 the constant `C` is chosen before `λ`, the boundary parameters and `u`. In Theorem 1.3 it is chosen after `σ`. In Theorem 1.4 it is chosen after `V` and `σ`, or after `V` and `τ`. In Theorem 1.2(b) the numbers `Λ` and `ℓ_*` depend only on `K` and `U`, and `C` is chosen after `ℓ₀`.
- **Corollary 1.5.** The three constants `c`, `C` and `lam₀` are chosen before `λ`, the boundary parameters and `u`.
- **Functions on `S`.** `u`, `V`, `σ` and `τ` are functions on all of `S`, but the theorems use their values only on `M`, on its boundary, or on `U`. The values elsewhere are free.
- **The normal derivative** is the derivative of `u` within `M`, so only the values of `u` on `M` count.
- **The normal.** The Robin condition is asked for every `ν` with `IsOutwardNormal M x ν`. On a C^{1,1} boundary there is exactly one, the usual outward unit normal. The library proves that this normal satisfies the definition (`isOutwardNormal` in `YauNodal/Surface/ChartGraph.lean`). That there is no other one is an easy fact and not a theorem of its own.
- **The length** counts only the zeros inside `M`. Zeros on the boundary do not count, as in the paper.
- **`thm_main`** is the common form of Theorems 1.3 and 1.4. In the library, Theorem 1.4 follows from it, and Theorem 1.1 is Theorem 1.3 with `σ = 1`.
- **`cor_3_4`** has the statement of `thm_1_2_a`. The paper prints the inequality twice, too.

## Conventions

- **Infinity.** `α` has values in `[0, ∞]`. In the Robin condition `(α x).toReal` is its finite value.
- **`Plane`** is defined twice, in the library https://github.com/openai/math and in `YauNodal/Defs.lean`. Both are short names for `EuclideanSpace ℝ (Fin 2)`.
- **Values outside of the usual range.** In Lean `x / 0 = 0` and `log 0 = 0`, and the integral of a function that is not integrable is 0. In Theorems 1.2, 3.3 and Corollary 3.4 the functions are continuous on the closed disks or balls that occur, and a solution is not zero on any of them. So the norms are finite and positive, and the quotients are the usual ones. In the two statements of Lemma 3.1 the norms are finite too, but they may be 0.
- **Hausdorff measure.** For curves the one-dimensional measure `μH[1]` is the length. The two-dimensional measure `μH[2]` of Mathlib is a constant multiple of the area. It occurs only in quotients.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
