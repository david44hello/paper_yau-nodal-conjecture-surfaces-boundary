# What to read

This guide explains what the Lean files prove about *Yau's Nodal Conjecture Holds on Smooth Surfaces with Boundary* and where to look. The numbers of sections, theorems and equations are those of version 2 of the paper ([doi:10.5281/zenodo.25548351](https://doi.org/10.5281/zenodo.25548351)).

## The short version

1. Theorems 1.1, 1.2(a), 1.2(b), 1.3, 1.4(a) and 1.4(b) and Corollary 1.5 are proved. So are Theorem 3.3, Corollary 3.4 and two statements of Lemma 3.1.
2. No theorem takes a result from the literature as a hypothesis. All hypotheses are conditions on the surface, the coefficients and the solution. All proofs use only Lean's three standard axioms.
3. To trust the result you need to read one file, `RegistryChallenge.lean`. It has all definitions and the twelve statements, and it imports only Mathlib. Lean checks the rest.
4. Lean proves the theorems, but it does not follow the printed proofs. Two sections below say where the proofs differ and which results of the paper are not checked.

## The objects

**Eigenfunctions.** Eigenfunctions are real-valued and classical: smooth inside and C¹ up to the boundary. That every weak eigenfunction (1.2) is of this kind is elliptic regularity. The paper cites it as known, and it is not in Lean.

**The surface.** The surface M is given as a part of a larger smooth surface S with a smooth metric, as in Section 2 of the paper. That every compact surface of Theorem 1.1 lies in such an S is Lemma 2.1, and it is not in Lean.

The definitions are in two files, `OAI/Analysis/NodalLength/Model.lean` and `YauNodal/Defs.lean`. `RegistryChallenge.lean` repeats those that the theorems need.

| Name in Lean | What it means | File |
| --- | --- | --- |
| `Plane` | The Euclidean plane | `OAI/Analysis/NodalLength/Model.lean`, and once more in `YauNodal/Defs.lean` |
| `laplaceBeltrami u x` | The Laplace-Beltrami operator at `x`, by the usual formula in the chart at `x`. `coordinateMetric`, `coordinateDensity` and `coordPartial` are the parts of this formula | `OAI/Analysis/NodalLength/Model.lean` |
| `IsC11Domain M` | `M` is compact and connected and has a nonempty boundary. Near each boundary point it is the set above the graph of a C¹ function with Lipschitz derivative, in smooth coordinates of `S` | `YauNodal/Defs.lean` |
| `IsOutwardNormal M x ν` | `ν` is the outward unit normal at the boundary point `x` | same file |
| `ConstOnBoundaryComponents M α` | `α` has one value on each connected component of the boundary | same file |
| `IsEigenfunction M V α σ τ lam u` | `u` is not zero everywhere on `M`, is C¹ on `M` and smooth inside, and solves `-Δu + V u = λu` inside. On the boundary `u = 0` where `α = ∞`, and `∂_ν u + (α σ + τ) u = 0` where `α < ∞` | same file |
| `nodalLength M u` | The length (one-dimensional Hausdorff measure) of the set of all points inside `M` where `u = 0` | same file |
| `areaL2 u B` | The L² norm of `u` on `B`, up to a constant factor | same file |
| `square`, `diskL2`, `growth`, `nodalSet` | The squares, the L² norms on disks, the growth `E(Q, 0)` of (1.4) and the zero set in the plane | same file |
| `Setting31`, `RootSquare` | The hypotheses of Theorem 3.3. The equation holds on a connected open set, with `k > 0`. There `q` is smooth, `Λ₀ > 0` and `Λ₁ > 0` bound `q` and its gradient, and `u` is smooth and not zero everywhere. The side `ℓ₀` of the square has `0 < ℓ₀ ≤ 1`, and the disk of radius `2000 ℓ₀` around its center lies in the set | same file |
| `tiltedGrowth`, `normTilted`, `freq` | `E(Q, b)`, `m(Q, b)` and `N(Q)` of (3.2) | same file |

The type `S` has a smooth structure without boundary, a smooth Riemannian metric and the distance of this metric. The distance is finite, so `S` is connected. These are the conditions in square brackets above the theorems.

The comments in the Lean files are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The compared statements

The names begin with `YauNodal.`, and those of the surface theorems with `YauNodal.Surface.` The library states them in `YauNodal/Surface/Statements.lean` and `YauNodal/Paper/Statements.lean`.

| Paper | Lean | What to know |
| --- | --- | --- |
| Theorem 1.1 | `Surface.thm_1_1` | One constant for all boundary parameters in [0, ∞] that are constant on each boundary component |
| Theorem 1.2(b) | `Surface.thm_1_2_b` | See points 1 to 3 below |
| Theorem 1.3 | `Surface.thm_1_3` | A positive Lipschitz weight `σ` |
| Theorem 1.4(a) | `Surface.thm_1_4_a` | Every real `λ`, a smooth potential |
| Theorem 1.4(b) | `Surface.thm_1_4_b` | Stronger than printed, see point 4 |
| Corollary 1.5 | `Surface.cor_1_5` | Both bounds for large `λ`, one pair of constants for all boundary parameters in [0, ∞] that are constant on each boundary component |
| Theorems 1.3 and 1.4 together | `Surface.thm_main` | The coefficient `α σ + τ`. The paper does not print this form |
| Theorem 1.2(a) | `thm_1_2_a` | Inequality (1.6) in the plane, see point 5 |
| Theorem 3.3 | `thm_3_3` | Inequality (3.10) |
| Corollary 3.4 | `cor_3_4` | The same statement as Theorem 1.2(a), as in the paper |
| Lemma 3.1, inequality (3.3) | `lemma_3_1_eq_3_3` | See point 6 |
| Lemma 3.1, the growth is not negative | `lemma_3_1_nonneg` | See point 6 |

## Where the statements differ from the print

1. **Theorem 1.2(b), the distance.** `S` is the interior of the surface. The distance is measured inside S. On balls that stay inside the surface it is the distance of the surface. The theorem says that the balls which it uses stay inside `U`.
2. **Theorem 1.2(b), the L² norms.** The norms in (1.7) use the two-dimensional Hausdorff measure of the distance. This is the Riemannian area up to a constant factor. The factor is the same in the numerator and in the denominator of (1.7), so it cancels.
3. **Theorem 1.2(b), the bounds.** The theorem gives the length bound for any supplied bounds `V₀` of `|V|` and `V₁` of `|∇V|` on `U`, and for any supplied finite upper bound `B` on the logarithmic growth at the points of `K`. Lean does not establish finiteness of the logarithmic-growth supremum uniformly on `K` (the global eigenfunction theorems 1.1, 1.3, 1.4 and Corollary 1.5 are unaffected).
4. **Theorem 1.4(b)** is stronger than printed. The boundary is only C^{1,1} and `τ` is only Lipschitz. The paper asks for C^{2,1} and C^{1,1}. The constant is chosen before the division of the boundary into its Dirichlet part and its Robin part, so one constant serves all divisions. Both parts are unions of whole boundary components.
5. **Theorem 1.2(a).** `V₀` and `V₁` are any bounds of `|V|` and `|∇V|`. The constant depends only on the upper bound of `p` and on the bound of `|∇p|`.
6. **Lemma 3.1.** The two statements hold for every function `u` that is smooth on the domain, also if it solves no equation. Inequality (3.3) is stated for `k > 0`, as in the paper. In both statements the closed disk of radius `1000 s` around the square of side `s` lies in the domain. If a norm in a denominator is 0, Lean takes 0 as the value of the quotient and of its logarithm. For a solution on a connected domain that is not zero everywhere this does not happen, by unique continuation.

## What is not covered

These results of the paper are not in Lean:

- Remark 1.6, and the vanishing order and the doubling bound for the lift after Theorem 1.3.
- Lemmas 2.1 and 2.2.
- Proposition 3.2.
- Section 4, Lemma 5.1, Proposition 5.2 and Lemma 6.1.
- Proposition 7.1.

The Lean proofs of the theorems take another way than Sections 3 to 6 of the paper. So the results in this list are not checked. Only the results of Section 3 in the table above are theorems in Lean.

## Where the proofs differ from the paper

### The plane

The paper proves Theorem 3.3 from Proposition 3.2. The Lean proof does not contain Proposition 3.2. It rests on the public Lean library https://github.com/openai/math, on its proof of the preprint *Sharp nodal length on smooth surfaces*. All files of this proof that are needed are included in the folder `OAI`, with their proofs. The library bounds the length for a bounded growth of the root square. `YauNodal/Proofs/RootGrowth.lean` extends this to a root square of any growth, with a bound that is linear in the growth. `YauNodal/Proofs/PlaneBound.lean` then scales the square and gets Theorem 3.3, Theorem 1.2(a) and Corollary 3.4.

### Near the boundary

The Lean proof is not the printed Section 4. Both proofs use the lift `e^{kt} u` to three dimensions and a frequency function. The differences are these:

1. **Weighted volume integrals.** The paper measures growth with integrals over spheres and with maxima. The Lean proof uses integrals of `v²` over a ball, with a weight that is a power of `r² - ρ`, where `ρ` is the square of a distance to the center. So it needs no integrals over spheres.
2. **No reflection.** The paper reflects the lift across the boundary. The Lean proof stays on the side of the surface. It adds the integrals for a center and for the mirror image of this center. In the sum the boundary terms cancel or have a good form. This treats all values of `α` from 0 to ∞ at once, with one constant.
3. **One lemma for two steps.** If a solution is bounded in a ball, and the solution and its gradient are small on a flat piece of this ball, then the solution is small in a smaller ball. The Lean proof uses this lemma both to show that the doubling index drops in one part of an interval, and to show that one part has no zeros when the index is bounded.
4. **No compactness in these two steps.** The paper shows by a limit argument that one cube has no zeros. The Lean proof uses explicit estimates: bounds for the second derivatives in L², a comparison function, and the maximum principle.
5. **Intervals in place of cubes.** The index of the lift does not change when `t` changes. So the Lean proof divides intervals of the boundary, not cubes.
6. **Any sign of the potential.** The estimates need only a bound of the potential. So Theorem 1.4 needs no shift of `λ`. The function `τ` is removed by a factor in the coordinates near a boundary point, and `τ` only has to be Lipschitz.

### The last step of Theorem 1.3

The constant 1 is absorbed because `λ` is at least a positive constant if `u` has a zero inside. The paper compares with the first positive Neumann eigenvalue. The Lean proof uses a limit argument with the Harnack inequality inside the surface and a comparison function near the boundary. The theorem is `spectral_gap` in `YauNodal/Surface/SpectralGapThm.lean`.

### The lower bound

The paper takes the lower bound of Corollary 1.5 from a theorem of Logunov that holds in all dimensions. Lean has a direct proof for surfaces. In isothermal coordinates each square whose side is a large multiple of `1/√λ` contains a zero of `u`. Around a zero every small circle meets the zero set, so the zero set in a small disk is at least as long as the radius. The sum over many disjoint disks gives the bound.

## Two examples

`YauNodal/Surface/Example.lean` takes the closed unit disk in the plane and `u(x) = x₁` (in Lean the coordinates are numbered from 0, so it is `x 0`). It proves that the disk is a C^{1,1} domain and that `u` is an eigenfunction with `V = 0`, `τ = -1` and `λ = 0` that has zeros inside. This is the example after Theorem 1.4 in the paper. It shows that the hypotheses of Theorem 1.4(b) can hold together.

`YauNodal/Surface/MoreExamples.lean` takes the same disk and `u(x) = x₁ (3 - |x|²)`. This is an eigenfunction with the potential `V(x) = -8 / (3 - |x|²)`, the Neumann condition and `λ = 0`, and it has zeros inside. The file then applies Theorem 1.4(a) to this function, and Theorem 1.4(b) to the function `x₁`.

## How the files are organized

| Part of the proof | Files in `YauNodal` |
| --- | --- |
| Definitions and statements | `Defs`, `Paper/Statements`, `Surface/Statements`. `Surface/Defs` only imports `Defs` |
| Theorem 3.3, Theorem 1.2(a), Corollary 3.4 and Lemma 3.1 | `Proofs/`: `Growth`, `Reduction`, `RootGrowth`, `PlaneBound` |
| The integral identities for one center and for a center with its mirror image | `Boundary/`: `EngineDefs`, `HalfSpace`, `CenterBounds`, `Fields`, `OneCenter`, `Coupled` |
| From these identities to doubling and three-ball inequalities | `Boundary/`: `Slope`, `Uses`, `DiskThree`, `ThreeArea`, `PlanarArea` |
| The model of an eigenfunction near the boundary, and its lift | `Boundary/`: `Model`, `ModelCenter`, `ModelProps`, `Rescale` |
| Smallness spreads from a flat piece | `Boundary/`: `CauchySpread`, `Caccioppoli` |
| The index drops | `Boundary/`: `Drop`, `DropCover`, `LayerData`, `DropSpread`, `SpreadHom`, `IndexAlternative` |
| One part has no zeros | `Boundary/`: `NoZeroBasic`, `NoZeroWeak`, `NoZeroShift`, `NoZeroEnergy`, `NoZeroDiff`, `NoZeroDiffEnergy`, `NoZeroSecond`, `NoZeroBarrier`, `NoZeroAffine`, `NoZeroCell`, `NoZeroMass`, `NoZeroLayer`, `NoZeroCore`, `NoZero` |
| The sum over all intervals | `Boundary/Tree` |
| Coordinates near a boundary point | `Surface/`: `ChartDefs`, `ChartGraph`, `ChartLip`, `ChartMeasure`, `Lifting`, `LipNear`, `PullEquation`, `Collar`, `CollarProps`, `CollarMap`, `BdryModel`, `BdryChartProof`, `BdryExists`, `ChartOne`, `ToModel` |
| Isothermal coordinates inside, Theorem 1.2(b) | `Surface/`: `InteriorDefs`, `InteriorChart`, `LocalLength`, `UniqueCont`, `BallInside`, `GrowthBound` |
| The bound of the growth on the whole surface | `Surface/`: `ThreeBallInner`, `ThreeBallBdry`, `ThreeBall`, `GlobalAbstract`, `GlobalGrowth`, `EigenLower`, `PotentialBounds`, `RootIndex` |
| The length near the boundary and the main bound | `Surface/`: `LayerLength`, `BoundaryLength`, `MainBound` |
| A positive lower bound of `λ` if there is a zero inside | `Surface/`: `EigenLocal`, `BarrierBox`, `BarrierHarnack`, `BarrierSurface`, `SpectralGap`, `SpectralGapThm` |
| The lower bound | `Surface/`: `LowerZero`, `LowerCircle`, `LowerPlane`, `LowerBound` |
| The examples | `Surface/Example`, `Surface/MoreExamples` |

The files in `OAI/Analysis/NodalLength` come from https://github.com/openai/math. `../NOTICE` names the source, the commit and the changes. Each file was made a module, and two proofs were adapted to Lean 4.35. No statement and no definition was changed.

## How to check it

`scripts/check.sh` scans the files, builds everything, and compares the axioms that Lean reports with `AUDIT.md`. The program `lake comparator` checks that the library proves exactly the statements in `RegistryChallenge.lean`:

```bash
lake comparator --config comparator.json
```

`CLAIM_MAP.tsv` has one line for each claim of the paper, and [AUDIT_NOTES.md](AUDIT_NOTES.md) has further notes.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`. The files in `OAI` come from https://github.com/openai/math, see `../NOTICE`.
