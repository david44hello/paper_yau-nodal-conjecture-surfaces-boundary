# What to read

This folder proves in Lean 4 the planar multiscale nodal-growth inequality of the paper, Theorem 3.3, and its Schrödinger form, Theorem 1.2(a) (which is also Corollary 3.4), given one named input, the paper's Proposition 3.2. It also proves, with no input, the packing lemma that the paper cites as [Ope26, Lemma 5.4], the tilt inequality (3.3) and the nonnegativity of the tilted growth from Lemma 3.1, and the admissibility of the squares of the subdivision tree from Section 3.1.

The paper's main boundary results, Theorems 1.1, 1.3 and 1.4, and the surface form Theorem 1.2(b), are not formalized. They concern eigenfunctions of the Laplace–Beltrami operator on Riemannian surfaces, with Dirichlet, Neumann or Robin boundary conditions. Lean's mathematical library (Mathlib) has Riemannian manifolds, but no Laplace–Beltrami operator, no isothermal coordinates and no such boundary eigenvalue problems.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or the reason a claim is outside the formalization. The statements are in [YauNodal/Paper/Statements.lean](YauNodal/Paper/Statements.lean), the shared definitions in [YauNodal/Defs.lean](YauNodal/Defs.lean), and the input and the statement of the cited lemma in [YauNodal/Inputs.lean](YauNodal/Inputs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`. The Lean files contain no axioms of their own.

## The definitions

The plane is `EuclideanSpace ℝ (Fin 2)`, so distances and disks are Euclidean. `R = 1000` is the disk ratio of the paper.

- `square c s` is the closed coordinate square of center `c` and side `s`.
- `diskL2 f c r` is the unnormalized `L²` norm `(∫_{D_r(c)} f²)^{1/2}` on the open disk `D_r(c)`.
- `nodalSet Ω u` is `Z_u = {x ∈ Ω : u(x) = 0}`; its length is the one-dimensional Hausdorff measure `μH[1]`.
- `growth u c s` is `E(Q, 0) = log(‖u‖_{L²(D_{Rs}(c))} / ‖u‖_{L²(D_s(c))})` of (1.4); `tiltedGrowth`, `normTilted` and `freq` are `E(Q, b)`, `m(Q, b)` and `N(Q)` of (3.2).
- `InCoeffClass Ω Λ₀ Λ₁ q` is the class `𝒫(Ω; Λ₀, Λ₁)`: `q` smooth on `Ω` with `|q| ≤ Λ₀` and `|∇q| ≤ Λ₁`. `IsSolution31 Ω k q u` says that `u` is a smooth real solution of `Δu + k² q u = 0` on `Ω`, not identically zero there; `Δ` is Mathlib's Laplacian.
- `RootSquare Ω c ℓ₀` says `0 < ℓ₀ ≤ 1` and `D_{2Rℓ₀}(c) ⊆ Ω`.
- The `A`-adic subdivision tree of a root square: a square at depth `j` has an index `i` with entries below `A^j`, side `ℓ₀/A^j` and center `cellCenter`; `ancFrom` gives the index of an ancestor.

Theorem 1.2(a) uses the norm `‖V‖_{W^{1,∞}(Ω)} = sup|V| + sup|∇V|`. The Lean statement takes any bounds `V₀ ≥ |V|` and `V₁ ≥ |∇V|` on `Ω` and uses `k = √(|λ| + 1 + V₀ + V₁)`; the two suprema are such bounds, which gives the printed inequality.

In Lean, `x / 0 = 0` and `log 0 = 0`. In the paper the inner norm `‖u‖_{L²(D_s(c))}` is positive by unique continuation (Lemma 3.1, first part). The Lean statements do not assume this, and the Lean proofs do not use it.

## What is taken as given

Theorems 1.2(a), 3.3 and Corollary 3.4 take one explicit hypothesis, a proposition defined in [YauNodal/Inputs.lean](YauNodal/Inputs.lean), not an axiom.

- `Prop32 Λ₀ Λ₁` is Proposition 3.2 of the paper, in the form that the proof of Theorem 3.3 uses: item (1), the local nodal bound (3.4) at the wavelength scale; item (3), the stopped descent (3.7) from any square of the tree, for the stopping time of Theorem 3.3, with tilts that exist by item (2); and item (3), the entry bound (3.8) (as a bound by some constant) and the nearby witnesses (3.9). The paper proves Proposition 3.2 from the methods of OpenAI, *Sharp nodal length on smooth surfaces* (2026), Sections 2–6, and G. Roy-Fortin, *Nodal sets and growth exponents of Laplace eigenfunctions on surfaces*, Anal. PDE 8 (2015), Theorem 2.1.1. These use Carleman estimates, subharmonic logarithmic profiles and elliptic estimates, which are not in Mathlib.

The paper also cites Lemma 5.4 (packing from nearby witnesses) of OpenAI, *Sharp nodal length on smooth surfaces* (2026), stated in Lean as `Ope26Lemma54`: a finite family of squares of an `A`-adic tree, each with a measurable witness set `Y_Q` in its concentric dilation `DQ` of area at least `δ|Q|` on which at most `J` smaller members overlap almost everywhere, has total area at most `C(A, D, δ, J)` times the area of the root. This lemma is proved here (`ope26_lemma_5_4`) and is not taken as given.

## Proved

- Theorem 3.3: for `Λ₀, Λ₁ > 0`, given `Prop32 Λ₀ Λ₁`, there is `C > 0` such that `μH[1](Q₀ ∩ Z_u) ≤ C ℓ₀² k + C ℓ₀ (1 + E(Q₀, 0))` for every connected open `Ω`, `q ∈ 𝒫(Ω; Λ₀, Λ₁)`, `k > 0`, nonzero smooth solution `u` of (3.1) and root square `Q₀` of side `ℓ₀ ∈ (0, 1]` with `D_{2Rℓ₀}(x_{Q₀}) ⊆ Ω`.
- Theorem 1.2(a) and Corollary 3.4: given `Prop32` for all `Λ₀, Λ₁ > 0`, for all `p₊` and `Λ_p` there is one constant `C > 0` with the inequality (1.6) for `Δu + p(λ − V)u = 0`, and with `√λ` in place of `k_{λ,V}` when `V ≡ 0` and `λ > 0`.
- [Ope26, Lemma 5.4], as stated above.
- Lemma 3.1: `N(Q) ≤ m(Q, b) + (R + 1)|b|` (3.3), and `E(Q, b) ≥ 0`.
- Section 3.1: every square of the tree of a root square with `D_{2Rℓ₀}(x_{Q₀}) ⊆ Ω` and `ℓ₀ ≤ 1` has side at most 1 and `D_{Rs(Q)}(x_Q) ⋐ Ω`.

## Not formalized

Theorems 1.1, 1.2(b), 1.3 and 1.4; Lemmas 2.1 and 2.2 and the reflection of Section 2.3; the first part of Lemma 3.1 (local nonvanishing); Proposition 3.2 (taken as the input `Prop32`); Section 4; Lemma 5.1 and Proposition 5.2; Section 6. The reasons are in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Where Lean takes another route

- Theorem 3.3, Case 2: the paper splits the terminal squares into three disjoint sets (the persistent root set, the post-root sets and the inactive set). The Lean proof charges each terminal square with `N > H` to the earliest ancestor above `H` after which the path stays above `L`; this ancestor is the root or a post-root entry. It then bounds a sum of nonnegative charges over this cover, so no partition along grid edges is needed. The stopped averages of (3.7) become area-weighted sums as in (3.13) and (3.14), the packing (3.12) bounds the post-root charges, the remaining squares contribute at most `H` times the root area as in (3.15), and (3.16) follows. The final step cancels the frequency from the initial growth term as in the paper.
- The integrals of the piecewise constant function `N_term` are written as finite sums over terminal squares.
- [Ope26, Lemma 5.4]: the Lean proof selects the largest remaining squares and discards every square whose witness meets a selected witness in positive area. Within one discarded group the concentric half-squares overlap at most `J + M + 2` times, where `A^M > 2D + 1`. Integrating this overlap and summing over the selected, almost disjoint witnesses gives the bound. The source proves the lemma by another geometric argument.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `YauNodal/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. It does not check that the statements match the paper. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md).
- `#print axioms` for each of the 7 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats four of them.
- The Lean kernel replayed the 11 modules containing declarations. The root module contains imports only.
- The export of all modules (41,971 declaration records) was checked by Lean's kernel checkers `leanchecker` and `leanchecker-paranoid`, and by Lean4Lean, con-leche, con-ron, the NanoDa bundled with the comparator and NanoDa 0.4.32. All seven checker runs passed.
- `lake comparator` in standard mode, in `--paranoid` mode, and in standard mode with NanoDa 0.4.32: each run ended with `Your solution is okay!`.
