-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators

/-!
# Definitions

Section 3 of the paper. The plane is `EuclideanSpace ℝ (Fin 2)`, so disks are Euclidean disks.

* `diskRatio` is the fixed disk ratio `R = 1000`.
* `square c s` is the closed coordinate square of center `c` and side `s`.
* `diskL2 f c r` is the unnormalized Euclidean `L²` norm of `f` on the open disk `D_r(c)`.
* `nodalSet Ω u` is the nodal set `Z_u = {x ∈ Ω : u(x) = 0}`.
* `growth u c s` is `E(Q, 0) = log (‖u‖_{L²(D_{Rs}(c))} / ‖u‖_{L²(D_s(c))})`, (1.4) and (3.2).
* `tiltedGrowth k u c s b` is the tilted growth `E(Q, b)` of (3.2); `normTilted` is `m(Q, b)`
  and `freq` is `N(Q) = m(Q, 0)`.
* `InCoeffClass Ω Λ₀ Λ₁ q` is `q ∈ 𝒫(Ω; Λ₀, Λ₁)`; `IsSolution31 Ω k q u` says that `u` is a
  nonzero smooth real solution of (3.1), `Δu + k² q u = 0` in `Ω`.
* The `A`-adic subdivision tree of a root square of center `c` and side `ℓ₀`: a square at depth
  `j` has an index `i : Fin 2 → ℕ` with `i t < A ^ j`, side `cellSide A ℓ₀ j`, and center
  `cellCenter A c ℓ₀ j i`. `ancFrom A j' j i` is the index at depth `j` of the ancestor of the
  depth-`j'` square of index `i`.
-/

@[expose] public section

noncomputable section

namespace YauNodal

open MeasureTheory Metric Laplacian
open scoped ContDiff

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The fixed disk ratio `R = 1000` (§3). -/
def diskRatio : ℝ := 1000

/-- The closed coordinate square of center `c` and side `s`. -/
def square (c : Plane) (s : ℝ) : Set Plane :=
  {y | ∀ t : Fin 2, |y t - c t| ≤ s / 2}

/-- The unnormalized Euclidean `L²` norm of `f` on the open disk `D_r(c)`. -/
def diskL2 (f : Plane → ℝ) (c : Plane) (r : ℝ) : ℝ :=
  Real.sqrt (∫ x in ball c r, f x ^ 2)

/-- The nodal set `Z_u = {x ∈ Ω : u x = 0}`. -/
def nodalSet (Ω : Set Plane) (u : Plane → ℝ) : Set Plane :=
  {x | x ∈ Ω ∧ u x = 0}

/-- The logarithmic `L²` growth `E(Q, 0)` of (1.4) for the square of center `c` and side `s`. -/
def growth (u : Plane → ℝ) (c : Plane) (s : ℝ) : ℝ :=
  Real.log (diskL2 u c (diskRatio * s) / diskL2 u c s)

/-- The weight `e^{-k b·(x - c)}` of the tilted growth (3.2). -/
def tiltWeight (k : ℝ) (c b : Plane) (x : Plane) : ℝ :=
  Real.exp (-(k * inner ℝ b (x - c)))

/-- The tilted logarithmic growth `E(Q, b)` of (3.2). -/
def tiltedGrowth (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ) (b : Plane) : ℝ :=
  Real.log (diskL2 (fun x => tiltWeight k c b x * u x) c (diskRatio * s) /
    diskL2 (fun x => tiltWeight k c b x * u x) c s)

/-- The normalized tilted growth `m(Q, b) = E(Q, b) / K_Q` with `K_Q = k s` (3.2). -/
def normTilted (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ) (b : Plane) : ℝ :=
  tiltedGrowth k u c s b / (k * s)

/-- The normalized growth `N(Q) = E(Q, 0) / (k s)` (3.2). -/
def freq (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ) : ℝ :=
  growth u c s / (k * s)

/-- `q ∈ 𝒫(Ω; Λ₀, Λ₁)`: `q` is smooth on `Ω`, `|q| ≤ Λ₀` and `‖∇q‖ ≤ Λ₁` on `Ω` (§3.1). -/
def InCoeffClass (Ω : Set Plane) (Λ₀ Λ₁ : ℝ) (q : Plane → ℝ) : Prop :=
  ContDiffOn ℝ ∞ q Ω ∧ (∀ x ∈ Ω, |q x| ≤ Λ₀) ∧ (∀ x ∈ Ω, ‖fderiv ℝ q x‖ ≤ Λ₁)

/-- `u` is a nonzero smooth real solution of `Δu + k² q u = 0` in `Ω` (3.1). -/
def IsSolution31 (Ω : Set Plane) (k : ℝ) (q u : Plane → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u Ω ∧ (∀ x ∈ Ω, Δ u x + k ^ 2 * q x * u x = 0) ∧ ∃ x ∈ Ω, u x ≠ 0

/-- The standing hypotheses of Section 3 on `(Ω, q, k, u)`: `Ω` is a connected open set,
`q ∈ 𝒫(Ω; Λ₀, Λ₁)`, `k > 0`, and `u` is a nonzero smooth real solution of (3.1). -/
def Setting31 (Λ₀ Λ₁ : ℝ) (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ InCoeffClass Ω Λ₀ Λ₁ q ∧ 0 < k ∧ IsSolution31 Ω k q u

/-- A root square `Q₀` of center `c` and side `ℓ₀ ∈ (0, 1]` with `D_{2Rℓ₀}(c) ⊆ Ω`. -/
def RootSquare (Ω : Set Plane) (c : Plane) (ℓ₀ : ℝ) : Prop :=
  0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧ ball c (2 * diskRatio * ℓ₀) ⊆ Ω

/-! ## The `A`-adic subdivision tree of a root square -/

/-- An index of a square of the tree: its column and row. -/
abbrev Idx : Type := Fin 2 → ℕ

/-- The indices of the `A^j × A^j` squares at depth `j`. -/
def levelIdx (A j : ℕ) : Finset Idx :=
  Fintype.piFinset fun _ => Finset.range (A ^ j)

/-- The side `A^{-j} ℓ₀` of a depth-`j` square. -/
def cellSide (A : ℕ) (ℓ₀ : ℝ) (j : ℕ) : ℝ :=
  ℓ₀ / (A : ℝ) ^ j

/-- The center of the depth-`j` square of index `i` in the tree of the root square of center
`c` and side `ℓ₀`. -/
def cellCenter (A : ℕ) (c : Plane) (ℓ₀ : ℝ) (j : ℕ) (i : Idx) : Plane :=
  WithLp.toLp 2 fun t => c t - ℓ₀ / 2 + ((i t : ℝ) + 1 / 2) * cellSide A ℓ₀ j

/-- The index at depth `j ≤ j'` of the ancestor of the depth-`j'` square of index `i`. -/
def ancFrom (A j' j : ℕ) (i : Idx) : Idx :=
  fun t => i t / A ^ (j' - j)

/-- A square of the tree, as (depth, index). -/
abbrev Node : Type := ℕ × Idx

/-- The closed square of a node. -/
def nodeSquare (A : ℕ) (c : Plane) (ℓ₀ : ℝ) (Q : Node) : Set Plane :=
  square (cellCenter A c ℓ₀ Q.1 Q.2) (cellSide A ℓ₀ Q.1)

/-- `N(Q)` at a node. -/
def nodeFreq (A : ℕ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ) (Q : Node) : ℝ :=
  freq k u (cellCenter A c ℓ₀ Q.1 Q.2) (cellSide A ℓ₀ Q.1)

/-- `m(Q, b)` at a node. -/
def nodeTilted (A : ℕ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ) (Q : Node) (b : Plane) :
    ℝ :=
  normTilted k u (cellCenter A c ℓ₀ Q.1 Q.2) (cellSide A ℓ₀ Q.1) b

/-- The stopping time of Theorem 3.3 on the descending path from depth `j₀` to the terminal
square of index `i` at depth `d`: the first depth `j ∈ [j₀, d]` with `N ≤ L`, and `d` if there
is none. -/
def stopDepth (A : ℕ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ L : ℝ) (j₀ d : ℕ) (i : Idx) :
    ℕ :=
  haveI := Classical.decPred fun j : ℕ => nodeFreq A k u c ℓ₀ (j, ancFrom A d j i) ≤ L
  (insert d ((Finset.Icc j₀ d).filter
    fun j => nodeFreq A k u c ℓ₀ (j, ancFrom A d j i) ≤ L)).min' (Finset.insert_nonempty _ _)

/-- The random-path quantity of (3.7) on the path from depth `j₀` to the terminal square `i`,
stopped at `T = stopDepth`, with tilts `b` at the nodes:
`Σ_{j=j₀}^{T} m(Q_j, b_j) + Σ_{j=j₀}^{T-1} |b_{j+1} - b_j|`. -/
def pathCost (A : ℕ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ L : ℝ) (j₀ d : ℕ)
    (b : ℕ → Idx → Plane) (i : Idx) : ℝ :=
  let T := stopDepth A k u c ℓ₀ L j₀ d i
  (∑ j ∈ Finset.Icc j₀ T, nodeTilted A k u c ℓ₀ (j, ancFrom A d j i) (b j (ancFrom A d j i))) +
    ∑ j ∈ Finset.Ico j₀ T, ‖b (j + 1) (ancFrom A d (j + 1) i) - b j (ancFrom A d j i)‖

/-- The parent index `ancFrom A j (j - 1)` of a node at depth `j ≥ 1`. -/
def parent (A : ℕ) (Q : Node) : Node :=
  (Q.1 - 1, ancFrom A Q.1 (Q.1 - 1) Q.2)

/-- Hypotheses (a) and (b) of Proposition 3.2(3) on a family `F` of squares of the depth-`d`
tree other than the root: (a) `N(Q^p) ≤ H < N(Q)`; (b) two nested members are separated by an
intermediate square `S` with `N(S) ≤ L`. -/
def EntryFamily (A : ℕ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ L H : ℝ) (d : ℕ)
    (F : Finset Node) : Prop :=
  (∀ Q ∈ F, 1 ≤ Q.1 ∧ Q.1 ≤ d ∧ Q.2 ∈ levelIdx A Q.1) ∧
  (∀ Q ∈ F, nodeFreq A k u c ℓ₀ (parent A Q) ≤ H ∧ H < nodeFreq A k u c ℓ₀ Q) ∧
  (∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁.1 < Q₂.1 → ancFrom A Q₂.1 Q₁.1 Q₂.2 = Q₁.2 →
    ∃ j, Q₁.1 < j ∧ j < Q₂.1 ∧ nodeFreq A k u c ℓ₀ (j, ancFrom A Q₂.1 j Q₂.2) ≤ L)

/-- The witness property (3.9) of Proposition 3.2(3) and of [Ope26, Lemma 5.4] for a family `F`
and a member `Q`: a measurable `Y ⊆ D Q` (the concentric dilation by `D`) with `|Y| ≥ δ |Q|` and,
for almost every `y ∈ Y`, at most `J` members of `F` of smaller side contain `y`. -/
def HasWitness (A : ℕ) (c : Plane) (ℓ₀ D δ : ℝ) (J : ℕ) (F : Finset Node) (Q : Node) :
    Prop :=
  ∃ Y : Set Plane, MeasurableSet Y ∧
    Y ⊆ square (cellCenter A c ℓ₀ Q.1 Q.2) (D * cellSide A ℓ₀ Q.1) ∧
    ENNReal.ofReal (δ * cellSide A ℓ₀ Q.1 ^ 2) ≤ volume Y ∧
    ∀ᵐ y ∂volume, y ∈ Y →
      haveI := Classical.decPred fun F' : Node =>
        cellSide A ℓ₀ F'.1 < cellSide A ℓ₀ Q.1 ∧ y ∈ nodeSquare A c ℓ₀ F'
      (F.filter fun F' => cellSide A ℓ₀ F'.1 < cellSide A ℓ₀ Q.1 ∧
        y ∈ nodeSquare A c ℓ₀ F').card ≤ J

end YauNodal
