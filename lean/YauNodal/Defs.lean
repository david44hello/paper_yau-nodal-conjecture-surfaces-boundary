-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import OAI.Analysis.NodalLength.Model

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
-/

/-!
# Surfaces with boundary and their eigenfunctions

As in Section 2 of the paper, the surface `(M, g)` is a compact connected piece `M` of a smooth
Riemannian surface `S` without boundary, and its boundary is locally a `C^{1,1}` graph in smooth
coordinates of `S`. The metric of `S` is smooth, its distance is the Riemannian distance. That every
compact surface of Theorem 1.1 lies in such an `S` is Lemma 2.1 of the paper, and it is not in Lean.

Eigenfunctions are classical: smooth inside and `C¹` up to the boundary. That every weak
eigenfunction (1.2) is of this kind is elliptic regularity. The paper cites it as known, and it is
not in Lean.

* `SharpNodal.Plane`, `laplaceBeltrami` and `coordinateMetric` come from the library https://github.com/openai/math.
* `IsC11Domain M`: `M` is compact, connected, has nonempty boundary, and is a `C^{1,1}` domain.
* `IsOutwardNormal M x ν`: `ν` is the outward unit normal of `M` at the boundary point `x`.
* `IsEigenfunction M V α σ τ lam u`: `u` is a nontrivial solution of the boundary value problem
  `-Δ_g u + V u = λ u` in the interior, `u = 0` where `α = ∞`, and
  `∂_ν u + (α σ + τ) u = 0` where `α < ∞`, in the classical sense (1.1): `u` is `C¹` up to the
  boundary and smooth inside.
-/

@[expose] public section

section

/-! ## Domains of the plane (Section 3 of the paper) -/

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

end YauNodal

end

end

section

/-! ## Surfaces with boundary and their eigenfunctions -/

open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
/-- `M` is a compact connected domain of `S` with nonempty boundary, and near each boundary point
it is the set `y₁ ≥ f(y₀)` in smooth coordinates `y`, where `f` is `C¹` with Lipschitz `f'`. -/
structure IsC11Domain (M : Set S) : Prop where
  isCompact : IsCompact M
  isConnected : IsConnected M
  boundary_nonempty : (frontier M).Nonempty
  graph : ∀ x ∈ frontier M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S, ∃ f : ℝ → ℝ,
    x ∈ e.source ∧ ContDiff ℝ 1 f ∧ (∃ L, LipschitzWith L (deriv f)) ∧
      M ∩ e.source = {y ∈ e.source | f (e y 0) ≤ e y 1}

/-- `ν` is the outward unit normal of `M` at `x`: the normalized gradient of a `C¹` function `F`
with `M = {F ≤ 0}` near `x`, `F x = 0` and `dF x ≠ 0`. -/
def IsOutwardNormal (M : Set S) (x : S) (ν : TangentSpace 𝓘(ℝ, Plane) x) : Prop :=
  ‖ν‖ = 1 ∧ ∃ F : S → ℝ, ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ) 1 F x ∧ F x = 0 ∧
    (∀ᶠ y in 𝓝 x, y ∈ M ↔ F y ≤ 0) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : TangentSpace 𝓘(ℝ, Plane) x,
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) F x w : ℝ) = κ * inner ℝ ν w

/-- `α` has one value on each connected component of the boundary of `M`. -/
def ConstOnBoundaryComponents (M : Set S) (α : S → ENNReal) : Prop :=
  ∀ x ∈ frontier M, ∀ y ∈ connectedComponentIn (frontier M) x, α y = α x

/-- The derivative of `u` at `x` in direction `ν`, where `u` is only looked at on `M`. -/
def directional (M : Set S) (u : S → ℝ) (x : S) (ν : TangentSpace 𝓘(ℝ, Plane) x) : ℝ :=
  mfderivWithin 𝓘(ℝ, Plane) 𝓘(ℝ) u M x ν

/-- Nontrivial real solutions of `-Δ_g u + V u = λ u` in the interior of `M` with the boundary
condition `u = 0` where `α = ∞` and `∂_ν u + (α σ + τ) u = 0` where `α < ∞`. -/
structure IsEigenfunction (M : Set S) (V : S → ℝ) (α : S → ENNReal) (σ τ : S → ℝ) (lam : ℝ)
    (u : S → ℝ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) 1 u M
  smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (interior M)
  equation : ∀ x ∈ interior M, -laplaceBeltrami u x + V x * u x = lam * u x
  dirichlet : ∀ x ∈ frontier M, α x = ⊤ → u x = 0
  robin : ∀ x ∈ frontier M, α x ≠ ⊤ → ∀ ν, IsOutwardNormal M x ν →
    directional M u x ν + ((α x).toReal * σ x + τ x) * u x = 0
  nontrivial : ∃ x ∈ M, u x ≠ 0

/-- The length `𝓗¹_g` of the interior nodal set `Z_u = {x ∈ M° : u x = 0}`. -/
def nodalLength (M : Set S) (u : S → ℝ) : ENNReal :=
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  μH[1] {x | x ∈ interior M ∧ u x = 0}

/-- The unnormalized `L²` norm of `u` on `B` for the Riemannian area, which is the
two-dimensional Hausdorff measure of the Riemannian distance up to a constant factor. The factor
cancels in the quotients of (1.7). -/
def areaL2 (u : S → ℝ) (B : Set S) : ℝ :=
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  Real.sqrt (∫ x in B, u x ^ 2 ∂μH[2])

end YauNodal.Surface

end

end
