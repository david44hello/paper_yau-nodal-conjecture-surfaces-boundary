-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The definitions and the compared theorems

D. Goel, *Yau's Nodal Conjecture Holds on Smooth Surfaces with Boundary*, https://doi.org/10.5281/zenodo.25323553.
All numbers of theorems, equations and sections are those of version 2 of the paper.

This file imports only Mathlib. It repeats the definitions of the library, word for word, and states the twelve compared
theorems with open proofs. The library proves them under the same names.

## What the words mean

* **The surface.** The surface M is given as a part of a larger smooth surface S with a smooth metric, as in Section 2 of
  the paper. That every compact surface of Theorem 1.1 lies in such an S is Lemma 2.1, and it is not in Lean. The type `S`
  has a smooth structure without boundary, a smooth Riemannian metric and the distance of this metric. The distance is finite, so `S` is
  connected. The definitions use any distance on `S`. The theorems ask that it is the distance of the metric. `M` is a subset
  of `S`.
* **Eigenfunctions are classical:** smooth inside and C¹ up to the boundary. That every weak eigenfunction (1.2) is of this
  kind is elliptic regularity. The paper cites it as known, and it is not in Lean.
* **Length** is the one-dimensional Hausdorff measure `μH[1]` of the distance of `S`, or of the Euclidean distance in the
  plane.
* **Boundary conditions.** `α x = ∞` is the Dirichlet condition `u = 0`. For `α x < ∞` the condition is
  `∂_ν u + (α σ + τ) u = 0`. The Neumann condition is `α = 0`, `τ = 0`. The condition for
  `α x < ∞` is asked at each boundary point that has an outward unit normal. On a C^{1,1} domain these are all boundary points.
* **Corollary 1.5** speaks about eigenvalues above a number `lam₀` that depends only on `M` and its metric.
* **The larger bound.** `max lam 0` is `λ₊`. Theorem 1.4 bounds the length by
  `C (1 + √λ₊)` with a constant `C > 0`.

## Values outside of the usual range

In Lean `x / 0 = 0`, `log 0 = 0`, the integral of a function that is not integrable is 0, and the derivative of a function
is 0 at a point where it is not differentiable. So the definitions have their usual meaning only for functions as in the
theorems: smooth on an open set, or C¹ up to the boundary of a C^{1,1} domain. The growth also needs a side `s > 0`, and
the closed disk of radius `1000 s` has to lie in this open set. The two theorems on Lemma 3.1 hold with the
value 0 for these quotients and logarithms too. In Theorems 1.2, 3.3 and Corollary 3.4 a solution is not zero everywhere on
any disk inside the domain (unique continuation), so the quotients of the norms are the usual ones.

## References

* [Yau82] S.-T. Yau, *Problem section*, Seminar on Differential Geometry, Ann. of Math. Stud. 102 (1982), 669-706.
* [Ope26] *Sharp nodal length on smooth surfaces*, 2026, https://github.com/openai/math.
-/

@[expose] public section

/-! ## The Laplace-Beltrami operator, from the library https://github.com/openai/math (see NOTICE) -/

section

namespace OAI

noncomputable section
open scoped ContDiff Bundle ENNReal
open Bundle Manifold MeasureTheory

namespace SharpNodal

/-- The Euclidean plane `ℝ²`, the model space of the charts. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]

/-- The matrix `(g_ij)` of the metric at the point `y` of the preferred chart at `x`: the inner
products of the images of the two unit vectors under the derivative of the inverse chart. -/
def coordinateMetric (x : M) (y : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => inner ℝ
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (chartAt Plane x).symm y
      (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (chartAt Plane x).symm y
      (EuclideanSpace.single j 1))

/-- The area density `√(det g)` in the preferred chart at `x`. -/
def coordinateDensity (x : M) (y : Plane) : ℝ :=
  Real.sqrt (coordinateMetric x y).det

/-- The partial derivative `∂_i f` at `y`. -/
def coordPartial (f : Plane → ℝ) (i : Fin 2) (y : Plane) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single i 1)

/-- The Laplace-Beltrami operator `Δ_g u = (1/√(det g)) ∑_i ∂_i (√(det g) ∑_j g^{ij} ∂_j u)` at `x`, computed in
the preferred chart at `x`. -/
def laplaceBeltrami (u : M → ℝ) (x : M) : ℝ :=
  (coordinateDensity x (chartAt Plane x x))⁻¹ *
    ∑ i : Fin 2, coordPartial (fun y => coordinateDensity x y *
      ∑ j : Fin 2, ((coordinateMetric x y)⁻¹ i j) *
        coordPartial (u ∘ (chartAt Plane x).symm) j y) i (chartAt Plane x x)

end SharpNodal

end

end OAI

end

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

section

/-! ## The theorems on surfaces -/

open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

/-- Theorem 1.1. -/
theorem thm_1_1 (M : Set S) (hM : IsC11Domain M) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam → ∀ (μ : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M μ → IsEigenfunction M 0 μ 1 0 lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * Real.sqrt lam) := by
  sorry

/-- Theorem 1.2(b). `S` is the interior of the surface, and `V₀`, `V₁` are any bounds for `|V|`
and `|∇V|` on `U`. The distance is measured inside `S`. On balls that stay inside the surface it is
the distance of the surface. For every nonzero smooth solution `u` on `U`, the denominator `L²`
norms on `K` are positive, the set of logarithmic growths on `K` is bounded above, and the nodal
length on `K` is bounded using its supremum. -/
theorem thm_1_2_b (K U : Set S) (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U)
    (hU : IsOpen U) (hUc : IsConnected U) (hUcl : IsCompact (closure U)) :
    ∃ Λ ℓs : ℝ, 1 ≤ Λ ∧ 0 < ℓs ∧ ℓs ≤ 1 ∧ ∀ ℓ₀ : ℝ, 0 < ℓ₀ → ℓ₀ ≤ ℓs →
      (∀ x ∈ K, IsCompact (closure (Metric.ball x (Λ * 1000 * ℓ₀))) ∧
        closure (Metric.ball x (Λ * 1000 * ℓ₀)) ⊆ U) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (V : S → ℝ) (V₀ V₁ : ℝ) (u : S → ℝ),
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V U → (∀ x ∈ U, |V x| ≤ V₀) →
        (∀ x ∈ U, ∀ w : TangentSpace 𝓘(ℝ, Plane) x,
          |directional U V x w| ≤ V₁ * ‖w‖) →
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U →
        (∀ x ∈ U, -laplaceBeltrami u x + V x * u x = lam * u x) → (∃ x ∈ U, u x ≠ 0) →
        (∀ x ∈ K, 0 < areaL2 u (Metric.ball x (ℓ₀ / Λ))) ∧
        BddAbove ((fun x => Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ₀)) /
          areaL2 u (Metric.ball x (ℓ₀ / Λ)))) '' K) ∧
        letI : MeasurableSpace S := borel S
        letI : BorelSpace S := ⟨rfl⟩
        μH[1] {x | x ∈ K ∧ u x = 0} ≤
          ENNReal.ofReal (C * (Real.sqrt (|lam| + 1 + V₀ + V₁) +
            sSup ((fun x => Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ₀)) /
              areaL2 u (Metric.ball x (ℓ₀ / Λ)))) '' K))) := by
  sorry

/-- Theorem 1.3. -/
theorem thm_1_3 (M : Set S) (hM : IsC11Domain M) (σ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam → ∀ (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M 0 α σ 0 lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * Real.sqrt lam) := by
  sorry

/-- Theorem 1.4(a). -/
theorem thm_1_4_a (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M V α σ 0 lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) := by
  sorry

/-- Theorem 1.4(b), for every Lipschitz `τ` and every `C^{1,1}` boundary, so in particular for
`τ ∈ C^{1,1}` and `C^{2,1}` boundaries. `ΓD` is a union of boundary components. -/
theorem thm_1_4_b (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (τ : S → ℝ)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ΓD : Set S,
      (∀ x ∈ frontier M, ∀ y ∈ connectedComponentIn (frontier M) x, y ∈ ΓD ↔ x ∈ ΓD) →
      ∀ (lam : ℝ) (u : S → ℝ), IsEigenfunction M V (ΓD.indicator fun _ => ⊤) 1 τ lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) := by
  sorry

/-- Corollary 1.5: both bounds for large eigenvalues. The paper takes the lower bound from a theorem of
Logunov. The library proves it, by an argument for two dimensions. -/
theorem cor_1_5 (M : Set S) (hM : IsC11Domain M) :
    ∃ c C lam₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∀ (μ : S → ENNReal) (u : S → ℝ), ConstOnBoundaryComponents M μ →
        IsEigenfunction M 0 μ 1 0 lam u →
          ENNReal.ofReal (c * Real.sqrt lam) ≤ nodalLength M u ∧
            nodalLength M u ≤ ENNReal.ofReal (C * Real.sqrt lam) := by
  sorry

/-- The common theorem behind 1.3 and 1.4: a smooth potential `V`, a positive Lipschitz weight `σ`
and a Lipschitz function `τ` of any sign on the boundary, one constant for all `λ` and all
`α ∈ [0, ∞]` that are constant on each boundary component. -/
theorem thm_main (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) := by
  sorry

end YauNodal.Surface

end

end

section

/-! ## The theorems in the plane -/

noncomputable section

namespace YauNodal

open MeasureTheory Metric Laplacian
open scoped ContDiff

/-- Theorem 1.2(a), eq. (1.6). `V₀` and `V₁` are any bounds for `|V|` and `|∇V|` on `Ω`, so that
`‖V‖_{W^{1,∞}(Ω)} ≤ V₀ + V₁` (with equality for the two suprema). The second conjunct is the case
`V ≡ 0`, `λ > 0`, with `k_{λ,V}` replaced by `√λ`, with the same constant. -/
theorem thm_1_2_a (pPlus Λp : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus : ℝ) (V : Plane → ℝ) (V₀ V₁ lam : ℝ)
          (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        ContDiffOn ℝ ∞ V Ω → (∀ x ∈ Ω, |V x| ≤ V₀) → (∀ x ∈ Ω, ‖fderiv ℝ V x‖ ≤ V₁) →
        ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * (lam - V x) * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt (|lam| + 1 + V₀ + V₁) +
            C * ℓ₀ * (1 + growth u c ℓ₀))) ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus lam : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        0 < lam → ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * lam * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt lam + C * ℓ₀ * (1 + growth u c ℓ₀))) := by
  sorry

/-- Theorem 3.3 (universal planar multiscale nodal-growth inequality), eq. (3.10). -/
theorem thm_3_3 (Λ₀ Λ₁ : ℝ) (hΛ₀ : 0 < Λ₀) (hΛ₁ : 0 < Λ₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        Setting31 Λ₀ Λ₁ Ω q k u → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * k + C * ℓ₀ * (1 + growth u c ℓ₀)) := by
  sorry

/-- Corollary 3.4 is Theorem 1.2(a). -/
theorem cor_3_4 (pPlus Λp : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus : ℝ) (V : Plane → ℝ) (V₀ V₁ lam : ℝ)
          (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        ContDiffOn ℝ ∞ V Ω → (∀ x ∈ Ω, |V x| ≤ V₀) → (∀ x ∈ Ω, ‖fderiv ℝ V x‖ ≤ V₁) →
        ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * (lam - V x) * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt (|lam| + 1 + V₀ + V₁) +
            C * ℓ₀ * (1 + growth u c ℓ₀))) ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus lam : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        0 < lam → ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * lam * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt lam + C * ℓ₀ * (1 + growth u c ℓ₀))) := by
  sorry

/-- Lemma 3.1, the tilt inequality (3.3): `N(Q) ≤ m(Q, b) + (R + 1)|b|` for `k > 0`, for a square of side `s`
with `D_{Rs}(c)` compactly inside `Ω` and `u` smooth on `Ω`. The first part of Lemma 3.1 (local
nonvanishing, by unique continuation) is not stated as a theorem of its own; here the quotients of
(3.2) are Lean's total ones (`x / 0 = 0`, `log 0 = 0`), so no positivity hypothesis on the inner
norm is needed. -/
theorem lemma_3_1_eq_3_3 (Ω : Set Plane) (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ) (b : Plane)
    (hk : 0 < k) (hs : 0 < s) (hΩ : closedBall c (diskRatio * s) ⊆ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) :
    freq k u c s ≤ normTilted k u c s b + (diskRatio + 1) * ‖b‖ := by
  sorry

/-- Lemma 3.1, nonnegativity: `E(Q, b) ≥ 0`, for a square of side `s` with `D_{Rs}(c)` compactly
inside `Ω` and `u` smooth on `Ω` (Lean's total quotients, as for (3.3)). -/
theorem lemma_3_1_nonneg (Ω : Set Plane) (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ) (b : Plane)
    (hs : 0 < s) (hΩ : closedBall c (diskRatio * s) ⊆ Ω) (hu : ContDiffOn ℝ ∞ u Ω) :
    0 ≤ tiltedGrowth k u c s b := by
  sorry

end YauNodal

end

end
