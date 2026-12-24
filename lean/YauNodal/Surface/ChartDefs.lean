-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Defs
public import YauNodal.Boundary.Model

/-!
# Straightened coordinates at the boundary, and the statements that lead to the main theorem

`BdryChart` is a map `Φ(x, s)` from a half box to the surface, bi-Lipschitz, with `s = 0` on the
boundary and `s > 0` inside, together with coefficients that do not depend on the eigenfunction.
In these coordinates `W = θ · (u ∘ Φ)` solves a divergence form equation with a Dirichlet or Robin
condition whose coefficient is `α b` with `b > 0`; the factor `θ` removes the term with `τ`.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

/-- The closed half box `|x| < R`, `0 ≤ s < R`. -/
def halfBox (R : ℝ) : Set E2 := {z ∈ box R | 0 ≤ z 1}

/-- Straightened coordinates near a boundary piece of `M`, for given `V`, `σ`, `τ`. -/
structure BdryChart (M : Set S) (V σ τ : S → ℝ) where
  R : ℝ
  lam : ℝ
  Lam : ℝ
  C₀ : ℝ
  K : ℝ
  Φ : E2 → S
  a : E2 → Matrix (Fin 2) (Fin 2) ℝ
  d : E2 → ℝ
  q : E2 → ℝ
  b : ℝ → ℝ
  θ : E2 → ℝ
  R_pos : 0 < R
  lam_pos : 0 < lam
  lam_le : lam ≤ Lam
  C₀_pos : 0 < C₀
  K_one : 1 ≤ K
  inside : ∀ z ∈ halfBox R, 0 < z 1 → Φ z ∈ interior M
  onBoundary : ∀ z ∈ halfBox R, z 1 = 0 → Φ z ∈ frontier M
  bilip : ∀ z ∈ halfBox R, ∀ z' ∈ halfBox R,
    dist (Φ z) (Φ z') ≤ K * ‖z - z'‖ ∧ ‖z - z'‖ ≤ K * dist (Φ z) (Φ z')
  factor : ∀ z ∈ halfBox R, K⁻¹ ≤ θ z ∧ θ z ≤ K
  symm : ∀ z ∈ halfBox R, (a z).transpose = a z
  lower : ∀ z ∈ halfBox R, ∀ ξ : E2, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a z).mulVec ξ
  upper : ∀ z ∈ halfBox R, ∀ ξ : E2, ξ ⬝ᵥ (a z).mulVec ξ ≤ Lam * (ξ ⬝ᵥ ξ)
  d_lower : ∀ z ∈ halfBox R, lam ≤ d z
  d_upper : ∀ z ∈ halfBox R, d z ≤ Lam
  block : ∀ z ∈ halfBox R, z 1 = 0 → a z 0 1 = 0
  cont_a : ∀ i j, ContinuousOn (fun z => a z i j) (halfBox R)
  cont_d : ContinuousOn d (halfBox R)
  diff_a : ∀ z ∈ halfBox R, 0 < z 1 → ∀ i j, DifferentiableAt ℝ (fun z => a z i j) z
  diff_d : ∀ z ∈ halfBox R, 0 < z 1 → DifferentiableAt ℝ d z
  bound_da : ∀ z ∈ halfBox R, 0 < z 1 → ∀ i j l,
    |fderiv ℝ (fun z => a z i j) z (Pi.single l 1)| ≤ C₀
  bound_dd : ∀ z ∈ halfBox R, 0 < z 1 → ∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ C₀
  bound_q : ∀ z ∈ halfBox R, |q z| ≤ C₀
  b_lower : ∀ x, |x| < R → lam ≤ b x
  b_upper : ∀ x, |x| < R → b x ≤ Lam
  b_lip : ∀ x x', |x| < R → |x'| < R → |b x - b x'| ≤ C₀ * |x - x'|
  /-- Every eigenfunction becomes a solution `W = θ · (u ∘ Φ)` of the model equation
  `div (a ∇W) + λ d W = q W`, with the boundary condition of the model. -/
  model : ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ), ConstOnBoundaryComponents M α →
    IsEigenfunction M V α σ τ ev u → ∃ G : E2 → E2,
      ContinuousOn (fun z => θ z * u (Φ z)) (halfBox R) ∧ ContinuousOn G (halfBox R) ∧
      (∀ z ∈ halfBox R, 0 < z 1 → DifferentiableAt ℝ (fun z => θ z * u (Φ z)) z ∧
        ∀ i, fderiv ℝ (fun z => θ z * u (Φ z)) z (Pi.single i 1) = G z i) ∧
      (∀ x, |x| < R → HasDerivAt (fun x => θ ![x, 0] * u (Φ ![x, 0])) (G ![x, 0] 0) x) ∧
      (∀ z ∈ halfBox R, 0 < z 1 → DifferentiableAt ℝ G z) ∧
      (∀ z ∈ halfBox R, 0 < z 1 → dvg2 (fun z => (a z).mulVec (G z)) z +
        ev * d z * (θ z * u (Φ z)) = q z * (θ z * u (Φ z))) ∧
      ((∀ x, |x| < R → u (Φ ![x, 0]) = 0) ∨
        ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |x| < R → ((a ![x, 0]).mulVec (G ![x, 0])) 1 =
          A * b x * (θ ![x, 0] * u (Φ ![x, 0])))

end YauNodal.Surface
