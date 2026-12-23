-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.ThreeBallBdry
public import YauNodal.Surface.ThreeBallInner

/-!
# Three balls at every point of the surface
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

/-- Three balls near every point of `M`. -/
theorem three_ball (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) (x₀ : S) (hx₀ : x₀ ∈ M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ, 0 < ρ → ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ ≤ 1 ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ), ConstOnBoundaryComponents M α →
        IsEigenfunction M V α σ τ ev u → ∀ y ∈ M, dist y x₀ < r₀ →
          areaL2 u (Metric.ball y r₀ ∩ M) ≤ Real.exp (C * (1 + Real.sqrt (max ev 0))) *
            areaL2 u (Metric.ball y ρ ∩ M) ^ ϑ * areaL2 u M ^ (1 - ϑ) := by
  by_cases h : x₀ ∈ interior M
  · exact three_ball_inner M hM V hV σ τ hσ hσ0 hτ x₀ h
  · exact three_ball_boundary M hM V hV σ τ hσ hσ0 hτ x₀
      ⟨subset_closure hx₀, h⟩

end YauNodal.Surface
