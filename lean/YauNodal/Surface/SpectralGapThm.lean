-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.SpectralGap

/-!
# Positive lower bound of the eigenvalue when there is an interior zero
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

/-- When `V = 0` and `τ = 0`, an eigenfunction with an interior zero has `λ ≥ c > 0`. -/
theorem spectral_gap (M : Set S) (hM : IsC11Domain M) (σ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ ev : ℝ, 0 < ev → ∀ (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M 0 α σ 0 ev u →
        (∃ x ∈ interior M, u x = 0) → c ≤ ev :=
  spectral_gap_proved M hM σ hσ hσ0

end YauNodal.Surface
