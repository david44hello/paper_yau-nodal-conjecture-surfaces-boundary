-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.BdryChartProof

/-!
# Straightened coordinates for `V = 0`, `τ = 0`

The construction of `exists_bdryChart` gives `θ = 1` and `q = 0` when `V = 0` and `τ = 0`.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane)
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

/-- For `τ = 0` the gauge function can be taken zero. -/
def Setup.flat {M : Set S} {x₀ : S} (s : Setup M (0 : S → ℝ) x₀) : Setup M (0 : S → ℝ) x₀ where
  e := s.e
  f := s.f
  x₁ := s.x₁
  φ₀ := s.φ₀
  φ₁ := s.φ₁
  ψ := fun _ => 0
  gc := s.gc
  mem := s.mem
  base := s.base
  col := { s.col with
    c1ψ := contDiff_const
    lipψ := ⟨0, by simpa using LipschitzWith.const (0 : E2 →L[ℝ] ℝ)⟩
    c2ψ := fun _ _ => contDiffAt_const
    valψ := fun _ => rfl
    dxψ := fun _ => by simp [pd]
    dsψ := Filter.Eventually.of_forall fun _ => by simp [pd] }

/-- `exists_bdryChart` for `V = 0` and `τ = 0`, with `θ = 1` and `q = 0`. -/
theorem exists_bdryChart_one (M : Set S) (hM : IsC11Domain M) (σ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (x₀ : S) (hx₀ : x₀ ∈ frontier M) :
    ∃ B : BdryChart M 0 σ 0, B.Φ 0 = x₀ ∧ (∀ z ∈ halfBox B.R, B.θ z = 1 ∧ B.q z = 0) ∧
      ∀ ρ, 0 < ρ → ρ ≤ B.R → ∃ ε > 0, Metric.ball x₀ ε ∩ M ⊆ B.Φ '' (halfBox ρ) := by
  have hτ : ∃ L, LipschitzOnWith L (0 : S → ℝ) (frontier M) :=
    ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  have hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ (0 : S → ℝ) M := contMDiffOn_const
  obtain ⟨s⟩ := exists_setup hM hτ hx₀
  obtain ⟨B, h0, hθ, hq, hB⟩ :=
    exists_bdryChart_of_setup M hM 0 hV σ 0 hσ hσ0 x₀ hx₀ s.flat
  refine ⟨B, h0, fun z _ => ⟨?_, ?_⟩, hB⟩
  · rw [hθ]
    simp [Setup.flat]
  · rw [hq]
    have hflux : gaugeFlux (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1) s.φ₀ s.φ₁ (fun _ => 0) =
        fun _ => 0 := by
      funext w i
      fin_cases i <;> simp [gaugeFlux, pd]
    simp [Setup.q, Setup.flat, coefQ, hflux, dvg2, pd]

end YauNodal.Surface
