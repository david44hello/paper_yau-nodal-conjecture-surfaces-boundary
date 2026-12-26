-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Defs
public import YauNodal.Boundary.Model

/-!
# Isothermal coordinates on a disk with uniform constants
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

open Laplacian in
/-- Isothermal coordinates `e` on a closed disk around `x₀`; the metric is `p |dy|²`. -/
structure InteriorChart (x₀ : S) where
  e : OpenPartialHomeomorph S Plane
  r : ℝ
  L : ℝ
  p : Plane → ℝ
  r_pos : 0 < r
  r_le : r ≤ 1
  L_one : 1 ≤ L
  mem : x₀ ∈ e.source
  disk : Metric.closedBall (e x₀) r ⊆ e.target
  smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ e e.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ e.symm e.target
  bilip : ∀ z ∈ Metric.closedBall (e x₀) r, ∀ z' ∈ Metric.closedBall (e x₀) r,
    dist (e.symm z) (e.symm z') ≤ L * ‖z - z'‖ ∧ ‖z - z'‖ ≤ L * dist (e.symm z) (e.symm z')
  deriv_symm : ∀ z ∈ Metric.closedBall (e x₀) r, ∀ v : Plane,
    ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) z v‖ ≤ L * ‖v‖
  p_smooth : ContDiffOn ℝ ∞ p e.target
  p_lower : ∀ z ∈ Metric.closedBall (e x₀) r, L⁻¹ ≤ p z
  p_upper : ∀ z ∈ Metric.closedBall (e x₀) r, p z ≤ L
  p_grad : ∀ z ∈ Metric.closedBall (e x₀) r, ‖fderiv ℝ p z‖ ≤ L
  near : Metric.ball x₀ (r / L) ⊆ e.symm '' Metric.ball (e x₀) r
  laplace : ∀ (U : Set S) (u : S → ℝ), IsOpen U → ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U →
    ∀ z ∈ e.target, e.symm z ∈ U →
      Δ (u ∘ e.symm) z = p z * laplaceBeltrami u (e.symm z)

end YauNodal.Surface
