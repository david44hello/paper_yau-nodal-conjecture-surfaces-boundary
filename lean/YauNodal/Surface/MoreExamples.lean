-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Statements
import all YauNodal.Surface.Example
public import YauNodal.Surface.Example

/-!
# More examples on the unit disk

* `disk_potential_isEigenfunction`: on the closed unit disk `u(x) = x₀ (3 - |x|²)` solves
  `-Δu + V u = 0` with `V(x) = -8 / (3 - |x|²)` and the Neumann condition, and it has zeros inside.
  So the hypotheses of Theorem 1.4(a) can hold together with a potential that is not constant.
* `disk_potential_length`: Theorem 1.4(a) applied to this eigenfunction.
* `disk_length`: Theorem 1.4(b) applied to the disk and the function `x₀` of `Example.lean`.
-/

@[expose] public section

open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (laplaceBeltrami coordPartial coordinateMetric coordinateDensity)

/-- The function `x₀ (3 - |x|²)`. -/
def cubic (x : OAI.SharpNodal.Plane) : ℝ := x 0 * (3 - ‖x‖ ^ 2)

/-- The potential `-8 / (3 - |x|²)`. -/
def cubicPotential (x : OAI.SharpNodal.Plane) : ℝ := -8 / (3 - ‖x‖ ^ 2)

private lemma cubic_eq : cubic = fun x => x 0 * (3 - (x 0 ^ 2 + x 1 ^ 2)) := by
  ext x
  rw [cubic, plane_norm_sq]

private lemma laplaceBeltrami_plane (u : OAI.SharpNodal.Plane → ℝ) (x : OAI.SharpNodal.Plane) :
    laplaceBeltrami u x = ∑ i : Fin 2, coordPartial (fun y => coordPartial u i y) i x := by
  have hm : ∀ y, coordinateMetric x y = 1 := by
    intro y
    rw [coordinateMetric_plane x y]
    ext i j
    simp [Matrix.one_apply, EuclideanSpace.inner_single_left]
  have hd : ∀ y, coordinateDensity x y = 1 := by
    intro y
    simp [coordinateDensity, hm]
  unfold laplaceBeltrami
  simp only [hd, hm, inv_one, one_mul, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rfl

private lemma hasFDerivAt_coord (i : Fin 2) (y : OAI.SharpNodal.Plane) :
    HasFDerivAt (fun z : OAI.SharpNodal.Plane => z i)
      (EuclideanSpace.proj i : OAI.SharpNodal.Plane →L[ℝ] ℝ) y :=
  (EuclideanSpace.proj i : OAI.SharpNodal.Plane →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_cubic (y : OAI.SharpNodal.Plane) :
    HasFDerivAt cubic ((3 - 3 * y 0 ^ 2 - y 1 ^ 2) • (EuclideanSpace.proj 0 : OAI.SharpNodal.Plane →L[ℝ] ℝ) +
      (-2 * y 0 * y 1) • (EuclideanSpace.proj 1 : OAI.SharpNodal.Plane →L[ℝ] ℝ)) y := by
  rw [cubic_eq]
  have h := (hasFDerivAt_coord 0 y).mul
    ((((hasFDerivAt_coord 0 y).pow 2).add ((hasFDerivAt_coord 1 y).pow 2)).const_sub 3)
  refine h.congr_fderiv ?_
  ext z
  simp
  ring

private lemma coordPartial_cubic (y : OAI.SharpNodal.Plane) :
    coordPartial cubic 0 y = 3 - 3 * y 0 ^ 2 - y 1 ^ 2 ∧ coordPartial cubic 1 y = -2 * y 0 * y 1 := by
  constructor <;> simp [coordPartial, (hasFDerivAt_cubic y).fderiv]

private lemma laplaceBeltrami_cubic (x : OAI.SharpNodal.Plane) : laplaceBeltrami cubic x = -8 * x 0 := by
  rw [laplaceBeltrami_plane, Fin.sum_univ_two]
  have h0 : (fun y => coordPartial cubic 0 y) = fun y => 3 - 3 * y 0 ^ 2 - y 1 ^ 2 :=
    funext fun y => (coordPartial_cubic y).1
  have h1 : (fun y => coordPartial cubic 1 y) = fun y => -2 * y 0 * y 1 :=
    funext fun y => (coordPartial_cubic y).2
  have d0 := ((((hasFDerivAt_coord 0 x).pow 2).const_mul 3).const_sub 3).fun_sub
    ((hasFDerivAt_coord 1 x).pow 2)
  have d1 := ((hasFDerivAt_coord 0 x).const_mul (-2)).fun_mul (hasFDerivAt_coord 1 x)
  rw [h0, h1, coordPartial, coordPartial, d0.fderiv, d1.fderiv]
  simp
  ring

private lemma contDiff_cubic : ContDiff ℝ ∞ cubic := by
  rw [cubic_eq]
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun z : OAI.SharpNodal.Plane => z i := fun i =>
    (EuclideanSpace.proj i : OAI.SharpNodal.Plane →L[ℝ] ℝ).contDiff
  exact (h 0).mul (contDiff_const.sub (((h 0).pow 2).add ((h 1).pow 2)))

/-- The potential is smooth on the disk. -/
theorem disk_potential_smooth : ContMDiffOn 𝓘(ℝ, OAI.SharpNodal.Plane) 𝓘(ℝ) ∞ cubicPotential
    (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) := by
  refine ContDiffOn.contMDiffOn ?_
  refine contDiffOn_const.div (contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  nlinarith [norm_nonneg x]

/-- `x₀ (3 - |x|²)` is an eigenfunction on the closed unit disk with the potential
`-8 / (3 - |x|²)`, the Neumann condition and `λ = 0`. -/
theorem disk_potential_isEigenfunction :
    IsEigenfunction (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) cubicPotential 0 1 0 0 cubic := by
  refine
    { contMDiffOn := (contDiff_cubic.contMDiff.of_le (by simp)).contMDiffOn
      smooth := contDiff_cubic.contMDiff.contMDiffOn
      equation := ?_
      dirichlet := fun _ _ h => absurd h (by simp)
      robin := ?_
      nontrivial := ⟨e0, by simp [Metric.mem_closedBall, dist_zero_right, norm_e0], ?_⟩ }
  · intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using interior_subset hx
    have h3 : (3 : ℝ) - ‖x‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
    rw [laplaceBeltrami_cubic, cubicPotential, cubic]
    field_simp
    ring
  · intro x hx _ ν hν
    have hx1 : ‖x‖ = 1 := disk_frontier_norm hx
    have hmem : x ∈ Metric.closedBall (0 : OAI.SharpNodal.Plane) 1 := by simp [hx1]
    have hud : UniqueDiffWithinAt ℝ (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) x :=
      uniqueDiffOn_convex (convex_closedBall (0 : OAI.SharpNodal.Plane) 1)
        ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
          (Metric.mem_ball_self zero_lt_one)⟩ x hmem
    have hfd := (hasFDerivAt_cubic x).hasFDerivWithinAt.fderivWithin hud
    have hν' : NormedSpace.fromTangentSpace x ν = x := disk_outwardNormal_eq hx1 hν
    have hdir : directional (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) cubic x ν =
        fderivWithin ℝ cubic (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) x
          (NormedSpace.fromTangentSpace x ν) := by
      change NormedSpace.fromTangentSpace (cubic x) (mfderivWithin 𝓘(ℝ, OAI.SharpNodal.Plane) 𝓘(ℝ)
        cubic (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) x ν) = _
      rw [mfderivWithin_eq_fderivWithin]
      simp
    have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← plane_norm_sq, hx1, one_pow]
    rw [hdir, hν', hfd]
    simp
    linear_combination (-3 * x 0) * hsq
  · simp [cubic, e0_apply_0, norm_e0]
    norm_num

/-- This eigenfunction has a zero inside the disk. -/
theorem disk_potential_nodal_nonempty :
    ∃ x ∈ interior (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1), cubic x = 0 :=
  ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    (Metric.mem_ball_self zero_lt_one), by simp [cubic]⟩

/-- Theorem 1.4(a) applied to the closed unit disk, the potential `-8 / (3 - |x|²)`, `σ = 1`,
`α = 0` and `u = x₀ (3 - |x|²)`. -/
theorem disk_potential_length : ∃ C : ℝ, 0 < C ∧
    nodalLength (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) cubic ≤
      ENNReal.ofReal (C * (1 + Real.sqrt (max 0 0))) := by
  obtain ⟨C, hC, h⟩ := thm_1_4_a (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) disk_isC11Domain
    cubicPotential disk_potential_smooth 1 ⟨0, (LipschitzWith.const (1 : ℝ)).lipschitzOnWith⟩
    (fun _ _ => one_pos)
  exact ⟨C, hC, h 0 0 cubic (fun _ _ _ _ => rfl) disk_potential_isEigenfunction⟩

/-- Theorem 1.4(b) applied to the closed unit disk, `V = 0`, `τ = -1` and `u = x₀`. -/
theorem disk_length : ∃ C : ℝ, 0 < C ∧
    nodalLength (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) (fun x => x 0) ≤
      ENNReal.ofReal (C * (1 + Real.sqrt (max 0 0))) := by
  obtain ⟨C, hC, h⟩ := thm_1_4_b (Metric.closedBall (0 : OAI.SharpNodal.Plane) 1) disk_isC11Domain
    0 contMDiffOn_const (-1) ⟨0, (LipschitzWith.const (-1 : ℝ)).lipschitzOnWith⟩
  exact ⟨C, hC, h ∅ (by simp) 0 _ (by rw [Set.indicator_empty]; exact disk_isEigenfunction)⟩

end YauNodal.Surface
