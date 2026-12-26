-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Defs
public import YauNodal.Surface.BarrierHarnack

/-!
# Solutions in the interior of `M`: the equation in isothermal charts and the Harnack inequality

`InnerSol M ev v`: `v` is continuous on `M`, smooth in the interior, and `-Δ v = λ v` there.
* `harnack_surface`: for `|v| ≤ 1`, `1 - v a ≤ 4 (1 - v b) + C λ` near an interior point, with `C`
  independent of `v` and `λ`.
* `zero_near`: if `v ≥ 0` has an interior zero, then `v = 0` near it.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Metric
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal OAI.SharpNodal.Carleman OAI.SharpNodal.Profiles OAI.SharpNodal.Geometry

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

lemma coordPartial_const_mul (c : ℝ) (f : Plane → ℝ) (i : Fin 2) :
    coordPartial (fun y => c * f y) i = fun y => c * coordPartial f i y := by
  funext y
  have h : fderiv ℝ (fun y => c * f y) y = c • fderiv ℝ f y :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) y
  unfold coordPartial
  rw [h]
  simp

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] in
/-- The Laplacian of a multiple, without any smoothness. -/
lemma laplaceBeltrami_mul_const (u : S → ℝ) (c : ℝ) (x : S) :
    laplaceBeltrami (fun z => c * u z) x = c * laplaceBeltrami u x := by
  have h : ((fun z => c * u z) ∘ (chartAt Plane x).symm) =
      fun y => c * (u ∘ (chartAt Plane x).symm) y := rfl
  have h2 : ∀ i : Fin 2, (fun y => coordinateDensity x y * ∑ j : Fin 2,
      ((coordinateMetric x y)⁻¹ i j) *
        (c * coordPartial (u ∘ (chartAt Plane x).symm) j y)) =
      fun y => c * (coordinateDensity x y * ∑ j : Fin 2, ((coordinateMetric x y)⁻¹ i j) *
        coordPartial (u ∘ (chartAt Plane x).symm) j y) := by
    intro i
    funext y
    simp only [Fin.sum_univ_two]
    ring
  unfold laplaceBeltrami
  rw [h]
  simp only [coordPartial_const_mul, h2]
  rw [← Finset.mul_sum]
  ring

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] in
/-- The Laplacian at `x` depends only on the function near `x`. -/
lemma laplaceBeltrami_congr {u v : S → ℝ} {x : S} (h : u =ᶠ[𝓝 x] v) :
    laplaceBeltrami u x = laplaceBeltrami v x := by
  have hx : (chartAt Plane x) x ∈ (chartAt Plane x).target :=
    (chartAt Plane x).map_source (mem_chart_source Plane x)
  have hc : Filter.Tendsto (chartAt Plane x).symm (𝓝 (chartAt Plane x x)) (𝓝 x) := by
    have := (chartAt Plane x).symm.continuousAt hx
    rwa [ContinuousAt, (chartAt Plane x).left_inv (mem_chart_source Plane x)] at this
  have h1 : u ∘ (chartAt Plane x).symm =ᶠ[𝓝 (chartAt Plane x x)] v ∘ (chartAt Plane x).symm :=
    hc.eventually h
  have h2 : ∀ i : Fin 2, (fun y => coordinateDensity x y * ∑ j : Fin 2,
      ((coordinateMetric x y)⁻¹ i j) * coordPartial (u ∘ (chartAt Plane x).symm) j y)
      =ᶠ[𝓝 (chartAt Plane x x)] (fun y => coordinateDensity x y * ∑ j : Fin 2,
      ((coordinateMetric x y)⁻¹ i j) * coordPartial (v ∘ (chartAt Plane x).symm) j y) := by
    intro i
    filter_upwards [h1.eventuallyEq_nhds] with y hy
    simp only [partial_germ hy]
  unfold laplaceBeltrami
  congr 1
  exact Finset.sum_congr rfl fun i _ => partial_germ (h2 i) i

omit [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
/-- A function that is smooth on an open set agrees near each of its points with a smooth one. -/
lemma exists_smooth_near {U : Set S} (hU : IsOpen U) {u : S → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U) {x : S} (hx : x ∈ U) :
    ∃ v : S → ℝ, ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ v ∧ v =ᶠ[𝓝 x] u := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Plane)) x).mem_iff.1
    (hU.mem_nhds hx)
  refine ⟨fun y => f y • u y, ?_, ?_⟩
  · refine contMDiff_of_tsupport fun y hy => ?_
    have hyU : y ∈ U := hf (tsupport_smul_subset_left _ _ hy)
    exact f.contMDiffAt.smul ((hu y hyU).contMDiffAt (hU.mem_nhds hyU))
  · filter_upwards [f.eventuallyEq_one] with y hy
    simp only [hy, Pi.one_apply, one_smul]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

/-- The Laplacian in an isothermal chart, for a function that is smooth on an open set only. -/
lemma laplace_local {e : OpenPartialHomeomorph S Plane} (he : IsConformal e) {U : Set S}
    (hU : IsOpen U) {u : S → ℝ} (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U) {y : Plane}
    (hy : y ∈ e.target) (hyU : e.symm y ∈ U) :
    euclideanLaplacian (u ∘ e.symm) y = conformalFactor e y * laplaceBeltrami u (e.symm y) := by
  obtain ⟨v, hv, hvu⟩ := exists_smooth_near hU hu hyU
  have h1 : v ∘ e.symm =ᶠ[𝓝 y] u ∘ e.symm := (e.symm.continuousAt hy).eventually hvu
  rw [← laplaceBeltrami_congr hvu, he.laplace hv hy, laplacian_germ h1,
    mul_div_cancel₀ _ (he.factor hy).1.ne']

/-- A disk in an isothermal chart around an interior point, with a smooth extension of every
function that is smooth in the interior. -/
lemma exists_disk {M : Set S} {y : S} (hy : y ∈ interior M) :
    ∃ (e : OpenPartialHomeomorph S Plane) (ρ P : ℝ), 0 < ρ ∧ 0 < P ∧ y ∈ e.source ∧
      (∀ x ∈ ball (e y) (3 * ρ), x ∈ e.target ∧ e.symm x ∈ interior M ∧
        0 < conformalFactor e x ∧ conformalFactor e x ≤ P) ∧
      ∀ v : S → ℝ, ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ v (interior M) → ∃ F : Plane → ℝ, Smooth F ∧
        ∀ x ∈ ball (e y) (3 * ρ), F x = v (e.symm x) ∧
          euclideanLaplacian F x = conformalFactor e x * laplaceBeltrami v (e.symm x) := by
  obtain ⟨e, hye, he⟩ := exists_isothermal_chart y
  have hΩ : IsOpen (e.target ∩ e.symm ⁻¹' interior M) := e.symm.isOpen_inter_preimage isOpen_interior
  have hyΩ : e y ∈ e.target ∩ e.symm ⁻¹' interior M :=
    ⟨e.map_source hye, by rw [mem_preimage, e.left_inv hye]; exact hy⟩
  obtain ⟨d, hd, hdΩ⟩ := Metric.isOpen_iff.1 hΩ _ hyΩ
  have hsub : closedBall (e y) (d / 2) ⊆ e.target ∩ e.symm ⁻¹' interior M :=
    (closedBall_subset_ball (by linarith)).trans hdΩ
  obtain ⟨P, hP⟩ := (isCompact_closedBall (e y) (d / 2)).exists_bound_of_continuousOn
    (he.factor_smooth.continuousOn.mono fun x hx => (hsub hx).1)
  let χ : ContDiffBump (e y) := ⟨d / 4, d / 2, by linarith, by linarith⟩
  have hball : ball (e y) (3 * (d / 12)) ⊆ closedBall (e y) (d / 4) := by
    rw [show 3 * (d / 12) = d / 4 by ring]
    exact ball_subset_closedBall
  have hball2 : ball (e y) (3 * (d / 12)) ⊆ closedBall (e y) (d / 2) :=
    hball.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨e, d / 12, |P| + 1, by positivity, by positivity, hye, ?_, ?_⟩
  · intro x hx
    have h1 := hsub (hball2 hx)
    refine ⟨h1.1, h1.2, (he.factor h1.1).1, ?_⟩
    have h2 := (le_abs_self _).trans (hP x (hball2 hx))
    linarith [le_abs_self P]
  · intro v hv
    have hvs : ContDiffOn ℝ ∞ (v ∘ e.symm) (e.target ∩ e.symm ⁻¹' interior M) :=
      (hv.comp (he.1.2.mono inter_subset_left) fun x hx => hx.2).contDiffOn
    have hF := smooth_mul_of_support hΩ χ.contDiff hvs (by
      rw [χ.tsupport_eq]
      exact hsub)
    have hEq : ∀ x ∈ ball (e y) (3 * (d / 12)), χ x * (v ∘ e.symm) x = (v ∘ e.symm) x := by
      intro x hx
      rw [χ.one_of_mem_closedBall (hball hx), one_mul]
    refine ⟨fun x => χ x * (v ∘ e.symm) x, hF, fun x hx => ⟨hEq x hx, ?_⟩⟩
    have h1 := hsub (hball2 hx)
    have h2 : (fun x => χ x * (v ∘ e.symm) x) =ᶠ[𝓝 x] v ∘ e.symm := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz using hEq z hz
    rw [laplacian_germ h2, laplace_local he isOpen_interior hv h1.1 h1.2]

/-- Solutions of `-Δ v = λ v` in the interior of `M`, continuous on `M`. -/
structure InnerSol (M : Set S) (ev : ℝ) (v : S → ℝ) : Prop where
  cont : ContinuousOn v M
  smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ v (interior M)
  equation : ∀ x ∈ interior M, laplaceBeltrami v x = -(ev * v x)

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
  (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
/-- Multiples of eigenfunctions with `V = 0`. -/
lemma IsEigenfunction.innerSol {M : Set S} {α : S → ENNReal} {σ τ : S → ℝ} {ev : ℝ} {u : S → ℝ}
    (hu : IsEigenfunction M 0 α σ τ ev u) (c : ℝ) : InnerSol M ev (fun x => c * u x) where
  cont := continuousOn_const.mul hu.contMDiffOn.continuousOn
  smooth := contMDiffOn_const.mul hu.smooth
  equation x hx := by
    have h := hu.equation x hx
    rw [laplaceBeltrami_mul_const]
    simp only [Pi.zero_apply, zero_mul, add_zero] at h
    linear_combination -c * h

/-- The Harnack inequality for `1 - v` near an interior point. -/
theorem harnack_surface {M : Set S} {y : S} (hy : y ∈ interior M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ball y r ⊆ interior M ∧ ∀ (ev : ℝ) (v : S → ℝ), 0 < ev →
      InnerSol M ev v → (∀ x ∈ M, |v x| ≤ 1) →
        ∀ a ∈ ball y r, ∀ b ∈ ball y r, 1 - v a ≤ 4 * (1 - v b) + C * ev := by
  obtain ⟨e, ρ, P, hρ, hP, hye, hdisk, hext⟩ := exists_disk hy
  have hnhds : e.source ∩ e ⁻¹' ball (e y) (ρ / 2) ∩ interior M ∈ 𝓝 y :=
    Filter.inter_mem (Filter.inter_mem (e.open_source.mem_nhds hye)
      ((e.continuousAt hye).preimage_mem_nhds (ball_mem_nhds _ (by linarith))))
      (isOpen_interior.mem_nhds hy)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨r, 12 * P * ρ ^ 2, hr, by positivity, fun x hx => (hrsub hx).2, ?_⟩
  intro ev v hev hv hv1 a ha b hb
  obtain ⟨G, hG, hGv⟩ := hext v hv.smooth
  have hnG : Smooth fun x => (-1) * G x := contDiff_const.mul hG
  have hF : Smooth fun x => (-1) * G x + 1 := hnG.add contDiff_const
  have hbound : ∀ x ∈ ball (e y) (3 * ρ), |G x| ≤ 1 := by
    intro x hx
    rw [(hGv x hx).1]
    exact hv1 _ (interior_subset (hdisk x hx).2.1)
  have hkey := harnack_disk hF (y₀ := e y) (κ := P * ev) hρ (by positivity)
    (fun x hx => by linarith [(abs_le.1 (hbound x hx)).2])
    (fun x hx => by linarith [(abs_le.1 (hbound x hx)).1])
    (fun x hx => by
      obtain ⟨-, h1, h2, h3⟩ := hdisk x hx
      have h4 : euclideanLaplacian (fun x => (-1) * G x + 1) x =
          conformalFactor e x * (ev * v (e.symm x)) := by
        rw [laplacian_add hnG contDiff_const, laplacian_const_mul hG, laplacian_const]
        simp only [(hGv x hx).2, hv.equation _ h1]
        ring
      rw [h4, abs_mul, abs_mul, abs_of_pos h2, abs_of_pos hev]
      have h5 := hv1 _ (interior_subset h1)
      calc conformalFactor e x * (ev * |v (e.symm x)|) ≤ P * (ev * 1) := by gcongr
        _ = P * ev := by ring)
    (hrsub ha).1.2 (hrsub hb).1.2
  have hea : e a ∈ ball (e y) (3 * ρ) := ball_subset_ball (by linarith) (hrsub ha).1.2
  have heb : e b ∈ ball (e y) (3 * ρ) := ball_subset_ball (by linarith) (hrsub hb).1.2
  have hGa := (hGv _ hea).1
  have hGb := (hGv _ heb).1
  rw [e.left_inv (hrsub ha).1.1] at hGa
  rw [e.left_inv (hrsub hb).1.1] at hGb
  simp only [hGa, hGb] at hkey
  linarith

/-- A solution `v ≥ 0` with `λ > 0` is zero near an interior zero. -/
theorem zero_near {M : Set S} {y : S} (hy : y ∈ interior M) {ev : ℝ} (hev : 0 < ev) {v : S → ℝ}
    (hv : InnerSol M ev v) (hpos : ∀ x ∈ M, 0 ≤ v x) (hzero : v y = 0) : ∀ᶠ x in 𝓝 y, v x = 0 := by
  obtain ⟨e, ρ, P, hρ, hP, hye, hdisk, hext⟩ := exists_disk hy
  obtain ⟨G, hG, hGv⟩ := hext v hv.smooth
  have hGy : G (e y) = 0 := by
    rw [(hGv _ (mem_ball_self (by linarith))).1, e.left_inv hye, hzero]
  have hz := zero_disk hG (a := e y) (by linarith : 0 < 3 * ρ)
    (fun x hx => by
      obtain ⟨-, h1, h2, -⟩ := hdisk x hx
      rw [(hGv x hx).2, hv.equation _ h1]
      have := mul_nonneg h2.le (mul_nonneg hev.le (hpos _ (interior_subset h1)))
      linarith)
    (fun x hx => by
      rw [(hGv x hx).1]
      exact hpos _ (interior_subset (hdisk x hx).2.1)) hGy
  filter_upwards [e.open_source.mem_nhds hye,
    (e.continuousAt hye).preimage_mem_nhds (ball_mem_nhds _ (by linarith : 0 < 3 * ρ))] with x hx hx'
  have := hz _ hx'
  rwa [(hGv _ hx').1, e.left_inv hx] at this

end YauNodal.Surface
