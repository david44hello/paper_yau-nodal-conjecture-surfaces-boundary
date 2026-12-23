-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.ChartDefs
public import YauNodal.Surface.ChartLip

/-!
# A `C^{1,1}` domain in the chart that shows it as a graph

`GraphChart M e f`: in the smooth chart `e` the set `M` is `{f(y₀) ≤ y₁}`. Then points of the graph
are in the frontier, points above it in the interior; the outward normal comes from the metric
gradient of `f(y₀) - y₁`; derivatives of `u` along `M` are derivatives of `u ∘ e.symm` along
`side e f`.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Filter
open scoped ContDiff Topology NNReal

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane coordPartial laplaceBeltrami)
open OAI.SharpNodal.Geometry

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S]

/-- `M` is the set above the graph of `f` in the chart `e`. -/
structure GraphChart (M : Set S) (e : OpenPartialHomeomorph S Plane) (f : ℝ → ℝ) : Prop where
  smooth : ChartSmooth e
  closed : IsClosed M
  cf : ContDiff ℝ 1 f
  graph : M ∩ e.source = {y ∈ e.source | f (e y 0) ≤ e y 1}

/-- The part of the chart domain that belongs to `M`. -/
def side (e : OpenPartialHomeomorph S Plane) (f : ℝ → ℝ) : Set Plane :=
  {y | y ∈ e.target ∧ f (y 0) ≤ y 1}

lemma continuous_coord (i : Fin 2) : Continuous fun y : Plane => y i := by fun_prop

lemma continuous_pt2 : Continuous fun p : ℝ × ℝ => pt2 p.1 p.2 := by unfold pt2; fun_prop

lemma uniqueDiffOn_graph {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    UniqueDiffOn ℝ {y : Plane | f (y 0) ≤ y 1} := by
  have hH : UniqueDiffOn ℝ {y : Plane | 0 ≤ y 1} := by
    refine uniqueDiffOn_convex ?_ ⟨pt2 0 1, ?_⟩
    · intro y hy z hz s t hs ht _
      have : 0 ≤ s * y 1 + t * z 1 := add_nonneg (mul_nonneg hs hy) (mul_nonneg ht hz)
      simpa using this
    · refine mem_interior.2 ⟨{y : Plane | 0 < y 1}, fun y hy => le_of_lt (mem_setOf.1 hy),
        isOpen_lt continuous_const (continuous_coord 1), ?_⟩
      simp
  have hp : ∀ (i : Fin 2) (y : Plane), HasFDerivAt (fun y : Plane => y i)
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) y := fun i y =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
  have hQ : ∀ y : Plane, HasFDerivAt (fun y : Plane => pt2 (y 0) (y 1 + f (y 0)))
      ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1 : Plane) +
        ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) +
          deriv f (y 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.single 1 1 : Plane)) y := fun y =>
    ((hp 0 y).smul_const _).add (((hp 1 y).add
      ((hf.differentiable one_ne_zero (y 0)).hasDerivAt.comp_hasFDerivAt y (hp 0 y))).smul_const _)
  have himg : (fun y : Plane => pt2 (y 0) (y 1 + f (y 0))) '' {y : Plane | 0 ≤ y 1} =
      {y : Plane | f (y 0) ≤ y 1} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      refine ⟨pt2 (y 0) (y 1 - f (y 0)), by simpa using hy, ?_⟩
      simp only [pt2_zero, pt2_one, sub_add_cancel, pt2_eta]
  rw [← himg]
  refine hH.image (fun y _ => (hQ y).hasFDerivWithinAt) fun y _ => Function.Surjective.denseRange ?_
  intro w
  refine ⟨pt2 (w 0) (w 1 - deriv f (y 0) * w 0), ?_⟩
  ext i
  fin_cases i <;> simp

omit [ChartedSpace Plane S] in
lemma uniqueDiffOn_side {e : OpenPartialHomeomorph S Plane} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    UniqueDiffOn ℝ (side e f) := by
  have : side e f = {y : Plane | f (y 0) ≤ y 1} ∩ e.target := by
    ext y; exact and_comm
  rw [this]
  exact (uniqueDiffOn_graph hf).inter e.open_target

namespace GraphChart

variable {M : Set S} {e : OpenPartialHomeomorph S Plane} {f : ℝ → ℝ} (h : GraphChart M e f)
include h

lemma mem_iff {y : Plane} (hy : y ∈ e.target) : e.symm y ∈ M ↔ f (y 0) ≤ y 1 := by
  have h1 := congrArg (fun A : Set S => e.symm y ∈ A) h.graph
  simp only [mem_inter_iff, mem_setOf_eq, e.map_target hy, e.right_inv hy, and_true,
    true_and, eq_iff_iff] at h1
  exact h1

lemma mapsTo : MapsTo (e.symm : Plane → S) (side e f) M := fun _ hy => (h.mem_iff hy.1).2 hy.2

lemma isOpen_above : IsOpen {y : Plane | y ∈ e.target ∧ f (y 0) < y 1} :=
  e.open_target.inter (isOpen_lt (h.cf.continuous.comp (continuous_coord 0)) (continuous_coord 1))

lemma interior_of_lt {y : Plane} (hy : y ∈ e.target) (hlt : f (y 0) < y 1) :
    e.symm y ∈ interior M := by
  have h1 := e.symm.isOpen_image_of_subset_source h.isOpen_above fun _ hz => hz.1
  refine mem_interior.2 ⟨_, ?_, h1, mem_image_of_mem _ ⟨hy, hlt⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (h.mem_iff hz.1).2 hz.2.le

lemma frontier_of_eq {y : Plane} (hy : y ∈ e.target) (heq : f (y 0) = y 1) :
    e.symm y ∈ frontier M := by
  rw [h.closed.frontier_eq]
  refine ⟨(h.mem_iff hy).2 heq.le, fun hint => ?_⟩
  have h1 : Tendsto (fun t : ℝ => pt2 (y 0) (y 1 - t)) (𝓝 0) (𝓝 y) := by
    have h2 : Continuous fun t : ℝ => pt2 (y 0) (y 1 - t) :=
      continuous_pt2.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
    simpa [pt2_eta] using h2.tendsto 0
  have h3 : ∀ᶠ z in 𝓝 y, z ∈ e.target ∧ e.symm z ∈ M := by
    have k1 : ∀ᶠ z in 𝓝 y, z ∈ e.target := e.open_target.mem_nhds hy
    have k2 : ∀ᶠ z in 𝓝 y, e.symm z ∈ M :=
      (e.symm.continuousAt hy) (mem_interior_iff_mem_nhds.1 hint)
    exact k1.and k2
  have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, pt2 (y 0) (y 1 - t) ∈ e.target ∧
      e.symm (pt2 (y 0) (y 1 - t)) ∈ M := (h1.mono_left nhdsWithin_le_nhds).eventually h3
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := (h4.and self_mem_nhdsWithin).exists
  have h5 := (h.mem_iff ht1).1 ht2
  simp only [pt2_zero, pt2_one] at h5
  have : (0 : ℝ) < t := ht0
  linarith

lemma eq_of_frontier {x : S} (hx : x ∈ e.source) (hf : x ∈ frontier M) : f (e x 0) = e x 1 := by
  have hy := e.map_source hx
  have h1 : f (e x 0) ≤ e x 1 := by
    rw [← h.mem_iff hy, e.left_inv hx]
    exact h.closed.frontier_subset hf
  refine h1.eq_of_not_lt fun hlt => ?_
  have h2 := h.interior_of_lt hy hlt
  rw [e.left_inv hx] at h2
  exact (h.closed.frontier_eq ▸ hf).2 h2

lemma contDiffOn_u {u : S → ℝ} (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) 1 u M) :
    ContDiffOn ℝ 1 (u ∘ e.symm) (side e f) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hu.comp ((h.smooth.2.of_le (by simp)).mono fun _ hy => hy.1) h.mapsTo

/-- Derivatives along `M` in the chart. -/
lemma directional_symm {u : S → ℝ} (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) 1 u M) {y : Plane}
    (hy : y ∈ side e f) (v : Plane) :
    directional M u (e.symm y) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v) =
      fderivWithin ℝ (u ∘ e.symm) (side e f) y v := by
  have h1 : UniqueMDiffWithinAt 𝓘(ℝ, Plane) (side e f) y := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_side h.cf y hy
  have h2 : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y :=
    h.smooth.mdiff.mdifferentiableAt_symm hy.1
  have h3 := mfderivWithin_comp y ((hu.mdifferentiableOn one_ne_zero) _ (h.mapsTo hy))
    h2.mdifferentiableWithinAt h.mapsTo h1
  rw [mfderivWithin_eq_mfderiv h1 h2, mfderivWithin_eq_fderivWithin] at h3
  exact (congrArg (fun T : Plane →L[ℝ] ℝ => T v) h3).symm

variable [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

/-- The outward unit normal at a point of the graph. -/
lemma isOutwardNormal {y : Plane} (hy : y ∈ e.target) (heq : f (y 0) = y 1) {n : Plane}
    (h0 : n 0 = -(pullMetric (e.symm : Plane → S) y 1 1 * deriv f (y 0) +
      pullMetric (e.symm : Plane → S) y 0 1))
    (h1 : n 1 = pullMetric (e.symm : Plane → S) y 0 1 * deriv f (y 0) +
      pullMetric (e.symm : Plane → S) y 0 0)
    (hN : 0 < ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y n‖) :
    IsOutwardNormal M (e.symm y)
      (-(‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y n‖⁻¹ •
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y n)) := by
  set N := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y n with hNd
  have hp := e.map_target hy
  have hD : 0 < pullMetric (e.symm : Plane → S) y 0 0 * pullMetric (e.symm : Plane → S) y 1 1 -
      pullMetric (e.symm : Plane → S) y 0 1 ^ 2 := by
    have h3 := (h.smooth.metric_positive hy).2
    rw [Matrix.det_fin_two, pullMetric_symm _ _ 1 0] at h3
    simpa only [pow_two] using h3
  have hF : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ) 1 (fun p => f (e p 0) - e p 1) (e.symm y) := by
    have k1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) 1 (e : S → Plane) (e.symm y) :=
      (h.smooth.1.contMDiffAt (e.open_source.mem_nhds hp)).of_le (by simp)
    have k2 : ContDiff ℝ 1 fun y : Plane => f (y 0) - y 1 :=
      (h.cf.comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff).sub
        (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff
    exact k2.contMDiff.contMDiffAt.comp (e.symm y) k1
  refine ⟨?_, fun p => f (e p 0) - e p 1, hF, ?_, ?_, ?_⟩
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
  · simp only [e.right_inv hy, heq, sub_self]
  · have k0 : ∀ᶠ p in 𝓝 (e.symm y), p ∈ e.source := e.open_source.mem_nhds hp
    filter_upwards [k0] with p hps
    have k1 := congrArg (fun A : Set S => p ∈ A) h.graph
    simp only [mem_inter_iff, mem_setOf_eq, hps, and_true, true_and, eq_iff_iff] at k1
    rw [k1, sub_nonpos]
  · refine ⟨‖N‖ / (pullMetric (e.symm : Plane → S) y 0 0 * pullMetric (e.symm : Plane → S) y 1 1 -
      pullMetric (e.symm : Plane → S) y 0 1 ^ 2), div_pos hN hD, fun w => ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v : Plane,
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v = w :=
      (h.smooth.mdiff.symm.mfderiv_bijective
      (show y ∈ e.symm.source from hy)).2 w
    have hp0 : ∀ i : Fin 2, HasFDerivAt (fun y : Plane => y i)
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) y := fun i =>
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
    have k1 : HasFDerivAt (fun y : Plane => f (y 0) - y 1)
        (deriv f (y 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) -
          (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)) y :=
      ((h.cf.differentiable one_ne_zero (y 0)).hasDerivAt.comp_hasFDerivAt y (hp0 0)).sub (hp0 1)
    have k2 : ((fun p => f (e p 0) - e p 1) ∘ (e.symm : Plane → S)) =ᶠ[𝓝 y]
        fun y : Plane => f (y 0) - y 1 := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      simp only [Function.comp_apply, e.right_inv hz]
    have k3 := mfderiv_comp y (hF.mdifferentiableAt one_ne_zero)
      (h.smooth.mdiff.mdifferentiableAt_symm hy)
    rw [mfderiv_eq_fderiv, k2.fderiv_eq, k1.fderiv] at k3
    have k4 := congrArg (fun T : Plane →L[ℝ] ℝ => T v) k3
    have k5 : deriv f (y 0) * v 0 - v 1 = mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) (fun p => f (e p 0) - e p 1)
        (e.symm y) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v) := k4
    refine k5.symm.trans ?_
    rw [inner_neg_left, real_inner_smul_left, hNd, inner_mfderiv, h0, h1, ← hNd]
    have := hN.ne'
    have := hD.ne'
    field_simp
    ring

omit [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] h in
lemma side_mem_nhds (h : GraphChart M e f) {y : Plane} (hy : y ∈ e.target) (hlt : f (y 0) < y 1) :
    ∀ᶠ z in 𝓝 y, z ∈ e.target ∧ f (z 0) < z 1 ∧ side e f ∈ 𝓝 z := by
  filter_upwards [h.isOpen_above.mem_nhds ⟨hy, hlt⟩] with z hz
  exact ⟨hz.1, hz.2, mem_of_superset (h.isOpen_above.mem_nhds hz) fun w hw => ⟨hw.1, hw.2.le⟩⟩

variable [IsManifold 𝓘(ℝ, Plane) ∞ S] [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
  (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

/-- The equation in the chart, in divergence form, with all the differentiability that is needed. -/
lemma equation {u V : S → ℝ} {ev : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (interior M))
    (heq : ∀ x ∈ interior M, -laplaceBeltrami u x + V x * u x = ev * u x)
    {U₀ U₁ : Plane → ℝ}
    (hU₀ : ∀ y, U₀ y = fderivWithin ℝ (u ∘ e.symm) (side e f) y (EuclideanSpace.single 0 1))
    (hU₁ : ∀ y, U₁ y = fderivWithin ℝ (u ∘ e.symm) (side e f) y (EuclideanSpace.single 1 1))
    {a b c : Plane → ℝ} (ha : a = fun y => pullMetric (e.symm : Plane → S) y 0 0)
    (hb : b = fun y => pullMetric (e.symm : Plane → S) y 0 1)
    (hc : c = fun y => pullMetric (e.symm : Plane → S) y 1 1)
    {y : Plane} (hy : y ∈ e.target) (hlt : f (y 0) < y 1) :
    DifferentiableAt ℝ (u ∘ e.symm) y ∧ coordPartial (u ∘ e.symm) 0 y = U₀ y ∧
      coordPartial (u ∘ e.symm) 1 y = U₁ y ∧ DifferentiableAt ℝ U₀ y ∧ DifferentiableAt ℝ U₁ y ∧
      DifferentiableAt ℝ (flux0 a b c U₀ U₁) y ∧ DifferentiableAt ℝ (flux1 a b c U₀ U₁) y ∧
      coordPartial (flux0 a b c U₀ U₁) 0 y + coordPartial (flux1 a b c U₀ U₁) 1 y =
        dens a b c y * ((V (e.symm y) - ev) * (u ∘ e.symm) y) := by
  have hint := h.interior_of_lt hy hlt
  have hua : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (e.symm y) :=
    hu.contMDiffAt (isOpen_interior.mem_nhds hint)
  have hU : ContDiffAt ℝ ∞ (u ∘ e.symm) y :=
    (hua.comp y (h.smooth.2.contMDiffAt (e.open_target.mem_nhds hy))).contDiffAt
  have hev := h.side_mem_nhds hy hlt
  have e0 : U₀ =ᶠ[𝓝 y] coordPartial (u ∘ e.symm) 0 := hev.mono fun z hz => by
    rw [hU₀, fderivWithin_of_mem_nhds hz.2.2]; rfl
  have e1 : U₁ =ᶠ[𝓝 y] coordPartial (u ∘ e.symm) 1 := hev.mono fun z hz => by
    rw [hU₁, fderivWithin_of_mem_nhds hz.2.2]; rfl
  have f0 : flux0 a b c U₀ U₁ =ᶠ[𝓝 y] scalarFlux0 a b c (u ∘ e.symm) := by
    filter_upwards [e0, e1] with z h0 h1
    simp only [flux0, scalarFlux0, dens, scalarDensity, h0, h1]
  have f1 : flux1 a b c U₀ U₁ =ᶠ[𝓝 y] scalarFlux1 a b c (u ∘ e.symm) := by
    filter_upwards [e0, e1] with z h0 h1
    simp only [flux1, scalarFlux1, dens, scalarDensity, h0, h1]
  have hm := metAt_chart h.smooth hy
  have hp : 0 < a y * c y - b y ^ 2 := by rw [ha, hb, hc]; exact hm.dpos
  have hs := fun i j => (h.smooth.metric_smooth i j).contDiffAt (e.open_target.mem_nhds hy)
  have hfl := smoothAt_scalarFlux (a := a) (b := b) (c := c) (by rw [ha]; exact hs 0 0)
    (by rw [hb]; exact hs 0 1) (by rw [hc]; exact hs 1 1) hU hp
  refine ⟨hU.differentiableAt (by simp), e0.self_of_nhds.symm, e1.self_of_nhds.symm,
    ((smoothAt_partial hU 0).differentiableAt (by simp)).congr_of_eventuallyEq e0,
    ((smoothAt_partial hU 1).differentiableAt (by simp)).congr_of_eventuallyEq e1,
    (hfl.1.differentiableAt (by simp)).congr_of_eventuallyEq f0,
    (hfl.2.differentiableAt (by simp)).congr_of_eventuallyEq f1, ?_⟩
  rw [partial_congr_nhds f0, partial_congr_nhds f1]
  have h1 := laplaceBeltrami_in_chart_at h.smooth (e.map_target hy) hua
  rw [e.right_inv hy, chartScalarLaplace, scalarLaplace, ← ha, ← hb, ← hc] at h1
  have h2 := heq _ hint
  have h3 : laplaceBeltrami u (e.symm y) = (V (e.symm y) - ev) * u (e.symm y) := by linarith
  have h4 : 0 < scalarDensity a b c y := Real.sqrt_pos.2 hp
  rw [h3, eq_div_iff h4.ne'] at h1
  rw [← h1]
  change _ = scalarDensity a b c y * _
  simp only [Function.comp_apply]
  ring

end GraphChart

end YauNodal.Surface
