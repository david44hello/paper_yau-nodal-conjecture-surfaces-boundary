-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.CollarProps
public import OAI.Analysis.NodalLength.Isothermal

/-!
# Smooth charts of a Riemannian surface

1. `laplaceBeltrami_in_chart_at`: the Laplacian in a chart, for functions smooth near one point.
2. `exists_bilip_chart`: a smooth chart is bi-Lipschitz near each point for the Riemannian distance.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Filter
open scoped ContDiff Topology NNReal

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane coordPartial laplaceBeltrami)
open OAI.SharpNodal.Geometry OAI.SharpNodal.Carleman OAI.SharpNodal.Profiles.Elliptic

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

/-- The local form of `chartScalarLaplace_covariant` of the library https://github.com/openai/math, with the same proof. -/
lemma chartScalarLaplace_covariant_at {e c : OpenPartialHomeomorph S Plane}
    (he : ChartSmooth e) (hc : ChartSmooth c) {x : S} (hxe : x ∈ e.source) (hxc : x ∈ c.source)
    {U : S → ℝ} (hU : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ U x) :
    chartScalarLaplace e U (e x) = chartScalarLaplace c U (c x) := by
  let t:=e.symm.trans c
  have ht : ChartSmooth t := by
    constructor
    · exact hc.1.comp (he.2.mono inter_subset_left) (fun _ h=>h.2)
    · exact he.1.comp (hc.2.mono inter_subset_left) (fun _ h=>h.2)
  have hxt : e x∈t.source:=⟨e.map_source hxe,by change e.symm (e x)∈c.source; rwa [e.left_inv hxe]⟩
  let f:=fun z=>t z 0
  let g:=fun z=>t z 1
  have hfg : coordMap f g=(t : Plane → Plane):=coordMap_components t
  have htval : t (e x)=c x:=by change c (e.symm (e x))=c x; rw [e.left_inv hxe]
  let a:=fun z=>pullMetric (c.symm : Plane → S) z 0 0
  let b:=fun z=>pullMetric (c.symm : Plane → S) z 0 1
  let d:=fun z=>pullMetric (c.symm : Plane → S) z 1 1
  have hcxs : coordMap f g (e x)∈c.target:=by rw [hfg,htval]; exact c.map_source hxc
  have hsf:=(smoothAt_component (ht.1.contDiffOn.contDiffAt (t.open_source.mem_nhds hxt)) 0)
  have hsg:=(smoothAt_component (ht.1.contDiffOn.contDiffAt (t.open_source.mem_nhds hxt)) 1)
  have hUa : ContDiffAt ℝ ∞ (U ∘ c.symm) (coordMap f g (e x)) := by
    rw [hfg, htval]
    refine ContMDiffAt.contDiffAt ?_
    refine ContMDiffAt.comp (c x) ?_ (hc.2.contMDiffAt (c.open_target.mem_nhds (c.map_source hxc)))
    rwa [c.left_inv hxc]
  have ha:=(hc.metric_smooth 0 0).contDiffAt (c.open_target.mem_nhds hcxs)
  have hb:=(hc.metric_smooth 0 1).contDiffAt (c.open_target.mem_nhds hcxs)
  have hd:=(hc.metric_smooth 1 1).contDiffAt (c.open_target.mem_nhds hcxs)
  have hpos : 0<a (coordMap f g (e x))*d (coordMap f g (e x))-(b (coordMap f g (e x)))^2 := by
    have hh:=(hc.metric_positive hcxs).2
    rw [Matrix.det_fin_two,pullMetric_symm _ _ 1 0] at hh
    simpa only [pow_two] using hh
  have hcov:=scalarLaplace_covariant ha hb hd hUa hsf hsg hpos (coordDet_chart_ne_zero ht hxt)
  have hEq : (e.symm : Plane → S)=ᶠ[𝓝 (e x)]fun z=>c.symm (coordMap f g z) := by
    filter_upwards [t.open_source.mem_nhds hxt] with z hz
    rw [hfg]
    exact (c.left_inv hz.2).symm
  have hm : ∀ᶠz in 𝓝 (e x),pullMetric (e.symm : Plane → S) z 0 0=transformA a b d f g z ∧
      pullMetric (e.symm : Plane → S) z 0 1=transformB a b d f g z ∧
      pullMetric (e.symm : Plane → S) z 1 1=transformC a b d f g z := by
    filter_upwards [hEq.eventually_nhds,t.open_source.mem_nhds hxt] with z hz hzt
    have hcz : coordMap f g z∈c.target:=by rw [hfg]; exact c.map_source hzt.2
    have hdz:=(ht.1.contDiffOn.contDiffAt (t.open_source.mem_nhds hzt))
    have hfp:=(smoothAt_component hdz 0).differentiableAt (by simp)
    have hgp:=(smoothAt_component hdz 1).differentiableAt (by simp)
    rw [pullMetric_congr hz]
    exact pullMetric_transform_three (hc.mdiff.mdifferentiableAt_symm hcz) hfp hgp
  have hUU : (U ∘ e.symm)=ᶠ[𝓝 (e x)]fun z=>(U ∘ c.symm) (coordMap f g z):=hEq.fun_comp U
  have hcong:=scalarLaplace_congr (hm.mono fun _ h=>h.1) (hm.mono fun _ h=>h.2.1)
    (hm.mono fun _ h=>h.2.2) hUU
  exact hcong.trans (by simpa only [chartScalarLaplace,a,b,d,hfg,htval] using hcov)

/-- The Laplacian in a smooth chart, for a function that is smooth near the point. -/
lemma laplaceBeltrami_in_chart_at {e : OpenPartialHomeomorph S Plane} (he : ChartSmooth e)
    {x : S} (hx : x ∈ e.source) {U : S → ℝ} (hU : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ U x) :
    laplaceBeltrami U x = chartScalarLaplace e U (e x) := by
  rw [laplaceBeltrami_eq_chartScalar]
  exact chartScalarLaplace_covariant_at (chartSmooth_chartAt x) he (mem_chart_source Plane x) hx hU

lemma inner_clm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (D : Plane →L[ℝ] F)
    (v w : Plane) : inner ℝ (D v) (D w) =
      v 0 * w 0 * inner ℝ (D (EuclideanSpace.single 0 1)) (D (EuclideanSpace.single 0 1)) +
      (v 0 * w 1 + v 1 * w 0) *
        inner ℝ (D (EuclideanSpace.single 0 1)) (D (EuclideanSpace.single 1 1)) +
      v 1 * w 1 * inner ℝ (D (EuclideanSpace.single 1 1)) (D (EuclideanSpace.single 1 1)) := by
  have h : ∀ v : Plane, D v =
      v 0 • D (EuclideanSpace.single 0 1) + v 1 • D (EuclideanSpace.single 1 1) := fun v => by
    conv_lhs => rw [← pt2_eta v, pt2, map_add, map_smul, map_smul]
  have hs := real_inner_comm (D (EuclideanSpace.single 0 1)) (D (EuclideanSpace.single 1 1))
  rw [h v, h w]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hs]
  ring

omit [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
lemma inner_mfderiv (F : Plane → S) (y v w : Plane) :
    inner ℝ (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) F y v) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) F y w) =
      v 0 * w 0 * pullMetric F y 0 0 + (v 0 * w 1 + v 1 * w 0) * pullMetric F y 0 1 +
        v 1 * w 1 * pullMetric F y 1 1 :=
  inner_clm (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) F y) v w

lemma metAt_chart {e : OpenPartialHomeomorph S Plane} (he : ChartSmooth e) {y : Plane}
    (hy : y ∈ e.target) : MetAt (fun y => pullMetric (e.symm : Plane → S) y 0 0)
      (fun y => pullMetric (e.symm : Plane → S) y 0 1)
      (fun y => pullMetric (e.symm : Plane → S) y 1 1) y := by
  have h1 := fun i j => ((he.metric_smooth i j).contDiffAt (e.open_target.mem_nhds hy)).of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have h2 := he.metric_positive hy
  refine ⟨h1 0 0, h1 0 1, h1 1 1, h2.1, ?_⟩
  have h3 := h2.2
  rw [Matrix.det_fin_two, pullMetric_symm _ _ 1 0] at h3
  simpa only [pow_two] using h3

/-- The derivative of the inverse chart is bounded above and below near each point. -/
lemma exists_mfderiv_bound {e : OpenPartialHomeomorph S Plane} (he : ChartSmooth e) {y₀ : Plane}
    (hy₀ : y₀ ∈ e.target) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 y₀, ∀ v : Plane,
      ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v‖ ≤ C * ‖v‖ ∧
      ‖v‖ ≤ C * ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v‖ := by
  have hm := metAt_chart he hy₀
  have hr : 0 < pullMetric (e.symm : Plane → S) y₀ 1 1 := by
    have h1 := hm.dpos
    have h2 := hm.apos
    by_contra h
    have := mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 h))
    nlinarith [sq_nonneg (pullMetric (e.symm : Plane → S) y₀ 0 1)]
  obtain ⟨lam, Lam, hl, hE⟩ := eventually_elliptic hm.ca.continuousAt hm.cb.continuousAt
    hm.cc.continuousAt hr hm.dpos
  refine ⟨√|Lam| + √(lam⁻¹) + 1, by positivity, hE.mono fun y hy v => ?_⟩
  obtain ⟨h1, h2⟩ := hy (v 0) (v 1)
  have hn : ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v‖ ^ 2 =
      pullMetric (e.symm : Plane → S) y 0 0 * v 0 ^ 2 +
        2 * pullMetric (e.symm : Plane → S) y 0 1 * v 0 * v 1 +
        pullMetric (e.symm : Plane → S) y 1 1 * v 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_mfderiv]; ring
  have hv : ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  rw [← hn, ← hv] at h1 h2
  have hN := norm_nonneg (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v)
  generalize ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v‖ = N at *
  have hv0 := norm_nonneg v
  have s1 := Real.sqrt_nonneg |Lam|
  have s2 := Real.sqrt_nonneg lam⁻¹
  constructor
  · have k : N ^ 2 ≤ (√|Lam| * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    refine (le_abs_self N).trans ((abs_le_of_sq_le_sq k (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hv0
  · have k : ‖v‖ ^ 2 ≤ (√(lam⁻¹) * N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← div_eq_inv_mul, le_div_iff₀ hl]
      linarith
    refine (le_abs_self ‖v‖).trans ((abs_le_of_sq_le_sq k (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hN

omit [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
/-- The inverse chart is Lipschitz on a ball where its derivative is bounded. -/
lemma dist_symm_le [IsRiemannianManifold 𝓘(ℝ, Plane) S] {e : OpenPartialHomeomorph S Plane}
    (he : ChartSmooth e) {y : Plane} {r C : ℝ} (hC : 0 ≤ C) (hball : Metric.ball y r ⊆ e.target)
    (hb : ∀ z ∈ Metric.ball y r, ∀ v : Plane,
      ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) z v‖ ≤ C * ‖v‖)
    {a b : Plane} (ha : a ∈ Metric.ball y r) (hb' : b ∈ Metric.ball y r) :
    dist (e.symm a) (e.symm b) ≤ C * dist a b := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) a b
  let γ := (e.symm : Plane → S) ∘ η
  have hη : Icc (0 : ℝ) 1 ⊆ η ⁻¹' Metric.ball y r := by
    rw [← image_subset_iff]
    simpa only [η, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap] using
      (convex_ball y r).segment_subset ha hb'
  have hηe : MapsTo η (Icc (0 : ℝ) 1) e.target := fun t ht => hball (hη ht)
  have η_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Plane) ∞ η := by
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Plane) 1 γ (Icc 0 1) :=
    he.2.of_le (by simp) |>.comp (η_smooth.of_le (by simp)).contMDiffOn hηe
  have hd : riemannianEDist 𝓘(ℝ, Plane) (e.symm a) (e.symm b) ≤
      pathELength 𝓘(ℝ, Plane) γ 0 1 := by
    apply riemannianEDist_le_pathELength hγ _ _ zero_le_one
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  have key : edist (e.symm a) (e.symm b) ≤ ENNReal.ofReal C * edist a b := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Plane))]
    apply hd.trans
    rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have hcomp : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Plane) γ (Icc 0 1) t =
        (mfderivWithin 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) e.target (η t)) ∘L
          (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Plane) η (Icc 0 1) t) := by
      apply mfderivWithin_comp
      · exact he.2.mdifferentiableOn (by simp) _ (hηe ht)
      · exact (η_smooth.mdifferentiable (by simp) t).mdifferentiableWithinAt
      · exact hηe
      · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
        exact uniqueDiffOn_Icc zero_lt_one t ht
    rw [hcomp, ContinuousLinearMap.comp_apply]
    have hh := hb (η t) (hη ht)
      (show Plane from mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Plane) η (Icc 0 1) t 1)
    rw [mfderivWithin_of_mem_nhds (e.open_target.mem_nhds (hηe ht))]
    have hh' := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul hC, ofReal_norm] at hh'
    have hrhs : ENNReal.ofReal ‖(show Plane from
        mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Plane) η (Icc 0 1) t 1)‖ =
        ‖fderivWithin ℝ (η : ℝ → Plane) (Icc 0 1) t 1‖ₑ := by
      rw [mfderivWithin_eq_fderivWithin]
      exact ofReal_norm _
    rw [hrhs] at hh'
    exact hh'
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hC] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

omit [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsManifold 𝓘(ℝ, Plane) ∞ S] in
lemma symm_comp_apply {e : OpenPartialHomeomorph S Plane} (he : ChartSmooth e) {p : S}
    (hp : p ∈ e.source) (w : TangentSpace 𝓘(ℝ, Plane) p) :
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) (e p)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) p w) = w := by
  have h := he.mdiff.symm_comp_deriv hp
  exact congrArg (fun T : TangentSpace 𝓘(ℝ, Plane) p →L[ℝ] TangentSpace 𝓘(ℝ, Plane) p => T w) h

omit [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
set_option backward.isDefEq.respectTransparency false in
/-- The chart is Lipschitz along short paths where its derivative is bounded. -/
lemma dist_chart_le [IsRiemannianManifold 𝓘(ℝ, Plane) S] {e : OpenPartialHomeomorph S Plane}
    (he : ChartSmooth e) {x : S} {δ C : ℝ} (hC : 0 ≤ C) (hball : Metric.ball x (5 * δ) ⊆ e.source)
    (hb : ∀ p ∈ Metric.ball x (5 * δ), ∀ w : TangentSpace 𝓘(ℝ, Plane) p,
      ‖(show Plane from mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) p w)‖ ≤ C * ‖w‖)
    {p q : S} (hp : p ∈ Metric.ball x δ) (hq : q ∈ Metric.ball x δ) :
    ‖e p - e q‖ ≤ 2 * C * dist p q := by
  rcases eq_or_ne p q with rfl | hpq
  · simp
  have hd0 : 0 < dist p q := dist_pos.2 hpq
  have hlt : riemannianEDist 𝓘(ℝ, Plane) p q < ENNReal.ofReal (2 * dist p q) := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, Plane)), edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  obtain ⟨γ, hγ0, hγ1, hγs, hγl, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
  have hpqd : dist p q < 2 * δ := by
    have h1 := Metric.mem_ball.1 hp
    have h2 := Metric.mem_ball.1 hq
    have := dist_triangle_right p q x
    linarith
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x (5 * δ) := by
    intro t ht
    have h1 : riemannianEDist 𝓘(ℝ, Plane) p (γ t) ≤ pathELength 𝓘(ℝ, Plane) γ 0 t :=
      riemannianEDist_le_pathELength hγs.contMDiffOn hγ0 rfl ht.1
    have h2 : pathELength 𝓘(ℝ, Plane) γ 0 t ≤ pathELength 𝓘(ℝ, Plane) γ 0 1 :=
      pathELength_mono le_rfl ht.2
    have h3 : edist p (γ t) < ENNReal.ofReal (2 * dist p q) := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Plane))]
      exact (h1.trans h2).trans_lt hγl
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by linarith)] at h3
    have h4 := Metric.mem_ball.1 hp
    have h5 := dist_triangle_left (γ t) x p
    rw [Metric.mem_ball]
    linarith
  let γ' := (e : S → Plane) ∘ γ
  have hγ' : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Plane) 1 γ' (Icc 0 1) :=
    (he.1.of_le (by simp)).comp hγs.contMDiffOn fun t ht => hball (hmem t ht)
  have key : ‖γ' 1 - γ' 0‖ₑ ≤ ENNReal.ofReal C * pathELength 𝓘(ℝ, Plane) γ 0 1 := by
    calc ‖γ' 1 - γ' 0‖ₑ
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin γ' (Icc 0 1) t‖ₑ := by
        apply enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ zero_le_one
        rwa [← contMDiffOn_iff_contDiffOn]
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal C *
            ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Plane) γ (Icc 0 1) t 1‖ₑ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        have hcomp : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Plane) γ' (Icc 0 1) t =
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) (γ t)) ∘L
              (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Plane) γ (Icc 0 1) t) := by
          apply mfderiv_comp_mfderivWithin
          · exact he.mdiff.mdifferentiableAt (hball (hmem t ht))
          · exact (hγs.mdifferentiable one_ne_zero).mdifferentiableOn _ ht
          · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
            exact uniqueDiffOn_Icc zero_lt_one t ht
        have h1 := hb (γ t) (hmem t ht) (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Plane) γ (Icc 0 1) t 1)
        have h2 := ENNReal.ofReal_le_ofReal h1
        rw [ENNReal.ofReal_mul hC, ofReal_norm, ofReal_norm] at h2
        refine le_trans (le_of_eq ?_) h2
        have h3 : derivWithin γ' (Icc 0 1) t = (show Plane from
            mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Plane) γ' (Icc 0 1) t 1) := by
          rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
          rfl
        rw [h3, hcomp]
        rfl
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          pathELength_eq_lintegral_mfderivWithin_Icc]
  have h6 : ‖e q - e p‖ₑ ≤ ENNReal.ofReal (C * (2 * dist p q)) := by
    have h7 : γ' 1 - γ' 0 = e q - e p := by simp [γ', hγ0, hγ1]
    rw [h7] at key
    rw [ENNReal.ofReal_mul hC]
    exact key.trans (mul_le_mul_right hγl.le _)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  rw [norm_sub_rev]
  linarith

/-- A smooth chart is bi-Lipschitz near each point of its source. -/
theorem exists_bilip_chart [IsRiemannianManifold 𝓘(ℝ, Plane) S] {e : OpenPartialHomeomorph S Plane}
    (he : ChartSmooth e) {x : S} (hx : x ∈ e.source) : ∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 x,
      U ⊆ e.source ∧ ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ K * ‖e p - e q‖ ∧ ‖e p - e q‖ ≤ K * dist p q := by
  obtain ⟨C, hC, hE⟩ := exists_mfderiv_bound he (e.map_source hx)
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1
    (hE.and (e.open_target.mem_nhds (e.map_source hx)))
  have h0 : ∀ᶠ p in 𝓝 x, p ∈ e.source := e.open_source.mem_nhds hx
  have h1 : ∀ᶠ p in 𝓝 x, p ∈ e.source ∧ e p ∈ Metric.ball (e x) r :=
    h0.and ((e.continuousAt hx) (Metric.ball_mem_nhds _ hr))
  obtain ⟨δ', hδ', hδb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h5 : 5 * (δ' / 5) = δ' := by ring
  refine ⟨2 * C, by positivity, Metric.ball x (δ' / 5), Metric.ball_mem_nhds _ (by positivity),
    fun p hp => (hδb p (Metric.ball_subset_ball (by linarith) hp)).1, fun p hp q hq => ⟨?_, ?_⟩⟩
  · have hp' := hδb p (Metric.ball_subset_ball (by linarith) hp)
    have hq' := hδb q (Metric.ball_subset_ball (by linarith) hq)
    have h2 := dist_symm_le he hC.le (fun z hz => (hrb z hz).2)
      (fun z hz v => ((hrb z hz).1 v).1) hp'.2 hq'.2
    rw [e.left_inv hp'.1, e.left_inv hq'.1, dist_eq_norm] at h2
    have := mul_nonneg hC.le (norm_nonneg (e p - e q))
    linarith
  · refine dist_chart_le he hC.le (δ := δ' / 5) (by rw [h5]; exact fun p hp => (hδb p hp).1) ?_ hp hq
    rw [h5]
    intro p hp w
    have h3 := ((hrb _ (hδb p hp).2).1
      (show Plane from mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) p w)).2
    have h4 := symm_comp_apply he (hδb p hp).1 w
    have h6 : ∀ q : S, q = p → ∀ v : Plane, v = (show Plane from w) →
        ‖(show TangentSpace 𝓘(ℝ, Plane) q from v)‖ = ‖w‖ := by
      rintro q rfl v rfl; rfl
    exact h3.trans (le_of_eq (congrArg (C * ·) (h6 _ (e.left_inv (hδb p hp).1) _ h4)))

end YauNodal.Surface
