-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.BdryModel

/-!
# Straightened coordinates exist at every boundary point

`exists_bdryChart_proved` is `exists_bdryChart` of `Charts.lean`: the graph chart, the collar map of
`Collar.lean` and a small box.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Filter
open scoped ContDiff Topology NNReal

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane coordPartial laplaceBeltrami)
open OAI.SharpNodal.Geometry
open YauNodal.Boundary (E2 dvg2 box)

lemma box_mono {R R' : ℝ} (h : R ≤ R') : box R ⊆ box R' := fun _ hz =>
  ⟨hz.1.trans_le h, hz.2.trans_le h⟩

lemma box_mem_nhds {R : ℝ} (hR : 0 < R) : box R ∈ 𝓝 (0 : E2) := by
  filter_upwards [Metric.ball_mem_nhds (0 : E2) hR] with z hz
  rw [mem_ball_zero_iff, pi_norm_lt_iff hR] at hz
  exact ⟨hz 0, hz 1⟩

lemma exists_box_of_eventually {P : E2 → Prop} (h : ∀ᶠ z in 𝓝 (0 : E2), P z) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ box R, P z := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨r, hr, fun z hz => hb z ?_⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
  intro i; fin_cases i
  · exact hz.1
  · exact hz.2

lemma exists_interval_of_eventually {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), P x) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, |x| < R → P x := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨r, hr, fun x hx => hb x (by simpa using hx)⟩

lemma LipNear.comp_on {X E E' : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E]
    [PseudoMetricSpace E'] {x : X} {H : E → E'} {F : X → E} {s : Set E} {K : ℝ≥0}
    (hH : LipschitzOnWith K H s) (hF : LipNear F x) (hs : ∀ᶠ y in 𝓝 x, F y ∈ s) :
    LipNear (fun y => H (F y)) x := by
  obtain ⟨K', U, hU, hK'⟩ := hF
  exact ⟨K * K', U ∩ {y | F y ∈ s}, inter_mem hU hs,
    hH.comp (hK'.mono inter_subset_left) fun y hy => hy.2⟩

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

lemma lipNear_symm {e : OpenPartialHomeomorph S Plane} (he : ChartSmooth e) {y : Plane}
    (hy : y ∈ e.target) : LipNear (e.symm : Plane → S) y := by
  obtain ⟨K, hK, U, hU, -, hb⟩ := exists_bilip_chart he (e.map_target hy)
  refine ⟨K.toNNReal, e.target ∩ e.symm ⁻¹' U,
    inter_mem (e.open_target.mem_nhds hy) (e.symm.continuousAt hy hU),
    LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_⟩
  have h1 := (hb _ hz.2 _ hw.2).1
  rw [e.right_inv hz.1, e.right_inv hw.1, ← dist_eq_norm] at h1
  rwa [Real.coe_toNNReal _ hK.le]

/-- A Lipschitz function on the boundary is Lipschitz along the graph. -/
lemma lipNear_boundary {M : Set S} {e : OpenPartialHomeomorph S Plane} {f : ℝ → ℝ}
    (gc : GraphChart M e f) {g : S → ℝ} {L : ℝ≥0} (hg : LipschitzOnWith L g (frontier M)) {x₁ : ℝ}
    (hx : pt2 x₁ (f x₁) ∈ e.target) :
    LipNear (fun x : ℝ => g (e.symm (pt2 (x₁ + x) (f (x₁ + x))))) 0 := by
  have h0 : pt2 (x₁ + 0) (f (x₁ + 0)) ∈ e.target := by rwa [add_zero]
  have hcd : ContDiff ℝ 1 fun x : ℝ => pt2 (x₁ + x) (f (x₁ + x)) :=
    contDiff_pt2 (by fun_prop) (gc.cf.comp (by fun_prop))
  have hγ : LipNear (fun x : ℝ => pt2 (x₁ + x) (f (x₁ + x))) 0 :=
    LipNear.of_contDiffAt hcd.contDiffAt
  have hβ : LipNear (fun x : ℝ => e.symm (pt2 (x₁ + x) (f (x₁ + x)))) 0 :=
    LipNear.comp (lipNear_symm gc.smooth h0) hγ
  refine LipNear.comp_on hg hβ ?_
  have hev : ∀ᶠ x : ℝ in 𝓝 0, pt2 (x₁ + x) (f (x₁ + x)) ∈ e.target :=
    hcd.continuous.continuousAt (e.open_target.mem_nhds h0)
  exact hev.mono fun x hx' => gc.frontier_of_eq hx' (by simp)

/-- The graph chart and the collar map exist. -/
lemma exists_setup {M : Set S} (hM : IsC11Domain M) {τ : S → ℝ}
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) {x₀ : S} (hx₀ : x₀ ∈ frontier M) :
    Nonempty (Setup M τ x₀) := by
  obtain ⟨e, heA, f, hxe, hf, hf', hg⟩ := hM.graph x₀ hx₀
  obtain ⟨L, hL⟩ := hτ
  have he : ChartSmooth e :=
    ⟨contMDiffOn_of_mem_maximalAtlas heA, contMDiffOn_symm_of_mem_maximalAtlas heA⟩
  have gc : GraphChart M e f := ⟨he, hM.isCompact.isClosed, hf, hg⟩
  have hb : pt2 (e x₀ 0) (f (e x₀ 0)) = e x₀ := by rw [gc.eq_of_frontier hxe hx₀, pt2_eta]
  have hy : pt2 (e x₀ 0) (f (e x₀ 0)) ∈ e.target := by rw [hb]; exact e.map_source hxe
  obtain ⟨φ₀, φ₁, ψ, hc⟩ := exists_collar (a := gm e 0 0) (b := gm e 0 1) (c := gm e 1 1) hf hf'
    (metAt_chart he hy) (lipNear_boundary gc hL hy)
  exact ⟨⟨e, f, e x₀ 0, φ₀, φ₁, ψ, gc, hxe, hb, hc⟩⟩

namespace Setup

variable {M : Set S} {τ : S → ℝ} {x₀ : S} (s : Setup M τ x₀)

omit [IsRiemannianManifold 𝓘(ℝ, Plane) S] in
lemma metAt : ∀ᶠ y in 𝓝 (pt2 s.x₁ (s.f s.x₁)), MetAt (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1) y := by
  have h0 : pt2 s.x₁ (s.f s.x₁) ∈ s.e.target := by rw [s.base]; exact s.e.map_source s.mem
  filter_upwards [s.e.open_target.mem_nhds h0] with y hy using metAt_chart s.gc.smooth hy

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] [IsRiemannianManifold 𝓘(ℝ, Plane) S]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
lemma eventually_tgt : ∀ᶠ z in 𝓝 (0 : E2), s.Y z ∈ s.e.target := by
  have h := s.col.tendsto_Y
  rw [s.base] at h
  exact h.eventually (s.e.open_target.mem_nhds (s.e.map_source s.mem))

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] [IsRiemannianManifold 𝓘(ℝ, Plane) S]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
lemma tendsto_Φ : Tendsto s.Φ (𝓝 0) (𝓝 x₀) := by
  have h := s.col.tendsto_Y
  rw [s.base] at h
  have h1 := s.e.symm.continuousAt (s.e.map_source s.mem)
  have h2 := h1.tendsto.comp h
  rwa [s.e.left_inv s.mem] at h2

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S] in
lemma Box.mono [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] {s : Setup M τ x₀}
    {R R' : ℝ} (h : s.Box R') (hR : R ≤ R') : s.Box R where
  tgt z hz := h.tgt z (box_mono hR hz)
  above z hz := h.above z (box_mono hR hz)
  below z hz := h.below z (box_mono hR hz)
  good z hz := h.good z (box_mono hR hz)
  met x hx := h.met x (hx.trans_le hR)
  nn_pos x hx := h.nn_pos x (hx.trans_le hR)
  ds₀ x hx := h.ds₀ x (hx.trans_le hR)
  ds₁ x hx := h.ds₁ x (hx.trans_le hR)
  dsψ x hx := h.dsψ x (hx.trans_le hR)

omit [IsRiemannianManifold 𝓘(ℝ, Plane) S] in
lemma exists_Box : ∃ R : ℝ, 0 < R ∧ s.Box R := by
  have hn : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < s.nn ![x, 0] :=
    tendsto_line.eventually ((s.col.lipNear_mets s.metAt).2.2.1.continuousAt.eventually_const_lt
      (s.col.metC_zero s.metAt))
  obtain ⟨R₁, h1, H1⟩ := exists_box_of_eventually
    (s.eventually_tgt.and ((s.col.sign s.metAt s.gc.cf).and (s.col.good s.metAt)))
  obtain ⟨R₂, h2, H2⟩ := exists_interval_of_eventually
    (s.col.metB_line.and (hn.and (s.col.ds₀.and (s.col.ds₁.and s.col.dsψ))))
  have k1 : ∀ z ∈ box (min R₁ R₂), _ := fun z hz => H1 z (box_mono (min_le_left _ _) hz)
  have k2 : ∀ x, |x| < min R₁ R₂ → _ := fun x hx => H2 x (hx.trans_le (min_le_right _ _))
  exact ⟨min R₁ R₂, lt_min h1 h2,
    { tgt := fun z hz => (k1 z hz).1
      above := fun z hz => (k1 z hz).2.1.1
      below := fun z hz => (k1 z hz).2.1.2
      good := fun z hz => (k1 z hz).2.2
      met := fun x hx => (k2 x hx).1
      nn_pos := fun x hx => (k2 x hx).2.1
      ds₀ := fun x hx => (k2 x hx).2.2.1
      ds₁ := fun x hx => (k2 x hx).2.2.2.1
      dsψ := fun x hx => (k2 x hx).2.2.2.2 }⟩

lemma lipNear_b {σ : S → ℝ} {L : ℝ≥0} (hσ : LipschitzOnWith L σ (frontier M)) :
    LipNear (s.b σ) 0 := by
  have hl : LipNear (fun x : ℝ => (![x, 0] : E2)) 0 :=
    LipNear.of_contDiffAt contDiff_line.contDiffAt
  have h1 : LipNear (fun x : ℝ => s.nn ![x, 0]) 0 :=
    LipNear.comp (F := fun x : ℝ => (![x, 0] : E2))
      (by rw [line_zero]; exact (s.col.lipNear_mets s.metAt).2.2.1) hl
  have h2 : LipNear (fun x : ℝ => s.a ![x, 0] 1 1) 0 :=
    LipNear.comp (H := fun z => s.a z 1 1) (F := fun x : ℝ => (![x, 0] : E2))
      (by rw [line_zero]; exact s.col.lipNear_coefA s.metAt 1 1) hl
  have h0 : pt2 s.x₁ (s.f s.x₁) ∈ s.e.target := by rw [s.base]; exact s.e.map_source s.mem
  have h3 := lipNear_boundary s.gc hσ h0
  have hn : 0 < s.nn ![0, 0] := by rw [line_zero]; exact s.col.metC_zero s.metAt
  refine (((h1.sqrt hn.ne').mul h2).mul h3).congr (Eventually.of_forall fun x => ?_)
  simp only [b, Φ, Y_line]

omit [IsRiemannianManifold 𝓘(ℝ, Plane) S] in
lemma b_zero_pos {σ : S → ℝ} (hσ : 0 < σ x₀) : 0 < s.b σ 0 := by
  have hn : 0 < s.nn 0 := s.col.metC_zero s.metAt
  have ha : 0 < s.a 0 1 1 :=
    mul_pos (by positivity) (div_pos (s.col.metA_zero s.metAt) (s.col.rho_zero s.metAt))
  rw [b, line_zero, Φ_zero]
  exact mul_pos (mul_pos (Real.sqrt_pos.2 hn) ha) hσ

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] [IsRiemannianManifold 𝓘(ℝ, Plane) S]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
lemma bound_V {V : S → ℝ} (hV : ContinuousOn V M) (hx₀ : x₀ ∈ M) {R : ℝ} (hR : 0 < R)
    (hB : s.Box R) : ∀ᶠ z in 𝓝 (0 : E2), 0 < z 1 → |V (s.Φ z)| ≤ |V x₀| + 1 := by
  have h1 : ∀ᶠ p in 𝓝[M] x₀, |V p| < |V x₀| + 1 :=
    (hV x₀ hx₀).abs.eventually_lt_const (lt_add_one _)
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [s.tendsto_Φ.eventually h1, box_mem_nhds hR] with z h2 h3 h4
  exact (h2 (hB.mem_M ⟨h3, h4.le⟩)).le

/-- The collar map is bi-Lipschitz for the Riemannian distance. -/
lemma bilip : ∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 (0 : E2), ∀ z ∈ U, ∀ z' ∈ U,
    dist (s.Φ z) (s.Φ z') ≤ K * ‖z - z'‖ ∧ ‖z - z'‖ ≤ K * dist (s.Φ z) (s.Φ z') := by
  obtain ⟨K₁, hK₁, U₁, hU₁, H₁⟩ := (s.col.bilip_open s.metAt).1
  obtain ⟨K₂, hK₂, U₂, hU₂, -, H₂⟩ := exists_bilip_chart s.gc.smooth s.mem
  refine ⟨K₁ * K₂, by positivity, U₁ ∩ (s.Φ ⁻¹' U₂ ∩ {z | s.Y z ∈ s.e.target}),
    inter_mem hU₁ (inter_mem (s.tendsto_Φ hU₂) s.eventually_tgt), ?_⟩
  rintro z ⟨z1, z2, z3⟩ z' ⟨z1', z2', z3'⟩
  obtain ⟨a1, a2⟩ := H₁ z z1 z' z1'
  obtain ⟨b1, b2⟩ := H₂ _ z2 _ z2'
  simp only [Φ, s.e.right_inv z3, s.e.right_inv z3'] at b1 b2
  change ‖s.Y z - s.Y z'‖ ≤ _ at a1
  change _ ≤ K₁ * ‖s.Y z - s.Y z'‖ at a2
  constructor
  · calc _ ≤ K₂ * ‖s.Y z - s.Y z'‖ := b1
      _ ≤ K₂ * (K₁ * ‖z - z'‖) := mul_le_mul_of_nonneg_left a1 hK₂.le
      _ = _ := by ring
  · calc _ ≤ K₁ * ‖s.Y z - s.Y z'‖ := a2
      _ ≤ K₁ * (K₂ * dist (s.Φ z) (s.Φ z')) := mul_le_mul_of_nonneg_left b2 hK₁.le
      _ = _ := by ring

omit [IsRiemannianManifold 𝓘(ℝ, Plane) S] in
/-- Every half box covers a neighbourhood of `x₀` in `M`. -/
lemma cover {R : ℝ} (hB : s.Box R) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    ∃ ε > 0, Metric.ball x₀ ε ∩ M ⊆ s.Φ '' halfBox ρ := by
  have h1 : s.Y '' box ρ ∈ 𝓝 (s.e x₀) := by
    have h2 := (s.col.bilip_open s.metAt).2
    rw [s.base] at h2
    rw [← h2]
    exact image_mem_map (box_mem_nhds hρ)
  have h3 : ∀ᶠ p in 𝓝 x₀, p ∈ s.e.source := s.e.open_source.mem_nhds s.mem
  have h4 : ∀ᶠ p in 𝓝 x₀, s.e p ∈ s.Y '' box ρ := s.e.continuousAt s.mem h1
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and h4)
  refine ⟨ε, hε, ?_⟩
  rintro p ⟨hp, hpM⟩
  obtain ⟨hps, z, hz, hzp⟩ := H p hp
  have h5 : s.Φ z = p := by rw [Φ, hzp, s.e.left_inv hps]
  exact ⟨z, ⟨hz, hB.nonneg_of_mem (box_mono hρR hz) (by rwa [h5])⟩, h5⟩

end Setup

/-- Every boundary point has straightened coordinates that cover a neighbourhood of it in `M`. -/
theorem exists_bdryChart_of_setup (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (x₀ : S) (hx₀ : x₀ ∈ frontier M) (s : Setup M τ x₀) :
    ∃ B : BdryChart M V σ τ, B.Φ 0 = x₀ ∧ (B.θ = fun z => Real.exp (s.ψ z)) ∧ B.q = s.q V ∧
      ∀ ρ, 0 < ρ → ρ ≤ B.R → ∃ ε > 0, Metric.ball x₀ ε ∩ M ⊆ B.Φ '' (halfBox ρ) := by
  obtain ⟨Lσ, hLσ⟩ := hσ
  have hx₀M : x₀ ∈ M := hM.isCompact.isClosed.frontier_subset hx₀
  obtain ⟨R₀, hR₀, hB₀⟩ := s.exists_Box
  obtain ⟨l₁, L₁, hl₁, he⟩ := s.col.elliptic s.metAt
  obtain ⟨l₂, L₂, hl₂, hd⟩ := s.col.bound_coefD s.metAt
  obtain ⟨C₁, hC₁, hc⟩ := s.col.bound_coef s.metAt
  obtain ⟨C₂, hC₂, hq⟩ := s.col.bound_coefQ s.metAt
    (s.bound_V hV.continuousOn hx₀M hR₀ hB₀)
  obtain ⟨K, hK, UK, hUK, hKb⟩ := s.bilip
  have hθ : ∀ᶠ z in 𝓝 (0 : E2), 1 / 2 ≤ Real.exp (s.ψ z) ∧ Real.exp (s.ψ z) ≤ 2 := by
    have h1 : ContinuousAt (fun z => Real.exp (s.ψ z)) 0 :=
      (Real.continuous_exp.comp s.col.c1ψ.continuous).continuousAt
    have h2 : Real.exp (s.ψ 0) = 1 := by rw [← line_zero, s.col.valψ, Real.exp_zero]
    filter_upwards [h1.eventually_const_lt (show (1 / 2 : ℝ) < Real.exp (s.ψ 0) by
      rw [h2]; norm_num), h1.eventually_lt_const (show Real.exp (s.ψ 0) < 2 by
      rw [h2]; norm_num)] with z h3 h4 using ⟨h3.le, h4.le⟩
  have hbL := s.lipNear_b hLσ
  have hb0 := s.b_zero_pos (hσ0 x₀ hx₀)
  have hbc := hbL.continuousAt
  obtain ⟨Kb, Ub, hUb, hKbL⟩ := hbL
  obtain ⟨R₁, hR₁, H₁⟩ := exists_box_of_eventually
    (he.and (hd.and (hc.and (hq.and ((s.col.cont_coef s.metAt).and (hθ.and
      (show ∀ᶠ z in 𝓝 (0 : E2), z ∈ UK from hUK)))))))
  obtain ⟨R₂, hR₂, H₂⟩ := exists_interval_of_eventually
    ((hbc.eventually_const_lt (half_lt_self hb0)).and
      ((hbc.eventually_lt_const (lt_add_one _)).and
        (show ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Ub from hUb)))
  set R := min R₀ (min R₁ R₂) with hRd
  have hR : 0 < R := lt_min hR₀ (lt_min hR₁ hR₂)
  have hB : s.Box R := hB₀.mono (min_le_left _ _)
  have h1 : ∀ z ∈ halfBox R, _ := fun z hz =>
    H₁ z (box_mono ((min_le_right _ _).trans (min_le_left _ _)) hz.1)
  have h2 : ∀ x, |x| < R → _ := fun x hx =>
    H₂ x (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hdot : ∀ ξ : E2, 0 ≤ ξ ⬝ᵥ ξ := fun ξ => by
    rw [dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  set lam := min l₁ (min l₂ (s.b σ 0 / 2)) with hlam
  set Lam := max (max L₁ L₂) (max (s.b σ 0 + 1) lam) with hLam
  have hKb0 : (0 : ℝ) ≤ Kb := Kb.coe_nonneg
  refine ⟨{
    R := R
    lam := lam
    Lam := Lam
    C₀ := C₁ + C₂ + Kb
    K := K + 2
    Φ := s.Φ
    a := s.a
    d := s.d
    q := s.q V
    b := s.b σ
    θ := fun z => Real.exp (s.ψ z)
    R_pos := hR
    lam_pos := lt_min hl₁ (lt_min hl₂ (half_pos hb0))
    lam_le := (le_max_right _ _).trans (le_max_right _ _)
    C₀_pos := by positivity
    K_one := by linarith
    inside := fun z hz h0 => hB.mem_interior hz h0
    onBoundary := fun z hz h0 => hB.mem_frontier hz h0
    bilip := ?_
    factor := ?_
    symm := ?_
    lower := ?_
    upper := ?_
    d_lower := fun z hz => ((min_le_right _ _).trans (min_le_left _ _)).trans (h1 z hz).2.1.1
    d_upper := fun z hz => (h1 z hz).2.1.2.trans ((le_max_right _ _).trans (le_max_left _ _))
    block := ?_
    cont_a := fun i j z hz => ((h1 z hz).2.2.2.2.1.1 i j).continuousWithinAt
    cont_d := fun z hz => (h1 z hz).2.2.2.2.1.2.continuousWithinAt
    diff_a := fun z hz h0 i j => (hB.good z hz.1 h0).diff_coefA i j
    diff_d := fun z hz h0 => (hB.good z hz.1 h0).diff_coefD
    bound_da := fun z hz _ i j l => ((h1 z hz).2.2.1.1 i j l).trans (by linarith)
    bound_dd := fun z hz _ l => ((h1 z hz).2.2.1.2 l).trans (by linarith)
    bound_q := fun z hz => (h1 z hz).2.2.2.1.trans (by linarith)
    b_lower := fun x hx => ((min_le_right _ _).trans (min_le_right _ _)).trans (h2 x hx).1.le
    b_upper := fun x hx => (h2 x hx).2.1.le.trans ((le_max_left _ _).trans (le_max_right _ _))
    b_lip := ?_
    model := fun ev α u hα hu => hB.model hR hα hu }, s.Φ_zero, rfl, rfl, fun ρ hρ hρR => s.cover hB hρ hρR⟩
  · intro z hz z' hz'
    obtain ⟨k1, k2⟩ := hKb z (h1 z hz).2.2.2.2.2.2 z' (h1 z' hz').2.2.2.2.2.2
    exact ⟨k1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
      k2.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩
  · intro z hz
    obtain ⟨k1, k2⟩ := (h1 z hz).2.2.2.2.2.1
    refine ⟨le_trans ?_ k1, k2.trans (by linarith)⟩
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith)
  · intro z _
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro z hz ξ
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hdot ξ)).trans ((h1 z hz).1 ξ).1
  · intro z hz ξ
    exact ((h1 z hz).1 ξ).2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (hdot ξ))
  · intro z hz h0
    have hz0 : |z 0| < R := hz.1.1
    rw [Setup.eq_line h0]
    change -(Real.exp (-s.ψ ![z 0, 0]) ^ 2 * (metB (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1)
      s.φ₀ s.φ₁ ![z 0, 0] / _)) = 0
    rw [hB.met _ hz0, zero_div, mul_zero, neg_zero]
  · intro x x' hx hx'
    have k := hKbL.dist_le_mul x (h2 x hx).2.2 x' (h2 x' hx').2.2
    rw [Real.dist_eq, Real.dist_eq] at k
    exact k.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

/-- Straightened coordinates exist at every boundary point. -/
theorem exists_bdryChart_proved (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) (x₀ : S) (hx₀ : x₀ ∈ frontier M) :
    ∃ B : BdryChart M V σ τ, B.Φ 0 = x₀ ∧
      ∀ ρ, 0 < ρ → ρ ≤ B.R → ∃ ε > 0, Metric.ball x₀ ε ∩ M ⊆ B.Φ '' (halfBox ρ) := by
  obtain ⟨s⟩ := exists_setup hM hτ hx₀
  obtain ⟨B, h0, _, _, hB⟩ := exists_bdryChart_of_setup M hM V hV σ τ hσ hσ0 x₀ hx₀ s
  exact ⟨B, h0, hB⟩

end YauNodal.Surface
