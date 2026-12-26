-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.InteriorDefs
public import YauNodal.Surface.ChartLip
public import YauNodal.Surface.EigenLocal
public import YauNodal.Proofs.PlaneBound

/-!
# Isothermal coordinates exist at every point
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

/-- Every point of the surface has isothermal coordinates with uniform constants. -/
theorem exists_interiorChart (x₀ : S) : Nonempty (InteriorChart x₀) := by
  obtain ⟨e, hx₀, he⟩ := OAI.SharpNodal.Geometry.exists_isothermal_chart x₀
  have he_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ e e.source := he.1.1
  have he_symm_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ e.symm e.target := he.1.2
  have hy₀ : e x₀ ∈ e.target := e.map_source hx₀
  let p : Plane → ℝ := OAI.SharpNodal.Geometry.conformalFactor e
  have hp_smooth : ContDiffOn ℝ ∞ p e.target := he.factor_smooth
  obtain ⟨K, _, U, hU_nhds, _, hU_bilip⟩ := exists_bilip_chart he.1 hx₀
  obtain ⟨C_d, _, hCd_ev⟩ := exists_mfderiv_bound he.1 hy₀
  have hcont_symm : ContinuousAt e.symm (e x₀) :=
    he_symm_smooth.continuousOn.continuousAt (e.open_target.mem_nhds hy₀)
  have hU_pre : e.symm ⁻¹' U ∈ 𝓝 (e x₀) :=
    hcont_symm.preimage_mem_nhds (by rw [e.left_inv hx₀]; exact hU_nhds)
  have hV_nhds : e.target ∩ (e.symm ⁻¹' U ∩ {y | ∀ v : Plane,
      ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v‖ ≤ C_d * ‖v‖ ∧
      ‖v‖ ≤ C_d * ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v‖}) ∈ 𝓝 (e x₀) :=
    Filter.inter_mem (e.open_target.mem_nhds hy₀) (Filter.inter_mem hU_pre hCd_ev)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let r : ℝ := min (r₀ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) one_pos
  have hr_le : r ≤ 1 := min_le_right _ _
  have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hB_sub : Metric.closedBall (e x₀) r ⊆ e.target ∩ (e.symm ⁻¹' U ∩ {y | ∀ v : Plane,
      ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v‖ ≤ C_d * ‖v‖ ∧
      ‖v‖ ≤ C_d * ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) y v‖}) :=
    (Metric.closedBall_subset_ball hr_lt).trans hr₀_sub
  have hdisk : Metric.closedBall (e x₀) r ⊆ e.target := fun z hz => (hB_sub hz).1
  have hmaps : ∀ z ∈ Metric.closedBall (e x₀) r, e.symm z ∈ U := fun z hz => (hB_sub hz).2.1
  have hderiv : ∀ z ∈ Metric.closedBall (e x₀) r, ∀ v : Plane,
      ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e.symm : Plane → S) z v‖ ≤ C_d * ‖v‖ :=
    fun z hz v => ((hB_sub hz).2.2 v).1
  have hB_compact : IsCompact (Metric.closedBall (e x₀) r) := isCompact_closedBall (e x₀) r
  have hB_nonempty : (Metric.closedBall (e x₀) r).Nonempty :=
    ⟨e x₀, Metric.mem_closedBall_self hr_pos.le⟩
  have hp_cont : ContinuousOn p (Metric.closedBall (e x₀) r) :=
    hp_smooth.continuousOn.mono hdisk
  obtain ⟨z_min, hz_min, hp_min⟩ := hB_compact.exists_isMinOn hB_nonempty hp_cont
  obtain ⟨z_max, _, hp_max⟩ := hB_compact.exists_isMaxOn hB_nonempty hp_cont
  have hp_min_pos : 0 < p z_min := (he.factor (hdisk hz_min)).1
  have hp_fderiv_cont : ContinuousOn (fderiv ℝ p) e.target :=
    hp_smooth.continuousOn_fderiv_of_isOpen e.open_target
      (by first | (simp; done) | (norm_cast; exact le_top) | exact WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hgrad_cont : ContinuousOn (fun z => ‖fderiv ℝ p z‖) (Metric.closedBall (e x₀) r) :=
    (hp_fderiv_cont.mono hdisk).norm
  obtain ⟨z_grad, _, hgrad_max⟩ := hB_compact.exists_isMaxOn hB_nonempty hgrad_cont
  have hcont_e : ContinuousAt e x₀ :=
    he_smooth.continuousOn.continuousAt (e.open_source.mem_nhds hx₀)
  have hnear_nhds : e.source ∩ e ⁻¹' Metric.ball (e x₀) r ∈ 𝓝 x₀ :=
    Filter.inter_mem (e.open_source.mem_nhds hx₀)
      (hcont_e.preimage_mem_nhds (Metric.ball_mem_nhds (e x₀) hr_pos))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnear_nhds
  let L₁ : ℝ := max 1 (max K C_d)
  let L₂ : ℝ := max (p z_min)⁻¹ (max (p z_max) (max ‖fderiv ℝ p z_grad‖ (r / ε)))
  let L : ℝ := max L₁ L₂
  have hL_one : 1 ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos hL_one
  have hK_le : K ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hCd_le : C_d ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hpmin_le : (p z_min)⁻¹ ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hpmax_le : p z_max ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hgrad_le : ‖fderiv ℝ p z_grad‖ ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hnear_le : r / ε ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hL_inv_le : L⁻¹ ≤ p z_min := by
    have h1 : 1 ≤ L * p z_min := by
      have h := mul_le_mul_of_nonneg_right hpmin_le hp_min_pos.le
      rwa [inv_mul_cancel₀ hp_min_pos.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)
    rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul] at h2
    exact h2
  have hrL_le : r / L ≤ ε := (div_le_iff₀ hL_pos).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε_pos).mp hnear_le)
  exact ⟨{
    e := e
    r := r
    L := L
    p := p
    r_pos := hr_pos
    r_le := hr_le
    L_one := hL_one
    mem := hx₀
    disk := hdisk
    smooth := he_smooth
    smooth_symm := he_symm_smooth
    bilip := fun z hz z' hz' => by
      have h1 := hU_bilip (e.symm z) (hmaps z hz) (e.symm z') (hmaps z' hz')
      rw [e.right_inv (hdisk hz), e.right_inv (hdisk hz')] at h1
      exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)),
        h1.2.trans (mul_le_mul_of_nonneg_right hK_le dist_nonneg)⟩
    deriv_symm := fun z hz v =>
      (hderiv z hz v).trans (mul_le_mul_of_nonneg_right hCd_le (norm_nonneg v))
    p_smooth := hp_smooth
    p_lower := fun z hz => hL_inv_le.trans (hp_min hz)
    p_upper := fun z hz => (hp_max hz).trans hpmax_le
    p_grad := fun z hz => (hgrad_max hz).trans hgrad_le
    near := fun x hx => by
      have hx' := hε_sub (Metric.ball_subset_ball hrL_le hx)
      exact ⟨e x, hx'.2, e.left_inv hx'.1⟩
    laplace := fun U' u hU' hu z hz hzU' => by
      have hΩ : IsOpen (e.target ∩ e.symm ⁻¹' U') := by
        rw [isOpen_iff_mem_nhds]
        intro y hy
        exact Filter.inter_mem (e.open_target.mem_nhds hy.1)
          ((he_symm_smooth.continuousOn.continuousAt
            (e.open_target.mem_nhds hy.1)).preimage_mem_nhds (hU'.mem_nhds hy.2))
      have hcomp : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' U') :=
        hu.comp (he_symm_smooth.mono inter_subset_left) (fun _ hy => hy.2)
      have hf : ContDiffOn ℝ ∞ (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' U') :=
        contMDiffOn_iff_contDiffOn.mp hcomp
      exact (YauNodal.Bridge.euclideanLaplacian_eq hΩ hf ⟨hz, hzU'⟩).symm.trans
        (laplace_local he hU' hu hz hzU')
  }⟩

end YauNodal.Surface
