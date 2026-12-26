-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.LowerPlane
public import YauNodal.Surface.InteriorChart

/-!
# The lower bound of Corollary 1.5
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

open Metric Laplacian in
/-- For large `λ` the nodal length is at least `c √λ`, for every boundary condition. -/
theorem lower_bound (M : Set S) (hM : IsC11Domain M) :
    ∃ c lam₀ : ℝ, 0 < c ∧ 0 < lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∀ (α : S → ENNReal) (σ τ u : S → ℝ), IsEigenfunction M 0 α σ τ lam u →
        ENNReal.ofReal (c * Real.sqrt lam) ≤ nodalLength M u := by
  have hne : (interior M).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hM.boundary_nonempty
    obtain ⟨e, _, f, hx₀_src, hf, _, hgraph⟩ := hM.graph x₀ hx₀
    have hx₀_M : x₀ ∈ M := hM.isCompact.isClosed.frontier_subset hx₀
    have hy₀_le : f (e x₀ 0) ≤ e x₀ 1 := by
      have hmem : x₀ ∈ {y ∈ e.source | f (e y 0) ≤ e y 1} := hgraph ▸ ⟨hx₀_M, hx₀_src⟩
      exact hmem.2
    have hcoord : ∀ i : Fin 2, Continuous (fun z : Plane => z i) := fun i =>
      continuousOn_univ.1
        (OAI.SharpNodal.Geometry.smoothOn_component
          (contDiffOn_id : ContDiffOn ℝ ∞ (id : Plane → Plane) univ) i).continuousOn
    let L : Fin 2 → (Plane →L[ℝ] ℝ) := fun i =>
      { toFun := fun z => z i
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp
        cont := hcoord i }
    have hsing : ∀ i : Fin 2,
        L i (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = if i = 1 then 1 else 0 := by
      intro i
      have hfderiv : fderiv ℝ (fun z : Plane => z i) 0 = L i :=
        (L i).hasFDerivAt.fderiv
      have hcp := OAI.SharpNodal.Geometry.coordPartial_component i 1 0
      change fderiv ℝ (fun z : Plane => z i) 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        if i = 1 then 1 else 0 at hcp
      rw [hfderiv] at hcp
      exact hcp
    have hcont_line :
        Continuous (fun s : ℝ => e x₀ + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hopen_pre :
        IsOpen {s : ℝ | e x₀ + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ e.target} :=
      e.open_target.preimage hcont_line
    have hmem0 :
        (0 : ℝ) ∈ {s : ℝ | e x₀ + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ e.target} := by
      simpa using e.map_source hx₀_src
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hopen_pre 0 hmem0
    set w : Plane := e x₀ + (δ / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hw_tgt : w ∈ e.target :=
      hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    have hw0 : w 0 = e x₀ 0 := by
      change L 0 (e x₀ + (δ / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = L 0 (e x₀)
      rw [map_add, map_smul, hsing 0]
      simp [show (0 : Fin 2) ≠ 1 by decide]
    have hw1 : w 1 = e x₀ 1 + δ / 2 := by
      change L 1 (e x₀ + (δ / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = L 1 (e x₀) + δ / 2
      rw [map_add, map_smul, hsing 1]
      simp
    have hw_lt : f (w 0) < w 1 := by
      rw [hw0, hw1]
      linarith
    set V : Set Plane := e.target ∩ {z : Plane | f (z 0) < z 1}
    have hV_open : IsOpen V :=
      e.open_target.inter (isOpen_lt (hf.continuous.comp (hcoord 0)) (hcoord 1))
    have hU_open : IsOpen (e.source ∩ e ⁻¹' V) := by
      rw [isOpen_iff_mem_nhds]
      intro y ⟨hy_src, hyV⟩
      exact Filter.inter_mem (e.open_source.mem_nhds hy_src)
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds hy_src)).preimage_mem_nhds
          (hV_open.mem_nhds hyV))
    have hU_sub : e.source ∩ e ⁻¹' V ⊆ M := by
      intro y ⟨hy_src, hyV⟩
      have hy_mem : y ∈ M ∩ e.source := by
        rw [hgraph]
        exact ⟨hy_src, hyV.2.le⟩
      exact hy_mem.1
    refine ⟨e.symm w, mem_interior.2 ⟨e.source ∩ e ⁻¹' V, hU_sub, hU_open, e.map_target hw_tgt, ?_⟩⟩
    change e (e.symm w) ∈ V
    rw [e.right_inv hw_tgt]
    exact ⟨hw_tgt, hw_lt⟩
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨I⟩ := exists_interiorChart x₁
  have hsymm_cont : ContinuousAt I.e.symm (I.e x₁) :=
    I.smooth_symm.continuousOn.continuousAt (I.e.open_target.mem_nhds (I.e.map_source I.mem))
  have hmem_nhds : I.e.symm ⁻¹' interior M ∈ 𝓝 (I.e x₁) := by
    refine hsymm_cont.preimage_mem_nhds ?_
    rw [I.e.left_inv I.mem]
    exact isOpen_interior.mem_nhds hx₁
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.1 hmem_nhds
  set r : ℝ := min I.r r₁
  have hr_pos : 0 < r := lt_min I.r_pos hr₁_pos
  have hball_closed : ball (I.e x₁) r ⊆ closedBall (I.e x₁) I.r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))
  have hball_tgt : ball (I.e x₁) r ⊆ I.e.target := hball_closed.trans I.disk
  have hball_int : MapsTo I.e.symm (ball (I.e x₁) r) (interior M) :=
    fun _ hw => hr₁_sub (ball_subset_ball (min_le_right _ _) hw)
  obtain ⟨c, lam₀, hc_pos, hlam₀_pos, hplanar⟩ := planar_lower I.L r I.L_one hr_pos
  have hL_pos : 0 < I.L := lt_of_lt_of_le zero_lt_one I.L_one
  refine ⟨c / I.L, lam₀, div_pos hc_pos hL_pos, hlam₀_pos, fun lam hlam α σ τ u hu => ?_⟩
  set U : Plane → ℝ := u ∘ I.e.symm
  have hU_smooth : ContDiffOn ℝ ∞ U (ball (I.e x₁) r) :=
    contMDiffOn_iff_contDiffOn.1 (hu.smooth.comp (I.smooth_symm.mono hball_tgt) hball_int)
  have hU_eq : ∀ w ∈ ball (I.e x₁) r, Δ U w = -(I.p w * lam * U w) := by
    intro w hw
    have hw_tgt : w ∈ I.e.target := hball_tgt hw
    have hw_int : I.e.symm w ∈ interior M := hball_int hw
    have hlap : Δ U w = I.p w * laplaceBeltrami u (I.e.symm w) :=
      I.laplace (interior M) u isOpen_interior hu.smooth w hw_tgt hw_int
    have heqn := hu.equation (I.e.symm w) hw_int
    simp only [Pi.zero_apply, zero_mul, add_zero] at heqn
    have hlb : laplaceBeltrami u (I.e.symm w) = -(lam * U w) := by
      dsimp only [U, Function.comp_apply]
      linarith
    rw [hlap, hlb]
    ring
  have hU_p : ∀ w ∈ ball (I.e x₁) r, I.L⁻¹ ≤ I.p w ∧ I.p w ≤ I.L :=
    fun w hw => ⟨I.p_lower w (hball_closed hw), I.p_upper w (hball_closed hw)⟩
  set N : Set Plane := {w : Plane | w ∈ ball (I.e x₁) r ∧ U w = 0}
  have hlen_plane : ENNReal.ofReal (c * Real.sqrt lam) ≤ μH[1] N :=
    hplanar lam hlam (I.e x₁) U I.p hU_smooth hU_eq hU_p
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  change ENNReal.ofReal (c / I.L * Real.sqrt lam) ≤ μH[1] {x | x ∈ interior M ∧ u x = 0}
  have himg_eq : I.e '' (I.e.symm '' N) = N := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hwN, rfl⟩, rfl⟩
      rwa [I.e.right_inv (hball_tgt hwN.1)]
    · intro hzN
      exact ⟨I.e.symm z, ⟨z, hzN, rfl⟩, I.e.right_inv (hball_tgt hzN.1)⟩
  set K : NNReal := Real.toNNReal I.L
  have hK : (K : ℝ) = I.L := Real.coe_toNNReal I.L hL_pos.le
  have hlip : LipschitzOnWith K I.e (I.e.symm '' N) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨w, hwN, rfl⟩ _ ⟨w', hw'N, rfl⟩
    have hw_cb : w ∈ closedBall (I.e x₁) I.r := hball_closed hwN.1
    have hw'_cb : w' ∈ closedBall (I.e x₁) I.r := hball_closed hw'N.1
    rw [I.e.right_inv (I.disk hw_cb), I.e.right_inv (I.disk hw'_cb), dist_eq_norm, hK]
    exact (I.bilip w hw_cb w' hw'_cb).2
  have himg : μH[1] N ≤ ENNReal.ofReal I.L * μH[1] (I.e.symm '' N) := by
    have h := hlip.hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1)
    rw [himg_eq] at h
    rw [← hK]
    simpa using h
  have hsub_nodal : I.e.symm '' N ⊆ {x | x ∈ interior M ∧ u x = 0} := by
    rintro _ ⟨w, hwN, rfl⟩
    exact ⟨hball_int hwN.1, hwN.2⟩
  have hle : ENNReal.ofReal (c * Real.sqrt lam) ≤
      ENNReal.ofReal I.L * μH[1] {x | x ∈ interior M ∧ u x = 0} :=
    hlen_plane.trans (himg.trans (mul_le_mul' le_rfl (measure_mono hsub_nodal)))
  have hL_ne_zero : ENNReal.ofReal I.L ≠ 0 := (ENNReal.ofReal_pos.2 hL_pos).ne'
  have hmul : ENNReal.ofReal I.L * ENNReal.ofReal (c / I.L * Real.sqrt lam) ≤
      ENNReal.ofReal I.L * μH[1] {x | x ∈ interior M ∧ u x = 0} := by
    rw [← ENNReal.ofReal_mul hL_pos.le,
      show I.L * (c / I.L * Real.sqrt lam) = c * Real.sqrt lam by
        rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, mul_comm I.L c, mul_assoc c I.L,
          mul_inv_cancel₀ hL_pos.ne', mul_one]]
    exact hle
  calc
    ENNReal.ofReal (c / I.L * Real.sqrt lam)
        = (ENNReal.ofReal I.L)⁻¹ *
            (ENNReal.ofReal I.L * ENNReal.ofReal (c / I.L * Real.sqrt lam)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hL_ne_zero ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal I.L)⁻¹ *
          (ENNReal.ofReal I.L * μH[1] {x | x ∈ interior M ∧ u x = 0}) :=
        mul_le_mul' le_rfl hmul
    _ = μH[1] {x | x ∈ interior M ∧ u x = 0} := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hL_ne_zero ENNReal.ofReal_ne_top, one_mul]

end YauNodal.Surface
