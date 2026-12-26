-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.InteriorChart

/-!
# Unique continuation inside the surface
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Laplacian Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

private lemma interior_chart_equation
    (U : Set S) (hU : IsOpen U) (V u : S → ℝ) (ev : ℝ)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U)
    (heq : ∀ x ∈ U, -laplaceBeltrami u x + V x * u x = ev * u x)
    {x : S} (I : InteriorChart x) {z : Plane}
    (hz : z ∈ I.e.target) (hzU : I.e.symm z ∈ U) :
    Δ (u ∘ I.e.symm) z +
      I.p z * (ev - (V ∘ I.e.symm) z) * (u ∘ I.e.symm) z = 0 := by
  rw [I.laplace U u hU hu z hz hzU]
  dsimp only [Function.comp_apply]
  have h := heq (I.e.symm z) hzU
  linear_combination -(I.p z) * h

private lemma planar_nodal_length_ne_top
    (pPlus Λp : ℝ) (Ω : Set Plane) (p : Plane → ℝ) (pMinus : ℝ)
    (V : Plane → ℝ) (V₀ V₁ ev : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ)
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (hp : ContDiffOn ℝ ∞ p Ω) (hpm : 0 < pMinus)
    (hpb : ∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus)
    (hdp : ∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp)
    (hV : ContDiffOn ℝ ∞ V Ω)
    (hV₀ : ∀ x ∈ Ω, |V x| ≤ V₀)
    (hV₁ : ∀ x ∈ Ω, ‖fderiv ℝ V x‖ ≤ V₁)
    (hu : ContDiffOn ℝ ∞ u Ω)
    (heq : ∀ x ∈ Ω, Δ u x + p x * (ev - V x) * u x = 0)
    (hne : ∃ x ∈ Ω, u x ≠ 0)
    (hroot : RootSquare Ω c s) :
    μH[1] (square c s ∩ nodalSet Ω u) ≠ ⊤ := by
  obtain ⟨C, _, hbound, _⟩ :=
    YauNodal.thm_1_2_a_proved pPlus Λp
  have hb := hbound Ω p pMinus V V₀ V₁ ev u c s
    hΩ hΩc hp hpm hpb hdp hV hV₀ hV₁ hu heq hne hroot
  exact (lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne

private lemma not_nonempty_of_open_subset_finite_length
    {N A : Set Plane} (hfinite : μH[1] N ≠ ⊤)
    (hA : IsOpen A) (hsub : A ⊆ N) :
    ¬ A.Nonempty := by
  intro hne
  apply hfinite
  apply top_unique
  calc
    ⊤ = μH[1] A := (YauNodal.Bridge.hausdorff_one_open hA hne).symm
    _ ≤ μH[1] N := measure_mono hsub

private lemma interior_chart_disk_data
    (U : Set S) (hU : IsOpen U) (V u : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V U)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U)
    {x : S} (I : InteriorChart x) (hxU : x ∈ U) :
    ∃ s V₀ V₁ : ℝ, 0 < s ∧ s ≤ 1 ∧
      Metric.closedBall (I.e x) (3000 * s) ⊆ Metric.closedBall (I.e x) I.r ∧
      (∀ z ∈ Metric.closedBall (I.e x) (3000 * s), I.e.symm z ∈ U) ∧
      ContDiffOn ℝ ∞ (V ∘ I.e.symm) (Metric.ball (I.e x) (3000 * s)) ∧
      ContDiffOn ℝ ∞ (u ∘ I.e.symm) (Metric.ball (I.e x) (3000 * s)) ∧
      (∀ z ∈ Metric.ball (I.e x) (3000 * s), |(V ∘ I.e.symm) z| ≤ V₀) ∧
      (∀ z ∈ Metric.ball (I.e x) (3000 * s),
        ‖fderiv ℝ (V ∘ I.e.symm) z‖ ≤ V₁) := by
  let H : Set Plane := I.e.target ∩ I.e.symm ⁻¹' U
  have hHo : IsOpen H := I.e.isOpen_inter_preimage_symm hU
  have hxH : I.e x ∈ H := by
    refine ⟨I.e.map_source I.mem, ?_⟩
    change I.e.symm (I.e x) ∈ U
    rw [I.e.left_inv I.mem]
    exact hxU
  have hIsmooth :
      ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (I.e.symm : Plane → S) H :=
    I.smooth_symm.mono (show H ⊆ I.e.target from inter_subset_left)
  have hmap : MapsTo (I.e.symm : Plane → S) H U :=
    fun _ hz => hz.2
  have hVsmooth : ContDiffOn ℝ ∞ (V ∘ I.e.symm) H :=
    (hV.comp hIsmooth hmap).contDiffOn
  have husmooth : ContDiffOn ℝ ∞ (u ∘ I.e.symm) H :=
    (hu.comp hIsmooth hmap).contDiffOn
  have hVat : ContDiffAt ℝ ∞ (V ∘ I.e.symm) (I.e x) :=
    hVsmooth.contDiffAt (hHo.mem_nhds hxH)
  have hLip : LipNear (V ∘ I.e.symm) (I.e x) :=
    LipNear.of_contDiffAt (hVat.of_le (by simp))
  obtain ⟨V₀, _, hb₀⟩ := hLip.eventually_bound
  obtain ⟨V₁, _, hb₁⟩ := hLip.eventually_fderiv
  have hN : H ∩ {z : Plane |
      |(V ∘ I.e.symm) z| ≤ V₀ ∧
        ‖fderiv ℝ (V ∘ I.e.symm) z‖ ≤ V₁} ∈ 𝓝 (I.e x) :=
    inter_mem (hHo.mem_nhds hxH) (hb₀.and hb₁)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hN
  let a : ℝ := min 1 (min I.r δ)
  have ha0 : 0 < a := lt_min zero_lt_one (lt_min I.r_pos hδ)
  have ha1 : a ≤ 1 := min_le_left _ _
  have har : a ≤ I.r :=
    (min_le_right 1 (min I.r δ)).trans (min_le_left I.r δ)
  have haδ : a ≤ δ :=
    (min_le_right 1 (min I.r δ)).trans (min_le_right I.r δ)
  let s : ℝ := a / 6000
  have hs0 : 0 < s := by
    dsimp only [s]
    positivity
  have hs1 : s ≤ 1 := by
    dsimp only [s]
    linarith
  have hsR : 3000 * s ≤ I.r := by
    dsimp only [s]
    linarith
  have hsδ : 3000 * s < δ := by
    dsimp only [s]
    linarith
  have hclosed : Metric.closedBall (I.e x) (3000 * s) ⊆
      H ∩ {z : Plane |
        |(V ∘ I.e.symm) z| ≤ V₀ ∧
          ‖fderiv ℝ (V ∘ I.e.symm) z‖ ≤ V₁} := by
    intro z hz
    apply hδsub
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hsδ)
  have hDsub : Metric.ball (I.e x) (3000 * s) ⊆ H := by
    intro z hz
    exact (hclosed (Metric.ball_subset_closedBall hz)).1
  refine ⟨s, V₀, V₁, hs0, hs1, ?_, ?_,
    hVsmooth.mono hDsub, husmooth.mono hDsub, ?_, ?_⟩
  · intro z hz
    exact Metric.mem_closedBall.mpr
      ((Metric.mem_closedBall.mp hz).trans hsR)
  · intro z hz
    exact (hclosed hz).1.2
  · intro z hz
    exact (hclosed (Metric.ball_subset_closedBall hz)).2.1
  · intro z hz
    exact (hclosed (Metric.ball_subset_closedBall hz)).2.2

private lemma center_mem_interior_square (c : Plane) {s : ℝ} (hs : 0 < s) :
    c ∈ interior (square c s) := by
  let B : Set Plane := {y | ∀ i : Fin 2, |y i - c i| < s / 2}
  have hBo : IsOpen B := by
    simp only [B, setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (by fun_prop) continuous_const
  have hBsub : B ⊆ square c s := by
    intro y hy
    change ∀ i : Fin 2, |y i - c i| ≤ s / 2
    intro i
    exact (hy i).le
  have hcB : c ∈ B := by
    change ∀ i : Fin 2, |c i - c i| < s / 2
    intro i
    simpa only [sub_self, abs_zero] using (half_pos hs)
  exact (interior_maximal hBsub hBo) hcB

private lemma exists_open_zero_subset
    {x : S} (I : InteriorChart x) (u : S → ℝ)
    {D : Set Plane} (hD : IsOpen D) (hxD : I.e x ∈ D)
    {s : ℝ} (hs : 0 < s)
    (hxcl : x ∈ closure (interior {y : S | u y = 0})) :
    ∃ A : Set Plane, IsOpen A ∧ A.Nonempty ∧
      A ⊆ square (I.e x) s ∩ nodalSet D (u ∘ I.e.symm) := by
  let Z : Set S := interior {y : S | u y = 0}
  let B : Set Plane := D ∩ interior (square (I.e x) s)
  have hBo : IsOpen B := hD.inter isOpen_interior
  let G : Set S := I.e.source ∩ I.e ⁻¹' B
  have hGo : IsOpen G := I.e.isOpen_inter_preimage hBo
  have hxG : x ∈ G :=
    ⟨I.mem, hxD, center_mem_interior_square (I.e x) hs⟩
  have hmeet : (G ∩ Z).Nonempty := by
    simpa only [Z, inter_comm] using
      (mem_closure_iff.mp hxcl) G hGo hxG
  obtain ⟨z, hzG, hzZ⟩ := hmeet
  let A : Set Plane := B ∩ (I.e.target ∩ I.e.symm ⁻¹' Z)
  have hAo : IsOpen A :=
    hBo.inter
      (I.e.isOpen_inter_preimage_symm (show IsOpen Z from isOpen_interior))
  refine ⟨A, hAo, ?_, ?_⟩
  · refine ⟨I.e z, ?_⟩
    change I.e z ∈ B ∧ I.e z ∈ I.e.target ∧ I.e.symm (I.e z) ∈ Z
    refine ⟨hzG.2, I.e.map_source hzG.1, ?_⟩
    rw [I.e.left_inv hzG.1]
    exact hzZ
  · intro y hy
    rcases hy with ⟨hyB, _, hyZ⟩
    refine ⟨
      (interior_subset :
        interior (square (I.e x) s) ⊆ square (I.e x) s) hyB.2,
      hyB.1, ?_⟩
    change u (I.e.symm y) = 0
    exact (interior_subset :
      interior {y : S | u y = 0} ⊆ {y : S | u y = 0}) hyZ

private lemma zero_interior_of_chart
    (U : Set S) (hU : IsOpen U) (V u : S → ℝ) (ev : ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V U)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U)
    (heq : ∀ x ∈ U, -laplaceBeltrami u x + V x * u x = ev * u x)
    {x : S} (I : InteriorChart x) (hxU : x ∈ U)
    (hxcl : x ∈ closure (interior {y : S | u y = 0})) :
    x ∈ interior {y : S | u y = 0} := by
  classical
  obtain ⟨s, V₀, V₁, hs, hs1, hsmall, hback, hVd, hud, hV₀, hV₁⟩ :=
    interior_chart_disk_data U hU V u hV hu I hxU
  let D : Set Plane := Metric.ball (I.e x) (3000 * s)
  have hDo : IsOpen D := Metric.isOpen_ball
  have hxD : I.e x ∈ D :=
    Metric.mem_ball_self (mul_pos (by norm_num) hs)
  have hDsmall : D ⊆ Metric.closedBall (I.e x) I.r := by
    intro z hz
    exact hsmall (Metric.ball_subset_closedBall hz)
  have hDt : D ⊆ I.e.target := fun _ hz => I.disk (hDsmall hz)
  have hDU : ∀ z ∈ D, I.e.symm z ∈ U := by
    intro z hz
    exact hback z (Metric.ball_subset_closedBall hz)
  have hDconv : Convex ℝ D := convex_ball _ _
  have hDc : IsConnected D :=
    ⟨⟨I.e x, hxD⟩, hDconv.isPreconnected⟩
  have hroot : RootSquare D (I.e x) s := by
    refine ⟨hs, hs1, ?_⟩
    intro z hz
    apply Metric.mem_ball.mpr
    apply lt_of_lt_of_le (Metric.mem_ball.mp hz)
    dsimp only [diskRatio]
    linarith
  have hpd : ContDiffOn ℝ ∞ I.p D := I.p_smooth.mono hDt
  have hpm : 0 < I.L⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le zero_lt_one I.L_one)
  have hpb : ∀ z ∈ D, I.L⁻¹ ≤ I.p z ∧ I.p z ≤ I.L := by
    intro z hz
    exact ⟨I.p_lower z (hDsmall hz), I.p_upper z (hDsmall hz)⟩
  have hdp : ∀ z ∈ D, ‖fderiv ℝ I.p z‖ ≤ I.L := by
    intro z hz
    exact I.p_grad z (hDsmall hz)
  have hEqD : ∀ z ∈ D, Δ (u ∘ I.e.symm) z +
      I.p z * (ev - (V ∘ I.e.symm) z) * (u ∘ I.e.symm) z = 0 := by
    intro z hz
    exact interior_chart_equation U hU V u ev hu heq I
      (hDt hz) (hDU z hz)
  have hzeroD : ∀ z ∈ D, (u ∘ I.e.symm) z = 0 := by
    intro z hz
    by_contra hz0
    have hfinite :
        μH[1] (square (I.e x) s ∩ nodalSet D (u ∘ I.e.symm)) ≠ ⊤ :=
      planar_nodal_length_ne_top I.L I.L D I.p I.L⁻¹
        (V ∘ I.e.symm) V₀ V₁ ev (u ∘ I.e.symm) (I.e x) s
        hDo hDc hpd hpm hpb hdp hVd hV₀ hV₁ hud hEqD
        ⟨z, hz, hz0⟩ hroot
    obtain ⟨A, hAo, hAne, hAsub⟩ :=
      exists_open_zero_subset I u hDo hxD hs hxcl
    exact (not_nonempty_of_open_subset_finite_length hfinite hAo hAsub) hAne
  have hImo : IsOpen (I.e.symm '' D) :=
    I.e.symm.isOpen_image_of_subset_source hDo hDt
  have hImsub : I.e.symm '' D ⊆ {y : S | u y = 0} := by
    rintro y ⟨z, hz, rfl⟩
    exact hzeroD z hz
  exact (interior_maximal hImsub hImo)
    ⟨I.e x, hxD, I.e.left_inv I.mem⟩

/-- A solution on a connected open set that vanishes on a nonempty open subset is zero. -/
theorem interior_unique (U : Set S) (hU : IsOpen U) (hUc : IsConnected U) (V u : S → ℝ) (ev : ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V U) (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U)
    (heq : ∀ x ∈ U, -laplaceBeltrami u x + V x * u x = ev * u x) (hne : ∃ x ∈ U, u x ≠ 0)
    (W : Set S) (hW : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty) : ∃ x ∈ W, u x ≠ 0 := by
  classical
  by_contra hnot
  have hzero : ∀ x ∈ W, u x = 0 := by
    intro x hx
    by_contra hx0
    exact hnot ⟨x, hx, hx0⟩
  let Z : Set S := interior {x : S | u x = 0}
  have hZo : IsOpen Z := isOpen_interior
  have hWZ : W ⊆ Z :=
    interior_maximal (show W ⊆ {x : S | u x = 0} from hzero) hW
  have hcl : U ∩ closure Z ⊆ Z := by
    rintro x ⟨hxU, hxcl⟩
    obtain ⟨I⟩ := exists_interiorChart x
    exact zero_interior_of_chart U hU V u ev hV hu heq I hxU hxcl
  have hBo : IsOpen (U \ closure Z) :=
    hU.sdiff isClosed_closure
  have hcover : U ⊆ Z ∪ (U \ closure Z) := by
    intro x hxU
    by_cases hxcl : x ∈ closure Z
    · exact Or.inl (hcl ⟨hxU, hxcl⟩)
    · exact Or.inr ⟨hxU, hxcl⟩
  obtain ⟨w, hwW⟩ := hWne
  have hleft : (U ∩ Z).Nonempty :=
    ⟨w, hWU hwW, hWZ hwW⟩
  obtain ⟨a, haU, ha0⟩ := hne
  have haZ : a ∉ Z := by
    intro ha
    exact ha0 ((interior_subset :
      interior {x : S | u x = 0} ⊆ {x : S | u x = 0}) ha)
  have haCl : a ∉ closure Z := by
    intro ha
    exact haZ (hcl ⟨haU, ha⟩)
  have hright : (U ∩ (U \ closure Z)).Nonempty :=
    ⟨a, haU, haU, haCl⟩
  obtain ⟨b, _, hbZ, hbB⟩ :=
    hUc.isPreconnected Z (U \ closure Z) hZo hBo hcover hleft hright
  exact hbB.2 (subset_closure hbZ)

end YauNodal.Surface
