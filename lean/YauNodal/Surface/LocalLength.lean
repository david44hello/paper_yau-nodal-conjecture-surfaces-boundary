-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.InteriorChart
public import YauNodal.Surface.ChartMeasure

/-!
# Length and growth on small balls in the interior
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

private lemma growth_eq_log_sqrt (u : Plane → ℝ) (c : Plane) (s : ℝ) :
    YauNodal.growth u c s =
      Real.log (Real.sqrt (∫ z in Metric.ball c (1000 * s), u z ^ 2) /
        Real.sqrt (∫ z in Metric.ball c s, u z ^ 2)) := by
  simp only [YauNodal.growth, YauNodal.diskL2, YauNodal.diskRatio]

private lemma chart_ball_inclusions {x₀ x : S} (I : InteriorChart x₀) {ℓ : ℝ}
    (hx : x ∈ Metric.ball x₀ (I.r / (100 * (4000 * I.L ^ 2) * I.L)))
    (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ I.r / (100 * (4000 * I.L ^ 2) * I.L)) :
    let Λ : ℝ := 4000 * I.L ^ 2
    let s : ℝ := 4 * I.L * ℓ / Λ
    Metric.ball (I.e x) (2000 * s) ⊆ Metric.closedBall (I.e x₀) I.r ∧
      MapsTo (I.e.symm : Plane → S) (Metric.ball (I.e x) (2000 * s)) (Metric.ball x (Λ * ℓ)) ∧
      Metric.ball x (ℓ / Λ) ⊆ (I.e.symm : Plane → S) '' Metric.ball (I.e x) (I.L * ℓ / Λ) ∧
      Metric.ball (I.e x) (I.L * ℓ / Λ) ⊆ Metric.ball (I.e x) s ∧
      Metric.ball x (Λ * ℓ) ⊆ (I.e.symm : Plane → S) '' Metric.ball (I.e x₀) I.r := by
  intro Λ s
  have hL_pos : 0 < I.L := lt_of_lt_of_le zero_lt_one I.L_one
  have hΛ_ge : 4000 ≤ Λ := by
    dsimp only [Λ]
    nlinarith [I.L_one]
  have hΛ_one : 1 ≤ Λ := by linarith
  have hΛ_pos : 0 < Λ := by linarith
  let ℓs : ℝ := I.r / (100 * Λ * I.L)
  have hℓs_pos : 0 < ℓs := div_pos I.r_pos (by positivity)
  have hℓs_mul : ℓs * (100 * Λ * I.L) = I.r :=
    div_mul_cancel₀ I.r (by positivity)
  have hr_div_L : I.r / I.L = 100 * Λ * ℓs := by
    rw [div_eq_iff hL_pos.ne', ← hℓs_mul]
    ring
  have hr_div_100Λ : I.L * ℓs = I.r / (100 * Λ) := by
    rw [eq_div_iff (by positivity : (100 * Λ : ℝ) ≠ 0), ← hℓs_mul]
    ring
  have hℓ_le' : ℓ ≤ ℓs := hℓ_le
  have hxx₀ : dist x x₀ < ℓs := Metric.mem_ball.mp hx
  let y : Plane := I.e x
  let Ω : Set Plane := Metric.ball y (2000 * s)
  have h2000s : 2000 * s = 2 * ℓ / I.L := by
    have h1 : 2000 * s = (2 * ℓ * (4000 * I.L)) / (I.L * (4000 * I.L)) := by
      dsimp only [s, Λ]
      ring
    rw [h1, mul_div_mul_right _ _ (by positivity)]
  have hx_near : x ∈ Metric.ball x₀ (I.r / I.L) := by
    rw [Metric.mem_ball, hr_div_L]
    nlinarith [hΛ_one, hℓs_pos]
  obtain ⟨w₀, hw₀_ball, hw₀_eq⟩ := I.near hx_near
  have hw₀_closed : w₀ ∈ Metric.closedBall (I.e x₀) I.r := Metric.ball_subset_closedBall hw₀_ball
  have hw₀_target : w₀ ∈ I.e.target := I.disk hw₀_closed
  have hy_eq : y = w₀ := by
    dsimp only [y]
    rw [← hw₀_eq]
    exact I.e.right_inv hw₀_target
  have hy_closed : y ∈ Metric.closedBall (I.e x₀) I.r := hy_eq ▸ hw₀_closed
  have hsymm_y : I.e.symm y = x := hy_eq ▸ hw₀_eq
  have hx₀_closed : I.e x₀ ∈ Metric.closedBall (I.e x₀) I.r := Metric.mem_closedBall_self I.r_pos.le
  have hsymm_x₀ : I.e.symm (I.e x₀) = x₀ := I.e.left_inv I.mem
  have hy_dist : ‖y - I.e x₀‖ < I.r / (100 * Λ) := by
    have h1 := (I.bilip y hy_closed (I.e x₀) hx₀_closed).2
    rw [hsymm_y, hsymm_x₀] at h1
    have h2 : I.L * dist x x₀ < I.L * ℓs := mul_lt_mul_of_pos_left hxx₀ hL_pos
    linarith [hr_div_100Λ]
  have hΩ_ball : Ω ⊆ Metric.ball (I.e x₀) I.r := by
    intro z hz
    rw [Metric.mem_ball]
    have hzy : dist z y < 2000 * s := Metric.mem_ball.mp hz
    have htri : dist z (I.e x₀) ≤ dist z y + dist y (I.e x₀) := dist_triangle z y (I.e x₀)
    have h2000_le : 2000 * s ≤ 2 * ℓs := by
      rw [h2000s]
      exact (div_le_self (by positivity) I.L_one).trans (by linarith)
    have hdy : dist y (I.e x₀) < I.L * ℓs := by
      rw [dist_eq_norm, hr_div_100Λ]
      exact hy_dist
    have hsum_le : 2 * ℓs + I.L * ℓs ≤ I.r := by
      have h1 : 2 + I.L ≤ 100 * Λ * I.L := by nlinarith [I.L_one, hΛ_one]
      calc 2 * ℓs + I.L * ℓs = ℓs * (2 + I.L) := by ring
        _ ≤ ℓs * (100 * Λ * I.L) := mul_le_mul_of_nonneg_left h1 hℓs_pos.le
        _ = I.r := hℓs_mul
    linarith
  have hΩ_closed : Ω ⊆ Metric.closedBall (I.e x₀) I.r := hΩ_ball.trans Metric.ball_subset_closedBall
  have hΩ_maps : MapsTo (I.e.symm : Plane → S) Ω (Metric.ball x (Λ * ℓ)) := by
    intro z hz
    rw [Metric.mem_ball]
    have h1 := (I.bilip z (hΩ_closed hz) y hy_closed).1
    rw [hsymm_y] at h1
    have hzy : ‖z - y‖ < 2000 * s := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have h2 : I.L * ‖z - y‖ < I.L * (2000 * s) := mul_lt_mul_of_pos_left hzy hL_pos
    have h3 : I.L * (2000 * s) = 2 * ℓ := by
      rw [h2000s, mul_div_cancel₀ _ hL_pos.ne']
    nlinarith [hΛ_ge, hℓ_pos]
  have hball_small : Metric.ball x (ℓ / Λ) ⊆ (I.e.symm : Plane → S) '' Metric.ball y (I.L * ℓ / Λ) := by
    intro q hq
    have hq_near : q ∈ Metric.ball x₀ (I.r / I.L) := by
      rw [Metric.mem_ball, hr_div_L]
      have htri : dist q x₀ ≤ dist q x + dist x x₀ := dist_triangle q x x₀
      have hqx : dist q x < ℓ / Λ := Metric.mem_ball.mp hq
      have hdiv : ℓ / Λ ≤ ℓ := div_le_self hℓ_pos.le hΛ_one
      nlinarith [hΛ_one, hℓ_le', hℓs_pos]
    obtain ⟨w, hw_ball, rfl⟩ := I.near hq_near
    refine ⟨w, ?_, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := (I.bilip w (Metric.ball_subset_closedBall hw_ball) y hy_closed).2
    rw [hsymm_y] at h1
    have h2 : I.L * dist (I.e.symm w) x < I.L * (ℓ / Λ) :=
      mul_lt_mul_of_pos_left (Metric.mem_ball.mp hq) hL_pos
    have h3 : I.L * (ℓ / Λ) = I.L * ℓ / Λ := by ring
    linarith
  have hball_small_s : Metric.ball y (I.L * ℓ / Λ) ⊆ Metric.ball y s := by
    apply Metric.ball_subset_ball
    have hs4 : s = 4 * (I.L * ℓ / Λ) := by
      dsimp only [s]
      ring
    have hnonneg : 0 ≤ I.L * ℓ / Λ := by positivity
    linarith
  have hball_big_near : Metric.ball x (Λ * ℓ) ⊆ (I.e.symm : Plane → S) '' Metric.ball (I.e x₀) I.r := by
    intro q hq
    apply I.near
    rw [Metric.mem_ball, hr_div_L]
    have htri : dist q x₀ ≤ dist q x + dist x x₀ := dist_triangle q x x₀
    have hqx : dist q x < Λ * ℓ := Metric.mem_ball.mp hq
    nlinarith [hΛ_one, hℓ_le', hℓs_pos]
  exact ⟨hΩ_closed, hΩ_maps, hball_small, hball_small_s, hball_big_near⟩

private lemma fderiv_comp_symm_le {x₀ x : S} (I : InteriorChart x₀) {R V₁ : ℝ}
    (hV₁ : 0 ≤ V₁) {V : S → ℝ}
    (hV_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V (Metric.ball x R))
    (hV_grad : ∀ y ∈ Metric.ball x R, ∀ w : TangentSpace 𝓘(ℝ, Plane) y,
      |directional (Metric.ball x R) V y w| ≤ V₁ * ‖w‖)
    {z : Plane} (hz_closed : z ∈ Metric.closedBall (I.e x₀) I.r)
    (hz_ball : I.e.symm z ∈ Metric.ball x R) :
    ‖fderiv ℝ (V ∘ (I.e.symm : Plane → S)) z‖ ≤ I.L * V₁ := by
  have hL_pos : 0 < I.L := lt_of_lt_of_le zero_lt_one I.L_one
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_pos.le hV₁) fun v => ?_
  have hV_diff : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ) V (I.e.symm z) :=
    (hV_smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hz_ball)).mdifferentiableAt (by simp)
  have he_diff : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (I.e.symm : Plane → S) z :=
    (I.smooth_symm.contMDiffAt (I.e.open_target.mem_nhds (I.disk hz_closed))).mdifferentiableAt
      (by simp)
  have hcomp : fderiv ℝ (V ∘ (I.e.symm : Plane → S)) z v =
      directional (Metric.ball x R) V (I.e.symm z)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (I.e.symm : Plane → S) z v) := by
    have hmf : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) (V ∘ (I.e.symm : Plane → S)) z =
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) V (I.e.symm z)).comp
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (I.e.symm : Plane → S) z) :=
      mfderiv_comp z hV_diff he_diff
    have h1 : fderiv ℝ (V ∘ (I.e.symm : Plane → S)) z v =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) (V ∘ (I.e.symm : Plane → S)) z v := by
      rw [mfderiv_eq_fderiv]
      rfl
    dsimp only [directional]
    rw [mfderivWithin_of_isOpen Metric.isOpen_ball hz_ball, h1, hmf]
    rfl
  rw [hcomp, Real.norm_eq_abs]
  calc |directional (Metric.ball x R) V (I.e.symm z)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (I.e.symm : Plane → S) z v)|
      ≤ V₁ * ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (I.e.symm : Plane → S) z v‖ :=
        hV_grad _ hz_ball _
    _ ≤ V₁ * (I.L * ‖v‖) :=
        mul_le_mul_of_nonneg_left (I.deriv_symm z hz_closed v) hV₁
    _ = I.L * V₁ * ‖v‖ := by ring

private lemma growth_ratio_bound {L I₁ I₂ J₁ J₂ : ℝ} (hL : 1 ≤ L)
    (hI₁_pos : 0 < I₁) (hI₁_le_I₂ : I₁ ≤ I₂)
    (hJ₂_le : J₂ ≤ 4 * L ^ 2 * I₂) (hI₁_le : I₁ ≤ 4 * L ^ 2 * J₁)
    (hJ₁_le_J₂ : J₁ ≤ J₂) :
    0 ≤ Real.log (Real.sqrt I₂ / Real.sqrt I₁) ∧
      Real.log (Real.sqrt J₂ / Real.sqrt J₁) ≤
        Real.log (4 * L ^ 2) + Real.log (Real.sqrt I₂ / Real.sqrt I₁) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hI₂_pos : 0 < I₂ := lt_of_lt_of_le hI₁_pos hI₁_le_I₂
  have hJ₁_pos : 0 < J₁ := by
    by_contra h
    push_neg at h
    have : 4 * L ^ 2 * J₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hJ₂_pos : 0 < J₂ := lt_of_lt_of_le hJ₁_pos hJ₁_le_J₂
  have hsqrt_J₂ : Real.sqrt J₂ ≤ 2 * L * Real.sqrt I₂ := by
    calc Real.sqrt J₂ ≤ Real.sqrt (4 * L ^ 2 * I₂) := Real.sqrt_le_sqrt hJ₂_le
      _ = Real.sqrt ((2 * L) ^ 2 * I₂) := by congr 1; ring
      _ = 2 * L * Real.sqrt I₂ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsqrt_I₁ : Real.sqrt I₁ ≤ 2 * L * Real.sqrt J₁ := by
    calc Real.sqrt I₁ ≤ Real.sqrt (4 * L ^ 2 * J₁) := Real.sqrt_le_sqrt hI₁_le
      _ = Real.sqrt ((2 * L) ^ 2 * J₁) := by congr 1; ring
      _ = 2 * L * Real.sqrt J₁ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hquot : Real.sqrt J₂ / Real.sqrt J₁ ≤ (4 * L ^ 2) * (Real.sqrt I₂ / Real.sqrt I₁) := by
    have h1 : 0 < Real.sqrt J₁ := Real.sqrt_pos.mpr hJ₁_pos
    have h2 : 0 < Real.sqrt I₁ := Real.sqrt_pos.mpr hI₁_pos
    rw [show (4 * L ^ 2) * (Real.sqrt I₂ / Real.sqrt I₁) =
        (4 * L ^ 2 * Real.sqrt I₂) / Real.sqrt I₁ by ring]
    rw [div_le_div_iff₀ h1 h2]
    calc Real.sqrt J₂ * Real.sqrt I₁
        ≤ (2 * L * Real.sqrt I₂) * (2 * L * Real.sqrt J₁) :=
          mul_le_mul hsqrt_J₂ hsqrt_I₁ (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * L ^ 2 * Real.sqrt I₂ * Real.sqrt J₁ := by ring
  refine ⟨Real.log_nonneg ((one_le_div (Real.sqrt_pos.mpr hI₁_pos)).mpr (Real.sqrt_le_sqrt hI₁_le_I₂)), ?_⟩
  calc Real.log (Real.sqrt J₂ / Real.sqrt J₁)
      ≤ Real.log ((4 * L ^ 2) * (Real.sqrt I₂ / Real.sqrt I₁)) :=
        Real.log_le_log (div_pos (Real.sqrt_pos.mpr hJ₂_pos) (Real.sqrt_pos.mpr hJ₁_pos)) hquot
    _ = Real.log (4 * L ^ 2) + Real.log (Real.sqrt I₂ / Real.sqrt I₁) :=
        Real.log_mul (by positivity)
          (div_pos (Real.sqrt_pos.mpr hI₂_pos) (Real.sqrt_pos.mpr hI₁_pos)).ne'

private lemma growth_area_bound {x₀ x : S} (I : InteriorChart x₀) {Λ ℓ s : ℝ}
    (hΛ_one : 1 ≤ Λ) (hℓ_pos : 0 < ℓ) (hs_pos : 0 < s)
    {u : S → ℝ}
    (hu_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (Metric.ball x (Λ * ℓ)))
    (hu_bdd : ∃ B : ℝ, ∀ q ∈ Metric.ball x (Λ * ℓ), |u q| ≤ B)
    (hu_pos : 0 < areaL2 u (Metric.ball x (ℓ / Λ)))
    (hΩ_closed : Metric.ball (I.e x) (2000 * s) ⊆ Metric.closedBall (I.e x₀) I.r)
    (hΩ_maps : MapsTo (I.e.symm : Plane → S) (Metric.ball (I.e x) (2000 * s)) (Metric.ball x (Λ * ℓ)))
    (hball_sub_s : Metric.ball x (ℓ / Λ) ⊆ (I.e.symm : Plane → S) '' Metric.ball (I.e x) s)
    (hball_big_near : Metric.ball x (Λ * ℓ) ⊆ (I.e.symm : Plane → S) '' Metric.ball (I.e x₀) I.r) :
    0 ≤ Real.log (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ))) ∧
      YauNodal.growth (u ∘ (I.e.symm : Plane → S)) (I.e x) s ≤
        Real.log (4 * I.L ^ 2) +
          Real.log (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ))) := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  let y : Plane := I.e x
  let Ω : Set Plane := Metric.ball y (2000 * s)
  let U : Plane → ℝ := u ∘ (I.e.symm : Plane → S)
  obtain ⟨B, hB⟩ := hu_bdd
  obtain ⟨_, hfin_big, _, _, _, _⟩ := area_compare_plane (I.e.symm : Plane → S)
    (Metric.ball (I.e x₀) I.r) I.L I.L_one Metric.isOpen_ball.measurableSet measure_ball_lt_top
    (fun z hz z' hz' =>
      I.bilip z (Metric.ball_subset_closedBall hz) z' (Metric.ball_subset_closedBall hz'))
    (fun _ => (0 : ℝ)) continuousOn_const ⟨0, fun _ _ => by simp⟩
  have hfin_ball : μH[2] (Metric.ball x (Λ * ℓ)) < ⊤ :=
    lt_of_le_of_lt (measure_mono hball_big_near) hfin_big
  haveI : IsFiniteMeasure ((μH[2] : Measure S).restrict (Metric.ball x (Λ * ℓ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin_ball⟩
  have hu2_int : IntegrableOn (fun q => u q ^ 2) (Metric.ball x (Λ * ℓ)) μH[2] := by
    refine (integrable_const (B ^ 2)).mono'
      ((hu_smooth.continuousOn.pow 2).aestronglyMeasurable Metric.isOpen_ball.measurableSet) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hqB : |u q| ≤ B := hB q hq
    rw [← sq_abs (u q), sq, sq]
    exact mul_le_mul hqB hqB (abs_nonneg _) ((abs_nonneg _).trans hqB)
  have hball_1000_Ω : Metric.ball y (1000 * s) ⊆ Ω := Metric.ball_subset_ball (by linarith)
  have himg_1000 : (I.e.symm : Plane → S) '' Metric.ball y (1000 * s) ⊆ Metric.ball x (Λ * ℓ) :=
    (Set.image_mono hball_1000_Ω).trans hΩ_maps.image_subset
  obtain ⟨_, _, _, hU2_int_1000, hJ₂_le_img, _⟩ := area_compare_plane (I.e.symm : Plane → S)
    (Metric.ball y (1000 * s)) I.L I.L_one Metric.isOpen_ball.measurableSet measure_ball_lt_top
    (fun z hz z' hz' =>
      I.bilip z (hΩ_closed (hball_1000_Ω hz)) z' (hΩ_closed (hball_1000_Ω hz')))
    u (hu_smooth.continuousOn.mono himg_1000) ⟨B, fun q hq => hB q (himg_1000 hq)⟩
  have hball_s_Ω : Metric.ball y s ⊆ Ω := Metric.ball_subset_ball (by linarith)
  have himg_s : (I.e.symm : Plane → S) '' Metric.ball y s ⊆ Metric.ball x (Λ * ℓ) :=
    (Set.image_mono hball_s_Ω).trans hΩ_maps.image_subset
  obtain ⟨_, _, hu2_int_img_s, _, _, himg_s_le_J₁⟩ := area_compare_plane (I.e.symm : Plane → S)
    (Metric.ball y s) I.L I.L_one Metric.isOpen_ball.measurableSet measure_ball_lt_top
    (fun z hz z' hz' =>
      I.bilip z (hΩ_closed (hball_s_Ω hz)) z' (hΩ_closed (hball_s_Ω hz')))
    u (hu_smooth.continuousOn.mono himg_s) ⟨B, fun q hq => hB q (himg_s hq)⟩
  let I₁ : ℝ := ∫ q in Metric.ball x (ℓ / Λ), u q ^ 2 ∂μH[2]
  let I₂ : ℝ := ∫ q in Metric.ball x (Λ * ℓ), u q ^ 2 ∂μH[2]
  let J₁ : ℝ := ∫ z in Metric.ball y s, U z ^ 2
  let J₂ : ℝ := ∫ z in Metric.ball y (1000 * s), U z ^ 2
  have hI₁_pos : 0 < I₁ := Real.sqrt_pos.mp hu_pos
  have hball_sub_big : Metric.ball x (ℓ / Λ) ⊆ Metric.ball x (Λ * ℓ) := by
    apply Metric.ball_subset_ball
    calc ℓ / Λ ≤ ℓ := div_le_self hℓ_pos.le hΛ_one
      _ = 1 * ℓ := (one_mul ℓ).symm
      _ ≤ Λ * ℓ := mul_le_mul_of_nonneg_right hΛ_one hℓ_pos.le
  have hI₁_le_I₂ : I₁ ≤ I₂ :=
    setIntegral_mono_set hu2_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hball_sub_big h)
  have hJ₂_le : J₂ ≤ 4 * I.L ^ 2 * I₂ := by
    have hmono : ∫ q in (I.e.symm : Plane → S) '' Metric.ball y (1000 * s), u q ^ 2 ∂μH[2] ≤ I₂ :=
      setIntegral_mono_set hu2_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ h => himg_1000 h)
    calc J₂ ≤ 4 * I.L ^ 2 *
            ∫ q in (I.e.symm : Plane → S) '' Metric.ball y (1000 * s), u q ^ 2 ∂μH[2] :=
          hJ₂_le_img
      _ ≤ 4 * I.L ^ 2 * I₂ := mul_le_mul_of_nonneg_left hmono (by positivity)
  have hI₁_le : I₁ ≤ 4 * I.L ^ 2 * J₁ := by
    have hmono : I₁ ≤ ∫ q in (I.e.symm : Plane → S) '' Metric.ball y s, u q ^ 2 ∂μH[2] :=
      setIntegral_mono_set hu2_int_img_s (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ h => hball_sub_s h)
    exact hmono.trans himg_s_le_J₁
  have hball_s_1000 : Metric.ball y s ⊆ Metric.ball y (1000 * s) :=
    Metric.ball_subset_ball (by linarith)
  have hJ₁_le_J₂ : J₁ ≤ J₂ :=
    setIntegral_mono_set hU2_int_1000 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hball_s_1000 h)
  rw [growth_eq_log_sqrt]
  exact growth_ratio_bound I.L_one hI₁_pos hI₁_le_I₂ hJ₂_le hI₁_le hJ₁_le_J₂

private lemma final_algebra_bound {L C₀ s ℓ ev V₀ V₁ g G : ℝ}
    (hL : 1 ≤ L) (hC₀ : 0 < C₀) (hs_pos : 0 < s) (hs_le : s ≤ ℓ)
    (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁) (hG : 0 ≤ G)
    (hgrowth : g ≤ Real.log (4 * L ^ 2) + G) :
    L * (C₀ * s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + L * V₁) + C₀ * s * (1 + g)) ≤
      (L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2))) *
        (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁) + ℓ * (1 + G)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hL1 : 1 ≤ L ^ 2 := by
    rw [sq]
    simpa using mul_le_mul hL hL zero_le_one hL_pos.le
  have hLL : L ≤ L ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hL_pos.le hL
  have hlogL : 0 ≤ Real.log (4 * L ^ 2) := Real.log_nonneg (by linarith)
  have hsqrt_V : Real.sqrt (|ev| + 1 + V₀ + L * V₁) ≤ L * Real.sqrt (|ev| + 1 + V₀ + V₁) := by
    have hA0 : 0 ≤ |ev| + 1 + V₀ := by linarith [abs_nonneg ev]
    have hA : |ev| + 1 + V₀ ≤ L ^ 2 * (|ev| + 1 + V₀) := le_mul_of_one_le_left hA0 hL1
    have hB' : L * V₁ ≤ L ^ 2 * V₁ := mul_le_mul_of_nonneg_right hLL hV₁
    calc Real.sqrt (|ev| + 1 + V₀ + L * V₁)
        ≤ Real.sqrt (L ^ 2 * (|ev| + 1 + V₀ + V₁)) := by
          apply Real.sqrt_le_sqrt
          calc |ev| + 1 + V₀ + L * V₁
              ≤ L ^ 2 * (|ev| + 1 + V₀) + L ^ 2 * V₁ := add_le_add hA hB'
            _ = L ^ 2 * (|ev| + 1 + V₀ + V₁) := by ring
      _ = L * Real.sqrt (|ev| + 1 + V₀ + V₁) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL_pos.le]
  have hs2_le : s ^ 2 ≤ ℓ ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hs_le hs_le hs_pos.le (hs_pos.le.trans hs_le)
  have hterm1 : L * (C₀ * s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + L * V₁)) ≤
      (L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2))) * (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁)) := by
    have h1 : s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + L * V₁) ≤
        ℓ ^ 2 * (L * Real.sqrt (|ev| + 1 + V₀ + V₁)) :=
      mul_le_mul hs2_le hsqrt_V (Real.sqrt_nonneg _) (sq_nonneg _)
    have h3 : L ^ 2 * C₀ ≤ L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2)) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    calc L * (C₀ * s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + L * V₁))
        = L * (C₀ * (s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + L * V₁))) := by ring
      _ ≤ L * (C₀ * (ℓ ^ 2 * (L * Real.sqrt (|ev| + 1 + V₀ + V₁)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC₀.le) hL_pos.le
      _ = (L ^ 2 * C₀) * (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁)) := by ring
      _ ≤ (L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2))) *
            (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
  have hterm2 : L * (C₀ * s * (1 + g)) ≤
      (L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2))) * (ℓ * (1 + G)) := by
    have h1 : 1 + g ≤ (1 + Real.log (4 * L ^ 2)) * (1 + G) := by
      have hprod : 0 ≤ Real.log (4 * L ^ 2) * G := mul_nonneg hlogL hG
      calc 1 + g ≤ 1 + (Real.log (4 * L ^ 2) + G) := by linarith
        _ ≤ 1 + Real.log (4 * L ^ 2) + G + Real.log (4 * L ^ 2) * G := by linarith
        _ = (1 + Real.log (4 * L ^ 2)) * (1 + G) := by ring
    have h2 : s * (1 + g) ≤ ℓ * ((1 + Real.log (4 * L ^ 2)) * (1 + G)) := by
      calc s * (1 + g)
          ≤ s * ((1 + Real.log (4 * L ^ 2)) * (1 + G)) :=
            mul_le_mul_of_nonneg_left h1 hs_pos.le
        _ ≤ ℓ * ((1 + Real.log (4 * L ^ 2)) * (1 + G)) :=
            mul_le_mul_of_nonneg_right hs_le (by positivity)
    have h4 : L * C₀ * (1 + Real.log (4 * L ^ 2)) ≤ L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2)) := by
      calc L * C₀ * (1 + Real.log (4 * L ^ 2))
          = L * (C₀ * (1 + Real.log (4 * L ^ 2))) := by ring
        _ ≤ L ^ 2 * (C₀ * (1 + Real.log (4 * L ^ 2))) :=
            mul_le_mul_of_nonneg_right hLL (by positivity)
        _ = L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2)) := by ring
    calc L * (C₀ * s * (1 + g))
        = L * (C₀ * (s * (1 + g))) := by ring
      _ ≤ L * (C₀ * (ℓ * ((1 + Real.log (4 * L ^ 2)) * (1 + G)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC₀.le) hL_pos.le
      _ = (L * C₀ * (1 + Real.log (4 * L ^ 2))) * (ℓ * (1 + G)) := by ring
      _ ≤ (L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2))) * (ℓ * (1 + G)) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg (hs_pos.le.trans hs_le) (add_nonneg zero_le_one hG))
  calc L * (C₀ * s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + L * V₁) + C₀ * s * (1 + g))
      = L * (C₀ * s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + L * V₁)) + L * (C₀ * s * (1 + g)) := by ring
    _ ≤ (L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2))) * (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁)) +
          (L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2))) * (ℓ * (1 + G)) := add_le_add hterm1 hterm2
    _ = (L ^ 2 * C₀ * (1 + Real.log (4 * L ^ 2))) *
          (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁) + ℓ * (1 + G)) := by ring

/-- The interior inequality with a constant that does not depend on the bounds of the potential. -/
theorem local_length_gen (x₀ : S) :
    ∃ Λ ℓs C : ℝ, 1 ≤ Λ ∧ 0 < ℓs ∧ ℓs ≤ 1 ∧ 0 < C ∧ ∀ V₀ V₁ : ℝ, 0 ≤ V₀ → 0 ≤ V₁ →
      ∀ x ∈ Metric.ball x₀ ℓs, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓs → ∀ (ev : ℝ) (V u : S → ℝ),
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V (Metric.ball x (Λ * ℓ)) →
        (∀ y ∈ Metric.ball x (Λ * ℓ), |V y| ≤ V₀) →
        (∀ y ∈ Metric.ball x (Λ * ℓ), ∀ w : TangentSpace 𝓘(ℝ, Plane) y,
          |directional (Metric.ball x (Λ * ℓ)) V y w| ≤ V₁ * ‖w‖) →
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (Metric.ball x (Λ * ℓ)) →
        (∀ y ∈ Metric.ball x (Λ * ℓ), -laplaceBeltrami u y + V y * u y = ev * u y) →
        (∃ B : ℝ, ∀ y ∈ Metric.ball x (Λ * ℓ), |u y| ≤ B) →
        0 < areaL2 u (Metric.ball x (ℓ / Λ)) →
        letI : MeasurableSpace S := borel S
        letI : BorelSpace S := ⟨rfl⟩
        μH[1] {y | y ∈ Metric.ball x (ℓ / Λ) ∧ u y = 0} ≤
          ENNReal.ofReal (C * (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁) + ℓ * (1 + Real.log
            (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ)))))) := by
  obtain ⟨I⟩ := exists_interiorChart x₀
  obtain ⟨C₀, hC₀_pos, hthm, _⟩ := YauNodal.thm_1_2_a_proved I.L I.L
  have hL_pos : 0 < I.L := lt_of_lt_of_le zero_lt_one I.L_one
  let Λ : ℝ := 4000 * I.L ^ 2
  have hΛ_one : 1 ≤ Λ := by
    dsimp only [Λ]
    nlinarith [I.L_one]
  have hΛ_pos : 0 < Λ := by linarith
  let ℓs : ℝ := I.r / (100 * Λ * I.L)
  have hℓs_pos : 0 < ℓs := div_pos I.r_pos (by positivity)
  have hℓs_le : ℓs ≤ 1 := by
    dsimp only [ℓs]
    rw [div_le_one (by positivity)]
    nlinarith [I.r_le, I.L_one, hΛ_one]
  have hlogL_nonneg : 0 ≤ Real.log (4 * I.L ^ 2) :=
    Real.log_nonneg (by nlinarith [I.L_one])
  let C : ℝ := I.L ^ 2 * C₀ * (1 + Real.log (4 * I.L ^ 2))
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨Λ, ℓs, C, hΛ_one, hℓs_pos, hℓs_le, hC_pos, ?_⟩
  intro V₀ V₁ hV₀ hV₁ x hx ℓ hℓ_pos hℓ_le ev V u
    hV_smooth hV_bound hV_grad hu_smooth hu_eq hu_bdd hu_pos
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  let y : Plane := I.e x
  let s : ℝ := 4 * I.L * ℓ / Λ
  let Ω : Set Plane := Metric.ball y (2000 * s)
  let U : Plane → ℝ := u ∘ (I.e.symm : Plane → S)
  let V' : Plane → ℝ := V ∘ (I.e.symm : Plane → S)
  have hs_pos : 0 < s := by
    dsimp only [s]
    positivity
  have hs_le_ℓ : s ≤ ℓ := by
    dsimp only [s]
    rw [div_le_iff₀ hΛ_pos]
    dsimp only [Λ]
    have h1 : 4 * I.L ≤ 4000 * I.L ^ 2 := by nlinarith [I.L_one]
    calc 4 * I.L * ℓ ≤ (4000 * I.L ^ 2) * ℓ := mul_le_mul_of_nonneg_right h1 hℓ_pos.le
      _ = ℓ * (4000 * I.L ^ 2) := by ring
  have hs_le_one : s ≤ 1 := hs_le_ℓ.trans (hℓ_le.trans hℓs_le)
  obtain ⟨hΩ_closed, hΩ_maps, hball_small, hball_small_s, hball_big_near⟩ :=
    chart_ball_inclusions I hx hℓ_pos hℓ_le
  have hΩ_target : Ω ⊆ I.e.target := hΩ_closed.trans I.disk
  have hball_small_Ω : Metric.ball y (I.L * ℓ / Λ) ⊆ Ω :=
    hball_small_s.trans (Metric.ball_subset_ball (by linarith))
  have hV'_smooth : ContDiffOn ℝ ∞ V' Ω :=
    contMDiffOn_iff_contDiffOn.mp (hV_smooth.comp (I.smooth_symm.mono hΩ_target) hΩ_maps)
  have hU_smooth : ContDiffOn ℝ ∞ U Ω :=
    contMDiffOn_iff_contDiffOn.mp (hu_smooth.comp (I.smooth_symm.mono hΩ_target) hΩ_maps)
  have hV'_grad : ∀ z ∈ Ω, ‖fderiv ℝ V' z‖ ≤ I.L * V₁ :=
    fun z hz => fderiv_comp_symm_le I hV₁ hV_smooth hV_grad (hΩ_closed hz) (hΩ_maps hz)
  have hU_nz : ∃ z ∈ Ω, U z ≠ 0 := by
    by_contra hzero
    push_neg at hzero
    have hint0 : ∫ q in Metric.ball x (ℓ / Λ), u q ^ 2 ∂μH[2] = 0 := by
      calc ∫ q in Metric.ball x (ℓ / Λ), u q ^ 2 ∂μH[2]
          = ∫ _ in Metric.ball x (ℓ / Λ), (0 : ℝ) ∂μH[2] :=
            setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun q hq => by
              obtain ⟨w, hw, rfl⟩ := hball_small hq
              have hUw : U w = 0 := hzero w (hball_small_Ω hw)
              dsimp only [U, Function.comp_apply] at hUw
              simp [hUw]
        _ = 0 := by simp
    have harea0 : areaL2 u (Metric.ball x (ℓ / Λ)) = 0 := by
      change Real.sqrt (∫ q in Metric.ball x (ℓ / Λ), u q ^ 2 ∂μH[2]) = 0
      rw [hint0, Real.sqrt_zero]
    linarith [hu_pos]
  have hplane : μH[1] (YauNodal.square y s ∩ YauNodal.nodalSet Ω U) ≤
      ENNReal.ofReal (C₀ * s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + I.L * V₁) +
        C₀ * s * (1 + YauNodal.growth U y s)) := by
    refine hthm Ω I.p I.L⁻¹ V' V₀ (I.L * V₁) ev U y s Metric.isOpen_ball
      ((convex_ball y (2000 * s)).isConnected (Metric.nonempty_ball.mpr (by positivity)))
      (I.p_smooth.mono hΩ_target) (inv_pos.mpr hL_pos)
      (fun z hz => ⟨I.p_lower z (hΩ_closed hz), I.p_upper z (hΩ_closed hz)⟩)
      (fun z hz => I.p_grad z (hΩ_closed hz))
      hV'_smooth (fun z hz => hV_bound _ (hΩ_maps hz)) hV'_grad hU_smooth ?_ hU_nz
      ⟨hs_pos, hs_le_one, by
        dsimp only [Ω, YauNodal.diskRatio]
        exact Metric.ball_subset_ball (by linarith)⟩
    intro z hz
    have h1 : Laplacian.laplacian U z = I.p z * laplaceBeltrami u (I.e.symm z) :=
      I.laplace (Metric.ball x (Λ * ℓ)) u Metric.isOpen_ball hu_smooth z
        (hΩ_target hz) (hΩ_maps hz)
    have h2 := hu_eq (I.e.symm z) (hΩ_maps hz)
    have h3 : laplaceBeltrami u (I.e.symm z) = (V' z - ev) * U z := by
      dsimp only [U, V', Function.comp_apply]
      linarith
    rw [h1, h3]
    ring
  obtain ⟨hG_nonneg, hgrowth⟩ := growth_area_bound I hΛ_one hℓ_pos hs_pos hu_smooth hu_bdd hu_pos
    hΩ_closed hΩ_maps (hball_small.trans (Set.image_mono hball_small_s)) hball_big_near
  let T : Set Plane := Ω ∩ (YauNodal.square y s ∩ YauNodal.nodalSet Ω U)
  have hT_sub_Ω : T ⊆ Ω := Set.inter_subset_left
  have hT_sub_sq : T ⊆ YauNodal.square y s ∩ YauNodal.nodalSet Ω U := Set.inter_subset_right
  have hnodal_sub : {q | q ∈ Metric.ball x (ℓ / Λ) ∧ u q = 0} ⊆ (I.e.symm : Plane → S) '' T := by
    intro q ⟨hq_ball, hq_zero⟩
    obtain ⟨w, hw, rfl⟩ := hball_small hq_ball
    refine ⟨w, ⟨hball_small_Ω hw, ⟨fun j => ?_, hball_small_Ω hw, hq_zero⟩⟩, rfl⟩
    have hcoord : |w j - y j| ≤ ‖w - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - y) j
    have hdist : ‖w - y‖ < I.L * ℓ / Λ := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hs4 : s = 4 * (I.L * ℓ / Λ) := by
      dsimp only [s]
      ring
    have hnonneg : 0 ≤ I.L * ℓ / Λ := by positivity
    linarith
  have hlip : LipschitzOnWith (Real.toNNReal I.L) (I.e.symm : Plane → S) T := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun z hz z' hz' => ?_
    rw [Real.coe_toNNReal I.L hL_pos.le, dist_eq_norm]
    exact (I.bilip z (hΩ_closed (hT_sub_Ω hz)) z' (hΩ_closed (hT_sub_Ω hz'))).1
  have hmeas_lip : μH[1] ((I.e.symm : Plane → S) '' T) ≤ ENNReal.ofReal I.L * μH[1] T := by
    have h := hlip.hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1)
    simpa [ENNReal.rpow_one, ENNReal.ofReal] using h
  calc μH[1] {q | q ∈ Metric.ball x (ℓ / Λ) ∧ u q = 0}
      ≤ μH[1] ((I.e.symm : Plane → S) '' T) := measure_mono hnodal_sub
    _ ≤ ENNReal.ofReal I.L * μH[1] T := hmeas_lip
    _ ≤ ENNReal.ofReal I.L * μH[1] (YauNodal.square y s ∩ YauNodal.nodalSet Ω U) := by gcongr
    _ ≤ ENNReal.ofReal I.L * ENNReal.ofReal
          (C₀ * s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + I.L * V₁) +
            C₀ * s * (1 + YauNodal.growth U y s)) := by gcongr
    _ = ENNReal.ofReal (I.L * (C₀ * s ^ 2 * Real.sqrt (|ev| + 1 + V₀ + I.L * V₁) +
          C₀ * s * (1 + YauNodal.growth U y s))) :=
        (ENNReal.ofReal_mul hL_pos.le).symm
    _ ≤ ENNReal.ofReal (C * (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁) + ℓ * (1 + Real.log
          (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ)))))) :=
        ENNReal.ofReal_le_ofReal (final_algebra_bound I.L_one hC₀_pos hs_pos hs_le_ℓ hV₀ hV₁
          hG_nonneg hgrowth)

/-- The interior inequality between length and growth on small balls, with constants that are
uniform near a point (from Theorem 1.2(a) and isothermal charts). -/
theorem local_length (x₀ : S) :
    ∃ Λ ℓs : ℝ, 1 ≤ Λ ∧ 0 < ℓs ∧ ℓs ≤ 1 ∧ ∀ V₀ V₁ : ℝ, 0 ≤ V₀ → 0 ≤ V₁ → ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ Metric.ball x₀ ℓs, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓs → ∀ (ev : ℝ) (V u : S → ℝ),
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V (Metric.ball x (Λ * ℓ)) →
        (∀ y ∈ Metric.ball x (Λ * ℓ), |V y| ≤ V₀) →
        (∀ y ∈ Metric.ball x (Λ * ℓ), ∀ w : TangentSpace 𝓘(ℝ, Plane) y,
          |directional (Metric.ball x (Λ * ℓ)) V y w| ≤ V₁ * ‖w‖) →
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (Metric.ball x (Λ * ℓ)) →
        (∀ y ∈ Metric.ball x (Λ * ℓ), -laplaceBeltrami u y + V y * u y = ev * u y) →
        (∃ B : ℝ, ∀ y ∈ Metric.ball x (Λ * ℓ), |u y| ≤ B) →
        0 < areaL2 u (Metric.ball x (ℓ / Λ)) →
        letI : MeasurableSpace S := borel S
        letI : BorelSpace S := ⟨rfl⟩
        μH[1] {y | y ∈ Metric.ball x (ℓ / Λ) ∧ u y = 0} ≤
          ENNReal.ofReal (C * (ℓ ^ 2 * (1 + Real.sqrt |ev|) + ℓ * (1 + Real.log
            (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ)))))) := by
  obtain ⟨Λ, ℓs, C', hΛ, hℓs_pos, hℓs_le, hC'_pos, hgen⟩ := local_length_gen x₀
  refine ⟨Λ, ℓs, hΛ, hℓs_pos, hℓs_le, fun V₀ V₁ hV₀ hV₁ => ?_⟩
  have hK_ge : 1 ≤ 1 + V₀ + V₁ := by linarith
  have hK_pos : 0 < 1 + V₀ + V₁ := by linarith
  have hsqrtK_ge : 1 ≤ Real.sqrt (1 + V₀ + V₁) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + V₀ + V₁) := Real.sqrt_le_sqrt hK_ge
  have hsqrtK_pos : 0 < Real.sqrt (1 + V₀ + V₁) := lt_of_lt_of_le zero_lt_one hsqrtK_ge
  refine ⟨C' * Real.sqrt (1 + V₀ + V₁), mul_pos hC'_pos hsqrtK_pos, ?_⟩
  intro x hx ℓ hℓ_pos hℓ_le ev V u hV_smooth hV_bound hV_grad hu_smooth hu_eq hu_bdd hu_pos
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  refine (hgen V₀ V₁ hV₀ hV₁ x hx ℓ hℓ_pos hℓ_le ev V u
    hV_smooth hV_bound hV_grad hu_smooth hu_eq hu_bdd hu_pos).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hsqrt_ev : Real.sqrt (|ev| + 1 + V₀ + V₁) ≤
      Real.sqrt (1 + V₀ + V₁) * (1 + Real.sqrt |ev|) := by
    have hsq : |ev| + 1 + V₀ + V₁ ≤ (Real.sqrt (1 + V₀ + V₁) * (1 + Real.sqrt |ev|)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_pos.le]
      have h1 : Real.sqrt |ev| ^ 2 = |ev| := Real.sq_sqrt (abs_nonneg ev)
      have h2 : (1 + Real.sqrt |ev|) ^ 2 = 1 + 2 * Real.sqrt |ev| + |ev| := by
        calc (1 + Real.sqrt |ev|) ^ 2 = 1 + 2 * Real.sqrt |ev| + Real.sqrt |ev| ^ 2 := by ring
          _ = 1 + 2 * Real.sqrt |ev| + |ev| := by rw [h1]
      rw [h2]
      nlinarith [hK_pos, hV₀, hV₁, Real.sqrt_nonneg |ev|, abs_nonneg ev]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hlog_nonneg : 0 ≤ Real.log
      (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ))) := by
    by_cases hint : IntegrableOn (fun y => u y ^ 2) (Metric.ball x (Λ * ℓ)) μH[2]
    · have hsub : Metric.ball x (ℓ / Λ) ⊆ Metric.ball x (Λ * ℓ) := by
        apply Metric.ball_subset_ball
        calc ℓ / Λ ≤ ℓ := div_le_self hℓ_pos.le hΛ
          _ = 1 * ℓ := (one_mul ℓ).symm
          _ ≤ Λ * ℓ := mul_le_mul_of_nonneg_right hΛ hℓ_pos.le
      have hmono : ∫ y in Metric.ball x (ℓ / Λ), u y ^ 2 ∂μH[2] ≤
          ∫ y in Metric.ball x (Λ * ℓ), u y ^ 2 ∂μH[2] :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ h => hsub h)
      have hle : areaL2 u (Metric.ball x (ℓ / Λ)) ≤ areaL2 u (Metric.ball x (Λ * ℓ)) :=
        Real.sqrt_le_sqrt hmono
      exact Real.log_nonneg ((one_le_div hu_pos).mpr hle)
    · have hzero : areaL2 u (Metric.ball x (Λ * ℓ)) = 0 := by
        change Real.sqrt (∫ y in Metric.ball x (Λ * ℓ), u y ^ 2 ∂μH[2]) = 0
        rw [integral_undef hint, Real.sqrt_zero]
      rw [hzero, zero_div, Real.log_zero]
  have hterm1 : ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁) ≤
      Real.sqrt (1 + V₀ + V₁) * (ℓ ^ 2 * (1 + Real.sqrt |ev|)) := by
    calc ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁)
        ≤ ℓ ^ 2 * (Real.sqrt (1 + V₀ + V₁) * (1 + Real.sqrt |ev|)) :=
          mul_le_mul_of_nonneg_left hsqrt_ev (sq_nonneg ℓ)
      _ = Real.sqrt (1 + V₀ + V₁) * (ℓ ^ 2 * (1 + Real.sqrt |ev|)) := by ring
  have hterm2 : ℓ * (1 + Real.log
      (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ)))) ≤
      Real.sqrt (1 + V₀ + V₁) * (ℓ * (1 + Real.log
        (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ))))) :=
    le_mul_of_one_le_left (mul_nonneg hℓ_pos.le (by linarith)) hsqrtK_ge
  have hsum : ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁) + ℓ * (1 + Real.log
      (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ)))) ≤
      Real.sqrt (1 + V₀ + V₁) * (ℓ ^ 2 * (1 + Real.sqrt |ev|) + ℓ * (1 + Real.log
        (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ))))) :=
    (add_le_add hterm1 hterm2).trans_eq (mul_add _ _ _).symm
  calc C' * (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁) + ℓ * (1 + Real.log
        (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ)))))
      ≤ C' * (Real.sqrt (1 + V₀ + V₁) * (ℓ ^ 2 * (1 + Real.sqrt |ev|) + ℓ * (1 + Real.log
        (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ)))))) :=
        mul_le_mul_of_nonneg_left hsum hC'_pos.le
    _ = C' * Real.sqrt (1 + V₀ + V₁) * (ℓ ^ 2 * (1 + Real.sqrt |ev|) + ℓ * (1 + Real.log
        (areaL2 u (Metric.ball x (Λ * ℓ)) / areaL2 u (Metric.ball x (ℓ / Λ))))) := by ring

end YauNodal.Surface
