-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OAI.Analysis.NodalLength.Eigenfunctions

/-!
# The Harnack inequality in a disk, for functions with a bounded Laplacian

`harnack_disk`: if `0 ≤ F ≤ 2` and `|ΔF| ≤ κ` on the disk of radius `3ρ`, then
`F a ≤ 4 F b + 12 κ ρ²` for `a, b` in the disk of radius `ρ / 2`. The proof compares the means of
`F ± κ|x|²/4` over the disks `B(a, ρ) ⊆ B(b, 2ρ)`.
`zero_disk`: a superharmonic function `≥ 0` with a zero in the center of a disk is `0` there.
-/

@[expose] public section


open MeasureTheory Set Metric
open scoped Topology ContDiff

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal OAI.SharpNodal.Carleman OAI.SharpNodal.Profiles

lemma fullTest_of_superharmonic {p : Plane → ℝ} (hp : Smooth p) {Ω : Set Plane}
    (hΔ : ∀ x ∈ Ω, euclideanLaplacian p x ≤ 0) :
    FullTestProperty Ω (fun x => ((-p x : ℝ) : EReal)) := by
  intro f hf x₀ hx₀ ht
  obtain ⟨h1, h2⟩ := ht
  have h1' : -p x₀ = f x₀ := EReal.coe_injective h1
  have hmin : IsLocalMin (fun y => f y + p y) x₀ := by
    filter_upwards [h2] with y hy
    have h3 : -p y ≤ f y := EReal.coe_le_coe_iff.1 hy
    linarith
  have h4 := laplacian_min (hf.add hp) hmin
  rw [laplacian_add hf hp] at h4
  linarith [hΔ x₀ hx₀]

lemma integrableOn_ball {p : Plane → ℝ} (hp : Continuous p) (a : Plane) (R : ℝ) :
    IntegrableOn p (ball a R) :=
  (hp.continuousOn.integrableOn_compact (isCompact_closedBall a R)).mono_set ball_subset_closedBall

/-- The mean value inequality for superharmonic functions `≥ 0`. -/
lemma disk_mean {p : Plane → ℝ} (hp : Smooth p) {a : Plane} {R : ℝ} (hR : 0 < R)
    (hΔ : ∀ x ∈ ball a R, euclideanLaplacian p x ≤ 0) (hpos : ∀ x ∈ ball a R, 0 ≤ p x) :
    ∫ x in ball a R, p x ≤ Real.pi * R ^ 2 * p a := by
  have h := disk_submean (Ω := ball a R) (V := fun x => ((-p x : ℝ) : EReal))
    ((continuous_coe_real_ereal.comp hp.continuous.neg).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x hx => by
      have := hpos x hx
      exact_mod_cast (by linarith : -p x ≤ 0))
    (fullTest_of_superharmonic hp hΔ) hR subset_rfl
  have ha : 0 ≤ p a := hpos a (mem_ball_self hR)
  simp only [← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_ball hp.continuous a R)
    (ae_restrict_of_forall_mem measurableSet_ball hpos), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

/-- A superharmonic function `≥ 0` with a zero at the center of a disk is zero on the disk. -/
lemma zero_disk {p : Plane → ℝ} (hp : Smooth p) {a : Plane} {R : ℝ} (hR : 0 < R)
    (hΔ : ∀ x ∈ ball a R, euclideanLaplacian p x ≤ 0) (hpos : ∀ x ∈ ball a R, 0 ≤ p x)
    (ha : p a = 0) : ∀ x ∈ ball a R, p x = 0 := by
  have h := disk_mean hp hR hΔ hpos
  rw [ha, mul_zero] at h
  have h0 : ∫ x in ball a R, p x = 0 :=
    le_antisymm h (setIntegral_nonneg measurableSet_ball hpos)
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_ball hpos)
    (integrableOn_ball hp.continuous a R)).1 h0
  exact Measure.eqOn_open_of_ae_eq h1 isOpen_ball hp.continuous.continuousOn continuousOn_const

/-- The Harnack inequality for functions with a bounded Laplacian. -/
theorem harnack_disk {F : Plane → ℝ} (hF : Smooth F) {y₀ : Plane} {ρ κ : ℝ} (hρ : 0 < ρ)
    (hκ : 0 ≤ κ) (h0 : ∀ x ∈ ball y₀ (3 * ρ), 0 ≤ F x) (h2 : ∀ x ∈ ball y₀ (3 * ρ), F x ≤ 2)
    (hΔ : ∀ x ∈ ball y₀ (3 * ρ), |euclideanLaplacian F x| ≤ κ) {a b : Plane}
    (ha : a ∈ ball y₀ (ρ / 2)) (hb : b ∈ ball y₀ (ρ / 2)) :
    F a ≤ 4 * F b + 12 * κ * ρ ^ 2 := by
  set q : ℝ → Plane → ℝ := fun m y => κ / 4 * ((3 * ρ) ^ 2 - radiusSquare y₀ y) + m with hq
  have hqs : ∀ m, Smooth (q m) := fun m =>
    (contDiff_const.mul (contDiff_const.sub (smooth_radiusSquare y₀))).add contDiff_const
  have hqΔ : ∀ m x, euclideanLaplacian (q m) x = -κ := by
    intro m x
    rw [hq]
    simp only
    rw [laplacian_quadraticBarrier]
    ring
  have hq0 : ∀ x ∈ ball y₀ (3 * ρ), 0 ≤ q 0 x := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have : ‖x - y₀‖ ^ 2 ≤ (3 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
    simp only [hq, radiusSquare]
    have : 0 ≤ κ / 4 * ((3 * ρ) ^ 2 - ‖x - y₀‖ ^ 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hq1 : ∀ x, q 0 x ≤ κ / 4 * (3 * ρ) ^ 2 := by
    intro x
    have : 0 ≤ κ / 4 * ‖x - y₀‖ ^ 2 := by positivity
    simp only [hq, radiusSquare]
    linarith
  have hqm : ∀ m x, q m x = q 0 x + m := fun m x => by simp [hq]
  -- the two superharmonic functions
  set p1 : Plane → ℝ := fun y => F y + q 0 y with hp1
  set p2 : Plane → ℝ := fun y => (-1) * F y + q 2 y with hp2
  have hp1s : Smooth p1 := hF.add (hqs 0)
  have hnF : Smooth fun y => (-1) * F y := contDiff_const.mul hF
  have hp2s : Smooth p2 := hnF.add (hqs 2)
  have hp1Δ : ∀ x ∈ ball y₀ (3 * ρ), euclideanLaplacian p1 x ≤ 0 := by
    intro x hx
    rw [hp1, laplacian_add hF (hqs 0), hqΔ]
    linarith [(abs_le.1 (hΔ x hx)).2]
  have hp2Δ : ∀ x ∈ ball y₀ (3 * ρ), euclideanLaplacian p2 x ≤ 0 := by
    intro x hx
    rw [hp2, laplacian_add hnF (hqs 2), hqΔ, laplacian_const_mul hF]
    linarith [(abs_le.1 (hΔ x hx)).1]
  have hp1p : ∀ x ∈ ball y₀ (3 * ρ), 0 ≤ p1 x := fun x hx => add_nonneg (h0 x hx) (hq0 x hx)
  have hp2p : ∀ x ∈ ball y₀ (3 * ρ), 0 ≤ p2 x := by
    intro x hx
    simp only [hp2]
    rw [hqm 2]
    linarith [h2 x hx, hq0 x hx]
  rw [mem_ball] at ha hb
  have hab : dist a b < ρ := by
    calc dist a b ≤ dist a y₀ + dist b y₀ := dist_triangle_right _ _ _
      _ < ρ := by linarith
  have hsA : ball a ρ ⊆ ball y₀ (3 * ρ) := ball_subset_ball' (by linarith)
  have hsB : ball b (2 * ρ) ⊆ ball y₀ (3 * ρ) := ball_subset_ball' (by linarith)
  have hsAB : ball a ρ ⊆ ball b (2 * ρ) := ball_subset_ball' (by linarith)
  have m1 := disk_mean hp1s (by linarith : 0 < 2 * ρ) (fun x hx => hp1Δ x (hsB hx))
    (fun x hx => hp1p x (hsB hx))
  have m2 := disk_mean hp2s hρ (fun x hx => hp2Δ x (hsA hx)) (fun x hx => hp2p x (hsA hx))
  have m3 : ∫ x in ball a ρ, p1 x ≤ ∫ x in ball b (2 * ρ), p1 x :=
    setIntegral_mono_set (integrableOn_ball hp1s.continuous _ _)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => hp1p x (hsB hx))
      hsAB.eventuallyLE
  have m4 : ∫ x in ball a ρ, (2 : ℝ) ≤ ∫ x in ball a ρ, (p1 x + p2 x) := by
    refine setIntegral_mono_on (integrableOn_ball continuous_const _ _)
      (integrableOn_ball (hp1s.continuous.add hp2s.continuous) _ _) measurableSet_ball fun x hx => ?_
    simp only [hp1, hp2]
    rw [hqm 2]
    linarith [hq0 x (hsA hx)]
  rw [integral_add (integrableOn_ball hp1s.continuous _ _) (integrableOn_ball hp2s.continuous _ _)] at m4
  have hvol : ∫ x in ball a ρ, (2 : ℝ) = Real.pi * ρ ^ 2 * 2 := by
    rw [setIntegral_const, Measure.real, EuclideanSpace.volume_ball_fin_two, smul_eq_mul]
    simp [ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  rw [hvol] at m4
  have m5 : Real.pi * ρ ^ 2 * 2 ≤ Real.pi * ρ ^ 2 * (4 * p1 b + p2 a) := by
    calc Real.pi * ρ ^ 2 * 2 ≤ Real.pi * (2 * ρ) ^ 2 * p1 b + Real.pi * ρ ^ 2 * p2 a := by linarith
      _ = _ := by ring
  have m6 := le_of_mul_le_mul_left m5 (by positivity)
  simp only [hp1, hp2] at m6
  rw [hqm 2] at m6
  have h7 := hq1 a
  have h8 := hq1 b
  have h9 : 0 ≤ κ * ρ ^ 2 := by positivity
  nlinarith

end YauNodal.Surface
