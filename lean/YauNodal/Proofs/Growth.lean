-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

namespace YauNodal

open MeasureTheory Metric Finset
open scoped ContDiff InnerProductSpace

/-- A pointwise comparison on a disk gives the same factor for the
unnormalized square-integral norm. -/
public theorem disk_comparison {c : Plane} {r C : ℝ} {u v : Plane → ℝ}
    (hu : ContinuousOn u (closedBall c r)) (hv : ContinuousOn v (closedBall c r))
    (hC : 0 ≤ C) (h : ∀ x ∈ ball c r, |u x| ≤ C * |v x|) :
    diskL2 u c r ≤ C * diskL2 v c r := by
  have hui : IntegrableOn (fun x => (u x)^2) (ball c r) :=
    ((hu.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hvi : IntegrableOn (fun x => C^2 * (v x)^2) (ball c r) :=
    ((continuousOn_const.mul (hv.pow 2)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hcomp : (∫ x in ball c r, (u x)^2) ≤ ∫ x in ball c r, C^2 * (v x)^2 := by
    refine setIntegral_mono_on hui hvi measurableSet_ball ?_
    intro x hx
    have hs := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
    simpa only [mul_pow, sq_abs] using hs
  rw [integral_const_mul] at hcomp
  have hs := Real.sqrt_le_sqrt hcomp
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at hs
  exact hs

/-- Nested disks have nested norms. Continuity up to the outer circle
ensures that the outer integral is finite. -/
public theorem disk_mono {c : Plane} {r R : ℝ} {u : Plane → ℝ}
    (hu : ContinuousOn u (closedBall c R)) (hr : r ≤ R) :
    diskL2 u c r ≤ diskL2 u c R := by
  have hui : IntegrableOn (fun x => (u x)^2) (ball c R) :=
    ((hu.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  exact Real.sqrt_le_sqrt (setIntegral_mono_set hui
    (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
    (Filter.Eventually.of_forall (ball_subset_ball hr)))

/-- Both directions of the comparison with the exponentially tilted function. -/
private theorem disk_tilt {c b : Plane} {k r : ℝ} {u : Plane → ℝ}
    (hu : ContinuousOn u (closedBall c r)) (hk : 0 < k)
    (v : Plane → ℝ) (hv : ∀ x, v x = Real.exp (-(k * ⟪b,x-c⟫_ℝ)) * u x) :
    diskL2 u c r ≤ Real.exp (k * r * ‖b‖) * diskL2 v c r ∧
    diskL2 v c r ≤ Real.exp (k * r * ‖b‖) * diskL2 u c r := by
  have hvc : ContinuousOn v (closedBall c r) := by
    rw [funext hv]
    exact (continuous_const.mul (continuous_const.inner (𝕜 := ℝ)
      (continuous_id.sub continuous_const))).neg.rexp.continuousOn.mul hu
  have hinner (x : Plane) (hx : x ∈ ball c r) : |k * ⟪b,x-c⟫_ℝ| ≤ k * r * ‖b‖ := by
    rw [abs_mul, abs_of_pos hk]
    have hx' : ‖x - c‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le
    calc
      _ ≤ k * (‖b‖ * r) := mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))) hk.le
      _ = _ := by ring
  constructor
  · refine disk_comparison hu hvc (Real.exp_pos _).le ?_
    intro x hx
    rw [hv, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
    have hone : 1 ≤ Real.exp (k * r * ‖b‖ + -(k * ⟪b,x-c⟫_ℝ)) :=
      Real.one_le_exp_iff.mpr (by linarith [(abs_le.mp (hinner x hx)).2])
    exact le_mul_of_one_le_left (abs_nonneg _) hone
  · refine disk_comparison hvc hu (Real.exp_pos _).le ?_
    intro x hx
    rw [hv, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hinner x hx)).1])) (abs_nonneg _)

/-- Tilted growth comparison in a Euclidean disk. Only the untilted inner
norm needs to be assumed positive. -/
public theorem tilted_growth {c b : Plane} {k s R : ℝ} {u : Plane → ℝ}
    (hu : ContinuousOn u (closedBall c (R*s))) (hk : 0 < k)
    (hs : 0 < s) (hR : 1 ≤ R) (hp : 0 < diskL2 u c s)
    (v : Plane → ℝ) (hv : ∀ x, v x = Real.exp (-(k * ⟪b,x-c⟫_ℝ)) * u x) :
    Real.log (diskL2 u c (R*s) / diskL2 u c s) / (k*s) ≤
      Real.log (diskL2 v c (R*s) / diskL2 v c s) / (k*s) + (R+1) * ‖b‖ := by
  have hr : s ≤ R*s := le_mul_of_one_le_left hs.le hR
  have houter := hp.trans_le (disk_mono hu hr)
  obtain ⟨hn, _⟩ := disk_tilt (b := b) hu hk v hv
  obtain ⟨hc, hd⟩ := disk_tilt (b := b) (hu.mono (closedBall_subset_closedBall hr)) hk v hv
  have hi := pos_of_mul_pos_right (hp.trans_le hc) (Real.exp_pos _).le
  have ho := pos_of_mul_pos_right (houter.trans_le hn) (Real.exp_pos _).le
  have hn' := Real.log_le_log houter hn
  have hd' := Real.log_le_log hi hd
  rw [Real.log_mul (Real.exp_pos _).ne' ho.ne', Real.log_exp] at hn'
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hd'
  rw [Real.log_div houter.ne' hp.ne', Real.log_div ho.ne' hi.ne']
  have hks : 0 < k*s := mul_pos hk hs
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hks]
  linarith


/-- Monotonicity of disk norms implies nonnegativity of the logarithmic growth.
At a zero denominator Lean's totalized quotient and logarithm give zero. -/
public theorem growth_nonneg {c : Plane} {s : ℝ} {u : Plane → ℝ}
    (hs : 0 < s) (hu : ContinuousOn u (closedBall c (diskRatio * s))) :
    0 ≤ growth u c s := by
  have nn : 0 ≤ diskL2 u c s := Real.sqrt_nonneg _
  unfold growth
  rcases nn.eq_or_lt with hz | hp
  · simp [← hz]
  · apply Real.log_nonneg
    exact (one_le_div hp).mpr (disk_mono hu (by unfold diskRatio; linarith))

public theorem lemma_3_1_nonneg_proved (Ω : Set Plane) (k : ℝ) (u : Plane → ℝ)
    (c : Plane) (s : ℝ) (b : Plane)
    (hs : 0 < s) (hΩ : closedBall c (diskRatio * s) ⊆ Ω) (hu : ContDiffOn ℝ ∞ u Ω) :
    0 ≤ tiltedGrowth k u c s b := by
  have hwt : Continuous (tiltWeight k c b) :=
    (continuous_const.mul (continuous_const.inner (𝕜 := ℝ)
      (continuous_id.sub continuous_const))).neg.rexp
  exact growth_nonneg hs (u := fun x => tiltWeight k c b x * u x) (c := c)
    (hwt.continuousOn.mul (hu.continuousOn.mono hΩ))

public theorem lemma_3_1_eq_3_3_proved (Ω : Set Plane) (k : ℝ) (u : Plane → ℝ)
    (c : Plane) (s : ℝ) (b : Plane)
    (hk : 0 < k) (hs : 0 < s) (hΩ : closedBall c (diskRatio * s) ⊆ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) :
    freq k u c s ≤ normTilted k u c s b + (diskRatio + 1) * ‖b‖ := by
  have nn : 0 ≤ diskL2 u c s := Real.sqrt_nonneg _
  rcases nn.eq_or_lt with hz | hp
  · have hn := lemma_3_1_nonneg_proved Ω k u c s b hs hΩ hu
    simp only [freq, growth, ← hz, div_zero, Real.log_zero, zero_div, normTilted]
    have hR : 0 < diskRatio := by norm_num [diskRatio]
    positivity
  · exact tilted_growth (hu.continuousOn.mono hΩ) hk hs (by norm_num [diskRatio])
      hp (b := b) (fun x => tiltWeight k c b x * u x) (fun _ => rfl)

end YauNodal

end
