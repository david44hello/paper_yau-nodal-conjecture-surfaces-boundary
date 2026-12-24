-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.Model

/-!
# Lifting boundary data into the half plane

`avg h (x, s) = ∫₀¹ h(x + s t) dt`. For `h` of class `C^{1,1}` it is `C^{1,1}` in the plane and `C²`
where `s ≠ 0`. `exists_lift`: for `h ∈ C^{1,1}` and `m` Lipschitz there is `G ∈ C^{1,1}`, `C²` for
`s > 0`, with `G = h` and `∂ₛ G = m` on the line `s = 0`.
-/

@[expose] public section


open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open YauNodal.Boundary (E2)

/-- `x + s t` as a linear function of `(x, s)`. -/
def ray (t : ℝ) : E2 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

@[simp] lemma ray_apply (t : ℝ) (z : E2) : ray t z = z 0 + t * z 1 := by simp [ray]

lemma norm_ray_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖ray t‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  have h2 := norm_le_pi_norm z 0
  have h3 := norm_le_pi_norm z 1
  rw [ray_apply]
  calc ‖z 0 + t * z 1‖ ≤ ‖z 0‖ + ‖t * z 1‖ := norm_add_le _ _
    _ ≤ ‖z‖ + 1 * ‖z‖ := by
      rw [norm_mul, Real.norm_of_nonneg h0]
      gcongr
    _ = 2 * ‖z‖ := by ring

lemma continuous_ray : Continuous ray := by unfold ray; fun_prop

/-- The average of `h` over the segment from `x` to `x + s`. -/
def avg (h : ℝ → ℝ) (z : E2) : ℝ := ∫ t in (0 : ℝ)..1, h (ray t z)

/-- The derivative of `avg h`. -/
def avgD (h : ℝ → ℝ) (z : E2) : E2 →L[ℝ] ℝ := ∫ t in (0 : ℝ)..1, h (ray t z) • ray t

lemma continuous_avgD_integrand {h : ℝ → ℝ} (hh : Continuous h) (z : E2) :
    Continuous fun t => h (ray t z) • ray t := by
  have h1 : Continuous fun t => ray t z := by simp only [ray_apply]; fun_prop
  exact (hh.comp h1).smul continuous_ray

lemma hasFDerivAt_avg {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (z : E2) :
    HasFDerivAt (avg h) (avgD (deriv h) z) z := by
  have hc' : Continuous (deriv h) := hh.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) (2 * (‖z‖ + 1))).exists_bound_of_continuousOn
    hc'.continuousOn
  have h1 : ∀ w : E2, Continuous fun t => ray t w := fun w => by simp only [ray_apply]; fun_prop
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun w t => h (ray t w)) (F' := fun w t => deriv h (ray t w) • ray t)
    (bound := fun _ => |C| * 2) (Metric.ball_mem_nhds z one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun w => (hh.continuous.comp (h1 w)).aestronglyMeasurable
  · exact (hh.continuous.comp (h1 z)).intervalIntegrable _ _
  · exact (continuous_avgD_integrand hc' z).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht w hw => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have h2 := norm_ray_le ht.1.le ht.2
    have h3 : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_le_norm_add_norm_sub' w z
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    have h4 : ray t w ∈ Metric.closedBall (0 : ℝ) (2 * (‖z‖ + 1)) := by
      rw [mem_closedBall_zero_iff]
      exact ((ray t).le_opNorm w).trans (mul_le_mul h2 h3 (norm_nonneg _) (by norm_num))
    rw [norm_smul]
    exact mul_le_mul ((hC _ h4).trans (le_abs_self C)) h2 (norm_nonneg _) (abs_nonneg _)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ w _ => ?_
    exact ((hh.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt w (ray t).hasFDerivAt

lemma lipschitz_avgD {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) :
    LipschitzWith (4 * L) (avgD h) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm, avgD, avgD, ← intervalIntegral.integral_sub
    ((continuous_avgD_integrand hh.continuous z).intervalIntegrable _ _)
    ((continuous_avgD_integrand hh.continuous w).intervalIntegrable _ _)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => h (ray t z) • ray t - h (ray t w) • ray t) (C := 4 * L * ‖z - w‖) ?_
  · simpa using h1
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have h2 := norm_ray_le ht.1.le ht.2
  rw [show h (ray t z) • ray t - h (ray t w) • ray t = (h (ray t z) - h (ray t w)) • ray t from
    (sub_smul _ _ _).symm, norm_smul]
  have h3 : ‖h (ray t z) - h (ray t w)‖ ≤ L * (2 * ‖z - w‖) := by
    have h4 := hh.dist_le_mul (ray t z) (ray t w)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    exact ((ray t).le_opNorm _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  calc _ ≤ L * (2 * ‖z - w‖) * 2 := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma contDiff_one_of_hasFDerivAt {G : E2 → ℝ} {D : E2 → E2 →L[ℝ] ℝ}
    (h : ∀ z, HasFDerivAt G (D z) z) (hD : Continuous D) : ContDiff ℝ 1 G := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (h z).differentiableAt, ?_⟩
  rwa [show fderiv ℝ G = D from funext fun z => (h z).fderiv]

lemma avg_zero (h : ℝ → ℝ) (x : ℝ) : avg h ![x, 0] = h x := by simp [avg]

lemma avgD_zero (h : ℝ → ℝ) (x : ℝ) (v : E2) :
    avgD h ![x, 0] v = h x * (v 0 + v 1 / 2) := by
  have h1 : ∀ t : ℝ, h (ray t ![x, 0]) • ray t = h x • ray t := fun t => by simp
  rw [avgD]
  simp_rw [h1]
  rw [intervalIntegral.integral_smul]
  have h2 : IntervalIntegrable ray volume 0 1 := continuous_ray.intervalIntegrable _ _
  rw [smul_apply, ContinuousLinearMap.intervalIntegral_apply h2, smul_eq_mul]
  congr 1
  simp only [ray_apply]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_mul_const, integral_id]
  simp
  ring

/-- Away from the line `s = 0` the average is a difference quotient of the antiderivative. -/
lemma avg_eq {h : ℝ → ℝ} (hh : Continuous h) {z : E2} (hz : z 1 ≠ 0) :
    avg h z = ((∫ t in (0 : ℝ)..(z 0 + z 1), h t) - ∫ t in (0 : ℝ)..(z 0), h t) / z 1 := by
  have h1 := intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := 1) h hz (z 0)
  have h2 : avg h z = ∫ t in (0 : ℝ)..1, h (z 0 + z 1 * t) := by
    simp only [avg, ray_apply, mul_comm]
  rw [h2, h1, intervalIntegral.integral_interval_sub_left (hh.intervalIntegrable _ _)
    (hh.intervalIntegrable _ _)]
  simp [div_eq_inv_mul]

lemma contDiff_antideriv {h : ℝ → ℝ} {n : ℕ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ (n + 1 : ℕ) fun x => ∫ t in (0 : ℝ)..x, h t := by
  have h1 : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, h t) (h x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable _ _)
      (hh.continuous.stronglyMeasurableAtFilter _ _) hh.continuous.continuousAt
  have h2 : ContDiff ℝ ((n : ℕ∞ω) + 1) fun x => ∫ t in (0 : ℝ)..x, h t := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (h1 x).differentiableAt, fun h3 => absurd h3 (by simp), ?_⟩
    rwa [show deriv (fun x => ∫ t in (0 : ℝ)..x, h t) = h from funext fun x => (h1 x).deriv]
  exact_mod_cast h2

lemma contDiffAt_avg {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {z : E2} (hz : z 1 ≠ 0) :
    ContDiffAt ℝ 2 (avg h) z := by
  have h1 : ContDiff ℝ 2 fun x => ∫ t in (0 : ℝ)..x, h t := by
    have := contDiff_antideriv (n := 1) (by exact_mod_cast hh)
    exact_mod_cast this
  have h2 : ∀ᶠ w : E2 in 𝓝 z, w 1 ≠ 0 :=
    (continuous_apply 1).continuousAt.eventually_ne hz
  have h3 : (avg h) =ᶠ[𝓝 z] fun w : E2 =>
      ((∫ t in (0 : ℝ)..(w 0 + w 1), h t) - ∫ t in (0 : ℝ)..(w 0), h t) / w 1 := by
    filter_upwards [h2] with w hw using avg_eq hh.continuous hw
  refine ContDiffAt.congr_of_eventuallyEq ?_ h3
  refine ContDiffAt.div ?_ (by fun_prop) hz
  exact (h1.comp (by fun_prop : ContDiff ℝ 2 fun w : E2 => w 0 + w 1)).contDiffAt.sub
    (h1.comp (by fun_prop : ContDiff ℝ 2 fun w : E2 => w 0)).contDiffAt

/-- The reflection `(x, s) ↦ (x, -s)`. -/
def flip2 : E2 →L[ℝ] E2 :=
  ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.proj 0
    else -ContinuousLinearMap.proj 1

@[simp] lemma flip2_zero (z : E2) : flip2 z 0 = z 0 := by simp [flip2]
@[simp] lemma flip2_one (z : E2) : flip2 z 1 = -z 1 := by simp [flip2]

lemma flip2_line (x : ℝ) : flip2 ![x, 0] = ![x, 0] := by
  ext i; fin_cases i <;> simp

lemma lipschitz_add_const_mul {h m : ℝ → ℝ} {L L' : NNReal} (hh : LipschitzWith L h)
    (hm : LipschitzWith L' m) : LipschitzWith (L' + L) fun x => m x - h x / 2 := by
  refine hm.sub (LipschitzWith.of_dist_le_mul fun x y => ?_)
  have h1 := hh.dist_le_mul x y
  rw [Real.dist_eq] at h1 ⊢
  rw [← sub_div, abs_div, abs_two]
  have := abs_nonneg (h x - h y)
  linarith

/-- Boundary values `h ∈ C^{1,1}` and a Lipschitz normal derivative `m` have an extension that is
`C^{1,1}` in the plane and `C²` for `s > 0`. -/
theorem exists_lift {h m : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hh' : ∃ L, LipschitzWith L (deriv h))
    (hm : ∃ L, LipschitzWith L m) : ∃ G : E2 → ℝ, ContDiff ℝ 1 G ∧
      (∃ L, LipschitzWith L (fderiv ℝ G)) ∧ (∀ z : E2, 0 < z 1 → ContDiffAt ℝ 2 G z) ∧
      (∀ x, G ![x, 0] = h x) ∧ (∀ x, fderiv ℝ G ![x, 0] (Pi.single 0 1) = deriv h x) ∧
      ∀ x, fderiv ℝ G ![x, 0] (Pi.single 1 1) = m x := by
  obtain ⟨L, hL⟩ := hh'
  obtain ⟨L', hL'⟩ := hm
  -- `k = m - h'/2` and its antiderivative
  set k : ℝ → ℝ := fun x => m x - deriv h x / 2 with hk
  have hkL : LipschitzWith (L' + L) k := lipschitz_add_const_mul hL hL'
  set P : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, k t with hP
  have hPd : ∀ x, HasDerivAt P (k x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hkL.continuous.intervalIntegrable _ _)
      (hkL.continuous.stronglyMeasurableAtFilter _ _) hkL.continuous.continuousAt
  have hP1 : ContDiff ℝ 1 P := by
    have := contDiff_antideriv (n := 0) (h := k) (by exact_mod_cast contDiff_zero.2 hkL.continuous)
    exact_mod_cast this
  have hP' : deriv P = k := funext fun x => (hPd x).deriv
  set D : E2 → E2 →L[ℝ] ℝ := fun z =>
    avgD (deriv h) z + (avgD k z - (avgD k (flip2 z)).comp flip2) with hD
  have hG : ∀ z, HasFDerivAt (fun z => avg h z + (avg P z - avg P (flip2 z))) (D z) z := by
    intro z
    have h1 := hasFDerivAt_avg hh z
    have h2 := hasFDerivAt_avg hP1 z
    have h3 := (hasFDerivAt_avg hP1 (flip2 z)).comp z flip2.hasFDerivAt
    rw [hP'] at h2 h3
    exact h1.add (h2.sub h3)
  have hDL : ∃ L, LipschitzWith L D := by
    have h1 := lipschitz_avgD hL
    have h2 := lipschitz_avgD hkL
    have h3 := h2.comp flip2.lipschitzWith
    have h4 := ((ContinuousLinearMap.compL ℝ E2 E2 ℝ).flip flip2).lipschitzWith.comp h3
    exact ⟨_, h1.add (h2.sub h4)⟩
  have hfd : fderiv ℝ (fun z => avg h z + (avg P z - avg P (flip2 z))) = D :=
    funext fun z => (hG z).fderiv
  refine ⟨fun z => avg h z + (avg P z - avg P (flip2 z)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_one_of_hasFDerivAt hG hDL.choose_spec.continuous
  · rw [hfd]; exact hDL
  · intro z hz
    refine (contDiffAt_avg hh hz.ne').add ((contDiffAt_avg hP1 hz.ne').sub ?_)
    exact (contDiffAt_avg hP1 (z := flip2 z) (by simpa using hz.ne')).comp z
      flip2.contDiff.contDiffAt
  · intro x
    simp only [flip2_line, sub_self, add_zero, avg_zero]
  · intro x
    rw [hfd, hD]
    simp only [flip2_line, add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, avgD_zero, flip2_zero, flip2_one]
    simp
  · intro x
    rw [hfd, hD]
    simp only [flip2_line, add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, avgD_zero, flip2_zero, flip2_one, hk]
    simp
    ring

end YauNodal.Surface
