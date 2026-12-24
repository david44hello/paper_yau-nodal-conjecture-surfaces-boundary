-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Defs
public import YauNodal.Surface.BarrierHarnack
public import YauNodal.Proofs.PlaneBound

/-!
# The nodal set near a zero is at least as long as the radius
-/

@[expose] public section


open MeasureTheory Set Metric Laplacian
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane)

private lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by
  intro h
  have h1 : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    rw [← WithTop.coe_one]
    exact WithTop.coe_le_coe.mpr le_top
  rw [h] at h1
  have h01 : (0 : WithTop ℕ∞) ≤ 1 := by
    rw [← WithTop.coe_zero, ← WithTop.coe_one]
    exact WithTop.coe_le_coe.mpr (by simp)
  exact one_ne_zero (le_antisymm h1 h01)

private lemma differentiableAt_fderiv_of_smooth {O : Set Plane} (hO : IsOpen O)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f O) {x : Plane} (hx : x ∈ O) :
    DifferentiableAt ℝ (fderiv ℝ f) x := by
  have hc : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hO.mem_nhds hx)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hc.fderiv_right (by
      rw [← WithTop.coe_one, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr le_top)
  exact h1.differentiableAt one_ne_zero

private lemma laplacian_eq_sum_basis {O : Set Plane} (hO : IsOpen O) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) {x : Plane} (hx : x ∈ O) :
    Δ f x = ∑ i : Fin 2, fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hc : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hO.mem_nhds hx)
  have hc2 : ContDiffAt ℝ 2 f x := hc.of_le (by
    rw [← one_add_one_eq_two, ← WithTop.coe_one, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top)
  have hd1 : DifferentiableAt ℝ f x := hc.differentiableAt infty_ne_zero
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) x := differentiableAt_fderiv_of_smooth hO hf hx
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp [b, iteratedFDeriv_two_apply]
  all_goals first | exact hd2 | exact hd1 | exact hc2 | exact hc

private lemma laplacian_nonneg_of_isLocalMin {O : Set Plane} (hO : IsOpen O)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f O) {x : Plane} (hx : x ∈ O)
    (hmin : IsLocalMin f x) : 0 ≤ Δ f x := by
  rw [← YauNodal.Bridge.euclideanLaplacian_eq hO hf hx]
  exact OAI.SharpNodal.Profiles.laplacian_min_local hO hx hf hmin

private lemma laplacian_const (c : ℝ) (x : Plane) : Δ (fun _ : Plane => c) x = 0 := by
  rw [laplacian_eq_sum_basis isOpen_univ contDiffOn_const (mem_univ x)]
  have h1 : fderiv ℝ (fun _ : Plane => c) = fun _ => 0 := by
    ext y v
    simp [fderiv_const]
  rw [h1]
  simp [fderiv_const]

private lemma laplacian_sub {O : Set Plane} (hO : IsOpen O) {f g : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) {x : Plane} (hx : x ∈ O) :
    Δ (fun w => f w - g w) x = Δ f x - Δ g x := by
  have hfg : ContDiffOn ℝ ∞ (fun w => f w - g w) O := hf.sub hg
  rw [laplacian_eq_sum_basis hO hfg hx, laplacian_eq_sum_basis hO hf hx,
    laplacian_eq_sum_basis hO hg hx, ← Finset.sum_sub_distrib]
  have h1 : fderiv ℝ (fun w => f w - g w) =ᶠ[𝓝 x] fun w => fderiv ℝ f w - fderiv ℝ g w := by
    filter_upwards [hO.mem_nhds hx] with y hy
    have hfy : DifferentiableAt ℝ f y := (hf.contDiffAt (hO.mem_nhds hy)).differentiableAt infty_ne_zero
    have hgy : DifferentiableAt ℝ g y := (hg.contDiffAt (hO.mem_nhds hy)).differentiableAt infty_ne_zero
    exact (hfy.hasFDerivAt.sub hgy.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun w => f w - g w)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
    rw [h1.fderiv_eq]
    exact ((differentiableAt_fderiv_of_smooth hO hf hx).hasFDerivAt.sub
      (differentiableAt_fderiv_of_smooth hO hg hx).hasFDerivAt).fderiv
  simp [h2]

private lemma laplacian_const_mul {O : Set Plane} (hO : IsOpen O) (c : ℝ) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) {x : Plane} (hx : x ∈ O) :
    Δ (fun w => c * f w) x = c * Δ f x := by
  have hcf : ContDiffOn ℝ ∞ (fun w => c * f w) O := contDiffOn_const.mul hf
  rw [laplacian_eq_sum_basis hO hcf hx, laplacian_eq_sum_basis hO hf hx, Finset.mul_sum]
  have h1 : fderiv ℝ (fun w => c * f w) =ᶠ[𝓝 x] fun w => c • fderiv ℝ f w := by
    filter_upwards [hO.mem_nhds hx] with y hy
    have hfy : DifferentiableAt ℝ f y := (hf.contDiffAt (hO.mem_nhds hy)).differentiableAt infty_ne_zero
    exact (hfy.hasFDerivAt.const_mul c).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun w => c * f w)) x = c • fderiv ℝ (fderiv ℝ f) x := by
    rw [h1.fderiv_eq]
    exact ((differentiableAt_fderiv_of_smooth hO hf hx).hasFDerivAt.const_smul c).fderiv
  simp [h2]

private lemma laplacian_neg {O : Set Plane} (hO : IsOpen O) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) {x : Plane} (hx : x ∈ O) :
    Δ (fun w => -f w) x = -Δ f x := by
  have h : (fun w => -f w) = fun w => (-1 : ℝ) * f w := by ext w; ring
  rw [h, laplacian_const_mul hO (-1) hf hx]
  ring

private def innerCLM (v : Plane) : Plane →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w => inner ℝ v w
      map_add' := fun w₁ w₂ => by simp [inner_add_right]
      map_smul' := fun c w => by simp [real_inner_smul_right] }
    ‖v‖
    (fun w => by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm v w)

@[simp]
private lemma innerCLM_apply (v w : Plane) : innerCLM v w = inner ℝ v w := by
  simp [innerCLM]

private def innerBilin : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := innerCLM
      map_add' := fun u v => by
        ext w
        simp [inner_add_left]
      map_smul' := fun c v => by
        ext w
        simp [real_inner_smul_left] }
    1
    (fun v => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w => by
        change ‖innerCLM v w‖ ≤ ‖v‖ * ‖w‖
        rw [innerCLM_apply, Real.norm_eq_abs]
        exact abs_real_inner_le_norm v w)

@[simp]
private lemma innerBilin_apply (u v : Plane) : innerBilin u v = inner ℝ u v := by
  simp [innerBilin]

private lemma contDiff_norm_sq_sub (z : Plane) :
    ContDiff ℝ ∞ (fun w : Plane => ‖w - z‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hnorm_sq : ∀ x : Plane, ‖x‖ ^ 2 = ∑ i : Fin 2, (innerCLM (b i) x) ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← b.sum_repr' x]
    have hite : ∀ i j : Fin 2, inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal
    have h00 : inner ℝ (b 0) (b 0) = 1 := by rw [hite 0 0]; simp
    have h11 : inner ℝ (b 1) (b 1) = 1 := by rw [hite 1 1]; simp
    have h01 : inner ℝ (b 0) (b 1) = 0 := by rw [hite 0 1]; simp
    have h10 : inner ℝ (b 1) (b 0) = 0 := by rw [hite 1 0]; simp
    simp only [Fin.sum_univ_two, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h00, h11, h01, h10, innerCLM_apply]
    ring
  have h : (fun w : Plane => ‖w - z‖ ^ 2) =
      fun w => (innerCLM (b 0) (w - z)) ^ 2 + (innerCLM (b 1) (w - z)) ^ 2 := by
    ext w
    rw [hnorm_sq (w - z), Fin.sum_univ_two]
  rw [h]
  exact (((innerCLM (b 0)).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2).add
    (((innerCLM (b 1)).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2)

private lemma hasFDerivAt_norm_sq_sub (z y : Plane) :
    HasFDerivAt (fun w : Plane => ‖w - z‖ ^ 2) ((2 : ℝ) • innerCLM (y - z)) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hfun : (fun h : Plane => ‖y + h - z‖ ^ 2 - ‖y - z‖ ^ 2 - ((2 : ℝ) • innerCLM (y - z)) h) =
      fun h => ‖h‖ ^ 2 := by
    ext h
    have hadd : y + h - z = (y - z) + h := by abel
    rw [hadd, norm_add_sq_real]
    simp [smul_eq_mul]
    ring
  rw [hfun, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [ball_mem_nhds (0 : Plane) hc] with h hh
  rw [mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma fderiv_fderiv_norm_sq_sub (z x : Plane) :
    fderiv ℝ (fderiv ℝ (fun w : Plane => ‖w - z‖ ^ 2)) x = (2 : ℝ) • innerBilin := by
  have h1 : fderiv ℝ (fun w : Plane => ‖w - z‖ ^ 2) =
      fun y => ((2 : ℝ) • innerBilin) y - ((2 : ℝ) • innerBilin) z := by
    ext y w
    rw [(hasFDerivAt_norm_sq_sub z y).fderiv]
    simp [inner_sub_left]
    ring
  rw [h1]
  exact (((2 : ℝ) • innerBilin).hasFDerivAt.sub_const (((2 : ℝ) • innerBilin) z)).fderiv

private lemma laplacian_norm_sq_sub (z x : Plane) :
    Δ (fun w : Plane => ‖w - z‖ ^ 2) x = 4 := by
  rw [laplacian_eq_sum_basis isOpen_univ (contDiff_norm_sq_sub z).contDiffOn (mem_univ x),
    fderiv_fderiv_norm_sq_sub z x]
  have hterm : ∀ i : Fin 2,
      ((2 : ℝ) • innerBilin) (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) = 2 := by
    intro i
    simp [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i]
  rw [Fin.sum_univ_two, hterm 0, hterm 1]
  norm_num

private lemma zero_on_circle_pos (L lam t : ℝ) (hL : 1 ≤ L) (hlam : 0 < lam) (ht : 0 < t)
    (hsmall : lam * L * t ^ 2 ≤ 1)
    (O : Set Plane) (hO : IsOpen O) (U p : Plane → ℝ) (hU : ContDiffOn ℝ ∞ U O)
    (heq : ∀ w ∈ O, Δ U w = -(p w * lam * U w))
    (hp : ∀ w ∈ O, 0 < p w ∧ p w ≤ L) (z : Plane) (hz : closedBall z t ⊆ O) (hUz : U z = 0)
    (hpos : ∀ w ∈ sphere z t, 0 < U w) : False := by
  have hneS : (sphere z t).Nonempty := by
    let e := EuclideanSpace.basisFun (Fin 2) ℝ 0
    refine ⟨z + t • e, ?_⟩
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, mul_one]
  have hUcontC : ContinuousOn U (closedBall z t) := hU.continuousOn.mono hz
  have hUcontS : ContinuousOn U (sphere z t) := hUcontC.mono sphere_subset_closedBall
  obtain ⟨w_min, hw_min, hminS⟩ := (isCompact_sphere z t).exists_isMinOn hneS hUcontS
  set δ : ℝ := U w_min
  have hδ : 0 < δ := hpos w_min hw_min
  have hUδ : ∀ w ∈ sphere z t, δ ≤ U w := fun w hw => hminS hw
  set K : ℝ := L * lam / 2
  set ψ : Plane → ℝ := fun w => 1 - K * ‖w - z‖ ^ 2
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq_sub z))
  have hsmall' : L * lam * t ^ 2 ≤ 1 := by rwa [mul_comm L lam]
  have hψ_bounds : ∀ w ∈ closedBall z t, 1 / 2 ≤ ψ w ∧ ψ w ≤ 1 := by
    intro w hw
    have hdist : ‖w - z‖ ≤ t := by
      rw [← dist_eq_norm]
      exact mem_closedBall.mp hw
    have hsq : ‖w - z‖ ^ 2 ≤ t ^ 2 := by nlinarith [norm_nonneg (w - z)]
    have hmul : L * lam * ‖w - z‖ ^ 2 ≤ L * lam * t ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    constructor
    · dsimp only [ψ, K]
      linarith
    · dsimp only [ψ, K]
      have hnonneg : 0 ≤ L * lam / 2 * ‖w - z‖ ^ 2 := by positivity
      linarith
  have hψ_pos : ∀ w ∈ closedBall z t, 0 < ψ w := fun w hw => by
    linarith [(hψ_bounds w hw).1]
  set v : Plane → ℝ := fun w => U w - δ
  set q : Plane → ℝ := fun w => v w / ψ w
  have hq_cont : ContinuousOn q (closedBall z t) :=
    (hUcontC.sub continuousOn_const).div hψ_smooth.continuous.continuousOn
      (fun w hw => (hψ_pos w hw).ne')
  obtain ⟨w₀, hw₀, hqmin⟩ :=
    (isCompact_closedBall z t).exists_isMinOn ⟨z, mem_closedBall_self ht.le⟩ hq_cont
  set m : ℝ := q w₀
  have hψz : ψ z = 1 := by simp [ψ]
  have hqz : q z = -δ := by simp [q, v, hUz, hψz]
  have hm_neg : m < 0 := by
    have hle : m ≤ q z := hqmin (mem_closedBall_self ht.le)
    linarith
  have hw₀_ball : w₀ ∈ ball z t := by
    rw [mem_ball]
    have hle : dist w₀ z ≤ t := mem_closedBall.mp hw₀
    refine lt_of_le_of_ne hle fun heq_t => ?_
    have hv0 : 0 ≤ v w₀ := by
      have := hUδ w₀ (mem_sphere.mpr heq_t)
      dsimp only [v]
      linarith
    have hm0 : 0 ≤ m := div_nonneg hv0 (hψ_pos w₀ hw₀).le
    linarith
  have hw₀_O : w₀ ∈ O := hz hw₀
  set F : Plane → ℝ := fun w => U w - δ - m * ψ w
  have hF_nonneg : ∀ w ∈ closedBall z t, 0 ≤ F w := by
    intro w hw
    have hle : m ≤ v w / ψ w := hqmin hw
    have hmul : m * ψ w ≤ v w := (le_div_iff₀ (hψ_pos w hw)).mp hle
    dsimp only [F, v] at *
    linarith
  have hFw₀ : F w₀ = 0 := by
    have hmul : m * ψ w₀ = v w₀ := div_mul_cancel₀ (v w₀) (hψ_pos w₀ hw₀).ne'
    dsimp only [F, v] at *
    linarith
  have hFmin : IsLocalMin F w₀ := by
    filter_upwards [isOpen_ball.mem_nhds hw₀_ball] with w hw
    rw [hFw₀]
    exact hF_nonneg w (ball_subset_closedBall hw)
  have hF_smooth : ContDiffOn ℝ ∞ F O :=
    (hU.sub contDiffOn_const).sub (contDiffOn_const.mul hψ_smooth.contDiffOn)
  have hΔF_nonneg : 0 ≤ Δ F w₀ := laplacian_nonneg_of_isLocalMin hO hF_smooth hw₀_O hFmin
  have hΔψ : Δ ψ w₀ = -2 * L * lam := by
    dsimp only [ψ]
    rw [laplacian_sub hO contDiffOn_const
        (contDiffOn_const.mul (contDiff_norm_sq_sub z).contDiffOn) hw₀_O,
      laplacian_const 1 w₀,
      laplacian_const_mul hO K (contDiff_norm_sq_sub z).contDiffOn hw₀_O,
      laplacian_norm_sq_sub z w₀]
    dsimp only [K]
    ring
  have hΔF : Δ F w₀ = (m * lam) * (2 * L - p w₀ * ψ w₀) - p w₀ * lam * δ := by
    have hU_w₀ : U w₀ = m * ψ w₀ + δ := by
      dsimp only [F] at hFw₀
      linarith
    dsimp only [F]
    rw [laplacian_sub hO (hU.sub contDiffOn_const) (contDiffOn_const.mul hψ_smooth.contDiffOn) hw₀_O,
      laplacian_sub hO hU contDiffOn_const hw₀_O,
      laplacian_const δ w₀,
      laplacian_const_mul hO m hψ_smooth.contDiffOn hw₀_O,
      heq w₀ hw₀_O, hΔψ, hU_w₀]
    ring
  obtain ⟨hp_pos, hp_le⟩ := hp w₀ hw₀_O
  have hψ_le : ψ w₀ ≤ 1 := (hψ_bounds w₀ hw₀).2
  have h1 : p w₀ * ψ w₀ ≤ L := (mul_le_of_le_one_right hp_pos.le hψ_le).trans hp_le
  have h2 : 0 < 2 * L - p w₀ * ψ w₀ := by linarith
  have h3 : m * lam < 0 := mul_neg_of_neg_of_pos hm_neg hlam
  have h4 : 0 < p w₀ * lam * δ := by positivity
  have h5 : (m * lam) * (2 * L - p w₀ * ψ w₀) < 0 := mul_neg_of_neg_of_pos h3 h2
  linarith

/-- Around a zero every small circle meets the nodal set. -/
theorem zero_on_circle (L lam t : ℝ) (hL : 1 ≤ L) (hlam : 0 < lam) (ht : 0 < t)
    (hsmall : lam * L * t ^ 2 ≤ 1)
    (O : Set Plane) (hO : IsOpen O) (U p : Plane → ℝ) (hU : ContDiffOn ℝ ∞ U O)
    (heq : ∀ w ∈ O, Δ U w = -(p w * lam * U w))
    (hp : ∀ w ∈ O, 0 < p w ∧ p w ≤ L) (z : Plane) (hz : closedBall z t ⊆ O) (hUz : U z = 0) :
    ∃ w : Plane, dist w z = t ∧ U w = 0 := by
  by_contra hno
  push_neg at hno
  have hrank : 1 < Module.rank ℝ Plane := by
    have hfin : Module.finrank ℝ Plane = 2 := by
      first
      | simp
      | (rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]; simp)
    rw [← Module.finrank_eq_rank, hfin]
    first
    | (rw [← Nat.cast_one]; exact Nat.cast_lt.mpr (by decide))
    | (exact lt_of_le_of_ne
        (by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
          exact le_add_of_nonneg_right zero_le_one)
        (by
          rw [← Nat.cast_one]
          exact Nat.cast_injective.ne (by decide)))
  have hsign : (∀ w ∈ sphere z t, 0 < U w) ∨ (∀ w ∈ sphere z t, U w < 0) := by
    by_contra h
    push_neg at h
    obtain ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩ := h
    have himg : IsPreconnected (U '' sphere z t) :=
      (isPreconnected_sphere hrank z t).image U
        (hU.continuousOn.mono (sphere_subset_closedBall.trans hz))
    have h0 : (0 : ℝ) ∈ U '' sphere z t :=
      himg.Icc_subset (mem_image_of_mem U hw₁) (mem_image_of_mem U hw₂) ⟨h1, h2⟩
    obtain ⟨w, hw, hUw⟩ := h0
    exact hno w (mem_sphere.mp hw) hUw
  rcases hsign with hpos | hneg
  · exact zero_on_circle_pos L lam t hL hlam ht hsmall O hO U p hU heq hp z hz hUz hpos
  · refine zero_on_circle_pos L lam t hL hlam ht hsmall O hO (fun w => -U w) p hU.neg ?_ hp z hz
      (by simp [hUz]) (fun w hw => neg_pos.mpr (hneg w hw))
    intro w hw
    rw [laplacian_neg hO hU hw, heq w hw]
    ring

/-- The length of the nodal set in the disk of radius `t` around a zero is at least `t`. -/
theorem length_near_zero (L lam t : ℝ) (hL : 1 ≤ L) (hlam : 0 < lam) (ht : 0 < t)
    (hsmall : lam * L * t ^ 2 ≤ 1)
    (O : Set Plane) (hO : IsOpen O) (U p : Plane → ℝ) (hU : ContDiffOn ℝ ∞ U O)
    (heq : ∀ w ∈ O, Δ U w = -(p w * lam * U w))
    (hp : ∀ w ∈ O, 0 < p w ∧ p w ≤ L) (z : Plane) (hz : closedBall z t ⊆ O) (hUz : U z = 0) :
    ENNReal.ofReal t ≤ μH[1] {w : Plane | w ∈ closedBall z t ∧ U w = 0} := by
  let N : Set Plane := {w : Plane | w ∈ closedBall z t ∧ U w = 0}
  let d : Plane → ℝ := fun w => dist w z
  have hsub : Ioc 0 t ⊆ d '' N := by
    intro s ⟨hs0, hst⟩
    have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith
    have hs_small : lam * L * s ^ 2 ≤ 1 := by
      have hmul : lam * L * s ^ 2 ≤ lam * L * t ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have hs_O : closedBall z s ⊆ O := (closedBall_subset_closedBall hst).trans hz
    obtain ⟨w, hdist, hUw⟩ :=
      zero_on_circle L lam s hL hlam hs0 hs_small O hO U p hU heq hp z hs_O hUz
    refine ⟨w, ⟨?_, hUw⟩, hdist⟩
    rw [mem_closedBall, hdist]
    exact hst
  have hlip : LipschitzWith 1 d :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      exact ⟨by linarith [dist_triangle y x z, dist_comm y x],
        by linarith [dist_triangle x y z]⟩
  have hlipOn : LipschitzOnWith 1 d N := fun x _ y _ => hlip x y
  have hle : μH[1] (d '' N) ≤ μH[1] N := by
    simpa using hlipOn.hausdorffMeasure_image_le (show (0 : ℝ) ≤ 1 by norm_num)
  calc
    ENNReal.ofReal t = volume (Ioc (0 : ℝ) t) := by rw [Real.volume_Ioc, sub_zero]
    _ = μH[1] (Ioc (0 : ℝ) t) := by rw [MeasureTheory.hausdorffMeasure_real]
    _ ≤ μH[1] (d '' N) := measure_mono hsub
    _ ≤ μH[1] N := hle

end YauNodal.Surface
