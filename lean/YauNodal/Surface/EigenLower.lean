-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.BdryExists
public import YauNodal.Surface.BarrierBox
public import YauNodal.Surface.InteriorChart

/-!
# Eigenvalues are bounded from below
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology BigOperators

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal
open OAI.SharpNodal.Carleman OAI.SharpNodal.Profiles OAI.SharpNodal.Geometry
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

private lemma planar_laplacian_nonneg_of_min
    (Ω : Set Plane) (hΩ : IsOpen Ω) (F : Plane → ℝ)
    (hF : ContDiff ℝ ∞ F) (x : Plane) (hx : x ∈ Ω)
    (hmin : ∀ y ∈ Ω, F x ≤ F y) :
    0 ≤ euclideanLaplacian F x := by
  have hlocal : IsLocalMin F x := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hmin y hy
  exact laplacian_min_local hΩ hx hF.contDiffOn hlocal

private lemma laplace_nonpos_of_max (M : Set S) (u : S → ℝ)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (interior M))
    (x : S) (hx : x ∈ interior M)
    (hmax : ∀ y ∈ M, u y ≤ u x) :
    laplaceBeltrami u x ≤ 0 := by
  obtain ⟨e, ρ, P, hρ, hP, he, hball, hext⟩ := exists_disk hx
  have hneg_smooth :
      ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞
        (fun y => (-1 : ℝ) * u y) (interior M) :=
    contMDiffOn_const.mul hu
  obtain ⟨F, hF, hFeq⟩ := hext (fun y => (-1 : ℝ) * u y) hneg_smooth
  have hc : e x ∈ Metric.ball (e x) (3 * ρ) :=
    Metric.mem_ball_self (by positivity)
  have hmin : ∀ y ∈ Metric.ball (e x) (3 * ρ), F (e x) ≤ F y := by
    intro y hy
    rw [(hFeq _ hc).1, (hFeq _ hy).1, e.left_inv he]
    have hyM : e.symm y ∈ M := interior_subset ((hball y hy).2.1)
    nlinarith [hmax (e.symm y) hyM]
  have hd := planar_laplacian_nonneg_of_min
    (Metric.ball (e x) (3 * ρ)) Metric.isOpen_ball F hF (e x) hc hmin
  have heq := (hFeq _ hc).2
  rw [e.left_inv he, laplaceBeltrami_mul_const] at heq
  rw [heq] at hd
  have hp : 0 < conformalFactor e (e x) := (hball _ hc).2.2.1
  have hneg : 0 ≤ (-1 : ℝ) * laplaceBeltrami u x := by
    by_contra hn
    have hlt := mul_neg_of_pos_of_neg hp (lt_of_not_ge hn)
    exact (not_lt_of_ge hd) hlt
  linarith

private lemma laplace_mul_nonpos_of_abs_max (M : Set S) (u : S → ℝ)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (interior M))
    (x : S) (hx : x ∈ interior M)
    (hmax : ∀ y ∈ M, |u y| ≤ |u x|) :
    u x * laplaceBeltrami u x ≤ 0 := by
  by_cases hux : 0 ≤ u x
  · have hmax' : ∀ y ∈ M, u y ≤ u x := by
      intro y hy
      calc
        u y ≤ |u y| := le_abs_self _
        _ ≤ |u x| := hmax y hy
        _ = u x := abs_of_nonneg hux
    exact mul_nonpos_of_nonneg_of_nonpos hux
      (laplace_nonpos_of_max M u hu x hx hmax')
  · have hux' : u x < 0 := lt_of_not_ge hux
    have hneg_smooth :
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞
          (fun y => (-1 : ℝ) * u y) (interior M) :=
      contMDiffOn_const.mul hu
    have hneg_max : ∀ y ∈ M, (-1 : ℝ) * u y ≤ (-1 : ℝ) * u x := by
      intro y hy
      calc
        (-1 : ℝ) * u y = -u y := by ring
        _ ≤ |u y| := neg_le_abs _
        _ ≤ |u x| := hmax y hy
        _ = (-1 : ℝ) * u x := by
          rw [abs_of_neg hux']
          ring
    have hΔ := laplace_nonpos_of_max M (fun y => (-1 : ℝ) * u y)
      hneg_smooth x hx hneg_max
    rw [laplaceBeltrami_mul_const] at hΔ
    exact mul_nonpos_of_nonpos_of_nonneg hux'.le (by linarith)

private lemma interior_eigenvalue_of_abs_max
    (M : Set S) (V : S → ℝ) (α : S → ENNReal) (σ τ : S → ℝ)
    (ev : ℝ) (u : S → ℝ) (hu : IsEigenfunction M V α σ τ ev u)
    (x : S) (hx : x ∈ interior M) (hux : u x ≠ 0)
    (hmax : ∀ y ∈ M, |u y| ≤ |u x|) :
    V x ≤ ev := by
  have hprod := laplace_mul_nonpos_of_abs_max M u hu.smooth x hx hmax
  have heq := congrArg (fun t : ℝ => t * u x) (hu.equation x hx)
  by_contra h
  have hcoeff : 0 < V x - ev := sub_pos.mpr (lt_of_not_ge h)
  have hsq : 0 < (u x) ^ 2 := sq_pos_of_ne_zero hux
  have hstrict : 0 < (V x - ev) * (u x) ^ 2 := mul_pos hcoeff hsq
  nlinarith

private lemma bdryChart_mem
    {M : Set S} (hM : IsClosed M) {V σ τ : S → ℝ}
    (B : BdryChart M V σ τ) {z : E2} (hz : z ∈ halfBox B.R) :
    B.Φ z ∈ M := by
  by_cases hz0 : z 1 = 0
  · have hcl : B.Φ z ∈ closure M :=
      frontier_subset_closure (B.onBoundary z hz hz0)
    simpa only [hM.closure_eq] using hcl
  · exact interior_subset
      (B.inside z hz (lt_of_le_of_ne hz.2 (Ne.symm hz0)))

private def lowerBarrier (K r x' : ℝ) (z : E2) : ℝ :=
  K⁻¹ / 2 + (2 * K / r ^ 2) * ((z 0 - x') ^ 2 + (z 1) ^ 2) -
    (K⁻¹ / (8 * r)) * z 1

private def lowerBarrierGrad (K r x' : ℝ) (z : E2) : E2 :=
  ![(4 * K / r ^ 2) * (z 0 - x'),
    (4 * K / r ^ 2) * z 1 - K⁻¹ / (8 * r)]

private def lowerBarrierDivBound (Lam C₀ K r : ℝ) : ℝ :=
  4 * C₀ * (4 * K / r + K⁻¹ / (8 * r)) + 8 * Lam * K / r ^ 2

private def lowerBarrierThreshold (Lam C₀ K r : ℝ) : ℝ :=
  4 * K * lowerBarrierDivBound Lam C₀ K r + 1

private lemma lowerBarrier_threshold_nonneg
    (Lam C₀ K r : ℝ) (hLam : 0 ≤ Lam) (hC₀ : 0 ≤ C₀)
    (hK : 0 < K) (hr : 0 < r) :
    0 ≤ lowerBarrierThreshold Lam C₀ K r := by
  unfold lowerBarrierThreshold lowerBarrierDivBound
  positivity

private lemma lowerBarrier_linear_bound
    (K r s : ℝ) (hK : 0 < K) (hr : 0 < r) (hs : s ≤ r) :
    (K⁻¹ / (8 * r)) * s ≤ K⁻¹ / 8 := by
  calc
    (K⁻¹ / (8 * r)) * s ≤ (K⁻¹ / (8 * r)) * r :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = K⁻¹ / 8 := by
      field_simp [hK.ne', hr.ne'] <;> ring

private lemma lowerBarrier_lower
    (K r x' : ℝ) (hK : 0 < K) (hr : 0 < r)
    (z : E2) (hs : z 1 ≤ r) :
    K⁻¹ / 4 ≤ lowerBarrier K r x' z := by
  have hki : 0 < K⁻¹ := inv_pos.mpr hK
  have hquad :
      0 ≤ (2 * K / r ^ 2) * ((z 0 - x') ^ 2 + (z 1) ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlin := lowerBarrier_linear_bound K r (z 1) hK hr hs
  unfold lowerBarrier
  linarith

private lemma lowerBarrier_center (K r x' : ℝ) :
    lowerBarrier K r x' ![x', 0] = K⁻¹ / 2 := by
  simp [lowerBarrier]

private lemma lowerBarrier_side
    (K r x' : ℝ) (hK : 0 < K) (hr : 0 < r)
    (z : E2) (hs : z 1 ≤ r)
    (hside : |z 0 - x'| = r ∨ z 1 = r) :
    K < lowerBarrier K r x' z := by
  have hki : 0 < K⁻¹ := inv_pos.mpr hK
  have hsq : r ^ 2 ≤ (z 0 - x') ^ 2 + (z 1) ^ 2 := by
    rcases hside with hside | hside
    · have he : (z 0 - x') ^ 2 = r ^ 2 := by
        rw [← hside, sq_abs]
      nlinarith [sq_nonneg (z 1)]
    · rw [hside]
      nlinarith [sq_nonneg (z 0 - x')]
  have hquad :
      2 * K ≤ (2 * K / r ^ 2) * ((z 0 - x') ^ 2 + (z 1) ^ 2) := by
    calc
      2 * K = (2 * K / r ^ 2) * r ^ 2 :=
        (div_mul_cancel₀ (2 * K) (pow_ne_zero 2 hr.ne')).symm
      _ ≤ (2 * K / r ^ 2) * ((z 0 - x') ^ 2 + (z 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
  have hlin := lowerBarrier_linear_bound K r (z 1) hK hr hs
  unfold lowerBarrier
  linarith

private lemma lowerBarrier_rectangle_subset
    (R x' : ℝ) (hR : 0 < R) (hx' : |x'| ≤ R / 2)
    (z : E2) (hx : |z 0 - x'| ≤ R / 4)
    (hs0 : 0 ≤ z 1) (hs1 : z 1 ≤ R / 4) :
    z ∈ halfBox R := by
  have hx0 : |z 0| ≤ |z 0 - x'| + |x'| := by
    calc
      |z 0| = |(z 0 - x') + x'| := by congr 1 <;> ring
      _ ≤ |z 0 - x'| + |x'| := abs_add_le _ _
  refine ⟨⟨?_, ?_⟩, hs0⟩
  · linarith
  · rw [abs_of_nonneg hs0]
    linarith

/-- First and second derivative conditions at an interior minimum. -/
private lemma critical_min {F : E2 → ℝ} {H : E2 → E2} {z : E2}
    (hF : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ F y ∧
      ∀ i, fderiv ℝ F y (Pi.single i 1) = H y i)
    (hH : DifferentiableAt ℝ H z) (hmin : IsLocalMin F z) :
    (∀ i, H z i = 0) ∧
    ∀ v0 v1 : ℝ, 0 ≤ v0 * v0 * fderiv ℝ H z (Pi.single 0 1) 0 +
      v0 * v1 * fderiv ℝ H z (Pi.single 0 1) 1 +
      v1 * v0 * fderiv ℝ H z (Pi.single 1 1) 0 +
      v1 * v1 * fderiv ℝ H z (Pi.single 1 1) 1 := by
  have hzero : ∀ i, H z i = 0 := by
    intro i
    rw [← hF.self_of_nhds.2 i, hmin.fderiv_eq_zero]
    rfl
  refine ⟨hzero, fun v0 v1 => ?_⟩
  set v : E2 := ![v0, v1] with hv
  have hv0 : v 0 = v0 := rfl
  have hv1 : v 1 = v1 := rfl
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hct : Filter.Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    have : ContinuousAt (fun t : ℝ => z + t • v) 0 := (hline 0).continuousAt
    simpa [ContinuousAt] using this
  have hfirst : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => F (z + t • v))
      (v0 * H (z + t • v) 0 + v1 * H (z + t • v) 1) t := by
    filter_upwards [hct.eventually hF] with t ht
    have h := ht.1.hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : fderiv ℝ F (z + t • v) v =
        v0 * H (z + t • v) 0 + v1 * H (z + t • v) 1 := by
      rw [clm_vec, ht.2, ht.2, smul_eq_mul, smul_eq_mul, hv0, hv1]
    rw [h2] at h
    exact h
  have hminv : IsLocalMin (fun t : ℝ => F (z + t • v)) 0 := by
    filter_upwards [hct.eventually hmin] with t ht
    simpa using ht
  have hHl : ∀ j, HasDerivAt (fun t : ℝ => H (z + t • v) j) (fderiv ℝ H z v j) 0 := by
    intro j
    have h1 : HasFDerivAt H (fderiv ℝ H z) (z + (0 : ℝ) • v) := by
      simpa using hH.hasFDerivAt
    exact (hasDerivAt_pi.1 (h1.comp_hasDerivAt 0 (hline 0))) j
  have hnn := second_deriv_nonneg hfirst (by simp [hzero])
    (((hHl 0).const_mul v0).add ((hHl 1).const_mul v1)) hminv
  have hlin : ∀ j, fderiv ℝ H z v j = v0 * fderiv ℝ H z (Pi.single 0 1) j +
      v1 * fderiv ℝ H z (Pi.single 1 1) j := by
    intro j
    rw [clm_vec]
    simp [hv0, hv1]
  rw [hlin, hlin] at hnn
  linarith

private lemma lowerBarrier_hasFDerivAt (K r x' : ℝ) (z : E2) :
    DifferentiableAt ℝ (lowerBarrier K r x') z ∧
      ∀ i, fderiv ℝ (lowerBarrier K r x') z (Pi.single i 1) =
        lowerBarrierGrad K r x' z i := by
  have h0 : HasFDerivAt (fun y : E2 => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) z :=
    hasFDerivAt_apply 0 z
  have h1 : HasFDerivAt (fun y : E2 => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) z :=
    hasFDerivAt_apply 1 z
  have h := ((((((h0.sub_const x').pow 2).add (h1.pow 2)).const_mul
    (2 * K / r ^ 2)).const_add (K⁻¹ / 2)).sub (h1.const_mul (K⁻¹ / (8 * r))))
  have h' : HasFDerivAt (lowerBarrier K r x') _ z := h
  refine ⟨h'.differentiableAt, fun i => ?_⟩
  rw [h'.fderiv]
  fin_cases i <;> simp [lowerBarrierGrad] <;> ring

private lemma lowerBarrierGrad_hasFDerivAt (K r x' : ℝ) (z : E2) :
    HasFDerivAt (lowerBarrierGrad K r x')
      ((4 * K / r ^ 2) • ContinuousLinearMap.id ℝ E2) z := by
  have h : lowerBarrierGrad K r x' = fun y : E2 =>
      (4 * K / r ^ 2) • y + ![-(4 * K / r ^ 2 * x'), -(K⁻¹ / (8 * r))] := by
    funext y
    ext i
    fin_cases i <;> simp [lowerBarrierGrad] <;> ring
  rw [h]
  have h1 : HasFDerivAt (fun y : E2 => y) (ContinuousLinearMap.id ℝ E2) z := hasFDerivAt_id z
  exact (h1.const_smul (4 * K / r ^ 2)).add_const _

/-- The arithmetic at an interior maximum of `W - m Ψ`. -/
private lemma robin_interior_arith {Lam C₀ K r m c W x s : ℝ}
    {a00 a01 a11 G0 G1 H00 H01 H10 H11 D000 D001 D110 D111 : ℝ}
    (hLam : 0 ≤ Lam) (hC : 0 < C₀) (hr : 0 < r) (hm : 0 < m) (hK : 0 < K)
    (hx : |x| ≤ r) (hs0 : 0 ≤ s) (hs1 : s ≤ r)
    (hG0 : G0 = m * ((4 * K / r ^ 2) * x))
    (hG1 : G1 = m * ((4 * K / r ^ 2) * s - K⁻¹ / (8 * r)))
    (h00 : a00 ≤ Lam) (h11 : a11 ≤ Lam)
    (hD1 : |D000| ≤ C₀) (hD2 : |D001| ≤ C₀) (hD3 : |D110| ≤ C₀) (hD4 : |D111| ≤ C₀)
    (heq : (D000 * G0 + a00 * H00 + (D001 * G1 + a01 * H01)) +
      (D110 * G0 + a01 * H10 + (D111 * G1 + a11 * H11)) = c * W)
    (htr : 0 ≤ a00 * (m * (4 * K / r ^ 2) - H00) + a01 * (-H01) + a01 * (-H10) +
      a11 * (m * (4 * K / r ^ 2) - H11))
    (hc : lowerBarrierThreshold Lam C₀ K r < c) (hW : m * (K⁻¹ / 4) < W) : False := by
  have hki : 0 < K⁻¹ := inv_pos.mpr hK
  have hq : 0 ≤ 4 * K / r ^ 2 := by positivity
  have hqr : (4 * K / r ^ 2) * r = 4 * K / r := by field_simp
  have he : 0 < K⁻¹ / (8 * r) := by positivity
  have hP : 0 ≤ 4 * K / r + K⁻¹ / (8 * r) := by positivity
  have hG0' : |G0| ≤ m * (4 * K / r + K⁻¹ / (8 * r)) := by
    rw [hG0, abs_mul, abs_of_pos hm, abs_mul, abs_of_nonneg hq]
    apply mul_le_mul_of_nonneg_left _ hm.le
    have := mul_le_mul_of_nonneg_left hx hq
    linarith
  have hG1' : |G1| ≤ m * (4 * K / r + K⁻¹ / (8 * r)) := by
    rw [hG1, abs_mul, abs_of_pos hm]
    apply mul_le_mul_of_nonneg_left _ hm.le
    have h1 := mul_le_mul_of_nonneg_left hs1 hq
    have h2 := mul_nonneg hq hs0
    rw [abs_le]
    constructor <;> linarith
  have e1 : (D000 + D110) * G0 ≤ 2 * C₀ * (m * (4 * K / r + K⁻¹ / (8 * r))) := by
    have h1 : |D000 + D110| ≤ 2 * C₀ := (abs_add_le _ _).trans (by linarith)
    calc (D000 + D110) * G0 ≤ |(D000 + D110) * G0| := le_abs_self _
      _ = |D000 + D110| * |G0| := abs_mul _ _
      _ ≤ _ := mul_le_mul h1 hG0' (abs_nonneg _) (by linarith)
  have e2 : (D001 + D111) * G1 ≤ 2 * C₀ * (m * (4 * K / r + K⁻¹ / (8 * r))) := by
    have h1 : |D001 + D111| ≤ 2 * C₀ := (abs_add_le _ _).trans (by linarith)
    calc (D001 + D111) * G1 ≤ |(D001 + D111) * G1| := le_abs_self _
      _ = |D001 + D111| * |G1| := abs_mul _ _
      _ ≤ _ := mul_le_mul h1 hG1' (abs_nonneg _) (by linarith)
  have hmq : 0 ≤ m * (4 * K / r ^ 2) := mul_nonneg hm.le hq
  have e3 := mul_le_mul_of_nonneg_right h00 hmq
  have e4 := mul_le_mul_of_nonneg_right h11 hmq
  have hup : c * W ≤ m * lowerBarrierDivBound Lam C₀ K r := by
    have e5 : m * lowerBarrierDivBound Lam C₀ K r =
        2 * C₀ * (m * (4 * K / r + K⁻¹ / (8 * r))) +
        2 * C₀ * (m * (4 * K / r + K⁻¹ / (8 * r))) +
        (Lam * (m * (4 * K / r ^ 2)) + Lam * (m * (4 * K / r ^ 2))) := by
      unfold lowerBarrierDivBound
      ring
    rw [e5]
    nlinarith
  have hT : 0 ≤ lowerBarrierThreshold Lam C₀ K r :=
    lowerBarrier_threshold_nonneg Lam C₀ K r hLam hC.le hK hr
  have hW0 : 0 < m * (K⁻¹ / 4) := by positivity
  have hlow : lowerBarrierThreshold Lam C₀ K r * (m * (K⁻¹ / 4)) < c * W :=
    mul_lt_mul'' hc hW hT hW0.le
  have e6 : lowerBarrierThreshold Lam C₀ K r * (m * (K⁻¹ / 4)) =
      m * lowerBarrierDivBound Lam C₀ K r + m * (K⁻¹ / 4) := by
    unfold lowerBarrierThreshold
    field_simp
  linarith

/-- The one-sided estimate behind `planar_robin_barrier`. -/
private lemma planar_robin_upper
    (R lam Lam C₀ K : ℝ)
    (hR : 0 < R) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hC₀ : 0 < C₀) (hK : 1 ≤ K)
    (a : E2 → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ)
    (hsymm : ∀ z ∈ halfBox R, (a z).transpose = a z)
    (hlower : ∀ z ∈ halfBox R, ∀ ξ : E2,
      lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a z).mulVec ξ)
    (hupper : ∀ z ∈ halfBox R, ∀ ξ : E2,
      ξ ⬝ᵥ (a z).mulVec ξ ≤ Lam * (ξ ⬝ᵥ ξ))
    (hblock : ∀ z ∈ halfBox R, z 1 = 0 → a z 0 1 = 0)
    (hdiffa : ∀ z ∈ halfBox R, 0 < z 1 → ∀ i j,
      DifferentiableAt ℝ (fun z => a z i j) z)
    (hda : ∀ z ∈ halfBox R, 0 < z 1 → ∀ i j l,
      |fderiv ℝ (fun z => a z i j) z (Pi.single l 1)| ≤ C₀)
    (hb : ∀ x, |x| < R → 0 ≤ b x)
    (c W : E2 → ℝ) (G : E2 → E2) (m A : ℝ)
    (hm : 0 < m) (hA : 0 ≤ A)
    (hW : ContinuousOn W (halfBox R))
    (hG : ContinuousOn G (halfBox R))
    (hgrad : ∀ z ∈ halfBox R, 0 < z 1 →
      DifferentiableAt ℝ W z ∧
        ∀ i, fderiv ℝ W z (Pi.single i 1) = G z i)
    (hdiffG : ∀ z ∈ halfBox R, 0 < z 1 → DifferentiableAt ℝ G z)
    (heq : ∀ z ∈ halfBox R, 0 < z 1 →
      dvg2 (fun z => (a z).mulVec (G z)) z = c z * W z)
    (hc : ∀ z ∈ halfBox R, 0 < z 1 →
      lowerBarrierThreshold Lam C₀ K (R / 4) < c z)
    (hrobin : ∀ x, |x| < R →
      ((a ![x, 0]).mulVec (G ![x, 0])) 1 = A * b x * W ![x, 0])
    (hbound : ∀ z ∈ halfBox R, W z ≤ K * m)
    (x' : ℝ) (hx' : |x'| ≤ R / 2) :
    W ![x', 0] ≤ (K⁻¹ * m) / 2 := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hki : 0 < K⁻¹ := inv_pos.mpr hK0
  set r := R / 4 with hr
  have hr0 : 0 < r := by positivity
  by_contra hcon
  push Not at hcon
  set β : E2 → ℝ := lowerBarrier K r x' with hβ
  set f : E2 → ℝ := fun y => m * β y - W y with hf
  set H : E2 → E2 := fun y => m • lowerBarrierGrad K r x' y - G y with hH
  set D : Set E2 := Icc (![x' - r, 0] : E2) ![x' + r, r] with hD
  have hmem : ∀ y : E2, y ∈ D ↔ |y 0 - x'| ≤ r ∧ 0 ≤ y 1 ∧ y 1 ≤ r := by
    intro y
    rw [hD, mem_Icc, Pi.le_def, Pi.le_def]
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, h2, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, h3⟩, by linarith, h4⟩
  have hDsub : D ⊆ halfBox R := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := (hmem y).1 hy
    exact lowerBarrier_rectangle_subset R x' hR hx' y h1 h2 h3
  have hβc : Continuous β :=
    continuous_iff_continuousAt.2 fun y => (lowerBarrier_hasFDerivAt K r x' y).1.continuousAt
  have hfc : ContinuousOn f D :=
    (continuousOn_const.mul hβc.continuousOn).sub (hW.mono hDsub)
  have hz₀D : (![x', 0] : E2) ∈ D := (hmem _).2 ⟨by simpa using hr0.le, by simp, by simpa using hr0.le⟩
  have hfz₀ : f ![x', 0] < 0 := by
    have h1 : β ![x', 0] = K⁻¹ / 2 := lowerBarrier_center K r x'
    simp only [hf, h1]
    linarith
  obtain ⟨z, hzD, hzmin⟩ := (isCompact_Icc : IsCompact D).exists_isMinOn ⟨_, hz₀D⟩ hfc
  have hfz : f z < 0 := (hzmin hz₀D).trans_lt hfz₀
  obtain ⟨hz0, hz1, hz2⟩ := (hmem z).1 hzD
  have hzbox : z ∈ halfBox R := hDsub hzD
  have hβz : K⁻¹ / 4 ≤ β z := lowerBarrier_lower K r x' hK0 hr0 z hz2
  have hWz : m * (K⁻¹ / 4) < W z := by
    have h1 := mul_le_mul_of_nonneg_left hβz hm.le
    simp only [hf] at hfz
    linarith
  have hWpos : 0 < W z := lt_trans (by positivity) hWz
  -- not on the sides and not on the top
  have hside : ¬(|z 0 - x'| = r ∨ z 1 = r) := by
    intro h
    have h1 : K < β z := lowerBarrier_side K r x' hK0 hr0 z hz2 h
    have h2 := mul_lt_mul_of_pos_left h1 hm
    have h3 := hbound z hzbox
    simp only [hf] at hfz
    linarith
  push Not at hside
  have hz0' : |z 0 - x'| < r := lt_of_le_of_ne hz0 hside.1
  have hz2' : z 1 < r := lt_of_le_of_ne hz2 hside.2
  obtain ⟨a10, a00l, a00u, a11l, adet⟩ :=
    entries_of_elliptic hlam (hsymm z hzbox) (hlower z hzbox) (hupper z hzbox)
  have a11u : a z 1 1 ≤ Lam := by
    have h := hupper z hzbox ![0, 1]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hfd : ∀ y ∈ halfBox R, 0 < y 1 → DifferentiableAt ℝ f y ∧
      ∀ i, fderiv ℝ f y (Pi.single i 1) = H y i := by
    intro y hy hy1
    obtain ⟨h1, h2⟩ := hgrad y hy hy1
    obtain ⟨h3, h4⟩ := lowerBarrier_hasFDerivAt K r x' y
    have h5 := (h3.hasFDerivAt.const_mul m).sub h1.hasFDerivAt
    have h6 : HasFDerivAt f (m • fderiv ℝ (lowerBarrier K r x') y - fderiv ℝ W y) y := h5
    refine ⟨h6.differentiableAt, fun i => ?_⟩
    rw [h6.fderiv, _root_.sub_apply, _root_.smul_apply, h2, h4]
    rfl
  rcases hz1.eq_or_lt with hz1 | hz1
  · -- the point is on the boundary
    have hz1 : z 1 = 0 := hz1.symm
    have hzv : z = ![z 0, 0] := vec2_eq hz1
    have hpt : ∀ s : ℝ, 0 ≤ s → s ≤ r → (![z 0, s] : E2) ∈ D := fun s h0 h1 =>
      (hmem _).2 ⟨by simpa using hz0, by simpa using h0, by simpa using h1⟩
    have hcurve : Continuous fun s : ℝ => (![z 0, s] : E2) := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    have hmaps : MapsTo (fun s : ℝ => (![z 0, s] : E2)) (Icc 0 r) D :=
      fun s hs => hpt s hs.1 hs.2
    have hgc : Continuous (lowerBarrierGrad K r x') :=
      continuous_iff_continuousAt.2 fun y =>
        (lowerBarrierGrad_hasFDerivAt K r x' y).continuousAt
    have hHc : ContinuousOn H D :=
      (hgc.const_smul m).continuousOn.sub (hG.mono hDsub)
    have hder : 0 ≤ H ![z 0, 0] 1 := by
      refine left_end_deriv (g := fun s => f ![z 0, s])
        (h := fun s => H ![z 0, s] 1) hr0
        (hfc.comp hcurve.continuousOn hmaps) ?_ ?_ ?_
      · exact (continuous_apply (1 : Fin 2)).comp_continuousOn
          (hHc.comp hcurve.continuousOn hmaps)
      · intro s hs
        have hsb : (![z 0, s] : E2) ∈ halfBox R := hDsub (hpt s hs.1.le hs.2.le)
        obtain ⟨h1, h2⟩ := hfd _ hsb (by simpa using hs.1)
        have h3 : HasDerivAt (fun s : ℝ => (![z 0, s] : E2)) (Pi.single 1 1) s := by
          refine hasDerivAt_pi.2 fun i => ?_
          fin_cases i
          · simpa using hasDerivAt_const s (z 0)
          · simpa using hasDerivAt_id' s
        have h4 := h1.hasFDerivAt.comp_hasDerivAt s h3
        rw [h2 1] at h4
        exact h4
      · intro s hs
        have := hzmin (hpt s hs.1 hs.2)
        rw [hzv] at this
        simpa using this
    have hG1 : G z 1 < 0 := by
      rw [← hzv] at hder
      have h1 : H z 1 = m * ((4 * K / r ^ 2) * z 1 - K⁻¹ / (8 * r)) - G z 1 := rfl
      have h2 : 0 < m * (K⁻¹ / (8 * r)) := by positivity
      rw [h1, hz1] at hder
      linarith
    have hzR : |z 0| < R := hzbox.1.1
    have h1 := hrobin (z 0) hzR
    rw [← hzv] at h1
    have h2 : ((a z).mulVec (G z)) 1 = a z 1 1 * G z 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a10, hblock z hzbox hz1]
    rw [h2] at h1
    have h3 : 0 ≤ A * b (z 0) * W z :=
      mul_nonneg (mul_nonneg hA (hb _ hzR)) hWpos.le
    have h4 : a z 1 1 * G z 1 < 0 := mul_neg_of_pos_of_neg (by linarith) hG1
    linarith
  · -- the point is inside
    have hnhds : ∀ᶠ y : E2 in 𝓝 z, |y 0 - x'| < r ∧ 0 < y 1 ∧ y 1 < r := by
      have c0 : Continuous fun y : E2 => |y 0 - x'| := by fun_prop
      have c1 : Continuous fun y : E2 => y 1 := by fun_prop
      exact ((c0.tendsto z).eventually (gt_mem_nhds hz0')).and
        (((c1.tendsto z).eventually (lt_mem_nhds hz1)).and
          ((c1.tendsto z).eventually (gt_mem_nhds hz2')))
    have hmin : IsLocalMin f z := by
      filter_upwards [hnhds] with y hy
      exact hzmin ((hmem y).2 ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩)
    have hfe : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y ∧
        ∀ i, fderiv ℝ f y (Pi.single i 1) = H y i := by
      filter_upwards [hnhds] with y hy
      exact hfd y (hDsub ((hmem y).2 ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩)) hy.2.1
    have hGz := hdiffG z hzbox hz1
    have hHd : HasFDerivAt H (m • ((4 * K / r ^ 2) • ContinuousLinearMap.id ℝ E2) -
        fderiv ℝ G z) z :=
      ((lowerBarrierGrad_hasFDerivAt K r x' z).const_smul m).sub hGz.hasFDerivAt
    obtain ⟨hH0, hquad⟩ := critical_min hfe hHd.differentiableAt hmin
    have htr := YauNodal.Surface.trace_nonneg (hlam.trans_le a00l) adet hquad
    rw [hHd.fderiv] at htr
    have hG0 : G z 0 = m * ((4 * K / r ^ 2) * (z 0 - x')) := by
      have h := hH0 0
      simp only [hH, lowerBarrierGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero] at h
      linarith
    have hG1 : G z 1 = m * ((4 * K / r ^ 2) * z 1 - K⁻¹ / (8 * r)) := by
      have h := hH0 1
      simp only [hH, lowerBarrierGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      linarith
    have hE := heq z hzbox hz1
    rw [dvg2_mulVec (hdiffa z hzbox hz1) hGz] at hE
    simp only [Fin.sum_univ_two, a10] at hE
    have hbd := hda z hzbox hz1
    refine robin_interior_arith (hlam.le.trans hLam) hC₀ hr0 hm hK0 hz0 hz1.le hz2
      hG0 hG1 a00u a11u (hbd 0 0 0) (hbd 0 1 0) (hbd 1 0 1) (hbd 1 1 1) hE ?_
      (hc z hzbox hz1) hWz
    simpa using htr

private lemma planar_robin_barrier
    (R lam Lam C₀ K : ℝ)
    (hR : 0 < R) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hC₀ : 0 < C₀) (hK : 1 ≤ K)
    (a : E2 → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ)
    (hsymm : ∀ z ∈ halfBox R, (a z).transpose = a z)
    (hlower : ∀ z ∈ halfBox R, ∀ ξ : E2,
      lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a z).mulVec ξ)
    (hupper : ∀ z ∈ halfBox R, ∀ ξ : E2,
      ξ ⬝ᵥ (a z).mulVec ξ ≤ Lam * (ξ ⬝ᵥ ξ))
    (hblock : ∀ z ∈ halfBox R, z 1 = 0 → a z 0 1 = 0)
    (hdiffa : ∀ z ∈ halfBox R, 0 < z 1 → ∀ i j,
      DifferentiableAt ℝ (fun z => a z i j) z)
    (hda : ∀ z ∈ halfBox R, 0 < z 1 → ∀ i j l,
      |fderiv ℝ (fun z => a z i j) z (Pi.single l 1)| ≤ C₀)
    (hb : ∀ x, |x| < R → 0 ≤ b x)
    (c W : E2 → ℝ) (G : E2 → E2) (m A : ℝ)
    (hm : 0 < m) (hA : 0 ≤ A)
    (hW : ContinuousOn W (halfBox R))
    (hG : ContinuousOn G (halfBox R))
    (hgrad : ∀ z ∈ halfBox R, 0 < z 1 →
      DifferentiableAt ℝ W z ∧
        ∀ i, fderiv ℝ W z (Pi.single i 1) = G z i)
    (hdiffG : ∀ z ∈ halfBox R, 0 < z 1 → DifferentiableAt ℝ G z)
    (heq : ∀ z ∈ halfBox R, 0 < z 1 →
      dvg2 (fun z => (a z).mulVec (G z)) z = c z * W z)
    (hc : ∀ z ∈ halfBox R, 0 < z 1 →
      lowerBarrierThreshold Lam C₀ K (R / 4) < c z)
    (hrobin : ∀ x, |x| < R →
      ((a ![x, 0]).mulVec (G ![x, 0])) 1 = A * b x * W ![x, 0])
    (hbound : ∀ z ∈ halfBox R, |W z| ≤ K * m) :
    ∀ x' : ℝ, |x'| ≤ R / 2 →
      |W ![x', 0]| ≤ (K⁻¹ * m) / 2 := by
  intro x' hx'
  have hup := planar_robin_upper R lam Lam C₀ K hR hlam hLam hC₀ hK a b hsymm hlower hupper
    hblock hdiffa hda hb c W G m A hm hA hW hG hgrad hdiffG heq hc hrobin
    (fun z hz => (abs_le.mp (hbound z hz)).2) x' hx'
  have hneg : ∀ z, (a z).mulVec (-G z) = -((a z).mulVec (G z)) :=
    fun z => Matrix.mulVec_neg _ _
  have hlo := planar_robin_upper R lam Lam C₀ K hR hlam hLam hC₀ hK a b hsymm hlower hupper
    hblock hdiffa hda hb c (fun z => -W z) (fun z => -G z) m A hm hA hW.neg hG.neg
    (fun z hz hs => by
      obtain ⟨h1, h2⟩ := hgrad z hz hs
      have h3 : HasFDerivAt (fun z => -W z) (-fderiv ℝ W z) z := h1.hasFDerivAt.neg
      refine ⟨h3.differentiableAt, fun i => ?_⟩
      rw [h3.fderiv, _root_.neg_apply, h2]
      rfl)
    (fun z hz hs => (hdiffG z hz hs).neg)
    (fun z hz hs => by
      have h3 : HasFDerivAt (fun z => -G z) (-fderiv ℝ G z) z :=
        (hdiffG z hz hs).hasFDerivAt.neg
      have h1 : dvg2 (fun z => (a z).mulVec (-G z)) z =
          -dvg2 (fun z => (a z).mulVec (G z)) z := by
        rw [dvg2_mulVec (G := fun z => -G z) (hdiffa z hz hs) h3.differentiableAt,
          dvg2_mulVec (hdiffa z hz hs) (hdiffG z hz hs), h3.fderiv]
        simp only [Fin.sum_univ_two, Pi.neg_apply, _root_.neg_apply]
        ring
      rw [h1, heq z hz hs]
      ring)
    hc
    (fun x hx => by
      rw [hneg, Pi.neg_apply, hrobin x hx]
      ring)
    (fun z hz => by linarith [(abs_le.mp (hbound z hz)).1]) x' hx'
  exact abs_le.mpr ⟨by linarith, hup⟩

private lemma bdryChart_abs_bound
    {M : Set S} (hM : IsClosed M) {V σ τ : S → ℝ}
    (B : BdryChart M V σ τ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ) (m : ℝ),
        ConstOnBoundaryComponents M α →
        IsEigenfunction M V α σ τ ev u →
        0 < m →
        (∀ y ∈ M, |u y| ≤ m) →
        ev < -Λ →
        ∀ x' : ℝ, |x'| ≤ B.R / 2 → |u (B.Φ ![x', 0])| < m := by
  have hK : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  let T := lowerBarrierThreshold B.Lam B.C₀ B.K (B.R / 4)
  have hT : 0 ≤ T :=
    lowerBarrier_threshold_nonneg B.Lam B.C₀ B.K (B.R / 4)
      (B.lam_pos.le.trans B.lam_le) B.C₀_pos.le hK (by linarith [B.R_pos])
  let Λ := (T + B.C₀ + 1) / B.lam
  have hΛ : 0 < Λ := by
    change 0 < (T + B.C₀ + 1) / B.lam
    exact div_pos (by linarith [B.C₀_pos]) B.lam_pos
  refine ⟨Λ, hΛ.le, ?_⟩
  intro ev α u m hα hu hm hbound hev
  obtain ⟨G, hW, hG, hgrad, -, hdiffG, heq, hbc⟩ :=
    B.model ev α u hα hu
  rcases hbc with hdir | ⟨A, hA, hrobin⟩
  · intro x' hx'
    have hxR : |x'| < B.R := by linarith [B.R_pos]
    rw [hdir x' hxR, abs_zero]
    exact hm
  · have hWbound :
        ∀ z ∈ halfBox B.R, |B.θ z * u (B.Φ z)| ≤ B.K * m := by
      intro z hz
      have hθ : 0 ≤ B.θ z :=
        (inv_nonneg.mpr hK.le).trans (B.factor z hz).1
      rw [abs_mul, abs_of_nonneg hθ]
      exact mul_le_mul (B.factor z hz).2
        (hbound (B.Φ z) (bdryChart_mem hM B hz)) (abs_nonneg _) hK.le
    have heq' :
        ∀ z ∈ halfBox B.R, 0 < z 1 →
          dvg2 (fun z => (B.a z).mulVec (G z)) z =
            (B.q z - ev * B.d z) * (B.θ z * u (B.Φ z)) := by
      intro z hz hs
      have h := heq z hz hs
      calc
        dvg2 (fun z => (B.a z).mulVec (G z)) z =
            B.q z * (B.θ z * u (B.Φ z)) -
              ev * B.d z * (B.θ z * u (B.Φ z)) := by linarith
        _ = (B.q z - ev * B.d z) * (B.θ z * u (B.Φ z)) := by ring
    have hc :
        ∀ z ∈ halfBox B.R, 0 < z 1 →
          T < B.q z - ev * B.d z := by
      intro z hz hs
      have hlt : (T + B.C₀ + 1) / B.lam < -ev := by
        change Λ < -ev
        linarith
      have hprod : T + B.C₀ + 1 < (-ev) * B.lam :=
        (div_lt_iff₀ B.lam_pos).mp hlt
      have hneg : 0 ≤ -ev := by linarith
      have hd := mul_le_mul_of_nonneg_left (B.d_lower z hz) hneg
      have hq : -B.C₀ ≤ B.q z := (abs_le.mp (B.bound_q z hz)).1
      nlinarith
    have hdec :=
      planar_robin_barrier B.R B.lam B.Lam B.C₀ B.K
        B.R_pos B.lam_pos B.lam_le B.C₀_pos B.K_one
        B.a B.b B.symm B.lower B.upper B.block B.diff_a B.bound_da
        (fun x hx => B.lam_pos.le.trans (B.b_lower x hx))
        (fun z => B.q z - ev * B.d z)
        (fun z => B.θ z * u (B.Φ z)) G m A hm hA
        hW hG hgrad hdiffG heq' hc hrobin hWbound
    intro x' hx'
    have hxR : |x'| < B.R := by linarith [B.R_pos]
    have hz : (![x', 0] : E2) ∈ halfBox B.R := Setup.line_mem_half hxR
    have hθ : 0 ≤ B.θ ![x', 0] :=
      (inv_nonneg.mpr hK.le).trans (B.factor _ hz).1
    have hh :
        |B.θ ![x', 0] * u (B.Φ ![x', 0])| ≤ (B.K⁻¹ * m) / 2 :=
      hdec x' hx'
    by_contra hn
    have hmu : m ≤ |u (B.Φ ![x', 0])| := le_of_not_gt hn
    have hlower :
        B.K⁻¹ * m ≤ |B.θ ![x', 0] * u (B.Φ ![x', 0])| := by
      rw [abs_mul, abs_of_nonneg hθ]
      exact mul_le_mul (B.factor _ hz).1 hmu hm.le hθ
    have hpos : 0 < B.K⁻¹ * m := mul_pos (inv_pos.mpr hK) hm
    linarith

private lemma boundary_local_abs_bound
    (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M))
    (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M))
    (x₀ : S) (hx₀ : x₀ ∈ frontier M) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ) (m : ℝ),
        ConstOnBoundaryComponents M α →
        IsEigenfunction M V α σ τ ev u →
        0 < m →
        (∀ y ∈ M, |u y| ≤ m) →
        ev < -Λ →
        ∀ x ∈ Metric.ball x₀ ε ∩ frontier M, |u x| < m := by
  obtain ⟨B, hbase, hcover⟩ :=
    exists_bdryChart M hM V hV σ τ hσ hσ0 hτ x₀ hx₀
  have hhalf : 0 < B.R / 2 := div_pos B.R_pos (by norm_num)
  have hhalfR : B.R / 2 ≤ B.R := by linarith [B.R_pos]
  obtain ⟨ε, hε, hcoverε⟩ := hcover (B.R / 2) hhalf hhalfR
  obtain ⟨Λ, hΛ, hB⟩ := bdryChart_abs_bound hM.isCompact.isClosed B
  refine ⟨ε, hε, Λ, hΛ, ?_⟩
  intro ev α u m hα hu hm hbound hev x hx
  have hxM : x ∈ M := by
    have hcl : x ∈ closure M := frontier_subset_closure hx.2
    simpa only [hM.isCompact.isClosed.closure_eq] using hcl
  obtain ⟨z, hz, hzx⟩ := hcoverε ⟨hx.1, hxM⟩
  have hzR : z ∈ halfBox B.R :=
    ⟨⟨hz.1.1.trans_le hhalfR, hz.1.2.trans_le hhalfR⟩, hz.2⟩
  have hz0 : z 1 = 0 := by
    by_contra hn
    have hpos : 0 < z 1 := lt_of_le_of_ne hz.2 (Ne.symm hn)
    have hxi : x ∈ interior M := hzx ▸ B.inside z hzR hpos
    exact hx.2.2 hxi
  have hzline : z = (![z 0, 0] : E2) := Setup.eq_line hz0
  have hxline : B.Φ ![z 0, 0] = x := by
    rw [← hzline]
    exact hzx
  have hstrict :=
    hB ev α u m hα hu hm hbound hev (z 0) hz.1.1.le
  simpa only [hxline] using hstrict

private lemma boundary_uniform_abs_bound
    (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M))
    (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ) (m : ℝ),
        ConstOnBoundaryComponents M α →
        IsEigenfunction M V α σ τ ev u →
        0 < m →
        (∀ y ∈ M, |u y| ≤ m) →
        ev < -Λ →
        ∀ x ∈ frontier M, |u x| < m := by
  classical
  have hfrontM : frontier M ⊆ M := by
    intro x hx
    have hxcl : x ∈ closure M := frontier_subset_closure hx
    simpa only [hM.isCompact.isClosed.closure_eq] using hxcl
  have hcompact : IsCompact (frontier M) :=
    hM.isCompact.of_isClosed_subset isClosed_frontier hfrontM
  choose ε hε L hL hlocal using
    fun x : {x : S // x ∈ frontier M} =>
      boundary_local_abs_bound M hM V hV σ τ hσ hσ0 hτ x.1 x.2
  have hcover :
      frontier M ⊆
        ⋃ x : {x : S // x ∈ frontier M}, Metric.ball (x : S) (ε x) := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact Metric.mem_ball_self (hε ⟨x, hx⟩)
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover
    (fun x : {x : S // x ∈ frontier M} => Metric.ball (x : S) (ε x))
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨∑ i ∈ t, L i, Finset.sum_nonneg (fun i _ => hL i), ?_⟩
  intro ev α u m hα hu hm hbound hev x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
  have hLi : L i ≤ ∑ j ∈ t, L j :=
    Finset.single_le_sum (fun j _ => hL j) hit
  have hevi : ev < -L i :=
    lt_of_lt_of_le hev (neg_le_neg hLi)
  exact hlocal i ev α u m hα hu hm hbound hevi x ⟨hxi, hx⟩

/-- Eigenvalues are bounded from below. -/
theorem eigenvalue_lower (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) :
    ∃ Λ₀ : ℝ, 0 ≤ Λ₀ ∧ ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ ev u → -Λ₀ ≤ ev := by
  classical
  obtain ⟨Λb, hΛb, hb⟩ :=
    boundary_uniform_abs_bound M hM V hV σ τ hσ hσ0 hτ
  obtain ⟨xV, hxV, hmaxV⟩ :=
    hM.isCompact.exists_isMaxOn hM.isConnected.nonempty hV.continuousOn.abs
  refine ⟨max Λb |V xV|, le_trans hΛb (le_max_left _ _), ?_⟩
  intro ev α u hα hu
  by_contra hev
  have hev' : ev < -(max Λb |V xV|) := lt_of_not_ge hev
  have hevb : ev < -Λb :=
    lt_of_lt_of_le hev' (neg_le_neg (le_max_left _ _))
  have hevV : ev < -|V xV| :=
    lt_of_lt_of_le hev' (neg_le_neg (le_max_right _ _))
  obtain ⟨x, hx, hxmax⟩ :=
    hM.isCompact.exists_isMaxOn hM.isConnected.nonempty hu.contMDiffOn.continuousOn.abs
  have hbound : ∀ y ∈ M, |u y| ≤ |u x| := by
    intro y hy
    exact hxmax hy
  have hm : 0 < |u x| := by
    obtain ⟨y, hy, huy⟩ := hu.nontrivial
    exact lt_of_lt_of_le (abs_pos.mpr huy) (hbound y hy)
  by_cases hxi : x ∈ interior M
  · have hve : V x ≤ ev :=
      interior_eigenvalue_of_abs_max M V α σ τ ev u hu x hxi
        (abs_pos.mp hm) hbound
    have hvbound : |V x| ≤ |V xV| := hmaxV hx
    have hvlower : -|V xV| ≤ V x :=
      (neg_le_neg hvbound).trans (neg_abs_le (V x))
    linarith
  · have hxf : x ∈ frontier M := ⟨subset_closure hx, hxi⟩
    have hxlt := hb ev α u |u x| hα hu hm hbound hevb x hxf
    exact (lt_irrefl _) hxlt

end YauNodal.Surface
