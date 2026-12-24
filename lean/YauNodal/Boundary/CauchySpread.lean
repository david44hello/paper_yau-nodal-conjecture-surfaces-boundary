-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.ModelProps

/-!
# Small Cauchy data spread
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

private lemma abs_coord_le_norm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

private lemma pt_zero_zero : pt 0 0 = (0 : E3) := by
  ext i
  fin_cases i <;> simp [pt]

private lemma norm_pt_zero_neg {h : ℝ} (hh : 0 ≤ h) : ‖pt 0 (-h)‖ ≤ h := by
  rw [pi_norm_le_iff_of_nonneg hh]
  intro i
  fin_cases i <;> simp [pt, Real.norm_eq_abs, abs_of_nonneg hh, hh]

private lemma norm_le_norm_onPlane (δ : ℝ) (z : Fin 2 → ℝ) : ‖z‖ ≤ ‖onPlane δ z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  fin_cases i
  · simpa [onPlane] using norm_le_pi_norm (onPlane δ z) 0
  · simpa [onPlane] using norm_le_pi_norm (onPlane δ z) 1

private lemma continuous_onPlane (δ : ℝ) : Continuous (onPlane δ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [onPlane] using (continuous_apply (0 : Fin 2) : Continuous fun z : Fin 2 → ℝ => z 0)
  · simpa [onPlane] using (continuous_apply (1 : Fin 2) : Continuous fun z : Fin 2 → ℝ => z 1)
  · simpa [onPlane] using (continuous_const : Continuous fun _ : Fin 2 → ℝ => δ)

private lemma continuous_zz (M : Mat3) (p : E3) : Continuous (zz M p) := by
  refine continuous_pi fun i => ?_
  simp only [zz, mulVec, dotProduct, Pi.sub_apply]
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).sub continuous_const)

private lemma continuous_rho (M : Mat3) (p : E3) : Continuous (rho M p) := by
  have hEq : rho M p = fun y => ∑ i : Fin 3, (y i - p i) * zz M p y i := by
    ext y; simp [rho, zz, dotProduct]
  rw [hEq]
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).sub continuous_const).mul
      ((continuous_apply i).comp (continuous_zz M p))

private lemma continuous_wt (M : Mat3) (p : E3) (r : ℝ) : Continuous (wt M p r) :=
  (continuous_const.sub (continuous_rho M p)).max continuous_const

private lemma measurableSet_side_ball (δ : ℝ) (p : E3) (r : ℝ) :
    MeasurableSet {y : E3 | δ < y 2 ∧ ‖y - p‖ < r} := by
  have hEq : {y : E3 | δ < y 2 ∧ ‖y - p‖ < r} = {y : E3 | δ < y 2} ∩ Metric.ball p r := by
    ext y; simp [Metric.mem_ball, dist_eq_norm]
  rw [hEq]
  have h1 : MeasurableSet {y : E3 | δ < y 2} :=
    (isOpen_lt continuous_const (continuous_apply (2 : Fin 3))).measurableSet
  have h2 : MeasurableSet (Metric.ball p r) := Metric.isOpen_ball.measurableSet
  exact h1.inter h2

private lemma continuousOn_gam {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) (Ap : Mat3) (p : E3) {K : Set E3}
    (hKU : K ⊆ U ∩ {y | δ ≤ y 2}) (hrho : ∀ y ∈ K, rho Ap⁻¹ p y ≠ 0) :
    ContinuousOn (S.gam Ap p) K := by
  have hnum : ContinuousOn (fun y => zz Ap⁻¹ p y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y)) K := by
    have hEq : (fun y => zz Ap⁻¹ p y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y)) =
        fun y => ∑ i : Fin 3, zz Ap⁻¹ p y i * ∑ j : Fin 3, S.A y i j * zz Ap⁻¹ p y j := by
      ext y; simp [dotProduct, mulVec]
    rw [hEq]
    refine continuousOn_finset_sum _ fun i _ => ?_
    refine ((continuous_apply i).comp (continuous_zz Ap⁻¹ p)).continuousOn.mul ?_
    refine continuousOn_finset_sum _ fun j _ => ?_
    exact ((S.contA i j).mono hKU).mul
      ((continuous_apply j).comp (continuous_zz Ap⁻¹ p)).continuousOn
  exact hnum.div (continuous_rho Ap⁻¹ p).continuousOn hrho

private lemma continuousOn_H_integrand {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) (Ap : Mat3) (p : E3) (r : ℝ) {K : Set E3}
    (hKU : K ⊆ U ∩ {y | δ ≤ y 2}) (hrho : ∀ y ∈ K, rho Ap⁻¹ p y ≠ 0) :
    ContinuousOn (fun y => wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) K :=
  (((continuous_wt Ap⁻¹ p r).continuousOn.pow 2).mul (continuousOn_gam S Ap p hKU hrho)).mul
    ((S.contv.mono hKU).pow 2)

private lemma continuousOn_plane_integrand {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) {K : Set (Fin 2 → ℝ)}
    (hmap : MapsTo (onPlane δ) K (U ∩ {y | δ ≤ y 2})) :
    ContinuousOn (fun z => S.v (onPlane δ z) ^ 2 + S.g (onPlane δ z) ⬝ᵥ S.g (onPlane δ z)) K := by
  have hv : ContinuousOn (fun z => S.v (onPlane δ z)) K :=
    S.contv.comp (continuous_onPlane δ).continuousOn hmap
  have hg : ContinuousOn (fun z => S.g (onPlane δ z)) K :=
    S.contg.comp (continuous_onPlane δ).continuousOn hmap
  have hgg : ContinuousOn (fun z => S.g (onPlane δ z) ⬝ᵥ S.g (onPlane δ z)) K := by
    have hEq : (fun z => S.g (onPlane δ z) ⬝ᵥ S.g (onPlane δ z)) =
        fun z => ∑ i : Fin 3, S.g (onPlane δ z) i * S.g (onPlane δ z) i := by
      ext z; simp [dotProduct]
    rw [hEq]
    refine continuousOn_finset_sum _ fun i _ => ?_
    exact ((continuous_apply i).comp_continuousOn hg).mul
      ((continuous_apply i).comp_continuousOn hg)
  exact (hv.pow 2).add hgg

private lemma setIntegral_eq_of_subset_of_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    {f : α → ℝ} (h0 : ∀ x ∈ t, x ∉ s → f x = 0) :
    ∫ x in t, f x ∂μ = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator ht, ← integral_indicator hs]
  congr 1
  ext x
  by_cases hxs : x ∈ s
  · have hxt : x ∈ t := hst hxs
    simp [Set.indicator, hxs, hxt]
  · by_cases hxt : x ∈ t
    · simp [Set.indicator, hxs, hxt, h0 x hxt hxs]
    · simp [Set.indicator, hxs, hxt]

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := by
  by_contra hlt
  push_neg at hlt
  have h1 : 0 < x - y := sub_pos.mpr hlt
  have h2 : 0 < x + y := by linarith only [hlt, hy]
  have h3 : 0 < (x - y) * (x + y) := mul_pos h1 h2
  have h4 : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
  linarith only [h, h3, h4]

private lemma lift_v {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (δ : ℝ) (hδ : 0 ≤ δ) :
    (m.lift δ hδ).v = m.vv := rfl

private lemma lift_g {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (δ : ℝ) (hδ : 0 ≤ δ) :
    (m.lift δ hδ).g = m.gg := rfl

private lemma rho_in_ball_and_U {Ap : Mat3} {p : E3} {K₂ r₁ h : ℝ}
    (hK₂ : 1 ≤ K₂) (hr₁_pos : 0 < r₁) (hK₂r₁ : K₂ * r₁ ≤ 1 / 4)
    (hh_le : h ≤ 1 / 400) (hp_norm : ‖p‖ ≤ h)
    (hrho1 : ∀ y : E3, ‖y - p‖ ^ 2 ≤ K₂ * rho Ap⁻¹ p y)
    {y : E3} (hy_rho : rho Ap⁻¹ p y ≤ r₁ ^ 2) :
    ‖y‖ < (1 : ℝ) / 2 ∧ y ∈ liftU 1 := by
  have hK₂_pos : 0 < K₂ := by linarith only [hK₂]
  have hK₂_le_sq : K₂ ≤ K₂ ^ 2 := by
    calc K₂ = K₂ * 1 := (mul_one K₂).symm
      _ ≤ K₂ * K₂ := mul_le_mul_of_nonneg_left hK₂ hK₂_pos.le
      _ = K₂ ^ 2 := (sq K₂).symm
  have hsq : ‖y - p‖ ^ 2 ≤ (K₂ * r₁) ^ 2 := by
    calc ‖y - p‖ ^ 2 ≤ K₂ * rho Ap⁻¹ p y := hrho1 y
      _ ≤ K₂ * r₁ ^ 2 := mul_le_mul_of_nonneg_left hy_rho hK₂_pos.le
      _ ≤ K₂ ^ 2 * r₁ ^ 2 := mul_le_mul_of_nonneg_right hK₂_le_sq (sq_nonneg _)
      _ = (K₂ * r₁) ^ 2 := by ring
  have hnorm_sub : ‖y - p‖ ≤ K₂ * r₁ :=
    le_of_sq_le_sq_nonneg hsq (mul_nonneg hK₂_pos.le hr₁_pos.le)
  have htri : ‖y‖ ≤ ‖y - p‖ + ‖p‖ := by
    simpa [sub_add_cancel] using norm_add_le (y - p) p
  have hnorm_y : ‖y‖ < (1 : ℝ) / 2 := by linarith only [htri, hnorm_sub, hK₂r₁, hp_norm, hh_le]
  have hyU : y ∈ liftU 1 :=
    ⟨lt_of_le_of_lt (abs_coord_le_norm y 0) (by linarith only [hnorm_y]),
     lt_of_le_of_lt (abs_coord_le_norm y 2) (by linarith only [hnorm_y])⟩
  exact ⟨hnorm_y, hyU⟩

private lemma pos_on_side {Ap : Mat3} {p : E3} {K₂ h δ : ℝ}
    (hK₂ : 1 ≤ K₂) (hh_pos : 0 < h) (hδ : 0 ≤ δ) (hp2 : p 2 = -h)
    (hrho1 : ∀ y : E3, ‖y - p‖ ^ 2 ≤ K₂ * rho Ap⁻¹ p y)
    {y : E3} (hy2 : δ ≤ y 2) :
    h ≤ ‖y - p‖ ∧ y ≠ p ∧ 0 < rho Ap⁻¹ p y := by
  have hK₂_pos : 0 < K₂ := by linarith only [hK₂]
  have hsub2 : (y - p) 2 = y 2 + h := by
    change y 2 - p 2 = y 2 + h
    rw [hp2, sub_neg_eq_add]
  have hge : h ≤ ‖y - p‖ := by
    have h3 : h ≤ |(y - p) 2| := by
      rw [hsub2, abs_of_nonneg (by linarith only [hδ, hy2, hh_pos])]
      linarith only [hδ, hy2]
    exact le_trans h3 (abs_coord_le_norm (y - p) 2)
  have hne : y ≠ p := by
    intro hEq
    rw [hEq, sub_self, norm_zero] at hge
    linarith only [hge, hh_pos]
  have hrho_pos : 0 < rho Ap⁻¹ p y := by
    have hsq1 : h ^ 2 ≤ ‖y - p‖ ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hge hge hh_pos.le (le_trans hh_pos.le hge)
    have hsq2 : h ^ 2 ≤ K₂ * rho Ap⁻¹ p y := le_trans hsq1 (hrho1 y)
    have hpos_prod : 0 < K₂ * rho Ap⁻¹ p y := lt_of_lt_of_le (sq_pos_of_pos hh_pos) hsq2
    by_contra hle
    push_neg at hle
    have hle0 : K₂ * rho Ap⁻¹ p y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK₂_pos.le hle
    linarith only [hpos_prod, hle0]
  exact ⟨hge, hne, hrho_pos⟩

private lemma plane_integral_le {δ lam Lam C₀ : ℝ} (S : OneSided δ (liftU 1) lam Lam C₀)
    {Ap : Mat3} {p : E3} {r₁ e : ℝ}
    (hδ : 0 ≤ δ) (hδ_lt1 : δ < 1)
    (hD_sub : {z : Fin 2 → ℝ | rho Ap⁻¹ p (onPlane δ z) ≤ r₁ ^ 2} ⊆
      {z : Fin 2 → ℝ | ‖z‖ ≤ (1 : ℝ) / 2})
    (hdata : (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ (1 : ℝ) / 2},
      (S.v (onPlane δ z) ^ 2 + S.g (onPlane δ z) ⬝ᵥ S.g (onPlane δ z))) ≤ e) :
    (∫ z in {z : Fin 2 → ℝ | rho Ap⁻¹ p (onPlane δ z) ≤ r₁ ^ 2},
      (S.v (onPlane δ z) ^ 2 + S.g (onPlane δ z) ⬝ᵥ S.g (onPlane δ z))) ≤ e := by
  have hball2_compact : IsCompact {z : Fin 2 → ℝ | ‖z‖ ≤ (1 : ℝ) / 2} := by
    have hEq : {z : Fin 2 → ℝ | ‖z‖ ≤ (1 : ℝ) / 2} = Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2) := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hEq]
    exact isCompact_closedBall _ _
  have hmap : MapsTo (onPlane δ) {z : Fin 2 → ℝ | ‖z‖ ≤ (1 : ℝ) / 2} (liftU 1 ∩ {y | δ ≤ y 2}) := by
    intro z hz
    have hz0 : |z 0| ≤ (1 : ℝ) / 2 := le_trans (abs_coord_le_norm z 0) hz
    have h0 : onPlane δ z 0 = z 0 := by simp [onPlane]
    have h2 : onPlane δ z 2 = δ := by simp [onPlane]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h0]; linarith only [hz0]
    · rw [h2, abs_of_nonneg hδ]; exact hδ_lt1
    · change δ ≤ onPlane δ z 2; exact le_of_eq h2.symm
  have hplane_int : IntegrableOn
      (fun z => S.v (onPlane δ z) ^ 2 + S.g (onPlane δ z) ⬝ᵥ S.g (onPlane δ z))
      {z : Fin 2 → ℝ | ‖z‖ ≤ (1 : ℝ) / 2} volume :=
    (continuousOn_plane_integrand S hmap).integrableOn_compact hball2_compact
  have hplane_nonneg : ∀ z : Fin 2 → ℝ,
      0 ≤ S.v (onPlane δ z) ^ 2 + S.g (onPlane δ z) ⬝ᵥ S.g (onPlane δ z) := fun z =>
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  exact le_trans
    (integral_mono_measure (Measure.restrict_mono hD_sub le_rfl)
      (Filter.Eventually.of_forall hplane_nonneg) hplane_int)
    hdata

private lemma H_eq_zero_at_small_r {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) {Ap : Mat3} {p : E3} {K₂ h h₀ : ℝ}
    (hK₂ : 1 ≤ K₂) (hh_pos : 0 < h) (hh₀_mul : h₀ * (2 * K₂) = h)
    (hpos : ∀ y : E3, δ ≤ y 2 → h ≤ ‖y - p‖)
    (hrho1 : ∀ y : E3, ‖y - p‖ ^ 2 ≤ K₂ * rho Ap⁻¹ p y) :
    S.H Ap p ((3 / 2) * h₀) = 0 := by
  have hK₂_pos : 0 < K₂ := by linarith only [hK₂]
  have hK₂_le_sq : K₂ ≤ K₂ ^ 2 := by
    calc K₂ = K₂ * 1 := (mul_one K₂).symm
      _ ≤ K₂ * K₂ := mul_le_mul_of_nonneg_left hK₂ hK₂_pos.le
      _ = K₂ ^ 2 := (sq K₂).symm
  have hside_meas : MeasurableSet (side δ) :=
    (isOpen_lt continuous_const (continuous_apply (2 : Fin 3))).measurableSet
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem hside_meas] with y hy
  have hy_ge : h ≤ ‖y - p‖ := hpos y (le_of_lt hy)
  have hsq1 : h ^ 2 ≤ ‖y - p‖ ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hy_ge hy_ge hh_pos.le (le_trans hh_pos.le hy_ge)
  have hsq2 : h ^ 2 ≤ K₂ * rho Ap⁻¹ p y := le_trans hsq1 (hrho1 y)
  have hsq3 : K₂ * ((3 / 2) * h₀) ^ 2 ≤ h ^ 2 := by
    have h_eq : h ^ 2 = (4 * K₂ ^ 2) * h₀ ^ 2 := by
      calc h ^ 2 = (h₀ * (2 * K₂)) ^ 2 := by rw [hh₀_mul]
        _ = (4 * K₂ ^ 2) * h₀ ^ 2 := by ring
    have hr_eq : K₂ * ((3 / 2) * h₀) ^ 2 = ((9 / 4) * K₂) * h₀ ^ 2 := by ring
    rw [h_eq, hr_eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hK₂, hK₂_le_sq]) (sq_nonneg h₀)
  have hr_sq_le : ((3 / 2) * h₀) ^ 2 ≤ rho Ap⁻¹ p y :=
    le_of_mul_le_mul_left (le_trans hsq3 hsq2) hK₂_pos
  have hwt0 : wt Ap⁻¹ p ((3 / 2) * h₀) y = 0 := max_eq_right (sub_nonpos.mpr hr_sq_le)
  simp [hwt0]

private lemma H_eq_setIntegral_ball {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) {Ap : Mat3} {p : E3} {r₁ u : ℝ}
    (hu : 0 < u) (hu_le : u ≤ r₁)
    (hrho_ball : ∀ y : E3, rho Ap⁻¹ p y ≤ r₁ ^ 2 → ‖y‖ < (1 : ℝ) / 2) :
    S.H Ap p u = ∫ y in {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2},
      wt Ap⁻¹ p u y ^ 2 * S.gam Ap p y * S.v y ^ 2 := by
  have hside_meas : MeasurableSet (side δ) :=
    (isOpen_lt continuous_const (continuous_apply (2 : Fin 3))).measurableSet
  have hB₁_meas : MeasurableSet {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2} :=
    measurableSet_side_ball δ (pt 0 0) ((1 : ℝ) / 2)
  refine setIntegral_eq_of_subset_of_zero hB₁_meas hside_meas (fun _ hy => hy.1) fun y hy hyB₁ => ?_
  have hgt : u ^ 2 < rho Ap⁻¹ p y := by
    by_contra hle
    push_neg at hle
    have hu_sq : u ^ 2 ≤ r₁ ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hu_le hu_le hu.le (le_trans hu.le hu_le)
    have hnorm_y : ‖y‖ < (1 : ℝ) / 2 := hrho_ball y (le_trans hle hu_sq)
    exact hyB₁ ⟨hy, by simpa [pt_zero_zero] using hnorm_y⟩
  have hwt0 : wt Ap⁻¹ p u y = 0 := max_eq_right (sub_nonpos.mpr hgt.le)
  simp [hwt0]

private lemma integrableOn_H_and_v_ball {δ lam Lam C₀ : ℝ}
    (S : OneSided δ (liftU 1) lam Lam C₀) {Ap : Mat3} {p : E3} (u : ℝ)
    (hrho_ne : ∀ y : E3, δ ≤ y 2 → rho Ap⁻¹ p y ≠ 0) :
    IntegrableOn (fun y => wt Ap⁻¹ p u y ^ 2 * S.gam Ap p y * S.v y ^ 2)
      {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2} volume ∧
    IntegrableOn (fun y => S.v y ^ 2)
      {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2} volume := by
  let B₁ : Set E3 := {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2}
  let Kset : Set E3 := {y : E3 | δ ≤ y 2 ∧ ‖y‖ ≤ (1 : ℝ) / 2}
  have hB₁_sub_Kset : B₁ ⊆ Kset := fun _ hy =>
    ⟨le_of_lt hy.1, le_of_lt (by simpa [pt_zero_zero] using hy.2)⟩
  have hKset_compact : IsCompact Kset := by
    have hEq : Kset = {y : E3 | δ ≤ y 2} ∩ Metric.closedBall (0 : E3) (1 / 2) := by
      ext y; simp [Kset, Metric.mem_closedBall, dist_zero_right]
    rw [hEq]
    exact (isCompact_closedBall (0 : E3) (1 / 2)).inter_left
      (isClosed_le continuous_const (continuous_apply (2 : Fin 3)))
  have hKset_sub_U : Kset ⊆ liftU 1 ∩ {y | δ ≤ y 2} := fun y hy =>
    ⟨⟨lt_of_le_of_lt (abs_coord_le_norm y 0) (by linarith only [hy.2]),
      lt_of_le_of_lt (abs_coord_le_norm y 2) (by linarith only [hy.2])⟩, hy.1⟩
  have hKset_rho_ne : ∀ y ∈ Kset, rho Ap⁻¹ p y ≠ 0 := fun y hy => hrho_ne y hy.1
  exact ⟨((continuousOn_H_integrand S Ap p u hKset_sub_U hKset_rho_ne).integrableOn_compact
      hKset_compact).mono_set hB₁_sub_Kset,
    (((S.contv.mono hKset_sub_U).pow 2).integrableOn_compact hKset_compact).mono_set hB₁_sub_Kset⟩

private lemma H_upper_bound {δ lam Lam C₀ : ℝ}
    (S : OneSided δ (liftU 1) lam Lam C₀) {Ap : Mat3} {p : E3} {K₂ r₂ : ℝ}
    (hK₂ : 1 ≤ K₂) (hr₂_pos : 0 < r₂) (hr₂_le1 : r₂ ≤ 1)
    (hH_eq : S.H Ap p r₂ = ∫ y in {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2},
      wt Ap⁻¹ p r₂ y ^ 2 * S.gam Ap p y * S.v y ^ 2)
    (hpos : ∀ y : E3, δ ≤ y 2 → y ≠ p ∧ 0 < rho Ap⁻¹ p y)
    (hgam : ∀ y ∈ liftU 1, δ ≤ y 2 → y ≠ p → K₂⁻¹ ≤ S.gam Ap p y ∧ S.gam Ap p y ≤ K₂)
    (hmass : (∫ y in {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2}, S.v y ^ 2) ≤ 1) :
    S.H Ap p r₂ ≤ K₂ := by
  let B₁ : Set E3 := {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2}
  have hK₂_pos : 0 < K₂ := by linarith only [hK₂]
  have hB₁_meas : MeasurableSet B₁ := measurableSet_side_ball δ (pt 0 0) ((1 : ℝ) / 2)
  obtain ⟨hH_int, hv_int⟩ := integrableOn_H_and_v_ball S r₂ (fun y hy => (hpos y hy).2.ne')
  rw [hH_eq]
  have hr₂_sq : r₂ ^ 2 ≤ 1 := by
    rw [sq]; simpa using mul_le_mul hr₂_le1 hr₂_le1 hr₂_pos.le zero_le_one
  have hle_int : (∫ y in B₁, wt Ap⁻¹ p r₂ y ^ 2 * S.gam Ap p y * S.v y ^ 2) ≤
      ∫ y in B₁, K₂ * S.v y ^ 2 := by
    refine integral_mono_ae hH_int (hv_int.const_mul K₂) ?_
    filter_upwards [ae_restrict_mem hB₁_meas] with y hy
    have hy2 : δ ≤ y 2 := le_of_lt hy.1
    have hy_norm : ‖y‖ < (1 : ℝ) / 2 := by simpa [pt_zero_zero] using hy.2
    have hyU : y ∈ liftU 1 :=
      ⟨lt_of_le_of_lt (abs_coord_le_norm y 0) (by linarith only [hy_norm]),
       lt_of_le_of_lt (abs_coord_le_norm y 2) (by linarith only [hy_norm])⟩
    have hpos_y := hpos y hy2
    have hgam_y := hgam y hyU hy2 hpos_y.1
    have hgam_lb : 0 ≤ S.gam Ap p y := le_trans (inv_nonneg.mpr hK₂_pos.le) hgam_y.1
    have hwt_le1 : wt Ap⁻¹ p r₂ y ≤ 1 := max_le (by linarith only [hr₂_sq, hpos_y.2]) zero_le_one
    have hwt_nonneg : 0 ≤ wt Ap⁻¹ p r₂ y := le_max_right _ _
    have hwt_sq : wt Ap⁻¹ p r₂ y ^ 2 ≤ 1 := by
      rw [sq]; simpa using mul_le_mul hwt_le1 hwt_le1 hwt_nonneg zero_le_one
    have hcoef : wt Ap⁻¹ p r₂ y ^ 2 * S.gam Ap p y ≤ K₂ := by
      simpa using mul_le_mul hwt_sq hgam_y.2 hgam_lb zero_le_one
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  calc (∫ y in B₁, wt Ap⁻¹ p r₂ y ^ 2 * S.gam Ap p y * S.v y ^ 2)
      ≤ ∫ y in B₁, K₂ * S.v y ^ 2 := hle_int
    _ = K₂ * ∫ y in B₁, S.v y ^ 2 := integral_const_mul K₂ _
    _ ≤ K₂ * 1 := mul_le_mul_of_nonneg_left hmass hK₂_pos.le
    _ = K₂ := mul_one K₂

private lemma H_lower_bound {δ lam Lam C₀ : ℝ}
    (S : OneSided δ (liftU 1) lam Lam C₀) {Ap : Mat3} {p : E3} {K₂ h s : ℝ}
    (hK₂ : 1 ≤ K₂) (hh_pos : 0 < h) (hh_lt : h < (1 : ℝ) / 2)
    (hp_norm : ‖p‖ ≤ h)
    (hH_eq : S.H Ap p s = ∫ y in {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2},
      wt Ap⁻¹ p s y ^ 2 * S.gam Ap p y * S.v y ^ 2)
    (hs_eq : s = 4 * K₂ * h)
    (hrho2 : ∀ y : E3, rho Ap⁻¹ p y ≤ K₂ * ‖y - p‖ ^ 2)
    (hpos : ∀ y : E3, δ ≤ y 2 → y ≠ p ∧ 0 < rho Ap⁻¹ p y)
    (hgam_lb : ∀ y ∈ liftU 1, δ ≤ y 2 → y ≠ p → K₂⁻¹ ≤ S.gam Ap p y) :
    (s ^ 4 / 4 * K₂⁻¹) * (∫ y in {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < h}, S.v y ^ 2) ≤
      S.H Ap p s := by
  let B₁ : Set E3 := {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < (1 : ℝ) / 2}
  let B₂ : Set E3 := {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < h}
  have hK₂_pos : 0 < K₂ := by linarith only [hK₂]
  have hK₂_le_sq : K₂ ≤ K₂ ^ 2 := by
    calc K₂ = K₂ * 1 := (mul_one K₂).symm
      _ ≤ K₂ * K₂ := mul_le_mul_of_nonneg_left hK₂ hK₂_pos.le
      _ = K₂ ^ 2 := (sq K₂).symm
  have hB₁_meas : MeasurableSet B₁ := measurableSet_side_ball δ (pt 0 0) ((1 : ℝ) / 2)
  have hB₂_meas : MeasurableSet B₂ := measurableSet_side_ball δ (pt 0 0) h
  have hB₂_sub_B₁ : B₂ ⊆ B₁ := fun _ hy => ⟨hy.1, lt_trans hy.2 hh_lt⟩
  obtain ⟨hH_int, hv_int⟩ := integrableOn_H_and_v_ball S s (fun y hy => (hpos y hy).2.ne')
  have hFs_nonneg : ∀ᵐ y ∂volume.restrict B₁,
      0 ≤ wt Ap⁻¹ p s y ^ 2 * S.gam Ap p y * S.v y ^ 2 := by
    filter_upwards [ae_restrict_mem hB₁_meas] with y hy
    have hy2 : δ ≤ y 2 := le_of_lt hy.1
    have hy_norm : ‖y‖ < (1 : ℝ) / 2 := by simpa [pt_zero_zero] using hy.2
    have hyU : y ∈ liftU 1 :=
      ⟨lt_of_le_of_lt (abs_coord_le_norm y 0) (by linarith only [hy_norm]),
       lt_of_le_of_lt (abs_coord_le_norm y 2) (by linarith only [hy_norm])⟩
    have hgam0 : 0 ≤ S.gam Ap p y :=
      le_trans (inv_nonneg.mpr hK₂_pos.le) (hgam_lb y hyU hy2 (hpos y hy2).1)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hgam0) (sq_nonneg _)
  have hHs_ge_B₂ : (∫ y in B₂, wt Ap⁻¹ p s y ^ 2 * S.gam Ap p y * S.v y ^ 2) ≤ S.H Ap p s := by
    rw [hH_eq]
    exact integral_mono_measure (Measure.restrict_mono hB₂_sub_B₁ le_rfl) hFs_nonneg hH_int
  have hle_B₂ : (∫ y in B₂, (s ^ 4 / 4 * K₂⁻¹) * S.v y ^ 2) ≤
      ∫ y in B₂, wt Ap⁻¹ p s y ^ 2 * S.gam Ap p y * S.v y ^ 2 := by
    refine integral_mono_ae ((hv_int.mono_set hB₂_sub_B₁).const_mul (s ^ 4 / 4 * K₂⁻¹))
      (hH_int.mono_set hB₂_sub_B₁) ?_
    filter_upwards [ae_restrict_mem hB₂_meas] with y hy
    have hy2 : δ ≤ y 2 := le_of_lt hy.1
    have hy_norm : ‖y‖ < h := by simpa [pt_zero_zero] using hy.2
    have hyU : y ∈ liftU 1 :=
      ⟨lt_of_le_of_lt (abs_coord_le_norm y 0) (by linarith only [hy_norm, hh_lt]),
       lt_of_le_of_lt (abs_coord_le_norm y 2) (by linarith only [hy_norm, hh_lt])⟩
    have hy_sub_le : ‖y - p‖ ≤ 2 * h := by
      have htri : ‖y - p‖ ≤ ‖y‖ + ‖p‖ := norm_sub_le y p
      linarith only [htri, hy_norm, hp_norm]
    have hy_rho_le : rho Ap⁻¹ p y ≤ s ^ 2 / 2 := by
      have h2 : ‖y - p‖ ^ 2 ≤ (2 * h) ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul hy_sub_le hy_sub_le (norm_nonneg _) (by linarith only [hh_pos])
      have h3 : K₂ * (2 * h) ^ 2 ≤ s ^ 2 / 2 := by
        have hL : K₂ * (2 * h) ^ 2 = (4 * K₂) * h ^ 2 := by ring
        have hR : s ^ 2 / 2 = (8 * K₂ ^ 2) * h ^ 2 := by rw [hs_eq]; ring
        rw [hL, hR]
        exact mul_le_mul_of_nonneg_right (by linarith only [hK₂, hK₂_le_sq]) (sq_nonneg h)
      exact le_trans (hrho2 y) (le_trans (mul_le_mul_of_nonneg_left h2 hK₂_pos.le) h3)
    have hwt_ge : s ^ 2 / 2 ≤ wt Ap⁻¹ p s y :=
      le_trans (by linarith only [hy_rho_le]) (le_max_left (s ^ 2 - rho Ap⁻¹ p y) 0)
    have hwt_sq : s ^ 4 / 4 ≤ wt Ap⁻¹ p s y ^ 2 := by
      have hnonneg : 0 ≤ s ^ 2 / 2 := div_nonneg (sq_nonneg s) (by norm_num)
      have hsq : (s ^ 2 / 2) * (s ^ 2 / 2) ≤ wt Ap⁻¹ p s y * wt Ap⁻¹ p s y :=
        mul_le_mul hwt_ge hwt_ge hnonneg (le_trans hnonneg hwt_ge)
      have hL : (s ^ 2 / 2) * (s ^ 2 / 2) = s ^ 4 / 4 := by ring
      have hR : wt Ap⁻¹ p s y * wt Ap⁻¹ p s y = wt Ap⁻¹ p s y ^ 2 := (sq _).symm
      rwa [hL, hR] at hsq
    have hcoef : s ^ 4 / 4 * K₂⁻¹ ≤ wt Ap⁻¹ p s y ^ 2 * S.gam Ap p y :=
      mul_le_mul hwt_sq (hgam_lb y hyU hy2 (hpos y hy2).1)
        (inv_nonneg.mpr hK₂_pos.le) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  calc (s ^ 4 / 4 * K₂⁻¹) * ∫ y in B₂, S.v y ^ 2
      = ∫ y in B₂, (s ^ 4 / 4 * K₂⁻¹) * S.v y ^ 2 := (integral_const_mul _ _).symm
    _ ≤ ∫ y in B₂, wt Ap⁻¹ p s y ^ 2 * S.gam Ap p y * S.v y ^ 2 := hle_B₂
    _ ≤ S.H Ap p s := hHs_ge_B₂

private lemma slope_bound_to_rpow {K₂ K₃ h₀ r s r₂ e a b : ℝ} {H : ℝ → ℝ}
    (hK₃ : 1 ≤ K₃) (hh₀_lt_r : h₀ < r) (hr_pos : 0 < r) (hr_lt_s : r < s)
    (hs_lt_r₂ : s < r₂) (he_pos : 0 < e)
    (ha : a = 1 / Real.log (s / r)) (hb : b = K₃ / Real.log (r₂ / s))
    (hSB : SlopeBound K₃ h₀ r₂ (fun u => H u + e))
    (hHr_zero : H r = 0) (hHt_le : H r₂ + e ≤ 2 * K₂) :
    H s + e ≤ Real.exp ((b * Real.log (2 * K₂) + K₃ ^ 2) / (a + b)) * e ^ (a / (a + b)) := by
  have hs_pos : 0 < s := lt_trans hr_pos hr_lt_s
  have hlog_sr_pos : 0 < Real.log (s / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_s)
  have hlog_ts_pos : 0 < Real.log (r₂ / s) := Real.log_pos ((one_lt_div hs_pos).mpr hs_lt_r₂)
  have ha_pos : 0 < a := by rw [ha]; exact one_div_pos.mpr hlog_sr_pos
  have hb_pos : 0 < b := by rw [hb]; exact div_pos (by linarith only [hK₃]) hlog_ts_pos
  have hab_pos : 0 < a + b := by linarith only [ha_pos, hb_pos]
  have hSB_ineq := hSB.2 r s s r₂ hh₀_lt_r hr_lt_s le_rfl hs_lt_r₂ le_rfl
  set Ls : ℝ := Real.log (H s + e)
  set Lt : ℝ := Real.log (H r₂ + e)
  have hh₀_lt_r₂ : h₀ < r₂ := lt_trans hh₀_lt_r (lt_trans hr_lt_s hs_lt_r₂)
  have hLt_le : Lt ≤ Real.log (2 * K₂) :=
    Real.log_le_log (hSB.1 r₂ hh₀_lt_r₂ le_rfl) hHt_le
  have hstep1 : a * (Ls - Real.log e) ≤ K₃ ^ 2 + b * (Lt - Ls) := by
    have hL : (Ls - Real.log e) / Real.log (s / r) = a * (Ls - Real.log e) := by
      rw [ha]; ring
    have hR : K₃ * (K₃ + (Lt - Ls) / Real.log (r₂ / s)) = K₃ ^ 2 + b * (Lt - Ls) := by
      rw [hb]; ring
    rw [← hL, ← hR]
    simpa [Ls, Lt, hHr_zero] using hSB_ineq
  have hstep2 : (a + b) * Ls ≤ a * Real.log e + b * Real.log (2 * K₂) + K₃ ^ 2 := by
    have hbLt : b * Lt ≤ b * Real.log (2 * K₂) := mul_le_mul_of_nonneg_left hLt_le hb_pos.le
    have heq1 : a * (Ls - Real.log e) = a * Ls - a * Real.log e := by ring
    have heq2 : b * (Lt - Ls) = b * Lt - b * Ls := by ring
    have heq3 : (a + b) * Ls = a * Ls + b * Ls := by ring
    rw [heq1, heq2] at hstep1
    rw [heq3]
    linarith only [hstep1, hbLt]
  have hLs_le : Ls ≤ (a / (a + b)) * Real.log e + (b * Real.log (2 * K₂) + K₃ ^ 2) / (a + b) := by
    have hdiv : Ls ≤ (a * Real.log e + b * Real.log (2 * K₂) + K₃ ^ 2) / (a + b) :=
      (le_div_iff₀ hab_pos).mpr (by rw [mul_comm]; exact hstep2)
    have hEq : (a * Real.log e + b * Real.log (2 * K₂) + K₃ ^ 2) / (a + b) =
        (a / (a + b)) * Real.log e + (b * Real.log (2 * K₂) + K₃ ^ 2) / (a + b) := by ring
    rw [← hEq]
    exact hdiv
  have hHs_pos : 0 < H s + e := hSB.1 s (lt_trans hh₀_lt_r hr_lt_s) hs_lt_r₂.le
  calc H s + e = Real.exp Ls := (Real.exp_log hHs_pos).symm
    _ ≤ Real.exp ((a / (a + b)) * Real.log e + (b * Real.log (2 * K₂) + K₃ ^ 2) / (a + b)) :=
      Real.exp_le_exp.mpr hLs_le
    _ = Real.exp ((b * Real.log (2 * K₂) + K₃ ^ 2) / (a + b)) *
        Real.exp (Real.log e * (a / (a + b))) := by
      rw [add_comm, Real.exp_add, mul_comm (a / (a + b)) (Real.log e)]
    _ = Real.exp ((b * Real.log (2 * K₂) + K₃ ^ 2) / (a + b)) * e ^ (a / (a + b)) := by
      rw [← Real.rpow_def_of_pos he_pos]

/-- Small Cauchy data on the plane `s = δ` spread to a ball. -/
theorem cauchy_spread (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ρ₁ ρ₂ δ₀ K θ : ℝ, 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < 1 ∧ 0 < δ₀ ∧ δ₀ < ρ₂ ∧ 1 ≤ K ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (m : HalfModel 1 lam Lam 1) (δ e : ℝ), 0 ≤ δ → δ ≤ δ₀ → 0 < e → e ≤ 1 →
        (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
          (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z))) ≤ e →
        m.mass δ 0 0 ρ₁ ≤ 1 → m.mass δ 0 0 ρ₂ ≤ K * e ^ θ := by
  have h4 : (0 : ℝ) < 4 * 1 := by norm_num
  obtain ⟨K₂, hK₂, hcb⟩ := center_bounds hlam hLam h4
  obtain ⟨r₀, hr₀_pos, _, hcs⟩ := cauchy_slope hlam hLam h4
  have hK₂_pos : 0 < K₂ := by linarith only [hK₂]
  have hK₂_sq : 1 ≤ K₂ ^ 2 := by
    rw [sq]; simpa using mul_le_mul hK₂ hK₂ zero_le_one hK₂_pos.le
  let r₁ : ℝ := min r₀ (1 / (4 * K₂))
  let h : ℝ := r₁ / (100 * K₂ ^ 2)
  let δ₀ : ℝ := h / 2
  let h₀ : ℝ := h / (2 * K₂)
  let r₂ : ℝ := r₁ / 2
  let r : ℝ := (3 / 2) * h₀
  let s : ℝ := 4 * K₂ * h
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by positivity)
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_le_inv : r₁ ≤ 1 / (4 * K₂) := min_le_right _ _
  have hK₂r₁ : K₂ * r₁ ≤ 1 / 4 := by
    have h1 : r₁ * (4 * K₂) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr₁_le_inv
    have h2 : r₁ * (4 * K₂) = 4 * (K₂ * r₁) := by ring
    linarith only [h1, h2]
  have hr₁_le_quarter : r₁ ≤ 1 / 4 := by
    have h1 : r₁ ≤ K₂ * r₁ := by simpa using mul_le_mul_of_nonneg_right hK₂ hr₁_pos.le
    linarith only [h1, hK₂r₁]
  have hh_pos : 0 < h := div_pos hr₁_pos (by positivity)
  have hh_mul : h * (100 * K₂ ^ 2) = r₁ := div_mul_cancel₀ r₁ (by positivity)
  have hh_bound : 100 * h ≤ r₁ := by
    have h1 : 100 * h = h * (100 * 1) := by ring
    have h2 : h * (100 * 1) ≤ h * (100 * K₂ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hK₂_sq]) hh_pos.le
    linarith only [h1, h2, hh_mul]
  have hh_le : h ≤ 1 / 400 := by linarith only [hh_bound, hr₁_le_quarter]
  have hh_lt_half : h < 1 / 2 := by linarith only [hh_le]
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith only [hh_pos]
  have hδ₀_lt_h : δ₀ < h := by dsimp only [δ₀]; linarith only [hh_pos]
  have hh₀_pos : 0 < h₀ := div_pos hh_pos (by positivity)
  have hh₀_mul : h₀ * (2 * K₂) = h := div_mul_cancel₀ h (by positivity)
  have hh₀_bound : 2 * h₀ ≤ h := by
    have h1 : 2 * h₀ = h₀ * (2 * 1) := by ring
    have h2 : h₀ * (2 * 1) ≤ h₀ * (2 * K₂) :=
      mul_le_mul_of_nonneg_left (by linarith only [hK₂]) hh₀_pos.le
    linarith only [h1, h2, hh₀_mul]
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith only [hr₁_pos]
  have hr₂_lt_r₁ : r₂ < r₁ := by dsimp only [r₂]; linarith only [hr₁_pos]
  have hr₂_le1 : r₂ ≤ 1 := by linarith only [hr₂_lt_r₁, hr₁_le_quarter]
  have hh₀_lt_r₂ : h₀ < r₂ := by dsimp only [r₂]; linarith only [hh₀_pos, hh₀_bound, hh_bound]
  have hh₀_lt_r₁ : h₀ < r₁ := lt_trans hh₀_lt_r₂ hr₂_lt_r₁
  have hr_pos : 0 < r := by dsimp only [r]; linarith only [hh₀_pos]
  have hh₀_lt_r : h₀ < r := by dsimp only [r]; linarith only [hh₀_pos]
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hr_lt_s : r < s := by
    have h1 : h ≤ K₂ * h := by simpa using mul_le_mul_of_nonneg_right hK₂ hh_pos.le
    have h2 : 4 * K₂ * h = 4 * (K₂ * h) := by ring
    dsimp only [r, s]
    linarith only [hh₀_pos, hh₀_bound, hh_pos, h1, h2]
  have hs_mul : 25 * K₂ * s = r₁ := by
    calc 25 * K₂ * s = h * (100 * K₂ ^ 2) := by dsimp only [s]; ring
      _ = r₁ := hh_mul
  have hs_lt_r₂ : s < r₂ := by
    have h1 : 25 * s ≤ 25 * K₂ * s :=
      mul_le_mul_of_nonneg_right (by linarith only [hK₂]) hs_pos.le
    dsimp only [r₂]
    linarith only [h1, hs_mul, hs_pos]
  have hs_lt_r₁ : s < r₁ := lt_trans hs_lt_r₂ hr₂_lt_r₁
  obtain ⟨K₃, hK₃, hslope⟩ := hcs h₀ hh₀_pos
  have hlog_sr_pos : 0 < Real.log (s / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_s)
  have hlog_ts_pos : 0 < Real.log (r₂ / s) := Real.log_pos ((one_lt_div hs_pos).mpr hs_lt_r₂)
  let a : ℝ := 1 / Real.log (s / r)
  let b : ℝ := K₃ / Real.log (r₂ / s)
  have ha_pos : 0 < a := one_div_pos.mpr hlog_sr_pos
  have hb_pos : 0 < b := div_pos (by linarith only [hK₃]) hlog_ts_pos
  have hab_pos : 0 < a + b := by linarith only [ha_pos, hb_pos]
  let θ : ℝ := a / (a + b)
  have hθ_pos : 0 < θ := div_pos ha_pos hab_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hab_pos).mpr (by linarith only [hb_pos])
  let C_log : ℝ := (b * Real.log (2 * K₂) + K₃ ^ 2) / (a + b)
  let c₄ : ℝ := s ^ 4 / 4 * K₂⁻¹
  have hc₄_pos : 0 < c₄ := by dsimp only [c₄]; positivity
  let K : ℝ := max 1 (Real.exp C_log / c₄)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  refine ⟨1 / 2, h, δ₀, K, θ, hh_pos, hh_lt_half, by norm_num, hδ₀_pos, hδ₀_lt_h,
    hK_ge1, hθ_pos, hθ_lt1, ?_⟩
  intro m δ e hδ hδ₀ he_pos he_le1 hdata hmass
  have hCenter : Center (m.lift δ hδ) (pt 0 (-h)) (mirM (m.liftA (pt 0 h))) :=
    (lift_center zero_le_one m δ hδ 0 h (by norm_num) hh_pos.le (by linarith only [hh_lt_half])).2
  obtain ⟨_, _, _, _, hrho, _, hgam⟩ :=
    hcb δ (liftU 1) (m.lift δ hδ) (pt 0 (-h)) (mirM (m.liftA (pt 0 h))) hCenter
  have hp_norm : ‖pt 0 (-h)‖ ≤ h := norm_pt_zero_neg hh_pos.le
  have hp2 : pt 0 (-h) 2 = -h := by simp [pt]
  have hrho_ball : ∀ y : E3, rho (mirM (m.liftA (pt 0 h)))⁻¹ (pt 0 (-h)) y ≤ r₁ ^ 2 →
      ‖y‖ < (1 : ℝ) / 2 ∧ y ∈ liftU 1 := fun y hy =>
    rho_in_ball_and_U hK₂ hr₁_pos hK₂r₁ hh_le hp_norm (fun z => (hrho z).1) hy
  have hpos : ∀ y : E3, δ ≤ y 2 →
      h ≤ ‖y - pt 0 (-h)‖ ∧ y ≠ pt 0 (-h) ∧
        0 < rho (mirM (m.liftA (pt 0 h)))⁻¹ (pt 0 (-h)) y := fun y hy =>
    pos_on_side hK₂ hh_pos hδ hp2 (fun z => (hrho z).1) hy
  have hD_sub : {z : Fin 2 → ℝ |
      rho (mirM (m.liftA (pt 0 h)))⁻¹ (pt 0 (-h)) (onPlane δ z) ≤ r₁ ^ 2} ⊆
      {z : Fin 2 → ℝ | ‖z‖ ≤ (1 : ℝ) / 2} := fun z hz =>
    le_trans (norm_le_norm_onPlane δ z) (le_of_lt (hrho_ball (onPlane δ z) hz).1)
  have hplane_le : (∫ z in {z : Fin 2 → ℝ |
      rho (mirM (m.liftA (pt 0 h)))⁻¹ (pt 0 (-h)) (onPlane δ z) ≤ r₁ ^ 2},
      ((m.lift δ hδ).v (onPlane δ z) ^ 2 +
        (m.lift δ hδ).g (onPlane δ z) ⬝ᵥ (m.lift δ hδ).g (onPlane δ z))) ≤ e :=
    plane_integral_le (m.lift δ hδ) hδ (by linarith only [hδ₀, hδ₀_lt_h, hh_lt_half])
      hD_sub (by rw [lift_v, lift_g]; exact hdata)
  have hHr_zero : (m.lift δ hδ).H (mirM (m.liftA (pt 0 h))) (pt 0 (-h)) r = 0 :=
    H_eq_zero_at_small_r (m.lift δ hδ) hK₂ hh_pos hh₀_mul (fun y hy => (hpos y hy).1)
      (fun y => (hrho y).1)
  have hHr₂_le : (m.lift δ hδ).H (mirM (m.liftA (pt 0 h))) (pt 0 (-h)) r₂ ≤ K₂ :=
    H_upper_bound (m.lift δ hδ) hK₂ hr₂_pos hr₂_le1
      (H_eq_setIntegral_ball (m.lift δ hδ) hr₂_pos hr₂_lt_r₁.le (fun y hy => (hrho_ball y hy).1))
      (fun y hy => (hpos y hy).2)
      (fun y hyU hy2 hyne => ⟨(hgam y hyU hy2 hyne).1, (hgam y hyU hy2 hyne).2.1⟩)
      (by rw [lift_v]; exact hmass)
  have hSB : SlopeBound K₃ h₀ r₂
      (fun u => (m.lift δ hδ).H (mirM (m.liftA (pt 0 h))) (pt 0 (-h)) u + e) :=
    hslope δ (liftU 1) (m.lift δ hδ) (pt 0 (-h)) (mirM (m.liftA (pt 0 h))) hCenter
      r₁ hh₀_lt_r₁ hr₁_le_r₀ (fun y hy _ => (hrho_ball y hy).2) e he_pos hplane_le
      r₂ hh₀_lt_r₂ hr₂_lt_r₁
  have hHt_le : (m.lift δ hδ).H (mirM (m.liftA (pt 0 h))) (pt 0 (-h)) r₂ + e ≤ 2 * K₂ := by
    linarith only [hHr₂_le, he_le1, hK₂]
  have hHs_le : (m.lift δ hδ).H (mirM (m.liftA (pt 0 h))) (pt 0 (-h)) s + e ≤
      Real.exp C_log * e ^ θ :=
    slope_bound_to_rpow (a := a) (b := b) hK₃ hh₀_lt_r hr_pos hr_lt_s hs_lt_r₂ he_pos
      rfl rfl hSB hHr_zero hHt_le
  have hlower : c₄ * m.mass δ 0 0 h ≤
      (m.lift δ hδ).H (mirM (m.liftA (pt 0 h))) (pt 0 (-h)) s := by
    have h0 := H_lower_bound (m.lift δ hδ) hK₂ hh_pos hh_lt_half hp_norm
      (H_eq_setIntegral_ball (m.lift δ hδ) hs_pos hs_lt_r₁.le (fun y hy => (hrho_ball y hy).1))
      rfl (fun y => (hrho y).2) (fun y hy => (hpos y hy).2)
      (fun y hyU hy2 hyne => (hgam y hyU hy2 hyne).1)
    rw [lift_v] at h0
    exact h0
  have hmass_le : m.mass δ 0 0 h ≤ (Real.exp C_log / c₄) * e ^ θ := by
    have h1 : c₄ * m.mass δ 0 0 h ≤ Real.exp C_log * e ^ θ := by
      linarith only [hlower, hHs_le, he_pos]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₄_pos, mul_comm (m.mass δ 0 0 h) c₄]
    exact h1
  exact le_trans hmass_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg he_pos.le θ))

end YauNodal.Boundary.HalfModel
