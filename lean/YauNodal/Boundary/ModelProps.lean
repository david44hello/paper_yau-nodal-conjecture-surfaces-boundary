-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.ModelCenter

/-!
# Doubling, comparison with the mass, and small Cauchy data for the planar model
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

/-- The value of the lift. -/
def vv {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) : ℝ :=
  Real.exp (m.k * y 1) * m.W (proj y)

/-- The gradient of the lift. -/
def gg {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) : E3 :=
  Real.exp (m.k * y 1) • ![m.G (proj y) 0, m.k * m.W (proj y), m.G (proj y) 1]

/-- `∫ v²` over the part `s > δ` of the ball with center `(x, 0, s₀)` and radius `r`. -/
def mass {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (δ x s₀ r : ℝ) : ℝ :=
  ∫ y in {y : E3 | δ < y 2 ∧ ‖y - pt x s₀‖ < r}, m.vv y ^ 2

private lemma pt_zero (x s : ℝ) : pt x s 0 = x := rfl
private lemma pt_one (x s : ℝ) : pt x s 1 = 0 := rfl
private lemma pt_two (x s : ℝ) : pt x s 2 = s := rfl
private lemma mir_zero (p : E3) : mir p 0 = p 0 := rfl
private lemma mir_one (p : E3) : mir p 1 = p 1 := rfl
private lemma mir_two (p : E3) : mir p 2 = -p 2 := rfl
private lemma proj_zero (y : E3) : proj y 0 = y 0 := rfl
private lemma proj_one (y : E3) : proj y 1 = y 2 := rfl

private lemma mir_pt (x s : ℝ) : mir (pt x s) = pt x (-s) := by
  funext i
  fin_cases i <;> rfl

private lemma norm_sub_pt_le_mir {x s : ℝ} {y : E3} (hs : 0 ≤ s) (hy : 0 ≤ y 2) :
    ‖y - pt x s‖ ≤ ‖y - mir (pt x s)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have hi : ‖(y - mir (pt x s)) i‖ ≤ ‖y - mir (pt x s)‖ := norm_le_pi_norm _ i
  fin_cases i
  · exact hi
  · exact hi
  · change ‖y 2 - s‖ ≤ ‖y - mir (pt x s)‖
    change ‖y 2 - -s‖ ≤ ‖y - mir (pt x s)‖ at hi
    rw [Real.norm_eq_abs] at hi ⊢
    have h1 : |y 2 - s| ≤ y 2 + s := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |y 2 - -s| = y 2 + s := by
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    linarith

private lemma mem_liftU_of_norm_le {R x s M : ℝ} {y : E3}
    (hs : 0 ≤ s) (hy : 0 ≤ y 2) (hM : ‖y - pt x s‖ ≤ M)
    (hxR : |x| + M < R) (hsR : s + M < R) : y ∈ liftU R := by
  have h0 : |y 0 - x| ≤ ‖y - pt x s‖ := by
    have h := norm_le_pi_norm (y - pt x s) 0
    rwa [Pi.sub_apply, pt_zero, Real.norm_eq_abs] at h
  have h2 : |y 2 - s| ≤ ‖y - pt x s‖ := by
    have h := norm_le_pi_norm (y - pt x s) 2
    rwa [Pi.sub_apply, pt_two, Real.norm_eq_abs] at h
  have h0' := abs_le.mp h0
  have h2' := abs_le.mp h2
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [neg_le_abs x]
  · linarith [le_abs_self x]
  · linarith [norm_nonneg (y - pt x s)]
  · linarith

private lemma norm_le_of_rho_le {M : Mat3} {c y : E3} {K r : ℝ}
    (hK : 1 ≤ K) (hr : 0 ≤ r) (hρ : ‖y - c‖ ^ 2 ≤ K * rho M c y)
    (h : rho M c y ≤ r ^ 2) : ‖y - c‖ ≤ K * r := by
  have hKsq : K ≤ K ^ 2 := by nlinarith
  have hKr : 0 ≤ K * r := mul_nonneg (by linarith) hr
  have hsq : ‖y - c‖ ^ 2 ≤ (K * r) ^ 2 := by
    have h1 : K * rho M c y ≤ K * r ^ 2 := by nlinarith
    have h2 : (K * r) ^ 2 = K ^ 2 * r ^ 2 := by ring
    nlinarith [sq_nonneg r]
  by_contra hc
  push_neg at hc
  nlinarith [norm_nonneg (y - c)]

private lemma norm_lt_of_rho_lt {M : Mat3} {c y : E3} {K r : ℝ}
    (hK : 1 ≤ K) (hr : 0 < r) (hρ : ‖y - c‖ ^ 2 ≤ K * rho M c y)
    (h : rho M c y < r ^ 2) : ‖y - c‖ < K * r := by
  have hKsq : K ≤ K ^ 2 := by nlinarith
  have hKr : 0 ≤ K * r := mul_nonneg (by linarith) (le_of_lt hr)
  have hsq : ‖y - c‖ ^ 2 < (K * r) ^ 2 := by
    have h1 : K * rho M c y < K * r ^ 2 := by nlinarith
    have h2 : (K * r) ^ 2 = K ^ 2 * r ^ 2 := by ring
    nlinarith [sq_nonneg r]
  by_contra hc
  push_neg at hc
  nlinarith [norm_nonneg (y - c)]

private lemma isOpen_side0 : IsOpen (side 0) :=
  isOpen_lt continuous_const (continuous_apply 2)

private lemma measurableSet_side0 : MeasurableSet (side 0) :=
  isOpen_side0.measurableSet

private lemma isOpen_halfBall (p : E3) (r : ℝ) :
    IsOpen {y : E3 | 0 < y 2 ∧ ‖y - p‖ < r} :=
  isOpen_side0.inter (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

private lemma continuous_rho (M : Mat3) (c : E3) : Continuous (fun y => rho M c y) := by
  unfold rho Matrix.mulVec dotProduct
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_id.sub continuous_const)).mul
      (continuous_finset_sum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp (continuous_id.sub continuous_const)))

private lemma continuous_zz_apply (M : Mat3) (c : E3) (i : Fin 3) :
    Continuous (fun y => zz M c y i) := by
  unfold zz Matrix.mulVec dotProduct
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (continuous_id.sub continuous_const))

private lemma continuous_wt (M : Mat3) (c : E3) (r : ℝ) : Continuous (fun y => wt M c r y) :=
  (continuous_const.sub (continuous_rho M c)).max continuous_const

private lemma ae_ne_singleton (c : E3) : ∀ᵐ y ∂(volume : Measure E3), y ≠ c := by
  rw [ae_iff]
  have h : {y : E3 | ¬ y ≠ c} = {c} := by
    ext y
    simp
  rw [h]
  exact measure_singleton c

private lemma diff_singleton_ae_eq (B : Set E3) (c : E3) :
    (B \ {c} : Set E3) =ᵐ[volume] B := by
  filter_upwards [ae_ne_singleton c] with y hy
  exact propext ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩

private lemma gam_self {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (Ac : Mat3) (c : E3) :
    (m.lift 0 le_rfl).gam Ac c c = 0 := by
  simp [OneSided.gam, rho]

private lemma integrableOn_vv_sq {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {x s r' : ℝ} (hs : 0 ≤ s) (hxR : |x| + r' < R) (hsR : s + r' < R) :
    IntegrableOn (fun y => m.vv y ^ 2) {y : E3 | 0 < y 2 ∧ ‖y - pt x s‖ < r'} := by
  let Kset : Set E3 := Metric.closedBall (pt x s) r' ∩ {y : E3 | 0 ≤ y 2}
  have hKcomp : IsCompact Kset :=
    (isCompact_closedBall (pt x s) r').inter_right
      (isClosed_le continuous_const (continuous_apply 2))
  have hKsub : Kset ⊆ liftU R ∩ {y : E3 | 0 ≤ y 2} := by
    intro y hy
    have hnorm : ‖y - pt x s‖ ≤ r' := by
      have h := Metric.mem_closedBall.mp hy.1
      rwa [dist_eq_norm] at h
    exact ⟨mem_liftU_of_norm_le hs hy.2 hnorm hxR hsR, hy.2⟩
  have hcont : ContinuousOn (fun y => m.vv y ^ 2) Kset :=
    ((m.lift 0 le_rfl).contv.pow 2).mono hKsub
  have hBsub : {y : E3 | 0 < y 2 ∧ ‖y - pt x s‖ < r'} ⊆ Kset := by
    intro y hy
    exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt hy.2, le_of_lt hy.1⟩
  exact (hcont.integrableOn_compact hKcomp).mono_set hBsub

private lemma continuousOn_gam {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {Ac : Mat3} {c : E3} {K₂ : ℝ} {U' : Set E3}
    (hK₂ : 1 ≤ K₂) (hρ : ∀ y, ‖y - c‖ ^ 2 ≤ K₂ * rho Ac⁻¹ c y)
    (hU' : U' ⊆ (liftU R ∩ {y : E3 | 0 ≤ y 2}) \ {c}) :
    ContinuousOn ((m.lift 0 le_rfl).gam Ac c) U' := by
  unfold OneSided.gam
  have hnum : ContinuousOn
      (fun y => zz Ac⁻¹ c y ⬝ᵥ ((m.lift 0 le_rfl).A y *ᵥ zz Ac⁻¹ c y)) U' := by
    unfold Matrix.mulVec dotProduct
    refine continuousOn_finset_sum _ fun i _ => ?_
    refine (continuous_zz_apply Ac⁻¹ c i).continuousOn.mul ?_
    refine continuousOn_finset_sum _ fun j _ => ?_
    exact (((m.lift 0 le_rfl).contA i j).mono (hU'.trans diff_subset)).mul
      (continuous_zz_apply Ac⁻¹ c j).continuousOn
  refine hnum.div (continuous_rho Ac⁻¹ c).continuousOn ?_
  intro y hy
  have hne : y ≠ c := (hU' hy).2
  have hpos : 0 < ‖y - c‖ := norm_sub_pos_iff.mpr hne
  have hρy := hρ y
  intro h0
  rw [h0, mul_zero] at hρy
  nlinarith

private lemma H_integrand_props {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {Ac : Mat3} {c : E3} {K₂ x s r : ℝ}
    (hK₂ : 1 ≤ K₂)
    (hρ : ∀ y, ‖y - c‖ ^ 2 ≤ K₂ * rho Ac⁻¹ c y)
    (hgam_lo : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ c → K₂⁻¹ ≤ (m.lift 0 le_rfl).gam Ac c y)
    (hgam_hi : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ c → (m.lift 0 le_rfl).gam Ac c y ≤ K₂)
    (hnorm_ge : ∀ y : E3, 0 ≤ y 2 → ‖y - pt x s‖ ≤ ‖y - c‖)
    (hs : 0 ≤ s) (hr : 0 < r) (hxR : |x| + K₂ * r < R) (hsR : s + K₂ * r < R) :
    let S := m.lift 0 le_rfl
    let B := {y : E3 | 0 < y 2 ∧ ‖y - pt x s‖ < K₂ * r}
    let f := fun y => wt Ac⁻¹ c r y ^ 2 * S.gam Ac c y * S.v y ^ 2
    (∀ y ∈ side 0, 0 ≤ f y) ∧
    (∀ y ∈ side 0 \ B, f y = 0) ∧
    IntegrableOn f (side 0) ∧
    S.H Ac c r = ∫ y in B, f y ∧
    S.H Ac c r ≤ K₂ * r ^ 4 * m.mass 0 x s (K₂ * r) ∧
    0 ≤ S.H Ac c r := by
  intro S B f
  have hB_open : IsOpen B := isOpen_halfBall (pt x s) (K₂ * r)
  have hB_sub_side : B ⊆ side 0 := fun y hy => hy.1
  have hB_sub_liftU : B ⊆ liftU R ∩ {y : E3 | 0 ≤ y 2} := fun y hy =>
    ⟨mem_liftU_of_norm_le hs (le_of_lt hy.1) (le_of_lt hy.2) hxR hsR, le_of_lt hy.1⟩
  have hf_zero : ∀ y ∈ side 0 \ B, f y = 0 := by
    intro y hy
    have hy2 : 0 < y 2 := hy.1
    have hnot : ¬ (0 < y 2 ∧ ‖y - pt x s‖ < K₂ * r) := hy.2
    have hnorm_p : K₂ * r ≤ ‖y - pt x s‖ := by
      by_contra hlt
      push_neg at hlt
      exact hnot ⟨hy2, hlt⟩
    have hnorm_c : K₂ * r ≤ ‖y - c‖ := le_trans hnorm_p (hnorm_ge y (le_of_lt hy2))
    have hρ_ge : r ^ 2 ≤ rho Ac⁻¹ c y := by
      by_contra hlt
      push_neg at hlt
      have := norm_lt_of_rho_lt hK₂ hr (hρ y) hlt
      linarith
    have hwt0 : wt Ac⁻¹ c r y = 0 := by
      unfold wt
      exact max_eq_right (by linarith)
    dsimp only [f]
    rw [hwt0]
    ring
  have hf_nn : ∀ y ∈ side 0, 0 ≤ f y := by
    intro y hy
    by_cases hyB : y ∈ B
    · by_cases hyc : y = c
      · dsimp only [f]
        subst hyc
        rw [gam_self]
        ring_nf
        exact le_rfl
      · have hyU := hB_sub_liftU hyB
        have hgam_nn : 0 ≤ S.gam Ac c y := le_trans (by positivity) (hgam_lo y hyU.1 hyU.2 hyc)
        exact mul_nonneg (mul_nonneg (sq_nonneg _) hgam_nn) (sq_nonneg _)
    · rw [hf_zero y ⟨hy, hyB⟩]
  have hB_sdiff_meas : MeasurableSet (B \ {c}) :=
    hB_open.measurableSet.diff (measurableSet_singleton c)
  have hBsdiff_sub : B \ {c} ⊆ (liftU R ∩ {y : E3 | 0 ≤ y 2}) \ {c} :=
    fun y hy => ⟨hB_sub_liftU hy.1, hy.2⟩
  have hf_cont : ContinuousOn f (B \ {c}) := by
    refine (((continuous_wt Ac⁻¹ c r).pow 2).continuousOn.mul
      (continuousOn_gam m hK₂ hρ hBsdiff_sub)).mul ?_
    exact (S.contv.pow 2).mono (diff_subset.trans hB_sub_liftU)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (B \ {c})) :=
    hf_cont.aestronglyMeasurable hB_sdiff_meas
  have h_le : ∀ y ∈ B \ {c}, f y ≤ K₂ * r ^ 4 * m.vv y ^ 2 := by
    intro y hy
    have hyU := hB_sub_liftU hy.1
    have hρ0 : 0 ≤ rho Ac⁻¹ c y := by nlinarith [hρ y, sq_nonneg ‖y - c‖]
    have hwt_le : wt Ac⁻¹ c r y ≤ r ^ 2 := by
      unfold wt
      exact max_le (by linarith) (sq_nonneg r)
    have hwt_nn : 0 ≤ wt Ac⁻¹ c r y := le_max_right _ _
    have hwt_sq : wt Ac⁻¹ c r y ^ 2 ≤ r ^ 4 := by
      have : (r ^ 2) ^ 2 = r ^ 4 := by ring
      nlinarith
    have hgam_le : S.gam Ac c y ≤ K₂ := hgam_hi y hyU.1 hyU.2 hy.2
    have hgam_nn : 0 ≤ S.gam Ac c y := le_trans (by positivity) (hgam_lo y hyU.1 hyU.2 hy.2)
    have hprod : wt Ac⁻¹ c r y ^ 2 * S.gam Ac c y ≤ K₂ * r ^ 4 := by
      calc wt Ac⁻¹ c r y ^ 2 * S.gam Ac c y
          ≤ r ^ 4 * K₂ := mul_le_mul hwt_sq hgam_le hgam_nn (by positivity)
        _ = K₂ * r ^ 4 := mul_comm _ _
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  have hg_B : IntegrableOn (fun y => K₂ * r ^ 4 * m.vv y ^ 2) B :=
    (integrableOn_vv_sq m hs hxR hsR).const_mul (K₂ * r ^ 4)
  have hf_Bsdiff : IntegrableOn f (B \ {c}) :=
    (hg_B.mono_set diff_subset).mono' hf_meas <|
      ae_restrict_of_forall_mem hB_sdiff_meas fun y hy => by
        rw [Real.norm_of_nonneg (hf_nn y hy.1.1)]
        exact h_le y hy
  have hBae : (B \ {c} : Set E3) =ᵐ[volume] B := diff_singleton_ae_eq B c
  have hf_B : IntegrableOn f B := by
    unfold IntegrableOn
    rw [← Measure.restrict_congr_set hBae]
    exact hf_Bsdiff
  have hf_diff : IntegrableOn f (side 0 \ B) :=
    integrableOn_zero.congr_fun (fun y hy => (hf_zero y hy).symm)
      (measurableSet_side0.diff hB_open.measurableSet)
  have hU : B ∪ (side 0 \ B) = side 0 := union_diff_cancel hB_sub_side
  have hf_side : IntegrableOn f (side 0) := by
    rw [← hU]
    exact hf_B.union hf_diff
  have hH_eq_B : S.H Ac c r = ∫ y in B, f y := by
    unfold OneSided.H
    rw [← hU, setIntegral_union disjoint_sdiff_self_right
      (measurableSet_side0.diff hB_open.measurableSet) hf_B hf_diff]
    have h0 : ∫ y in side 0 \ B, f y = 0 := by
      rw [setIntegral_congr_fun (measurableSet_side0.diff hB_open.measurableSet) hf_zero,
        integral_zero]
    rw [h0, add_zero]
  have hH_upper : S.H Ac c r ≤ K₂ * r ^ 4 * m.mass 0 x s (K₂ * r) := by
    rw [hH_eq_B, ← Measure.restrict_congr_set hBae]
    calc ∫ y in B \ {c}, f y
        ≤ ∫ y in B \ {c}, K₂ * r ^ 4 * m.vv y ^ 2 :=
          setIntegral_mono_on hf_Bsdiff (hg_B.mono_set diff_subset) hB_sdiff_meas h_le
      _ = ∫ y in B, K₂ * r ^ 4 * m.vv y ^ 2 := by rw [Measure.restrict_congr_set hBae]
      _ = K₂ * r ^ 4 * m.mass 0 x s (K₂ * r) := integral_const_mul _ _
  have hH_nn : 0 ≤ S.H Ac c r := setIntegral_nonneg measurableSet_side0 hf_nn
  exact ⟨hf_nn, hf_zero, hf_side, hH_eq_B, hH_upper, hH_nn⟩

private lemma H_mono_of_center {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {Ac : Mat3} {c : E3} {K₂ x s r' r : ℝ}
    (hK₂ : 1 ≤ K₂)
    (hρ : ∀ y, ‖y - c‖ ^ 2 ≤ K₂ * rho Ac⁻¹ c y)
    (hgam_lo : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ c → K₂⁻¹ ≤ (m.lift 0 le_rfl).gam Ac c y)
    (hgam_hi : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ c → (m.lift 0 le_rfl).gam Ac c y ≤ K₂)
    (hnorm_ge : ∀ y : E3, 0 ≤ y 2 → ‖y - pt x s‖ ≤ ‖y - c‖)
    (hs : 0 ≤ s) (hr' : 0 < r') (hrr : r' ≤ r)
    (hxR : |x| + K₂ * r < R) (hsR : s + K₂ * r < R) :
    (m.lift 0 le_rfl).H Ac c r' ≤ (m.lift 0 le_rfl).H Ac c r := by
  have hr : 0 < r := lt_of_lt_of_le hr' hrr
  have hxR' : |x| + K₂ * r' < R := by nlinarith
  have hsR' : s + K₂ * r' < R := by nlinarith
  obtain ⟨_, hf'_zero, hf'_int, _, _, _⟩ :=
    H_integrand_props m hK₂ hρ hgam_lo hgam_hi hnorm_ge hs hr' hxR' hsR'
  obtain ⟨hf_nn, _, hf_int, _, _, _⟩ :=
    H_integrand_props m hK₂ hρ hgam_lo hgam_hi hnorm_ge hs hr hxR hsR
  refine setIntegral_mono_on hf'_int hf_int measurableSet_side0 ?_
  intro y hy
  let B' := {y : E3 | 0 < y 2 ∧ ‖y - pt x s‖ < K₂ * r'}
  by_cases hyB' : y ∈ B'
  · have hyU : y ∈ liftU R := mem_liftU_of_norm_le hs (le_of_lt hyB'.1) (le_of_lt hyB'.2) hxR' hsR'
    have hgam_nn : 0 ≤ (m.lift 0 le_rfl).gam Ac c y := by
      by_cases hyc : y = c
      · subst hyc; rw [gam_self]
      · exact le_trans (by positivity) (hgam_lo y hyU (le_of_lt hy) hyc)
    have hwt_le : wt Ac⁻¹ c r' y ≤ wt Ac⁻¹ c r y := by
      unfold wt
      exact max_le_max_right 0 (by nlinarith)
    have hwt_sq : wt Ac⁻¹ c r' y ^ 2 ≤ wt Ac⁻¹ c r y ^ 2 := by
      have hnn : 0 ≤ wt Ac⁻¹ c r' y := le_max_right _ _
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwt_sq hgam_nn) (sq_nonneg _)
  · have h0 : wt Ac⁻¹ c r' y ^ 2 * (m.lift 0 le_rfl).gam Ac c y * (m.lift 0 le_rfl).v y ^ 2 = 0 :=
      hf'_zero y ⟨hy, hyB'⟩
    rw [h0]
    exact hf_nn y hy

private lemma ht_mono {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {K₂ x s r' r : ℝ} (hK₂ : 1 ≤ K₂)
    (hρ_p : ∀ y, ‖y - pt x s‖ ^ 2 ≤ K₂ * rho (m.liftA (pt x s))⁻¹ (pt x s) y)
    (hgam_p_lo : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ pt x s →
      K₂⁻¹ ≤ (m.lift 0 le_rfl).gam (m.liftA (pt x s)) (pt x s) y)
    (hgam_p_hi : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ pt x s →
      (m.lift 0 le_rfl).gam (m.liftA (pt x s)) (pt x s) y ≤ K₂)
    (hρ_mir : ∀ y, ‖y - mir (pt x s)‖ ^ 2 ≤
      K₂ * rho (mirM (m.liftA (pt x s)))⁻¹ (mir (pt x s)) y)
    (hgam_mir_lo : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ mir (pt x s) →
      K₂⁻¹ ≤ (m.lift 0 le_rfl).gam (mirM (m.liftA (pt x s))) (mir (pt x s)) y)
    (hgam_mir_hi : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ mir (pt x s) →
      (m.lift 0 le_rfl).gam (mirM (m.liftA (pt x s))) (mir (pt x s)) y ≤ K₂)
    (hs : 0 ≤ s) (hr' : 0 < r') (hrr : r' ≤ r)
    (hxR : |x| + K₂ * r < R) (hsR : s + K₂ * r < R) :
    m.ht x s r' ≤ m.ht x s r := by
  have hp := H_mono_of_center m hK₂ hρ_p hgam_p_lo hgam_p_hi (fun _ _ => le_rfl)
    hs hr' hrr hxR hsR
  have hmir := H_mono_of_center m hK₂ hρ_mir hgam_mir_lo hgam_mir_hi
    (fun _ hy => norm_sub_pt_le_mir hs hy) hs hr' hrr hxR hsR
  exact add_le_add hp hmir

private lemma liftA_mulVec_e1 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (p : E3) :
    m.liftA p *ᵥ ![0, 1, 0] = m.d (proj p) • ![0, 1, 0] := by
  funext i
  fin_cases i
  · change ∑ j : Fin 3, m.liftA p 0 j * (![0, 1, 0] : E3) j = m.d (proj p) * 0
    rw [Fin.sum_univ_three]
    change m.a (proj p) 0 0 * 0 + 0 * 1 + m.a (proj p) 0 1 * 0 = m.d (proj p) * 0
    ring
  · change ∑ j : Fin 3, m.liftA p 1 j * (![0, 1, 0] : E3) j = m.d (proj p) * 1
    rw [Fin.sum_univ_three]
    change 0 * 0 + m.d (proj p) * 1 + 0 * 0 = m.d (proj p) * 1
    ring
  · change ∑ j : Fin 3, m.liftA p 2 j * (![0, 1, 0] : E3) j = m.d (proj p) * 0
    rw [Fin.sum_univ_three]
    change m.a (proj p) 1 0 * 0 + 0 * 1 + m.a (proj p) 1 1 * 0 = m.d (proj p) * 0
    ring

private lemma diag_mir_mulVec_e1 :
    Matrix.diagonal (![1, 1, -1] : E3) *ᵥ ![0, 1, 0] = ![0, 1, 0] := by
  funext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i
  · change (1 : ℝ) * 0 = 0; ring
  · change (1 : ℝ) * 1 = 1; ring
  · change (-1 : ℝ) * 0 = 0; ring

private lemma mirM_liftA_mulVec_e1 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (p : E3) :
    mirM (m.liftA p) *ᵥ ![0, 1, 0] = m.d (proj p) • ![0, 1, 0] := by
  unfold mirM
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diag_mir_mulVec_e1, liftA_mulVec_e1,
    Matrix.mulVec_smul, diag_mir_mulVec_e1]

private lemma dotProduct_mulVec_symm {M : Mat3} (hM : Mᵀ = M) (u v : E3) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hji : M i j = M j i := by
    have := congr_fun (congr_fun hM j) i
    simpa [Matrix.transpose_apply] using this
  rw [hji]
  ring

private lemma dotProduct_e1 (η : E3) : η ⬝ᵥ ![0, 1, 0] = η 1 := by
  unfold dotProduct
  rw [Fin.sum_univ_three]
  change η 0 * 0 + η 1 * 1 + η 2 * 0 = η 1
  ring

private lemma rho_add_smul_e1 {M : Mat3} (c : E3) {d : ℝ}
    (hM : Mᵀ = M) (hMe1 : M *ᵥ ![0, 1, 0] = d⁻¹ • ![0, 1, 0]) (y : E3) (τ : ℝ) :
    rho M c (y + τ • ![0, 1, 0]) =
      rho M c y + 2 * τ * d⁻¹ * (y - c) 1 + τ ^ 2 * d⁻¹ := by
  unfold rho
  have hsub : y + τ • (![0, 1, 0] : E3) - c = (y - c) + τ • ![0, 1, 0] :=
    add_sub_right_comm y (τ • ![0, 1, 0]) c
  rw [hsub]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_mulVec_symm hM (![0, 1, 0] : E3) (y - c), hMe1]
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_e1]
  have he1 : (![0, 1, 0] : E3) 1 = 1 := rfl
  rw [he1]
  ring

private lemma wt_le_shift {M : Mat3} {c : E3} {d r : ℝ}
    (hM : Mᵀ = M) (hMe1 : M *ᵥ ![0, 1, 0] = d⁻¹ • ![0, 1, 0])
    (hρ0 : ∀ z, 0 ≤ rho M c z) (hd : 0 < d) (hr : 0 < r) (y : E3) :
    wt M c r y ≤ wt M c (2 * r) (y + (r * Real.sqrt d) • ![0, 1, 0]) := by
  by_cases h : rho M c y ≤ r ^ 2
  · have hshift := rho_add_smul_e1 c hM hMe1 y (r * Real.sqrt d)
    have hdiag := rho_add_smul_e1 c hM hMe1 y (-((y - c) 1))
    have hnn := hρ0 (y + (-((y - c) 1)) • ![0, 1, 0])
    have hdiag_simp :
        rho M c y + 2 * (-((y - c) 1)) * d⁻¹ * (y - c) 1 + (-((y - c) 1)) ^ 2 * d⁻¹ =
          rho M c y - d⁻¹ * ((y - c) 1) ^ 2 := by ring
    have hcoord : d⁻¹ * ((y - c) 1) ^ 2 ≤ rho M c y := by linarith
    have htau_sq : (r * Real.sqrt d) ^ 2 * d⁻¹ = r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hd), mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
    have hcross_sq : ((r * Real.sqrt d) * d⁻¹ * (y - c) 1) ^ 2 ≤ (r ^ 2) ^ 2 := by
      have h1 : ((r * Real.sqrt d) * d⁻¹ * (y - c) 1) ^ 2 =
          ((r * Real.sqrt d) ^ 2 * d⁻¹) * (d⁻¹ * ((y - c) 1) ^ 2) := by ring
      rw [h1, htau_sq, sq (r ^ 2)]
      exact mul_le_mul_of_nonneg_left (le_trans hcoord h) (sq_nonneg r)
    have hcross : (r * Real.sqrt d) * d⁻¹ * (y - c) 1 ≤ r ^ 2 := by
      by_contra hc
      push_neg at hc
      nlinarith [sq_nonneg r]
    have h2 : 2 * (r * Real.sqrt d) * d⁻¹ * (y - c) 1 =
        2 * ((r * Real.sqrt d) * d⁻¹ * (y - c) 1) := by ring
    have h4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
    unfold wt
    exact max_le_max_right 0 (by linarith)
  · have hwt0 : wt M c r y = 0 := by
      unfold wt
      exact max_eq_right (by linarith)
    rw [hwt0]
    exact le_max_right _ _

private lemma H_shift_of_center {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {Ac : Mat3} {c : E3} {K₂ x s r : ℝ}
    (hK₂ : 1 ≤ K₂) (hd : 0 < m.d (proj (pt x s)))
    (hc_center : Center (m.lift 0 le_rfl) c Ac)
    (hAc_inv_symm : (Ac⁻¹)ᵀ = Ac⁻¹) (hAc_mul : Ac * Ac⁻¹ = 1)
    (hρ : ∀ y, ‖y - c‖ ^ 2 ≤ K₂ * rho Ac⁻¹ c y)
    (hgam_lo : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ c → K₂⁻¹ ≤ (m.lift 0 le_rfl).gam Ac c y)
    (hgam_hi : ∀ y ∈ liftU R, 0 ≤ y 2 → y ≠ c → (m.lift 0 le_rfl).gam Ac c y ≤ K₂)
    (hnorm_ge : ∀ y : E3, 0 ≤ y 2 → ‖y - pt x s‖ ≤ ‖y - c‖)
    (hAe1 : Ac *ᵥ ![0, 1, 0] = m.d (proj (pt x s)) • ![0, 1, 0])
    (hs : 0 ≤ s) (hr : 0 < r) (hxR : |x| + K₂ * (2 * r) < R) (hsR : s + K₂ * (2 * r) < R) :
    (K₂ ^ 2)⁻¹ * Real.exp (2 * m.k * (r * Real.sqrt (m.d (proj (pt x s))))) *
        (m.lift 0 le_rfl).H Ac c r ≤
      (m.lift 0 le_rfl).H Ac c (2 * r) := by
  let S := m.lift 0 le_rfl
  let d := m.d (proj (pt x s))
  let τ := r * Real.sqrt d
  let v : E3 := τ • ![0, 1, 0]
  let c_scale := (K₂ ^ 2)⁻¹ * Real.exp (2 * m.k * τ)
  let f := fun y => wt Ac⁻¹ c r y ^ 2 * S.gam Ac c y * S.v y ^ 2
  let g := fun y => wt Ac⁻¹ c (2 * r) y ^ 2 * S.gam Ac c y * S.v y ^ 2
  have hK₂_pos : 0 < K₂ := by linarith
  have hinv_mul : Ac⁻¹ * Ac = 1 := by
    calc Ac⁻¹ * Ac = (Ac⁻¹)ᵀ * Acᵀ := by rw [hAc_inv_symm, hc_center.symm]
      _ = (Ac * Ac⁻¹)ᵀ := (Matrix.transpose_mul Ac Ac⁻¹).symm
      _ = 1ᵀ := by rw [hAc_mul]
      _ = 1 := Matrix.transpose_one
  have hMe1 : Ac⁻¹ *ᵥ ![0, 1, 0] = d⁻¹ • ![0, 1, 0] := by
    have h1 : Ac⁻¹ *ᵥ (Ac *ᵥ ![0, 1, 0]) = ![0, 1, 0] := by
      rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    rw [hAe1, Matrix.mulVec_smul] at h1
    calc Ac⁻¹ *ᵥ ![0, 1, 0]
        = d⁻¹ • (d • (Ac⁻¹ *ᵥ ![0, 1, 0])) := by rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      _ = d⁻¹ • ![0, 1, 0] := by rw [h1]
  have hρ0 : ∀ z, 0 ≤ rho Ac⁻¹ c z := fun z => by nlinarith [hρ z, sq_nonneg ‖z - c‖]
  have hxR1 : |x| + K₂ * r < R := by nlinarith
  have hsR1 : s + K₂ * r < R := by nlinarith
  obtain ⟨_, _, hf_int, _, _, _⟩ :=
    H_integrand_props m hK₂ hρ hgam_lo hgam_hi hnorm_ge hs hr hxR1 hsR1
  obtain ⟨hg_nn, _, hg_int, _, _, _⟩ :=
    H_integrand_props m hK₂ hρ hgam_lo hgam_hi hnorm_ge hs (by linarith : 0 < 2 * r) hxR hsR
  have hcoord0 : ∀ y : E3, (y + v) 0 = y 0 := fun y => by change y 0 + τ * 0 = y 0; ring
  have hcoord1 : ∀ y : E3, (y + v) 1 = y 1 + τ := fun y => by change y 1 + τ * 1 = y 1 + τ; ring
  have hcoord2 : ∀ y : E3, (y + v) 2 = y 2 := fun y => by change y 2 + τ * 0 = y 2; ring
  have hside_iff : ∀ y : E3, y + v ∈ side 0 ↔ y ∈ side 0 := fun y => by
    simp [side, hcoord2]
  have hliftU_iff : ∀ y : E3, y + v ∈ liftU R ↔ y ∈ liftU R := fun y => by
    simp [liftU, hcoord0, hcoord2]
  have hproj_shift : ∀ y : E3, proj (y + v) = proj y := fun y => by
    funext i
    fin_cases i
    · exact hcoord0 y
    · exact hcoord2 y
  have hv_shift : ∀ y : E3, S.v (y + v) ^ 2 = Real.exp (2 * m.k * τ) * S.v y ^ 2 := by
    intro y
    have hv_eq : S.v (y + v) = Real.exp (m.k * τ) * S.v y := by
      change Real.exp (m.k * (y + v) 1) * m.W (proj (y + v)) =
        Real.exp (m.k * τ) * (Real.exp (m.k * y 1) * m.W (proj y))
      rw [hcoord1, hproj_shift, mul_add, Real.exp_add]
      ring
    rw [hv_eq, mul_pow, sq (Real.exp (m.k * τ)), ← Real.exp_add]
    have h2k : m.k * τ + m.k * τ = 2 * m.k * τ := by ring
    rw [h2k]
  have hae_ne : ∀ᵐ y ∂(volume : Measure E3), y ≠ c ∧ y ≠ c - v :=
    (ae_ne_singleton c).and (ae_ne_singleton (c - v))
  have hle_ae : (fun y => c_scale * (side 0).indicator f y) ≤ᵐ[volume]
      (fun y => (side 0).indicator g (y + v)) := by
    filter_upwards [hae_ne] with y ⟨hy1, hy2⟩
    by_cases hy : y ∈ side 0
    · have hy' : y + v ∈ side 0 := (hside_iff y).mpr hy
      simp only [Set.indicator, if_pos hy, if_pos hy']
      by_cases hρ_lt : rho Ac⁻¹ c y < r ^ 2
      · have hnorm_c : ‖y - c‖ < K₂ * r := norm_lt_of_rho_lt hK₂ hr (hρ y) hρ_lt
        have hnorm_p : ‖y - pt x s‖ ≤ K₂ * r :=
          le_trans (hnorm_ge y (le_of_lt hy)) (le_of_lt hnorm_c)
        have hyU : y ∈ liftU R := mem_liftU_of_norm_le hs (le_of_lt hy) hnorm_p hxR1 hsR1
        have hy'U : y + v ∈ liftU R := (hliftU_iff y).mpr hyU
        have hy'_ne : y + v ≠ c := fun h => hy2 (eq_sub_of_add_eq h)
        have hgam_y : S.gam Ac c y ≤ K₂ := hgam_hi y hyU (le_of_lt hy) hy1
        have hgam_y' : K₂⁻¹ ≤ S.gam Ac c (y + v) := hgam_lo (y + v) hy'U (le_of_lt hy') hy'_ne
        have hgam_le : (K₂ ^ 2)⁻¹ * S.gam Ac c y ≤ S.gam Ac c (y + v) := by
          have h1 : (K₂ ^ 2)⁻¹ * K₂ = K₂⁻¹ := by
            rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hK₂_pos.ne', mul_one]
          have h2 : (K₂ ^ 2)⁻¹ * S.gam Ac c y ≤ (K₂ ^ 2)⁻¹ * K₂ :=
            mul_le_mul_of_nonneg_left hgam_y (by positivity)
          linarith
        have hwt_le : wt Ac⁻¹ c r y ≤ wt Ac⁻¹ c (2 * r) (y + v) :=
          wt_le_shift hAc_inv_symm hMe1 hρ0 hd hr y
        have hwt_sq : wt Ac⁻¹ c r y ^ 2 ≤ wt Ac⁻¹ c (2 * r) (y + v) ^ 2 := by
          have hnn : 0 ≤ wt Ac⁻¹ c r y := le_max_right _ _
          nlinarith
        have hgam_nn' : 0 ≤ S.gam Ac c (y + v) := le_trans (by positivity) hgam_y'
        have hprod : (K₂ ^ 2)⁻¹ * (wt Ac⁻¹ c r y ^ 2 * S.gam Ac c y) ≤
            wt Ac⁻¹ c (2 * r) (y + v) ^ 2 * S.gam Ac c (y + v) := by
          calc (K₂ ^ 2)⁻¹ * (wt Ac⁻¹ c r y ^ 2 * S.gam Ac c y)
              = wt Ac⁻¹ c r y ^ 2 * ((K₂ ^ 2)⁻¹ * S.gam Ac c y) := by ring
            _ ≤ wt Ac⁻¹ c r y ^ 2 * S.gam Ac c (y + v) :=
                mul_le_mul_of_nonneg_left hgam_le (sq_nonneg _)
            _ ≤ wt Ac⁻¹ c (2 * r) (y + v) ^ 2 * S.gam Ac c (y + v) :=
                mul_le_mul_of_nonneg_right hwt_sq hgam_nn'
        dsimp only [f, g]
        rw [hv_shift]
        calc c_scale * (wt Ac⁻¹ c r y ^ 2 * S.gam Ac c y * S.v y ^ 2)
            = ((K₂ ^ 2)⁻¹ * (wt Ac⁻¹ c r y ^ 2 * S.gam Ac c y)) *
                (Real.exp (2 * m.k * τ) * S.v y ^ 2) := by dsimp only [c_scale]; ring
          _ ≤ (wt Ac⁻¹ c (2 * r) (y + v) ^ 2 * S.gam Ac c (y + v)) *
                (Real.exp (2 * m.k * τ) * S.v y ^ 2) :=
              mul_le_mul_of_nonneg_right hprod (by positivity)
      · have hwt0 : wt Ac⁻¹ c r y = 0 := by
          unfold wt
          exact max_eq_right (by linarith)
        have hf0 : f y = 0 := by dsimp only [f]; rw [hwt0]; ring
        rw [hf0, mul_zero]
        exact hg_nn (y + v) hy'
    · have hy' : y + v ∉ side 0 := mt (hside_iff y).mp hy
      simp only [Set.indicator, if_neg hy, if_neg hy', mul_zero, le_refl]
  have hf_ind : Integrable ((side 0).indicator f) volume :=
    (integrable_indicator_iff measurableSet_side0).mpr hf_int
  have hg_ind : Integrable ((side 0).indicator g) volume :=
    (integrable_indicator_iff measurableSet_side0).mpr hg_int
  have hmp_add : MeasurePreserving (MeasurableEquiv.addRight v) (volume : Measure E3) volume :=
    measurePreserving_add_right (volume : Measure E3) v
  have hg_shift_ind : Integrable (fun y => (side 0).indicator g (y + v)) volume :=
    (hmp_add.integrable_comp_emb (MeasurableEquiv.addRight v).measurableEmbedding).mpr hg_ind
  have hmono := integral_mono_ae (hf_ind.const_mul c_scale) hg_shift_ind hle_ae
  rw [integral_const_mul, integral_indicator measurableSet_side0] at hmono
  have htrans : ∫ y, (side 0).indicator g (y + v) = ∫ y in side 0, g y := by
    rw [integral_add_right_eq_self ((side 0).indicator g) v, integral_indicator measurableSet_side0]
  rw [htrans] at hmono
  exact hmono

variable {lam Lam C₀ : ℝ}

/-- Doubling and three balls for the heights of the model, uniformly in `k` and `α`. -/
theorem slope (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ K r₀ : ℝ, 1 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (R : ℝ) (m : HalfModel R lam Lam C₀) (x s r₁ : ℝ), 0 ≤ s → 0 < r₁ → r₁ ≤ r₀ →
        |x| + K * r₁ < R → s + K * r₁ < R → 0 < m.ht x s r₁ →
          SlopeBound K 0 r₁ (m.ht x s) := by
  have hC₀' : 0 < 4 * C₀ := by linarith
  have hC₀_nn : 0 ≤ C₀ := le_of_lt hC₀
  obtain ⟨K₁, r₀₁, hK₁, hr₀₁_pos, hr₀₁_le, hcoupled⟩ := coupled_slope hlam hLam hC₀'
  obtain ⟨K₂, hK₂, hcb⟩ := center_bounds hlam hLam hC₀'
  refine ⟨max K₁ (2 * K₂), r₀₁ / 2, le_trans hK₁ (le_max_left _ _),
    by linarith, by linarith, ?_⟩
  intro R m x s r₁ hs hr₁ hr₁_le hxR hsR hht_pos
  have hK₁_le : K₁ ≤ max K₁ (2 * K₂) := le_max_left _ _
  have h2K₂_le : 2 * K₂ ≤ max K₁ (2 * K₂) := le_max_right _ _
  have hK_ge1 : 1 ≤ max K₁ (2 * K₂) := le_trans hK₁ hK₁_le
  have hx : |x| < R := by nlinarith
  have hsR' : s < R := by nlinarith
  obtain ⟨hc_p, hc_mir'⟩ := m.lift_center hC₀_nn 0 le_rfl x s hx hs hsR'
  have hc_mir : Center (m.lift 0 le_rfl) (mir (pt x s)) (mirM (m.liftA (pt x s))) := by
    rwa [mir_pt]
  have hbc := m.lift_boundary hC₀_nn
  rcases hcb 0 (liftU R) (m.lift 0 le_rfl) (pt x s) (m.liftA (pt x s)) hc_p with
    ⟨_, _, _, _, hρ_p, _, hgam_p⟩
  rcases hcb 0 (liftU R) (m.lift 0 le_rfl) (mir (pt x s)) (mirM (m.liftA (pt x s))) hc_mir with
    ⟨_, _, _, _, hρ_mir, _, hgam_mir⟩
  have hU_p : ∀ y, rho (m.liftA (pt x s))⁻¹ (pt x s) y ≤ (2 * r₁) ^ 2 →
      0 ≤ y 2 → y ∈ liftU R := by
    intro y hρy hy2
    have hnorm : ‖y - pt x s‖ ≤ K₂ * (2 * r₁) :=
      norm_le_of_rho_le hK₂ (by linarith) (hρ_p y).1 hρy
    exact mem_liftU_of_norm_le hs hy2 hnorm (by nlinarith) (by nlinarith)
  have hU_mir : ∀ y, rho (mirM (m.liftA (pt x s)))⁻¹ (mir (pt x s)) y ≤ (2 * r₁) ^ 2 →
      0 ≤ y 2 → y ∈ liftU R := by
    intro y hρy hy2
    have hnorm : ‖y - mir (pt x s)‖ ≤ K₂ * (2 * r₁) :=
      norm_le_of_rho_le hK₂ (by linarith) (hρ_mir y).1 hρy
    have hnorm_p : ‖y - pt x s‖ ≤ K₂ * (2 * r₁) :=
      le_trans (norm_sub_pt_le_mir hs hy2) hnorm
    exact mem_liftU_of_norm_le hs hy2 hnorm_p (by nlinarith) (by nlinarith)
  have hSB : SlopeBound K₁ 0 r₁ (m.ht x s) :=
    hcoupled (liftU R) (m.lift 0 le_rfl) m.α (fun z => m.b (z 0)) m.dir hbc
      (pt x s) (m.liftA (pt x s)) (by simpa [pt_two] using hs) hc_p hc_mir
      (2 * r₁) (by linarith) (by linarith) hU_p hU_mir r₁ hr₁ (by linarith) hht_pos
  refine ⟨hSB.1, ?_⟩
  intro r r' s' t hr hr' hrs' hs't ht
  have hbound := hSB.2 r r' s' t hr hr' hrs' hs't ht
  have hs'_pos : 0 < s' := by linarith
  have hhts'_pos : 0 < m.ht x s s' := hSB.1 s' hs'_pos (by linarith)
  have hmono : m.ht x s s' ≤ m.ht x s t :=
    ht_mono m hK₂
      (fun y => (hρ_p y).1)
      (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).1)
      (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).2.1)
      (fun y => (hρ_mir y).1)
      (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).1)
      (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).2.1)
      hs hs'_pos (le_of_lt hs't) (by nlinarith) (by nlinarith)
  have hlog_num : 0 ≤ Real.log (m.ht x s t) - Real.log (m.ht x s s') :=
    sub_nonneg.mpr (Real.log_le_log hhts'_pos hmono)
  have hlog_den : 0 < Real.log (t / s') :=
    Real.log_pos ((one_lt_div hs'_pos).mpr hs't)
  have hslope_nn : 0 ≤ (Real.log (m.ht x s t) - Real.log (m.ht x s s')) / Real.log (t / s') :=
    div_nonneg hlog_num (le_of_lt hlog_den)
  nlinarith

/-- Heights and masses are comparable. The height is nondecreasing in the radius. -/
theorem ht_mass (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ K r₀ : ℝ, 1 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (R : ℝ) (m : HalfModel R lam Lam C₀) (x s r : ℝ), 0 ≤ s → 0 < r → r ≤ r₀ →
        |x| + K * r < R → s + K * r < R →
          K⁻¹ * r ^ 4 * m.mass 0 x s (r / K) ≤ m.ht x s r ∧
          m.ht x s r ≤ K * r ^ 4 * m.mass 0 x s (K * r) ∧
          (∀ r', 0 < r' → r' ≤ r → m.ht x s r' ≤ m.ht x s r) := by
  have hC₀' : 0 < 4 * C₀ := by linarith
  have hC₀_nn : 0 ≤ C₀ := le_of_lt hC₀
  obtain ⟨K₂, hK₂, hcb⟩ := center_bounds hlam hLam hC₀'
  let K := 4 * K₂
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  have hK₂_pos : 0 < K₂ := by linarith
  refine ⟨K, 1, hK_ge1, zero_lt_one, le_rfl, ?_⟩
  intro R m x s r hs hr _ hxR hsR
  have hx : |x| < R := by nlinarith
  have hsR' : s < R := by nlinarith
  obtain ⟨hc_p, hc_mir'⟩ := m.lift_center hC₀_nn 0 le_rfl x s hx hs hsR'
  have hc_mir : Center (m.lift 0 le_rfl) (mir (pt x s)) (mirM (m.liftA (pt x s))) := by
    rwa [mir_pt]
  rcases hcb 0 (liftU R) (m.lift 0 le_rfl) (pt x s) (m.liftA (pt x s)) hc_p with
    ⟨_, _, _, _, hρ_p, _, hgam_p⟩
  rcases hcb 0 (liftU R) (m.lift 0 le_rfl) (mir (pt x s)) (mirM (m.liftA (pt x s))) hc_mir with
    ⟨_, _, _, _, hρ_mir, _, hgam_mir⟩
  have hxR₂ : |x| + K₂ * r < R := by dsimp only [K] at hxR; nlinarith
  have hsR₂ : s + K₂ * r < R := by dsimp only [K] at hsR; nlinarith
  let S := m.lift 0 le_rfl
  let p := pt x s
  let Ap := m.liftA p
  obtain ⟨hf_p_nn, _, hf_p_side, hHp_eq_B, hHp_upper, _⟩ :=
    H_integrand_props m hK₂ (fun y => (hρ_p y).1)
      (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).1)
      (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).2.1)
      (fun _ _ => le_rfl) hs hr hxR₂ hsR₂
  obtain ⟨_, _, _, _, hHmir_upper, hHmir_nn⟩ :=
    H_integrand_props m hK₂ (fun y => (hρ_mir y).1)
      (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).1)
      (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).2.1)
      (fun _ hy => norm_sub_pt_le_mir hs hy) hs hr hxR₂ hsR₂
  have hlower : K⁻¹ * r ^ 4 * m.mass 0 x s (r / K) ≤ m.ht x s r := by
    let B_in := {y : E3 | 0 < y 2 ∧ ‖y - p‖ < r / K}
    let B_out := {y : E3 | 0 < y 2 ∧ ‖y - p‖ < K₂ * r}
    let fp := fun y => wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2
    have hBin_open : IsOpen B_in := isOpen_halfBall p (r / K)
    have hBout_open : IsOpen B_out := isOpen_halfBall p (K₂ * r)
    have hBin_sdiff_meas : MeasurableSet (B_in \ {p}) :=
      hBin_open.measurableSet.diff (measurableSet_singleton p)
    have hrK_le : r / K ≤ K₂ * r := by
      have h1 : r / K ≤ r := div_le_self (le_of_lt hr) hK_ge1
      nlinarith
    have hBin_sub : B_in ⊆ B_out := fun y hy => ⟨hy.1, lt_of_lt_of_le hy.2 hrK_le⟩
    have hxR_in : |x| + r / K < R := by linarith
    have hsR_in : s + r / K < R := by linarith
    have hg_Bin : IntegrableOn (fun y => K⁻¹ * r ^ 4 * m.vv y ^ 2) B_in :=
      (integrableOn_vv_sq m hs hxR_in hsR_in).const_mul (K⁻¹ * r ^ 4)
    have hf_Bout : IntegrableOn fp B_out := hf_p_side.mono_set (fun y hy => hy.1)
    have hBinae : (B_in \ {p} : Set E3) =ᵐ[volume] B_in := diff_singleton_ae_eq B_in p
    have h_pt : ∀ y ∈ B_in \ {p}, K⁻¹ * r ^ 4 * m.vv y ^ 2 ≤ fp y := by
      intro y hy
      have hyU : y ∈ liftU R := mem_liftU_of_norm_le hs (le_of_lt hy.1.1) (le_of_lt hy.1.2)
        hxR_in hsR_in
      have h2K₂ : 2 * K₂ ≤ K ^ 2 := by dsimp only [K]; nlinarith
      have hρ_le : rho Ap⁻¹ p y ≤ r ^ 2 / 2 := by
        have h1 : ‖y - p‖ ^ 2 ≤ (r / K) ^ 2 := by
          nlinarith [norm_nonneg (y - p), hy.1.2]
        have hKsq_pos : 0 < K ^ 2 := by positivity
        have hmul : K ^ 2 * (K₂ * (r / K) ^ 2) = K₂ * r ^ 2 := by
          rw [div_pow]
          have h3 : K ^ 2 * (K₂ * (r ^ 2 / K ^ 2)) = K₂ * r ^ 2 * (K ^ 2 / K ^ 2) := by ring
          rw [h3, div_self (pow_ne_zero 2 hK_pos.ne'), mul_one]
        have h2 : K₂ * (r / K) ^ 2 ≤ r ^ 2 / 2 := by nlinarith [sq_nonneg r]
        nlinarith [(hρ_p y).2]
      have hwt_ge : r ^ 2 / 2 ≤ wt Ap⁻¹ p r y :=
        le_trans (by linarith) (le_max_left (r ^ 2 - rho Ap⁻¹ p y) 0)
      have hwt_sq : r ^ 4 / 4 ≤ wt Ap⁻¹ p r y ^ 2 := by
        have hsq : (r ^ 2 / 2) ^ 2 = r ^ 4 / 4 := by ring
        nlinarith [sq_nonneg r]
      have hgam_ge : K₂⁻¹ ≤ S.gam Ap p y := (hgam_p y hyU (le_of_lt hy.1.1) hy.2).1
      have hinv : K⁻¹ = K₂⁻¹ / 4 := by
        dsimp only [K]
        rw [mul_inv, div_eq_mul_inv, mul_comm]
      have hprod : K⁻¹ * r ^ 4 ≤ wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y := by
        calc K⁻¹ * r ^ 4 = (r ^ 4 / 4) * K₂⁻¹ := by rw [hinv]; ring
          _ ≤ wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y :=
              mul_le_mul hwt_sq hgam_ge (by positivity) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    have hHp_lower : K⁻¹ * r ^ 4 * m.mass 0 x s (r / K) ≤ S.H Ap p r := by
      calc K⁻¹ * r ^ 4 * m.mass 0 x s (r / K)
          = ∫ y in B_in, K⁻¹ * r ^ 4 * m.vv y ^ 2 := (integral_const_mul _ _).symm
        _ = ∫ y in B_in \ {p}, K⁻¹ * r ^ 4 * m.vv y ^ 2 := by
            rw [← Measure.restrict_congr_set hBinae]
        _ ≤ ∫ y in B_in \ {p}, fp y :=
            setIntegral_mono_on (hg_Bin.mono_set diff_subset)
              (hf_Bout.mono_set (diff_subset.trans hBin_sub)) hBin_sdiff_meas h_pt
        _ = ∫ y in B_in, fp y := by rw [Measure.restrict_congr_set hBinae]
        _ ≤ ∫ y in B_out, fp y :=
            setIntegral_mono_set hf_Bout
              (ae_restrict_of_forall_mem hBout_open.measurableSet fun y hy => hf_p_nn y hy.1)
              (Filter.Eventually.of_forall fun y hy => hBin_sub hy)
        _ = S.H Ap p r := hHp_eq_B.symm
    have hht_eq : m.ht x s r = S.H Ap p r + S.H (mirM Ap) (mir p) r := rfl
    linarith
  have hupper : m.ht x s r ≤ K * r ^ 4 * m.mass 0 x s (K * r) := by
    have hmass_mono : m.mass 0 x s (K₂ * r) ≤ m.mass 0 x s (K * r) :=
      setIntegral_mono_set (integrableOn_vv_sq m hs hxR hsR)
        (Filter.Eventually.of_forall fun y => sq_nonneg (m.vv y))
        (Filter.Eventually.of_forall fun y hy => ⟨hy.1, lt_of_lt_of_le hy.2 (by dsimp only [K]; nlinarith)⟩)
    have hmass_nn : 0 ≤ m.mass 0 x s (K * r) :=
      setIntegral_nonneg (isOpen_halfBall p (K * r)).measurableSet fun y _ => sq_nonneg _
    have hht_eq : m.ht x s r = S.H Ap p r + S.H (mirM Ap) (mir p) r := rfl
    have hsum : m.ht x s r ≤ 2 * K₂ * r ^ 4 * m.mass 0 x s (K₂ * r) := by linarith
    have hK_eq : 2 * K₂ ≤ K := by dsimp only [K]; linarith
    have h2 : 2 * K₂ * r ^ 4 * m.mass 0 x s (K₂ * r) ≤ 2 * K₂ * r ^ 4 * m.mass 0 x s (K * r) :=
      mul_le_mul_of_nonneg_left hmass_mono (by positivity)
    have h3 : 2 * K₂ * r ^ 4 * m.mass 0 x s (K * r) ≤ K * r ^ 4 * m.mass 0 x s (K * r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_eq (by positivity)) hmass_nn
    linarith
  have hmono : ∀ r', 0 < r' → r' ≤ r → m.ht x s r' ≤ m.ht x s r := fun r' hr' hrr =>
    ht_mono m hK₂
      (fun y => (hρ_p y).1)
      (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).1)
      (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).2.1)
      (fun y => (hρ_mir y).1)
      (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).1)
      (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).2.1)
      hs hr' hrr hxR₂ hsR₂
  exact ⟨hlower, hupper, hmono⟩

/-- A shift in the direction `t`: the index controls `k`. -/
theorem ht_shift (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ K r₀ : ℝ, 1 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (R : ℝ) (m : HalfModel R lam Lam C₀) (x s r : ℝ), 0 ≤ s → 0 < r → r ≤ r₀ →
        |x| + 2 * K * r < R → s + 2 * K * r < R →
          K⁻¹ * Real.exp (m.k * r / K) * m.ht x s r ≤ m.ht x s (2 * r) := by
  have hC₀' : 0 < 4 * C₀ := by linarith
  have hC₀_nn : 0 ≤ C₀ := le_of_lt hC₀
  obtain ⟨K₂, hK₂, hcb⟩ := center_bounds hlam hLam hC₀'
  let K := max (K₂ ^ 2) (2 * Real.sqrt lam)⁻¹
  have hK₂_sq_ge1 : 1 ≤ K₂ ^ 2 := by nlinarith
  have hK_ge1 : 1 ≤ K := le_trans hK₂_sq_ge1 (le_max_left _ _)
  have hK₂_le_K : K₂ ≤ K := le_trans (by nlinarith : K₂ ≤ K₂ ^ 2) (le_max_left _ _)
  refine ⟨K, 1, hK_ge1, zero_lt_one, le_rfl, ?_⟩
  intro R m x s r hs hr _ hxR hsR
  have hx : |x| < R := by nlinarith
  have hsR' : s < R := by nlinarith
  obtain ⟨hc_p, hc_mir'⟩ := m.lift_center hC₀_nn 0 le_rfl x s hx hs hsR'
  have hc_mir : Center (m.lift 0 le_rfl) (mir (pt x s)) (mirM (m.liftA (pt x s))) := by
    rwa [mir_pt]
  rcases hcb 0 (liftU R) (m.lift 0 le_rfl) (pt x s) (m.liftA (pt x s)) hc_p with
    ⟨hAp_inv_symm, hAp_mul, _, _, hρ_p, _, hgam_p⟩
  rcases hcb 0 (liftU R) (m.lift 0 le_rfl) (mir (pt x s)) (mirM (m.liftA (pt x s))) hc_mir with
    ⟨hAmir_inv_symm, hAmir_mul, _, _, hρ_mir, _, hgam_mir⟩
  have hproj_box : proj (pt x s) ∈ box R :=
    ⟨by simpa [proj_zero, pt_zero] using hx,
     by simpa [proj_one, pt_two, abs_of_nonneg hs] using hsR'⟩
  have hproj_nn : 0 ≤ proj (pt x s) 1 := by simpa [proj_one, pt_two] using hs
  have hd_ge : lam ≤ m.d (proj (pt x s)) := m.d_lower _ hproj_box hproj_nn
  have hd : 0 < m.d (proj (pt x s)) := lt_of_lt_of_le hlam hd_ge
  have hxR2 : |x| + K₂ * (2 * r) < R := by nlinarith
  have hsR2 : s + K₂ * (2 * r) < R := by nlinarith
  have hxR1 : |x| + K₂ * r < R := by nlinarith
  have hsR1 : s + K₂ * r < R := by nlinarith
  have hshift_p := H_shift_of_center m hK₂ hd hc_p hAp_inv_symm hAp_mul
    (fun y => (hρ_p y).1)
    (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).1)
    (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).2.1)
    (fun _ _ => le_rfl) (liftA_mulVec_e1 m (pt x s)) hs hr hxR2 hsR2
  have hshift_mir := H_shift_of_center m hK₂ hd hc_mir hAmir_inv_symm hAmir_mul
    (fun y => (hρ_mir y).1)
    (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).1)
    (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).2.1)
    (fun _ hy => norm_sub_pt_le_mir hs hy) (mirM_liftA_mulVec_e1 m (pt x s)) hs hr hxR2 hsR2
  obtain ⟨_, _, _, _, _, hHp_nn⟩ :=
    H_integrand_props m hK₂ (fun y => (hρ_p y).1)
      (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).1)
      (fun y hyU hy2 hne => (hgam_p y hyU hy2 hne).2.1)
      (fun _ _ => le_rfl) hs hr hxR1 hsR1
  obtain ⟨_, _, _, _, _, hHmir_nn⟩ :=
    H_integrand_props m hK₂ (fun y => (hρ_mir y).1)
      (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).1)
      (fun y hyU hy2 hne => (hgam_mir y hyU hy2 hne).2.1)
      (fun _ hy => norm_sub_pt_le_mir hs hy) hs hr hxR1 hsR1
  have hht_nn : 0 ≤ m.ht x s r := add_nonneg hHp_nn hHmir_nn
  have hsqrt_lam_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hKinv_le : K⁻¹ ≤ 2 * Real.sqrt lam := by
    have h1 : K⁻¹ ≤ ((2 * Real.sqrt lam)⁻¹)⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
    rwa [inv_inv] at h1
  have hsqrt_le : Real.sqrt lam ≤ Real.sqrt (m.d (proj (pt x s))) := Real.sqrt_le_sqrt hd_ge
  have hexp_arg : m.k * r / K ≤ 2 * m.k * (r * Real.sqrt (m.d (proj (pt x s)))) := by
    have h1 : m.k * r / K = m.k * r * K⁻¹ := div_eq_mul_inv _ _
    have h2 : m.k * r * K⁻¹ ≤ m.k * r * (2 * Real.sqrt lam) :=
      mul_le_mul_of_nonneg_left hKinv_le (mul_nonneg m.k_nonneg (le_of_lt hr))
    have h3 : m.k * r * (2 * Real.sqrt lam) ≤ m.k * r * (2 * Real.sqrt (m.d (proj (pt x s)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg m.k_nonneg (le_of_lt hr))
    have h4 : m.k * r * (2 * Real.sqrt (m.d (proj (pt x s)))) =
        2 * m.k * (r * Real.sqrt (m.d (proj (pt x s)))) := by ring
    linarith
  have hKinv_le2 : K⁻¹ ≤ (K₂ ^ 2)⁻¹ := inv_anti₀ (by positivity) (le_max_left _ _)
  have hexp_le : Real.exp (m.k * r / K) ≤
      Real.exp (2 * m.k * (r * Real.sqrt (m.d (proj (pt x s))))) :=
    Real.exp_le_exp.mpr hexp_arg
  have hcoeff_le : K⁻¹ * Real.exp (m.k * r / K) ≤
      (K₂ ^ 2)⁻¹ * Real.exp (2 * m.k * (r * Real.sqrt (m.d (proj (pt x s))))) :=
    mul_le_mul hKinv_le2 hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
  calc K⁻¹ * Real.exp (m.k * r / K) * m.ht x s r
      ≤ (K₂ ^ 2)⁻¹ * Real.exp (2 * m.k * (r * Real.sqrt (m.d (proj (pt x s))))) * m.ht x s r :=
        mul_le_mul_of_nonneg_right hcoeff_le hht_nn
    _ = (K₂ ^ 2)⁻¹ * Real.exp (2 * m.k * (r * Real.sqrt (m.d (proj (pt x s))))) *
          (m.lift 0 le_rfl).H (m.liftA (pt x s)) (pt x s) r +
        (K₂ ^ 2)⁻¹ * Real.exp (2 * m.k * (r * Real.sqrt (m.d (proj (pt x s))))) *
          (m.lift 0 le_rfl).H (mirM (m.liftA (pt x s))) (mir (pt x s)) r := by
        dsimp only [ht, OneSided.hh]; ring
    _ ≤ (m.lift 0 le_rfl).H (m.liftA (pt x s)) (pt x s) (2 * r) +
        (m.lift 0 le_rfl).H (mirM (m.liftA (pt x s))) (mir (pt x s)) (2 * r) :=
        add_le_add hshift_p hshift_mir
    _ = m.ht x s (2 * r) := rfl

end YauNodal.Boundary.HalfModel
