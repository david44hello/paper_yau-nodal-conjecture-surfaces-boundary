-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.HalfSpace
public import YauNodal.Boundary.Fields

/-!
# The integral identities for one center
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary

private lemma continuous_dotProduct {α : Type*} [TopologicalSpace α] {f g : α → E3}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => f y ⬝ᵥ g y :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

private lemma continuousOn_dotProduct {α : Type*} [TopologicalSpace α] {s : Set α} {f g : α → E3}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun y => f y ⬝ᵥ g y) s :=
  continuousOn_finset_sum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hg)

private lemma continuous_mulVec (M : Mat3) : Continuous fun x : E3 => M *ᵥ x :=
  continuous_pi fun i => by
    change Continuous fun x : E3 => M i ⬝ᵥ x
    exact continuous_dotProduct continuous_const continuous_id

private lemma continuousOn_mulVec_apply {s : Set E3} {A : E3 → Mat3} {f : E3 → E3}
    (hA : ∀ i j, ContinuousOn (fun y => A y i j) s) (hf : ContinuousOn f s) :
    ContinuousOn (fun y => A y *ᵥ f y) s :=
  continuousOn_pi.2 fun i => by
    change ContinuousOn (fun y => A y i ⬝ᵥ f y) s
    exact continuousOn_dotProduct (continuousOn_pi.2 fun j => hA i j) hf

private lemma continuous_zz (M : Mat3) (p : E3) : Continuous (zz M p) :=
  (continuous_mulVec M).comp (continuous_id.sub continuous_const)

private lemma continuous_rho (M : Mat3) (p : E3) : Continuous (rho M p) :=
  continuous_dotProduct (continuous_id.sub continuous_const) (continuous_zz M p)

private lemma continuous_wt (M : Mat3) (p : E3) (r : ℝ) : Continuous (wt M p r) :=
  (continuous_const.sub (continuous_rho M p)).max continuous_const

private lemma abs_dotProduct_le (u v : E3) : |u ⬝ᵥ v| ≤ 3 * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ v| = |∑ i : Fin 3, u i * v i| := rfl
    _ ≤ ∑ i : Fin 3, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 3, |u i| * |v i| := by simp [abs_mul]
    _ ≤ ∑ _i : Fin 3, ‖u‖ * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hu : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
      have hv : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
      exact mul_le_mul hu hv (abs_nonneg _) (norm_nonneg _)
    _ = 3 * ‖u‖ * ‖v‖ := by simp [mul_assoc]

private lemma sq_le_one_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 2 ≤ 1 := by
  nlinarith only [h0, h1]

private lemma cube_le_one_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ 1 := by
  have h2 : x ^ 2 ≤ 1 := sq_le_one_of_mem h0 h1
  nlinarith only [h0, h1, h2]

private lemma cube_le_sq_of_mem {x : ℝ} (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 := by
  have h2 : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith only [h1, h2]

private lemma sq_le_sq_of_abs_le {x M : ℝ} (h : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := by
  have h1 := abs_le.1 h
  nlinarith only [h1.1, h1.2]

private lemma mul_le_one_of_mem {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : x * y ≤ 1 := by
  nlinarith only [hx0, hx1, hy0, hy1]

private lemma wt_nonneg (M : Mat3) (p : E3) (r : ℝ) (y : E3) : 0 ≤ wt M p r y :=
  le_max_right _ _

private lemma wt_eq_zero_of_lt {M : Mat3} {p : E3} {r : ℝ} {y : E3} (h : r ^ 2 < rho M p y) :
    wt M p r y = 0 :=
  max_eq_right (by linarith only [h])

private lemma wt_le_sq {M : Mat3} {p : E3} {r : ℝ} {y : E3} (hρ : 0 ≤ rho M p y) :
    wt M p r y ≤ r ^ 2 :=
  max_le (by linarith only [hρ]) (sq_nonneg r)

private lemma sq_mul_wt (M : Mat3) (p : E3) (r : ℝ) (y : E3) :
    r ^ 2 * wt M p r y = wt M p r y ^ 2 + wt M p r y * rho M p y := by
  unfold wt
  rcases le_total (r ^ 2 - rho M p y) 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

private lemma sq_mul_wt_sq (M : Mat3) (p : E3) (r : ℝ) (y : E3) :
    r ^ 2 * wt M p r y ^ 2 = wt M p r y ^ 3 + wt M p r y ^ 2 * rho M p y := by
  have h := sq_mul_wt M p r y
  calc r ^ 2 * wt M p r y ^ 2 = (r ^ 2 * wt M p r y) * wt M p r y := by ring
    _ = (wt M p r y ^ 2 + wt M p r y * rho M p y) * wt M p r y := by rw [h]
    _ = wt M p r y ^ 3 + wt M p r y ^ 2 * rho M p y := by ring

private lemma measurable_dvg (F : E3 → E3) : Measurable (dvg F) := by
  letI : MeasurableSpace (E3 →L[ℝ] E3) := borel _
  haveI : BorelSpace (E3 →L[ℝ] E3) := ⟨rfl⟩
  unfold dvg
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  have h1 : Measurable (fderiv ℝ F) := measurable_fderiv (𝕜 := ℝ) F
  have h2 : Continuous fun L : E3 →L[ℝ] E3 => L (Pi.single i 1) :=
    continuous_iff_continuousAt.2 fun L => Metric.continuousAt_iff.2 fun ε hε => by
      set c : ℝ := ‖(Pi.single i (1 : ℝ) : E3)‖ + 1
      have hc : 0 < c := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
      refine ⟨ε / c, div_pos hε hc, fun L' hL' => ?_⟩
      rw [dist_eq_norm] at hL'
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_apply]
      calc ‖(L' - L) (Pi.single i 1)‖
          ≤ ‖L' - L‖ * ‖(Pi.single i (1 : ℝ) : E3)‖ := (L' - L).le_opNorm _
        _ ≤ ‖L' - L‖ * c :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        _ < (ε / c) * c := mul_lt_mul_of_pos_right hL' hc
        _ = ε := div_mul_cancel₀ ε hc.ne'
  exact ((continuous_apply i).comp h2).measurable.comp h1

private lemma restrict_diff_singleton (s : Set E3) (p : E3) :
    volume.restrict (s \ {p}) = volume.restrict s := by
  refine Measure.restrict_congr_set ?_
  have hne : ∀ᵐ y ∂(volume : Measure E3), y ≠ p := by
    rw [ae_iff]
    have : {y : E3 | ¬ y ≠ p} = {p} := by ext y; simp
    rw [this, measure_singleton]
  filter_upwards [hne] with y hy
  exact propext ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩

private lemma ae_side_ne (δ : ℝ) (p : E3) :
    ∀ᵐ y ∂(volume.restrict (side δ)), δ < y 2 ∧ y ≠ p := by
  have hopen : IsOpen (side δ) := isOpen_lt continuous_const (continuous_apply 2)
  have h1 : ∀ᵐ y ∂(volume.restrict (side δ)), δ < y 2 :=
    ae_restrict_mem hopen.measurableSet
  have hne : ∀ᵐ y ∂(volume : Measure E3), y ≠ p := by
    rw [ae_iff]
    have : {y : E3 | ¬ y ≠ p} = {p} := by ext y; simp
    rw [this, measure_singleton]
  exact h1.and (ae_restrict_of_ae hne)

private lemma integrable_indicator_closedBall (p : E3) (C : ℝ) (s : Set E3) :
    Integrable ((Metric.closedBall p 1).indicator fun _ => C) (volume.restrict s) := by
  rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  refine ⟨aestronglyMeasurable_const, ?_⟩
  rw [HasFiniteIntegral, lintegral_const]
  refine ENNReal.mul_lt_top (by simp) ?_
  rw [Measure.restrict_apply_univ]
  calc volume.restrict s (Metric.closedBall p 1)
      ≤ volume (Metric.closedBall p 1) := Measure.restrict_apply_le _ _
    _ < ⊤ := (isCompact_closedBall p 1).measure_lt_top

private lemma integrableOn_of_bound_closedBall {f : E3 → ℝ} {s : Set E3} {p : E3} {C : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict s))
    (hsupp : ∀ᵐ y ∂(volume.restrict s), y ∉ Metric.closedBall p 1 → f y = 0)
    (hbound : ∀ᵐ y ∂(volume.restrict s), y ∈ Metric.closedBall p 1 → ‖f y‖ ≤ C) :
    IntegrableOn f s := by
  refine (integrable_indicator_closedBall p (max C 0) s).mono' hm ?_
  filter_upwards [hsupp, hbound] with y hy0 hyb
  by_cases hy : y ∈ Metric.closedBall p 1
  · simp only [Set.indicator, hy, ↓reduceIte]
    exact (hyb hy).trans (le_max_left _ _)
  · simp [Set.indicator, hy, hy0 hy]

private lemma abs_integral_le_of_ae_abs_le {s : Set E3} {f g : E3 → ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (h : ∀ᵐ y ∂(volume.restrict s), |f y| ≤ g y) :
    |∫ y in s, f y| ≤ ∫ y in s, g y := by
  calc |∫ y in s, f y|
      = ‖∫ y in s, f y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in s, ‖f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in s, g y := integral_mono_ae hf.norm hg (by
        filter_upwards [h] with y hy
        simpa [Real.norm_eq_abs] using hy)

private lemma eventuallyEq_zero_of_lt_rho {β : Type*} [Zero β] {M : Mat3} {p : E3} {r : ℝ}
    {F : E3 → β} {y : E3} (hF0 : ∀ z, r ^ 2 < rho M p z → F z = 0) (hy : r ^ 2 < rho M p y) :
    F =ᶠ[nhds y] fun _ => (0 : β) := by
  have hopen : IsOpen {z : E3 | r ^ 2 < rho M p z} :=
    isOpen_lt continuous_const (continuous_rho M p)
  exact Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => hF0 z hz

private lemma differentiableAt_and_dvg_eq_zero_of_eventually_zero {F : E3 → E3} {y : E3}
    (h : F =ᶠ[nhds y] fun _ => (0 : E3)) :
    DifferentiableAt ℝ F y ∧ dvg F y = 0 := by
  refine ⟨(differentiableAt_const (0 : E3)).congr_of_eventuallyEq h, ?_⟩
  unfold dvg
  rw [h.fderiv_eq]
  simp

private lemma isCompact_cap (δ r₁ : ℝ) (M : Mat3) (p : E3)
    (hsub : {y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2} ⊆ Metric.closedBall p 1) :
    IsCompact ({y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2}) := by
  have hclosed : IsClosed ({y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2}) :=
    (isClosed_le (continuous_rho M p) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 2))
  exact (isCompact_closedBall p 1).of_isClosed_subset hclosed hsub

private lemma exists_nonneg_bound_real {B : Set E3} (hB : IsCompact B) {f : E3 → ℝ}
    (hf : ContinuousOn f B) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ B, |f y| ≤ M := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hf
  refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM y hy).trans (le_max_left M 0)

private lemma exists_nonneg_bound_vec {B : Set E3} (hB : IsCompact B) {f : E3 → E3}
    (hf : ContinuousOn f B) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ B, ‖f y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _, fun y hy => (hM y hy).trans (le_max_left M 0)⟩

private lemma continuousOn_halfspace_of_wt {δ r r₁ : ℝ} {M : Mat3} {p : E3} {F : E3 → E3}
    (hr : 0 < r) (hr₁ : r < r₁)
    (hcont : ContinuousOn F ({y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2}))
    (hF0 : ∀ y, r ^ 2 < rho M p y → F y = 0) :
    ContinuousOn F {y : E3 | δ ≤ y 2} := by
  intro y hyδ
  by_cases hlt : rho M p y < r₁ ^ 2
  · have hV : IsOpen {z : E3 | rho M p z < r₁ ^ 2} :=
      isOpen_lt (continuous_rho M p) continuous_const
    have hmem : {z : E3 | rho M p z ≤ r₁ ^ 2} ∩ {z : E3 | δ ≤ z 2} ∈
        nhdsWithin y {z : E3 | δ ≤ z 2} :=
      mem_nhdsWithin.2 ⟨{z : E3 | rho M p z < r₁ ^ 2}, hV, hlt, fun z hz => by
        have h1 : rho M p z < r₁ ^ 2 := hz.1
        exact ⟨h1.le, hz.2⟩⟩
    exact (hcont y ⟨hlt.le, hyδ⟩).mono_left
      (le_inf inf_le_left (Filter.le_principal_iff.2 hmem))
  · push_neg at hlt
    have hrlt : r ^ 2 < rho M p y := lt_of_lt_of_le (by nlinarith only [hr, hr₁]) hlt
    rw [ContinuousWithinAt, hF0 y hrlt]
    exact tendsto_const_nhds.congr'
      ((eventuallyEq_zero_of_lt_rho hF0 hrlt).filter_mono nhdsWithin_le_nhds).symm

private lemma integrableOn_side_of_wt {δ r r₁ : ℝ} {M : Mat3} {p : E3} {f : E3 → ℝ} {C : ℝ}
    (hr : 0 < r) (hr₁ : r < r₁)
    (hB_sub : {y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2} ⊆ Metric.closedBall p 1)
    (hcont : ContinuousOn f (({y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2}) \ {p}))
    (h0 : ∀ y, r ^ 2 < rho M p y → f y = 0)
    (hbound : ∀ y ∈ ({y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2}) \ {p}, |f y| ≤ C) :
    IntegrableOn f (side δ) := by
  have hside_open : IsOpen (side δ) := isOpen_lt continuous_const (continuous_apply 2)
  have hr2 : r ^ 2 < r₁ ^ 2 := by nlinarith only [hr, hr₁]
  have hcont_side : ContinuousOn f (side δ \ {p}) := by
    intro y hy
    rcases hy with ⟨hyδ, hyp⟩
    have hδ : δ < y 2 := hyδ
    by_cases hlt : rho M p y < r₁ ^ 2
    · have hV : IsOpen {z : E3 | rho M p z < r₁ ^ 2} :=
        isOpen_lt (continuous_rho M p) continuous_const
      have hmem : (({z : E3 | rho M p z ≤ r₁ ^ 2} ∩ {z : E3 | δ ≤ z 2}) \ {p}) ∈
          nhdsWithin y (side δ \ {p}) :=
        mem_nhdsWithin.2 ⟨{z : E3 | rho M p z < r₁ ^ 2}, hV, hlt, fun z hz => by
          have h1 : rho M p z < r₁ ^ 2 := hz.1
          have h2 : δ < z 2 := hz.2.1
          exact ⟨⟨h1.le, h2.le⟩, hz.2.2⟩⟩
      exact (hcont y ⟨⟨hlt.le, hδ.le⟩, hyp⟩).mono_left
        (le_inf inf_le_left (Filter.le_principal_iff.2 hmem))
    · push_neg at hlt
      have hrlt : r ^ 2 < rho M p y := lt_of_lt_of_le hr2 hlt
      rw [ContinuousWithinAt, h0 y hrlt]
      exact tendsto_const_nhds.congr'
        ((eventuallyEq_zero_of_lt_rho h0 hrlt).filter_mono nhdsWithin_le_nhds).symm
  have hm : AEStronglyMeasurable f (volume.restrict (side δ)) := by
    rw [← restrict_diff_singleton (side δ) p]
    exact hcont_side.aestronglyMeasurable
      (hside_open.measurableSet.diff (measurableSet_singleton p))
  refine integrableOn_of_bound_closedBall (p := p) (C := max C 0) hm ?_ ?_
  · filter_upwards [ae_restrict_mem hside_open.measurableSet] with y hyδ hnotball
    have hδ : δ < y 2 := hyδ
    have hgt : r₁ ^ 2 < rho M p y := by
      by_contra hle
      push_neg at hle
      exact hnotball (hB_sub ⟨hle, hδ.le⟩)
    exact h0 y (hr2.trans hgt)
  · filter_upwards [ae_side_ne δ p] with y ⟨hyδ, hyp⟩ _
    by_cases hle : rho M p y ≤ r₁ ^ 2
    · rw [Real.norm_eq_abs]
      exact (hbound y ⟨⟨hle, hyδ.le⟩, Set.mem_singleton_iff.not.mpr hyp⟩).trans (le_max_left _ _)
    · push_neg at hle
      have hrlt : r ^ 2 < rho M p y := hr2.trans hle
      rw [h0 y hrlt, norm_zero]
      exact le_max_right _ _

private lemma integrableOn_cap_of_cont {δ r₁ : ℝ} {M : Mat3} {p : E3} {f : E3 → ℝ} {C : ℝ}
    (hB_sub : {y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2} ⊆ Metric.closedBall p 1)
    (hcont : ContinuousOn f (({y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2}) \ {p}))
    (hbound : ∀ y ∈ ({y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2}) \ {p}, |f y| ≤ C) :
    IntegrableOn f (side δ ∩ {y : E3 | rho M p y ≤ r₁ ^ 2}) := by
  set s : Set E3 := side δ ∩ {y : E3 | rho M p y ≤ r₁ ^ 2}
  have hs_meas : MeasurableSet s :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet.inter
      (isClosed_le (continuous_rho M p) continuous_const).measurableSet
  have hs_sub : s \ {p} ⊆ ({y : E3 | rho M p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2}) \ {p} := by
    intro y hy
    have h1 : δ < y 2 := hy.1.1
    exact ⟨⟨hy.1.2, h1.le⟩, hy.2⟩
  have hm : AEStronglyMeasurable f (volume.restrict s) := by
    rw [← restrict_diff_singleton s p]
    exact (hcont.mono hs_sub).aestronglyMeasurable (hs_meas.diff (measurableSet_singleton p))
  have hne : ∀ᵐ y ∂(volume : Measure E3), y ≠ p := by
    rw [ae_iff]
    have : {y : E3 | ¬ y ≠ p} = {p} := by ext y; simp
    rw [this, measure_singleton]
  refine integrableOn_of_bound_closedBall (p := p) (C := C) hm ?_ ?_
  · filter_upwards [ae_restrict_mem hs_meas] with y hy hnotball
    have h1 : δ < y 2 := hy.1
    exact False.elim (hnotball (hB_sub ⟨hy.2, h1.le⟩))
  · filter_upwards [ae_restrict_mem hs_meas, ae_restrict_of_ae hne] with y hy hyp _
    have h1 : δ < y 2 := hy.1
    rw [Real.norm_eq_abs]
    exact hbound y ⟨⟨hy.2, h1.le⟩, Set.mem_singleton_iff.not.mpr hyp⟩

private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c) : b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · simp [hb0]
    · have h2b : (2 : ℝ) * b ≠ 0 := mul_ne_zero two_ne_zero hb0
      have h1 := h (-(c + 1) / (2 * b))
      have h2 : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
        calc 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) * ((2 * b) / (2 * b)) := by ring
          _ = -(c + 1) := by rw [div_self h2b, mul_one]
      linarith only [h1, h2]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 := h (-b / a)
    have hmul : 0 ≤ ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) * a := mul_nonneg h1 ha_pos.le
    have h2 : ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) * a = a * c - b ^ 2 := by
      field_simp [ha0]
      ring
    linarith only [hmul, h2]

private abbrev capB (δ r₁ : ℝ) (Ap : Mat3) (p : E3) : Set E3 :=
  {y : E3 | rho Ap⁻¹ p y ≤ r₁ ^ 2} ∩ {y : E3 | δ ≤ y 2}

private abbrev fieldF1 {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) (Ap : Mat3) (p : E3) (r : ℝ) (y : E3) : E3 :=
  (wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) • (S.A y *ᵥ zz Ap⁻¹ p y)

private abbrev fieldF2 {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) (Ap : Mat3) (p : E3) (r : ℝ) (y : E3) : E3 :=
  (wt Ap⁻¹ p r y ^ 3 * S.v y) • S.P y

private abbrev fieldF3 {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) (Ap : Mat3) (p : E3) (r : ℝ) (y : E3) : E3 :=
  wt Ap⁻¹ p r y ^ 3 • S.Xi Ap p y

private structure OneCenterData {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (K r₁ r : ℝ) : Prop where
  hlam : 0 < lam
  hC₀ : 0 < C₀
  hS : Center S p Ap
  hK1 : 1 ≤ K
  hr : 0 < r
  hr_lt : r < r₁
  hr₁_le : r₁ ≤ 1 / K
  hU : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → δ ≤ y 2 → y ∈ U
  hrho0 : ∀ y, 0 ≤ rho Ap⁻¹ p y
  hrho_pos : ∀ y, y ≠ p → 0 < rho Ap⁻¹ p y
  hnorm_le1 : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → ‖y - p‖ ≤ 1
  hnorm_le_Kr : ∀ y, rho Ap⁻¹ p y ≤ r ^ 2 → ‖y - p‖ ≤ K * r
  hgam_props : ∀ y ∈ capB δ r₁ Ap p \ {p},
    K⁻¹ ≤ S.gam Ap p y ∧ S.gam Ap p y ≤ K ∧ |S.gam Ap p y - 1| ≤ K * ‖y - p‖ ∧
      ‖S.X Ap p y‖ ≤ K * ‖y - p‖
  hf1 : ∀ y ∈ U, δ < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
    DifferentiableAt ℝ (fieldF1 S Ap p r) y ∧
      |dvg (fieldF1 S Ap p r) y -
        (3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 + 2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
          4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2)| ≤
        K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2
  hf3 : ∀ y ∈ U, δ < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
    DifferentiableAt ℝ (fieldF3 S Ap p r) y ∧
      |dvg (fieldF3 S Ap p r) y -
        (wt Ap⁻¹ p r y ^ 3 * S.en y - 6 * wt Ap⁻¹ p r y ^ 2 *
          (rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y))| ≤
        K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2)

private structure OneCenterBounds {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (r₁ : ℝ) where
  Mv : ℝ
  Mg : ℝ
  MP : ℝ
  Men : ℝ
  MzP : ℝ
  hMv0 : 0 ≤ Mv
  hMg0 : 0 ≤ Mg
  hMP0 : 0 ≤ MP
  hMen0 : 0 ≤ Men
  hMzP0 : 0 ≤ MzP
  hcontv : ContinuousOn S.v (capB δ r₁ Ap p)
  hcontg : ContinuousOn S.g (capB δ r₁ Ap p)
  hcontP : ContinuousOn S.P (capB δ r₁ Ap p)
  hconten : ContinuousOn S.en (capB δ r₁ Ap p)
  hcontAZ : ContinuousOn (fun y => S.A y *ᵥ zz Ap⁻¹ p y) (capB δ r₁ Ap p)
  hcontzP : ContinuousOn (S.zP Ap p) (capB δ r₁ Ap p)
  hcont_gam : ContinuousOn (S.gam Ap p) (capB δ r₁ Ap p \ {p})
  hcont_Xi : ContinuousOn (S.Xi Ap p) (capB δ r₁ Ap p)
  hMv : ∀ y ∈ capB δ r₁ Ap p, |S.v y| ≤ Mv
  hMg : ∀ y ∈ capB δ r₁ Ap p, ‖S.g y‖ ≤ Mg
  hMP : ∀ y ∈ capB δ r₁ Ap p, ‖S.P y‖ ≤ MP
  hMen : ∀ y ∈ capB δ r₁ Ap p, |S.en y| ≤ Men
  hMzP : ∀ y ∈ capB δ r₁ Ap p, |S.zP Ap p y| ≤ MzP
  hen_nonneg : ∀ y ∈ capB δ r₁ Ap p, 0 ≤ S.en y

private structure OneCenterInt {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (r₁ r : ℝ) : Prop where
  hI_H : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) (side δ)
  hI_E : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y) (side δ)
  hI_D : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 3 * S.en y) (side δ)
  hI_Q : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y)) (side δ)
  hI_wρH : IntegrableOn (fun y => wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2) (side δ)
  hI_w2ρD : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y * S.en y) (side δ)
  hI_cap_H : IntegrableOn (fun y => S.gam Ap p y * S.v y ^ 2)
    (side δ ∩ {y : E3 | rho Ap⁻¹ p y ≤ r₁ ^ 2})
  hI_cap_D : IntegrableOn S.en (side δ ∩ {y : E3 | rho Ap⁻¹ p y ≤ r₁ ^ 2})

namespace OneCenterData

variable {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
  {S : OneSided δ U lam Lam C₀} {p : E3} {Ap : Mat3} {K r₁ r : ℝ}

private lemma hK_pos (d : OneCenterData S p Ap K r₁ r) : 0 < K :=
  lt_of_lt_of_le zero_lt_one d.hK1

private lemma hr₁_pos (d : OneCenterData S p Ap K r₁ r) : 0 < r₁ :=
  d.hr.trans d.hr_lt

private lemma hr₁_le1 (d : OneCenterData S p Ap K r₁ r) : r₁ ≤ 1 :=
  d.hr₁_le.trans (div_le_one_of_le₀ d.hK1 d.hK_pos.le)

private lemma hr_lt1 (d : OneCenterData S p Ap K r₁ r) : r < 1 :=
  d.hr_lt.trans_le d.hr₁_le1

private lemma hr2_le1 (d : OneCenterData S p Ap K r₁ r) : r ^ 2 ≤ 1 :=
  sq_le_one_of_mem d.hr.le d.hr_lt1.le

private lemma hr12_le1 (d : OneCenterData S p Ap K r₁ r) : r₁ ^ 2 ≤ 1 :=
  sq_le_one_of_mem d.hr₁_pos.le d.hr₁_le1

private lemma hr2_lt_r12 (d : OneCenterData S p Ap K r₁ r) : r ^ 2 < r₁ ^ 2 := by
  nlinarith only [d.hr, d.hr_lt]

private lemma hw_le1 (d : OneCenterData S p Ap K r₁ r) (y : E3) : wt Ap⁻¹ p r y ≤ 1 :=
  (wt_le_sq (d.hrho0 y)).trans d.hr2_le1

private lemma hB_sub_ball (d : OneCenterData S p Ap K r₁ r) :
    capB δ r₁ Ap p ⊆ Metric.closedBall p 1 := fun y hy => by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact d.hnorm_le1 y hy.1

private lemma hB_sub_U (d : OneCenterData S p Ap K r₁ r) :
    capB δ r₁ Ap p ⊆ U ∩ {y : E3 | δ ≤ y 2} := fun y hy => ⟨d.hU y hy.1 hy.2, hy.2⟩

private lemma hgam_pos (d : OneCenterData S p Ap K r₁ r) {y : E3} (hy : y ∈ capB δ r₁ Ap p \ {p}) :
    0 < S.gam Ap p y :=
  lt_of_lt_of_le (inv_pos.2 d.hK_pos) (d.hgam_props y hy).1

private lemma hKgam_ge1 (d : OneCenterData S p Ap K r₁ r) {y : E3} (hy : y ∈ capB δ r₁ Ap p \ {p}) :
    1 ≤ K * S.gam Ap p y := by
  have h := mul_le_mul_of_nonneg_left (d.hgam_props y hy).1 d.hK_pos.le
  rwa [mul_inv_cancel₀ d.hK_pos.ne'] at h

private lemma hfar (d : OneCenterData S p Ap K r₁ r) {y : E3} (hy : ‖p‖ + 2 ≤ ‖y‖) :
    r ^ 2 < rho Ap⁻¹ p y := by
  by_contra h
  push_neg at h
  have h1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := h.trans d.hr2_lt_r12.le
  have hnorm : ‖y - p‖ ≤ 1 := d.hnorm_le1 y h1
  have htri : ‖y‖ ≤ ‖y - p‖ + ‖p‖ := by
    calc ‖y‖ = ‖(y - p) + p‖ := by congr 1; abel
      _ ≤ ‖y - p‖ + ‖p‖ := norm_add_le _ _
  linarith only [hy, hnorm, htri]

private lemma exists_bounds (d : OneCenterData S p Ap K r₁ r) :
    Nonempty (OneCenterBounds S p Ap r₁) := by
  have hB_compact : IsCompact (capB δ r₁ Ap p) := isCompact_cap δ r₁ Ap⁻¹ p d.hB_sub_ball
  have hcontv : ContinuousOn S.v (capB δ r₁ Ap p) := S.contv.mono d.hB_sub_U
  have hcontg : ContinuousOn S.g (capB δ r₁ Ap p) := S.contg.mono d.hB_sub_U
  have hcontA : ∀ i j, ContinuousOn (fun y => S.A y i j) (capB δ r₁ Ap p) := fun i j =>
    (S.contA i j).mono d.hB_sub_U
  have hcontP : ContinuousOn S.P (capB δ r₁ Ap p) := continuousOn_mulVec_apply hcontA hcontg
  have hconten : ContinuousOn S.en (capB δ r₁ Ap p) := continuousOn_dotProduct hcontg hcontP
  have hcontAZ : ContinuousOn (fun y => S.A y *ᵥ zz Ap⁻¹ p y) (capB δ r₁ Ap p) :=
    continuousOn_mulVec_apply hcontA (continuous_zz Ap⁻¹ p).continuousOn
  have hcontzP : ContinuousOn (S.zP Ap p) (capB δ r₁ Ap p) :=
    continuousOn_dotProduct (continuous_zz Ap⁻¹ p).continuousOn hcontP
  obtain ⟨Mv, hMv0, hMv⟩ := exists_nonneg_bound_real hB_compact hcontv
  obtain ⟨Mg, hMg0, hMg⟩ := exists_nonneg_bound_vec hB_compact hcontg
  obtain ⟨MP, hMP0, hMP⟩ := exists_nonneg_bound_vec hB_compact hcontP
  obtain ⟨Men, hMen0, hMen⟩ := exists_nonneg_bound_real hB_compact hconten
  obtain ⟨MzP, hMzP0, hMzP⟩ := exists_nonneg_bound_real hB_compact hcontzP
  have hen_nonneg : ∀ y ∈ capB δ r₁ Ap p, 0 ≤ S.en y := fun y hy => by
    have hlow := S.lower y (d.hB_sub_U hy).1 hy.2 (S.g y)
    have hgg : 0 ≤ S.g y ⬝ᵥ S.g y :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (S.g y i)
    exact (mul_nonneg d.hlam.le hgg).trans hlow
  have hXp : S.X Ap p p = 0 := by unfold OneSided.X zz; simp
  have hXip : S.Xi Ap p p = 0 := by unfold OneSided.Xi; simp [hXp]
  have hX_le : ∀ y ∈ capB δ r₁ Ap p, ‖S.X Ap p y‖ ≤ K * ‖y - p‖ := fun y hyB => by
    by_cases hyp : y = p
    · rw [hyp, hXp]; simp
    · exact (d.hgam_props y ⟨hyB, Set.mem_singleton_iff.not.mpr hyp⟩).2.2.2
  have hcont_gam : ContinuousOn (S.gam Ap p) (capB δ r₁ Ap p \ {p}) := by
    unfold OneSided.gam
    refine ContinuousOn.div
      (continuousOn_dotProduct (continuous_zz Ap⁻¹ p).continuousOn (hcontAZ.mono Set.diff_subset))
      (continuous_rho Ap⁻¹ p).continuousOn ?_
    intro y hy
    exact (d.hrho_pos y (Set.mem_singleton_iff.not.mp hy.2)).ne'
  have hcont_X : ContinuousOn (S.X Ap p) (capB δ r₁ Ap p \ {p}) := by
    unfold OneSided.X
    exact (hcont_gam.inv₀ fun y hy => (d.hgam_pos hy).ne').smul (hcontAZ.mono Set.diff_subset)
  have hcont_Xi_diff : ContinuousOn (S.Xi Ap p) (capB δ r₁ Ap p \ {p}) := by
    unfold OneSided.Xi
    refine ((hconten.mono Set.diff_subset).smul hcont_X).sub ?_
    exact (continuousOn_const.mul
      (continuousOn_dotProduct hcont_X (hcontg.mono Set.diff_subset))).smul
      (hcontP.mono Set.diff_subset)
  have hXi_lip : ∀ y ∈ capB δ r₁ Ap p, ‖S.Xi Ap p y‖ ≤ ((Men + 6 * Mg * MP) * K + 1) * ‖y - p‖ := by
    intro y hyB
    unfold OneSided.Xi
    have hX : ‖S.X Ap p y‖ ≤ K * ‖y - p‖ := hX_le y hyB
    have hen : |S.en y| ≤ Men := hMen y hyB
    have hg : ‖S.g y‖ ≤ Mg := hMg y hyB
    have hP : ‖S.P y‖ ≤ MP := hMP y hyB
    have hdot : |S.X Ap p y ⬝ᵥ S.g y| ≤ 3 * ‖S.X Ap p y‖ * ‖S.g y‖ := abs_dotProduct_le _ _
    have hKpos := d.hK_pos
    calc ‖S.en y • S.X Ap p y - (2 * (S.X Ap p y ⬝ᵥ S.g y)) • S.P y‖
        ≤ ‖S.en y • S.X Ap p y‖ + ‖(2 * (S.X Ap p y ⬝ᵥ S.g y)) • S.P y‖ := norm_sub_le _ _
      _ = |S.en y| * ‖S.X Ap p y‖ + 2 * |S.X Ap p y ⬝ᵥ S.g y| * ‖S.P y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ Men * (K * ‖y - p‖) + 2 * (3 * (K * ‖y - p‖) * Mg) * MP := by
          have h1 : |S.en y| * ‖S.X Ap p y‖ ≤ Men * (K * ‖y - p‖) :=
            mul_le_mul hen hX (norm_nonneg _) hMen0
          have h2a : |S.X Ap p y ⬝ᵥ S.g y| ≤ 3 * (K * ‖y - p‖) * Mg :=
            hdot.trans (mul_le_mul (by linarith only [hX]) hg (norm_nonneg _) (by positivity))
          have h2 : 2 * |S.X Ap p y ⬝ᵥ S.g y| * ‖S.P y‖ ≤ 2 * (3 * (K * ‖y - p‖) * Mg) * MP :=
            mul_le_mul (by linarith only [h2a]) hP (norm_nonneg _) (by positivity)
          exact add_le_add h1 h2
      _ = (Men + 6 * Mg * MP) * K * ‖y - p‖ := by ring
      _ ≤ ((Men + 6 * Mg * MP) * K + 1) * ‖y - p‖ := by
          have hn := norm_nonneg (y - p)
          nlinarith only [hn]
  have hcont_Xi : ContinuousOn (S.Xi Ap p) (capB δ r₁ Ap p) := by
    intro y hyB
    by_cases hyp : y = p
    · set CXi : ℝ := (Men + 6 * Mg * MP) * K + 1
      have hKpos := d.hK_pos
      have hCXi_pos : 0 < CXi := by positivity
      rw [ContinuousWithinAt, hyp, hXip, Metric.tendsto_nhds]
      intro ε hε
      have hε' : 0 < ε / CXi := div_pos hε hCXi_pos
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hε')] with z hzB hzball
      rw [dist_zero_right]
      have hzdist : ‖z - p‖ < ε / CXi := by
        have hball := Metric.mem_ball.1 hzball
        rwa [dist_eq_norm] at hball
      calc ‖S.Xi Ap p z‖ ≤ CXi * ‖z - p‖ := hXi_lip z hzB
        _ < CXi * (ε / CXi) := mul_lt_mul_of_pos_left hzdist hCXi_pos
        _ = ε := mul_div_cancel₀ ε hCXi_pos.ne'
    · have hmem : capB δ r₁ Ap p \ {p} ∈ nhdsWithin y (capB δ r₁ Ap p) :=
        mem_nhdsWithin.2 ⟨{p}ᶜ, isOpen_compl_singleton, Set.mem_singleton_iff.not.mpr hyp,
          fun z hz => ⟨hz.2, hz.1⟩⟩
      exact (hcont_Xi_diff y ⟨hyB, Set.mem_singleton_iff.not.mpr hyp⟩).mono_left
        (le_inf inf_le_left (Filter.le_principal_iff.2 hmem))
  exact ⟨⟨Mv, Mg, MP, Men, MzP, hMv0, hMg0, hMP0, hMen0, hMzP0,
    hcontv, hcontg, hcontP, hconten, hcontAZ, hcontzP, hcont_gam, hcont_Xi,
    hMv, hMg, hMP, hMen, hMzP, hen_nonneg⟩⟩

private lemma integrability (d : OneCenterData S p Ap K r₁ r) (b : OneCenterBounds S p Ap r₁) :
    OneCenterInt S p Ap r₁ r := by
  have hw_cont : Continuous (wt Ap⁻¹ p r) := continuous_wt Ap⁻¹ p r
  have hI_H : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) (side δ) := by
    refine integrableOn_side_of_wt (M := Ap⁻¹) (p := p) (C := K * b.Mv ^ 2)
      d.hr d.hr_lt d.hB_sub_ball ?_ ?_ ?_
    · exact ((hw_cont.continuousOn.pow 2).mul b.hcont_gam).mul
        ((b.hcontv.mono Set.diff_subset).pow 2)
    · intro y hy; simp [wt_eq_zero_of_lt hy]
    · intro y hy
      have hgam0 : 0 ≤ S.gam Ap p y := (d.hgam_pos hy).le
      have hv2 : S.v y ^ 2 ≤ b.Mv ^ 2 := sq_le_sq_of_abs_le (b.hMv y hy.1)
      have hw2 : wt Ap⁻¹ p r y ^ 2 ≤ 1 := sq_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hgam0) (sq_nonneg _))]
      have h1 : wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y ≤ 1 * K :=
        mul_le_mul hw2 (d.hgam_props y hy).2.1 hgam0 zero_le_one
      calc wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2
          ≤ (1 * K) * b.Mv ^ 2 := mul_le_mul h1 hv2 (sq_nonneg _) (mul_nonneg zero_le_one d.hK_pos.le)
        _ = K * b.Mv ^ 2 := by ring
  have hI_E : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y) (side δ) := by
    refine integrableOn_side_of_wt (M := Ap⁻¹) (p := p) (C := b.Mv * b.MzP)
      d.hr d.hr_lt d.hB_sub_ball ?_ ?_ ?_
    · exact ((hw_cont.continuousOn.pow 2).mul (b.hcontv.mono Set.diff_subset)).mul
        (b.hcontzP.mono Set.diff_subset)
    · intro y hy; simp [wt_eq_zero_of_lt hy]
    · intro y hy
      have hw2 : wt Ap⁻¹ p r y ^ 2 ≤ 1 := sq_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h1 : wt Ap⁻¹ p r y ^ 2 * |S.v y| ≤ 1 * b.Mv :=
        mul_le_mul hw2 (b.hMv y hy.1) (abs_nonneg _) zero_le_one
      calc wt Ap⁻¹ p r y ^ 2 * |S.v y| * |S.zP Ap p y|
          ≤ (1 * b.Mv) * b.MzP := mul_le_mul h1 (b.hMzP y hy.1) (abs_nonneg _) (mul_nonneg zero_le_one b.hMv0)
        _ = b.Mv * b.MzP := by ring
  have hI_D : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 3 * S.en y) (side δ) := by
    refine integrableOn_side_of_wt (M := Ap⁻¹) (p := p) (C := b.Men)
      d.hr d.hr_lt d.hB_sub_ball ?_ ?_ ?_
    · exact (hw_cont.continuousOn.pow 3).mul (b.hconten.mono Set.diff_subset)
    · intro y hy; simp [wt_eq_zero_of_lt hy]
    · intro y hy
      have hw3 : wt Ap⁻¹ p r y ^ 3 ≤ 1 := cube_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
      rw [abs_mul, abs_of_nonneg (pow_nonneg (wt_nonneg _ _ _ _) 3)]
      calc wt Ap⁻¹ p r y ^ 3 * |S.en y| ≤ 1 * b.Men :=
            mul_le_mul hw3 (b.hMen y hy.1) (abs_nonneg _) zero_le_one
        _ = b.Men := one_mul _
  have hI_Q : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y)) (side δ) := by
    refine integrableOn_side_of_wt (M := Ap⁻¹) (p := p) (C := K * b.MzP ^ 2)
      d.hr d.hr_lt d.hB_sub_ball ?_ ?_ ?_
    · exact (hw_cont.continuousOn.pow 2).mul
        (((b.hcontzP.mono Set.diff_subset).pow 2).div b.hcont_gam fun y hy => (d.hgam_pos hy).ne')
    · intro y hy; simp [wt_eq_zero_of_lt hy]
    · intro y hy
      have hgp := d.hgam_pos hy
      have hK1g := d.hKgam_ge1 hy
      have hz2 : S.zP Ap p y ^ 2 ≤ b.MzP ^ 2 := sq_le_sq_of_abs_le (b.hMzP y hy.1)
      have hq : S.zP Ap p y ^ 2 / S.gam Ap p y ≤ K * b.MzP ^ 2 := by
        rw [div_le_iff₀ hgp]
        calc S.zP Ap p y ^ 2 ≤ b.MzP ^ 2 * 1 := by simpa only [mul_one] using hz2
          _ ≤ b.MzP ^ 2 * (K * S.gam Ap p y) := mul_le_mul_of_nonneg_left hK1g (sq_nonneg _)
          _ = K * b.MzP ^ 2 * S.gam Ap p y := by ring
      have hw2 : wt Ap⁻¹ p r y ^ 2 ≤ 1 := sq_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hgp.le))]
      calc wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y)
          ≤ 1 * (K * b.MzP ^ 2) := mul_le_mul hw2 hq (div_nonneg (sq_nonneg _) hgp.le) zero_le_one
        _ = K * b.MzP ^ 2 := one_mul _
  have hI_wρH : IntegrableOn
      (fun y => wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2) (side δ) := by
    refine integrableOn_side_of_wt (M := Ap⁻¹) (p := p) (C := K * b.Mv ^ 2)
      d.hr d.hr_lt d.hB_sub_ball ?_ ?_ ?_
    · exact (((hw_cont.continuousOn.mul (continuous_rho Ap⁻¹ p).continuousOn).mul b.hcont_gam).mul
        ((b.hcontv.mono Set.diff_subset).pow 2))
    · intro y hy; simp [wt_eq_zero_of_lt hy]
    · intro y hy
      have hgam0 : 0 ≤ S.gam Ap p y := (d.hgam_pos hy).le
      have hρr1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := hy.1.1
      have hρ1 : rho Ap⁻¹ p y ≤ 1 := hρr1.trans d.hr12_le1
      have hv2 : S.v y ^ 2 ≤ b.Mv ^ 2 := sq_le_sq_of_abs_le (b.hMv y hy.1)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (wt_nonneg _ _ _ _) (d.hrho0 y)) hgam0)
        (sq_nonneg _))]
      have h1 : wt Ap⁻¹ p r y * rho Ap⁻¹ p y ≤ 1 :=
        mul_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y) (d.hrho0 y) hρ1
      have h2 : wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y ≤ 1 * K :=
        mul_le_mul h1 (d.hgam_props y hy).2.1 hgam0 zero_le_one
      calc wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2
          ≤ (1 * K) * b.Mv ^ 2 := mul_le_mul h2 hv2 (sq_nonneg _) (mul_nonneg zero_le_one d.hK_pos.le)
        _ = K * b.Mv ^ 2 := by ring
  have hI_w2ρD : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y * S.en y) (side δ) := by
    refine integrableOn_side_of_wt (M := Ap⁻¹) (p := p) (C := b.Men)
      d.hr d.hr_lt d.hB_sub_ball ?_ ?_ ?_
    · exact ((hw_cont.continuousOn.pow 2).mul (continuous_rho Ap⁻¹ p).continuousOn).mul
        (b.hconten.mono Set.diff_subset)
    · intro y hy; simp [wt_eq_zero_of_lt hy]
    · intro y hy
      have hρr1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := hy.1.1
      have hρ1 : rho Ap⁻¹ p y ≤ 1 := hρr1.trans d.hr12_le1
      have hw2 : wt Ap⁻¹ p r y ^ 2 ≤ 1 := sq_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
      have h1 : wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y ≤ 1 :=
        mul_le_one_of_mem (sq_nonneg _) hw2 (d.hrho0 y) hρ1
      rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (d.hrho0 y))]
      calc wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y * |S.en y| ≤ 1 * b.Men :=
            mul_le_mul h1 (b.hMen y hy.1) (abs_nonneg _) zero_le_one
        _ = b.Men := one_mul _
  have hI_cap_H : IntegrableOn (fun y => S.gam Ap p y * S.v y ^ 2)
      (side δ ∩ {y : E3 | rho Ap⁻¹ p y ≤ r₁ ^ 2}) := by
    refine integrableOn_cap_of_cont (M := Ap⁻¹) (p := p) (C := K * b.Mv ^ 2) d.hB_sub_ball
      (b.hcont_gam.mul ((b.hcontv.mono Set.diff_subset).pow 2)) ?_
    intro y hy
    have hgam0 : 0 ≤ S.gam Ap p y := (d.hgam_pos hy).le
    have hv2 : S.v y ^ 2 ≤ b.Mv ^ 2 := sq_le_sq_of_abs_le (b.hMv y hy.1)
    rw [abs_of_nonneg (mul_nonneg hgam0 (sq_nonneg _))]
    exact mul_le_mul (d.hgam_props y hy).2.1 hv2 (sq_nonneg _) d.hK_pos.le
  have hI_cap_D : IntegrableOn S.en (side δ ∩ {y : E3 | rho Ap⁻¹ p y ≤ r₁ ^ 2}) := by
    refine integrableOn_cap_of_cont (M := Ap⁻¹) (p := p) (C := b.Men) d.hB_sub_ball
      (b.hconten.mono Set.diff_subset) ?_
    intro y hy
    exact b.hMen y hy.1
  exact ⟨hI_H, hI_E, hI_D, hI_Q, hI_wρH, hI_w2ρD, hI_cap_H, hI_cap_D⟩

private lemma hF2_eq (d : OneCenterData S p Ap K r₁ r) :
    ∀ y ∈ side δ, dvg (fieldF2 S Ap p r) y =
      wt Ap⁻¹ p r y ^ 3 * (S.en y + S.c y * S.v y ^ 2) -
        6 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y := by
  intro y hyδ
  have hδ : δ < y 2 := hyδ
  by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
  · have hle1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := hle.trans d.hr2_lt_r12.le
    exact (field_two d.hlam δ U S p Ap d.hS r y (d.hU y hle1 hδ.le) hδ).2
  · push_neg at hle
    have hF2_zero : ∀ z, r ^ 2 < rho Ap⁻¹ p z → fieldF2 S Ap p r z = 0 := fun z hz => by
      simp [fieldF2, wt_eq_zero_of_lt hz]
    have hdvg0 := (differentiableAt_and_dvg_eq_zero_of_eventually_zero
      (eventuallyEq_zero_of_lt_rho hF2_zero hle)).2
    simp [hdvg0, wt_eq_zero_of_lt hle]

private lemma div_F1 (d : OneCenterData S p Ap K r₁ r) (b : OneCenterBounds S p Ap r₁) :
    IntegrableOn (dvg (fieldF1 S Ap p r)) (side δ) ∧
      ∫ y in side δ, dvg (fieldF1 S Ap p r) y = - S.bH Ap p r := by
  have hF1_zero : ∀ y, r ^ 2 < rho Ap⁻¹ p y → fieldF1 S Ap p r y = 0 := fun y hy => by
    simp [fieldF1, wt_eq_zero_of_lt hy]
  have hF1_cont : ContinuousOn (fieldF1 S Ap p r) {y : E3 | δ ≤ y 2} :=
    continuousOn_halfspace_of_wt d.hr d.hr_lt
      ((((continuous_wt Ap⁻¹ p r).continuousOn.pow 2).mul (b.hcontv.pow 2)).smul b.hcontAZ) hF1_zero
  have hF1_diff : ∀ y, δ < y 2 → y ∉ ({p} : Set E3) → DifferentiableAt ℝ (fieldF1 S Ap p r) y := by
    intro y hyδ hyp
    have hyp' : y ≠ p := Set.mem_singleton_iff.not.mp hyp
    by_cases hle : rho Ap⁻¹ p y ≤ r₁ ^ 2
    · exact (d.hf1 y (d.hU y hle hyδ.le) hyδ hyp' (d.hnorm_le1 y hle)).1
    · push_neg at hle
      exact (differentiableAt_and_dvg_eq_zero_of_eventually_zero
        (eventuallyEq_zero_of_lt_rho hF1_zero (d.hr2_lt_r12.trans hle))).1
  have hside_open : IsOpen (side δ) := isOpen_lt continuous_const (continuous_apply 2)
  have hI_dvg1 : IntegrableOn (dvg (fieldF1 S Ap p r)) (side δ) := by
    refine integrableOn_of_bound_closedBall (p := p) (C := (5 * K + 3) * b.Mv ^ 2 + 2 * b.Mv * b.MzP)
      (measurable_dvg (fieldF1 S Ap p r)).aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem hside_open.measurableSet] with y hyδ hnotball
      have hδ : δ < y 2 := hyδ
      have hgt : r₁ ^ 2 < rho Ap⁻¹ p y := by
        by_contra hle; push_neg at hle
        exact hnotball (d.hB_sub_ball ⟨hle, hδ.le⟩)
      exact (differentiableAt_and_dvg_eq_zero_of_eventually_zero
        (eventuallyEq_zero_of_lt_rho hF1_zero (d.hr2_lt_r12.trans hgt))).2
    · filter_upwards [ae_side_ne δ p] with y ⟨hyδ, hyp⟩ _
      rw [Real.norm_eq_abs]
      by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
      · have hle1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := hle.trans d.hr2_lt_r12.le
        have hyB : y ∈ capB δ r₁ Ap p := ⟨hle1, hyδ.le⟩
        have hyB' : y ∈ capB δ r₁ Ap p \ {p} := ⟨hyB, Set.mem_singleton_iff.not.mpr hyp⟩
        have hgp := d.hgam_props y hyB'
        have hgam0 : 0 ≤ S.gam Ap p y := (d.hgam_pos hyB').le
        have hnorm1 : ‖y - p‖ ≤ 1 := d.hnorm_le1 y hle1
        have h1 := (d.hf1 y (d.hU y hle1 hyδ.le) hyδ hyp hnorm1).2
        have hw2 : wt Ap⁻¹ p r y ^ 2 ≤ 1 := sq_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
        have hρ1 : rho Ap⁻¹ p y ≤ 1 := hle.trans d.hr2_le1
        have hv2 : S.v y ^ 2 ≤ b.Mv ^ 2 := sq_le_sq_of_abs_le (b.hMv y hyB)
        set main1 : ℝ := 3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 +
          2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
          4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2
        have herr : |dvg (fieldF1 S Ap p r) y - main1| ≤ K * b.Mv ^ 2 := by
          have ha : ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 ≤ 1 :=
            mul_le_one_of_mem (norm_nonneg _) hnorm1 (sq_nonneg _) hw2
          have hb : K * (‖y - p‖ * wt Ap⁻¹ p r y ^ 2) ≤ K * 1 :=
            mul_le_mul_of_nonneg_left ha d.hK_pos.le
          have hc : K * (‖y - p‖ * wt Ap⁻¹ p r y ^ 2) * S.v y ^ 2 ≤ (K * 1) * b.Mv ^ 2 :=
            mul_le_mul hb hv2 (sq_nonneg _) (mul_nonneg d.hK_pos.le zero_le_one)
          calc |dvg (fieldF1 S Ap p r) y - main1|
              ≤ K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 := h1
            _ = K * (‖y - p‖ * wt Ap⁻¹ p r y ^ 2) * S.v y ^ 2 := by ring
            _ ≤ (K * 1) * b.Mv ^ 2 := hc
            _ = K * b.Mv ^ 2 := by ring
        have hmain : |main1| ≤ (4 * K + 3) * b.Mv ^ 2 + 2 * b.Mv * b.MzP := by
          have ha : |3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2| ≤ 3 * b.Mv ^ 2 := by
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))]
            have hmul : wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 ≤ 1 * b.Mv ^ 2 :=
              mul_le_mul hw2 hv2 (sq_nonneg _) zero_le_one
            linarith only [hmul]
          have hb : |2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y| ≤ 2 * b.Mv * b.MzP := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg _)]
            have h1' : wt Ap⁻¹ p r y ^ 2 * |S.v y| ≤ 1 * b.Mv :=
              mul_le_mul hw2 (b.hMv y hyB) (abs_nonneg _) zero_le_one
            have h2' : wt Ap⁻¹ p r y ^ 2 * |S.v y| * |S.zP Ap p y| ≤ (1 * b.Mv) * b.MzP :=
              mul_le_mul h1' (b.hMzP y hyB) (abs_nonneg _) (mul_nonneg zero_le_one b.hMv0)
            linarith only [h2']
          have hc : |4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2| ≤ 4 * K * b.Mv ^ 2 := by
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
              (wt_nonneg _ _ _ _)) (d.hrho0 y)) hgam0) (sq_nonneg _))]
            have h1' : wt Ap⁻¹ p r y * rho Ap⁻¹ p y ≤ 1 :=
              mul_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y) (d.hrho0 y) hρ1
            have h2' : wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y ≤ 1 * K :=
              mul_le_mul h1' hgp.2.1 hgam0 zero_le_one
            have h3' : wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2 ≤ (1 * K) * b.Mv ^ 2 :=
              mul_le_mul h2' hv2 (sq_nonneg _) (mul_nonneg zero_le_one d.hK_pos.le)
            linarith only [h3']
          have htri1 : |main1| ≤ |3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 +
              2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y| +
              |4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2| := abs_sub _ _
          have htri2 : |3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 +
              2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y| ≤
              |3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2| +
              |2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y| := abs_add_le _ _
          linarith only [ha, hb, hc, htri1, htri2]
        have htri : |dvg (fieldF1 S Ap p r) y| ≤ |dvg (fieldF1 S Ap p r) y - main1| + |main1| := by
          have h := abs_add_le (dvg (fieldF1 S Ap p r) y - main1) main1
          rwa [sub_add_cancel] at h
        linarith only [herr, hmain, htri]
      · push_neg at hle
        rw [(differentiableAt_and_dvg_eq_zero_of_eventually_zero
          (eventuallyEq_zero_of_lt_rho hF1_zero hle)).2, abs_zero]
        have hKpos := d.hK_pos
        have hMv0 := b.hMv0
        have hMzP0 := b.hMzP0
        positivity
  refine ⟨hI_dvg1, ?_⟩
  simpa [fieldF1, OneSided.bH, Pi.smul_apply, smul_eq_mul] using
    half_space_divergence δ (fieldF1 S Ap p r) {p} (Set.countable_singleton p) (‖p‖ + 2)
      hF1_cont hF1_diff (fun y _ hy => hF1_zero y (d.hfar hy)) hI_dvg1

private lemma div_F2 (d : OneCenterData S p Ap K r₁ r) (b : OneCenterBounds S p Ap r₁) :
    IntegrableOn (dvg (fieldF2 S Ap p r)) (side δ) ∧
      ∫ y in side δ, dvg (fieldF2 S Ap p r) y = - S.bE Ap p r := by
  have hF2_zero : ∀ y, r ^ 2 < rho Ap⁻¹ p y → fieldF2 S Ap p r y = 0 := fun y hy => by
    simp [fieldF2, wt_eq_zero_of_lt hy]
  have hF2_cont : ContinuousOn (fieldF2 S Ap p r) {y : E3 | δ ≤ y 2} :=
    continuousOn_halfspace_of_wt d.hr d.hr_lt
      ((((continuous_wt Ap⁻¹ p r).continuousOn.pow 3).mul b.hcontv).smul b.hcontP) hF2_zero
  have hF2_diff : ∀ y, δ < y 2 → y ∉ ({p} : Set E3) → DifferentiableAt ℝ (fieldF2 S Ap p r) y := by
    intro y hyδ _
    by_cases hle : rho Ap⁻¹ p y ≤ r₁ ^ 2
    · exact (field_two d.hlam δ U S p Ap d.hS r y (d.hU y hle hyδ.le) hyδ).1
    · push_neg at hle
      exact (differentiableAt_and_dvg_eq_zero_of_eventually_zero
        (eventuallyEq_zero_of_lt_rho hF2_zero (d.hr2_lt_r12.trans hle))).1
  have hside_open : IsOpen (side δ) := isOpen_lt continuous_const (continuous_apply 2)
  have hI_dvg2 : IntegrableOn (dvg (fieldF2 S Ap p r)) (side δ) := by
    refine integrableOn_of_bound_closedBall (p := p) (C := b.Men + C₀ * b.Mv ^ 2 + 6 * b.Mv * b.MzP)
      (measurable_dvg (fieldF2 S Ap p r)).aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem hside_open.measurableSet] with y hyδ hnotball
      have hδ : δ < y 2 := hyδ
      have hgt : r₁ ^ 2 < rho Ap⁻¹ p y := by
        by_contra hle; push_neg at hle
        exact hnotball (d.hB_sub_ball ⟨hle, hδ.le⟩)
      exact (differentiableAt_and_dvg_eq_zero_of_eventually_zero
        (eventuallyEq_zero_of_lt_rho hF2_zero (d.hr2_lt_r12.trans hgt))).2
    · filter_upwards [ae_restrict_mem hside_open.measurableSet] with y hyδ _
      have hδ : δ < y 2 := hyδ
      rw [Real.norm_eq_abs, d.hF2_eq y hyδ]
      by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
      · have hle1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := hle.trans d.hr2_lt_r12.le
        have hyB : y ∈ capB δ r₁ Ap p := ⟨hle1, hδ.le⟩
        have hw2 : wt Ap⁻¹ p r y ^ 2 ≤ 1 := sq_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
        have hw3 : wt Ap⁻¹ p r y ^ 3 ≤ 1 := cube_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
        have hv2 : S.v y ^ 2 ≤ b.Mv ^ 2 := sq_le_sq_of_abs_le (b.hMv y hyB)
        have hc : |S.c y| ≤ C₀ := S.boundc y (d.hU y hle1 hδ.le) hδ
        have ha : |wt Ap⁻¹ p r y ^ 3 * (S.en y + S.c y * S.v y ^ 2)| ≤ b.Men + C₀ * b.Mv ^ 2 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (wt_nonneg _ _ _ _) 3)]
          have hsum : |S.en y + S.c y * S.v y ^ 2| ≤ b.Men + C₀ * b.Mv ^ 2 := by
            calc |S.en y + S.c y * S.v y ^ 2|
                ≤ |S.en y| + |S.c y * S.v y ^ 2| := abs_add_le _ _
              _ = |S.en y| + |S.c y| * S.v y ^ 2 := by
                  rw [abs_mul, abs_of_nonneg (sq_nonneg (S.v y))]
              _ ≤ b.Men + C₀ * b.Mv ^ 2 :=
                  add_le_add (b.hMen y hyB) (mul_le_mul hc hv2 (sq_nonneg _) d.hC₀.le)
          calc wt Ap⁻¹ p r y ^ 3 * |S.en y + S.c y * S.v y ^ 2|
              ≤ 1 * (b.Men + C₀ * b.Mv ^ 2) := mul_le_mul hw3 hsum (abs_nonneg _) zero_le_one
            _ = b.Men + C₀ * b.Mv ^ 2 := one_mul _
        have hb : |6 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y| ≤ 6 * b.Mv * b.MzP := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
            abs_of_nonneg (sq_nonneg _)]
          have h1' : wt Ap⁻¹ p r y ^ 2 * |S.v y| ≤ 1 * b.Mv :=
            mul_le_mul hw2 (b.hMv y hyB) (abs_nonneg _) zero_le_one
          have h2' : wt Ap⁻¹ p r y ^ 2 * |S.v y| * |S.zP Ap p y| ≤ (1 * b.Mv) * b.MzP :=
            mul_le_mul h1' (b.hMzP y hyB) (abs_nonneg _) (mul_nonneg zero_le_one b.hMv0)
          linarith only [h2']
        exact (abs_sub _ _).trans (by linarith only [ha, hb])
      · push_neg at hle
        simp only [wt_eq_zero_of_lt hle, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, mul_zero, sub_self, abs_zero]
        have hMen0 := b.hMen0
        have hC₀ := d.hC₀
        have hMv0 := b.hMv0
        have hMzP0 := b.hMzP0
        positivity
  refine ⟨hI_dvg2, ?_⟩
  simpa [fieldF2, OneSided.bE, Pi.smul_apply, smul_eq_mul] using
    half_space_divergence δ (fieldF2 S Ap p r) {p} (Set.countable_singleton p) (‖p‖ + 2)
      hF2_cont hF2_diff (fun y _ hy => hF2_zero y (d.hfar hy)) hI_dvg2

private lemma div_F3 (d : OneCenterData S p Ap K r₁ r) (b : OneCenterBounds S p Ap r₁) :
    IntegrableOn (dvg (fieldF3 S Ap p r)) (side δ) ∧
      ∫ y in side δ, dvg (fieldF3 S Ap p r) y = - S.bD Ap p r := by
  have hF3_zero : ∀ y, r ^ 2 < rho Ap⁻¹ p y → fieldF3 S Ap p r y = 0 := fun y hy => by
    simp [fieldF3, wt_eq_zero_of_lt hy]
  have hF3_cont : ContinuousOn (fieldF3 S Ap p r) {y : E3 | δ ≤ y 2} :=
    continuousOn_halfspace_of_wt d.hr d.hr_lt
      (((continuous_wt Ap⁻¹ p r).continuousOn.pow 3).smul b.hcont_Xi) hF3_zero
  have hF3_diff : ∀ y, δ < y 2 → y ∉ ({p} : Set E3) → DifferentiableAt ℝ (fieldF3 S Ap p r) y := by
    intro y hyδ hyp
    have hyp' : y ≠ p := Set.mem_singleton_iff.not.mp hyp
    by_cases hle : rho Ap⁻¹ p y ≤ r₁ ^ 2
    · exact (d.hf3 y (d.hU y hle hyδ.le) hyδ hyp' (d.hnorm_le1 y hle)).1
    · push_neg at hle
      exact (differentiableAt_and_dvg_eq_zero_of_eventually_zero
        (eventuallyEq_zero_of_lt_rho hF3_zero (d.hr2_lt_r12.trans hle))).1
  have hside_open : IsOpen (side δ) := isOpen_lt continuous_const (continuous_apply 2)
  have hI_dvg3 : IntegrableOn (dvg (fieldF3 S Ap p r)) (side δ) := by
    refine integrableOn_of_bound_closedBall (p := p)
      (C := (K + 7) * b.Men + K * b.Mv ^ 2 + 12 * K * b.MzP ^ 2)
      (measurable_dvg (fieldF3 S Ap p r)).aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem hside_open.measurableSet] with y hyδ hnotball
      have hδ : δ < y 2 := hyδ
      have hgt : r₁ ^ 2 < rho Ap⁻¹ p y := by
        by_contra hle; push_neg at hle
        exact hnotball (d.hB_sub_ball ⟨hle, hδ.le⟩)
      exact (differentiableAt_and_dvg_eq_zero_of_eventually_zero
        (eventuallyEq_zero_of_lt_rho hF3_zero (d.hr2_lt_r12.trans hgt))).2
    · filter_upwards [ae_side_ne δ p] with y ⟨hyδ, hyp⟩ _
      rw [Real.norm_eq_abs]
      by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
      · have hle1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := hle.trans d.hr2_lt_r12.le
        have hyB : y ∈ capB δ r₁ Ap p := ⟨hle1, hyδ.le⟩
        have hyB' : y ∈ capB δ r₁ Ap p \ {p} := ⟨hyB, Set.mem_singleton_iff.not.mpr hyp⟩
        have hgp := d.hgam_pos hyB'
        have hK1g := d.hKgam_ge1 hyB'
        have hen0 : 0 ≤ S.en y := b.hen_nonneg y hyB
        have henM : S.en y ≤ b.Men := (abs_le.1 (b.hMen y hyB)).2
        have hv2 : S.v y ^ 2 ≤ b.Mv ^ 2 := sq_le_sq_of_abs_le (b.hMv y hyB)
        have hz2 : S.zP Ap p y ^ 2 ≤ b.MzP ^ 2 := sq_le_sq_of_abs_le (b.hMzP y hyB)
        have hw2 : wt Ap⁻¹ p r y ^ 2 ≤ 1 := sq_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
        have hw3 : wt Ap⁻¹ p r y ^ 3 ≤ 1 := cube_le_one_of_mem (wt_nonneg _ _ _ _) (d.hw_le1 y)
        have hρ1 : rho Ap⁻¹ p y ≤ 1 := hle.trans d.hr2_le1
        have hnorm1 : ‖y - p‖ ≤ 1 := d.hnorm_le1 y hle1
        have h3 := (d.hf3 y (d.hU y hle1 hyδ.le) hyδ hyp hnorm1).2
        set main3 : ℝ := wt Ap⁻¹ p r y ^ 3 * S.en y -
          6 * wt Ap⁻¹ p r y ^ 2 * (rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y)
        have herr : |dvg (fieldF3 S Ap p r) y - main3| ≤ K * (b.Men + b.Mv ^ 2) := by
          have h1' : ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 ≤ 1 :=
            mul_le_one_of_mem (norm_nonneg _) hnorm1 (pow_nonneg (wt_nonneg _ _ _ _) 3) hw3
          have h2' : K * (‖y - p‖ * wt Ap⁻¹ p r y ^ 3) ≤ K * 1 :=
            mul_le_mul_of_nonneg_left h1' d.hK_pos.le
          have h3'' : K * (‖y - p‖ * wt Ap⁻¹ p r y ^ 3) * (S.en y + S.v y ^ 2) ≤
              (K * 1) * (b.Men + b.Mv ^ 2) :=
            mul_le_mul h2' (add_le_add henM hv2) (add_nonneg hen0 (sq_nonneg _))
              (mul_nonneg d.hK_pos.le zero_le_one)
          calc |dvg (fieldF3 S Ap p r) y - main3|
              ≤ K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2) := h3
            _ = K * (‖y - p‖ * wt Ap⁻¹ p r y ^ 3) * (S.en y + S.v y ^ 2) := by ring
            _ ≤ (K * 1) * (b.Men + b.Mv ^ 2) := h3''
            _ = K * (b.Men + b.Mv ^ 2) := by ring
        have hq : S.zP Ap p y ^ 2 / S.gam Ap p y ≤ K * b.MzP ^ 2 := by
          rw [div_le_iff₀ hgp]
          calc S.zP Ap p y ^ 2 ≤ b.MzP ^ 2 * 1 := by simpa only [mul_one] using hz2
            _ ≤ b.MzP ^ 2 * (K * S.gam Ap p y) := mul_le_mul_of_nonneg_left hK1g (sq_nonneg _)
            _ = K * b.MzP ^ 2 * S.gam Ap p y := by ring
        have hmain : |main3| ≤ 7 * b.Men + 12 * K * b.MzP ^ 2 := by
          have ha : |wt Ap⁻¹ p r y ^ 3 * S.en y| ≤ b.Men := by
            rw [abs_of_nonneg (mul_nonneg (pow_nonneg (wt_nonneg _ _ _ _) 3) hen0)]
            calc wt Ap⁻¹ p r y ^ 3 * S.en y ≤ 1 * b.Men := mul_le_mul hw3 henM hen0 zero_le_one
              _ = b.Men := one_mul _
          have hb : |6 * wt Ap⁻¹ p r y ^ 2 *
              (rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y)| ≤
              6 * b.Men + 12 * K * b.MzP ^ 2 := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
            have hdiff : |rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y| ≤
                b.Men + 2 * K * b.MzP ^ 2 := by
              have h1' : |rho Ap⁻¹ p y * S.en y| ≤ b.Men := by
                rw [abs_of_nonneg (mul_nonneg (d.hrho0 y) hen0)]
                calc rho Ap⁻¹ p y * S.en y ≤ 1 * b.Men := mul_le_mul hρ1 henM hen0 zero_le_one
                  _ = b.Men := one_mul _
              have h2' : |2 * S.zP Ap p y ^ 2 / S.gam Ap p y| ≤ 2 * K * b.MzP ^ 2 := by
                rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hgp.le),
                  mul_div_assoc]
                linarith only [hq]
              exact (abs_sub _ _).trans (by linarith only [h1', h2'])
            have h6w : 6 * wt Ap⁻¹ p r y ^ 2 ≤ 6 := by linarith only [hw2]
            calc 6 * wt Ap⁻¹ p r y ^ 2 *
                  |rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y|
                ≤ 6 * (b.Men + 2 * K * b.MzP ^ 2) :=
                  mul_le_mul h6w hdiff (abs_nonneg _) (by norm_num)
              _ = 6 * b.Men + 12 * K * b.MzP ^ 2 := by ring
          exact (abs_sub _ _).trans (by linarith only [ha, hb])
        have htri : |dvg (fieldF3 S Ap p r) y| ≤ |dvg (fieldF3 S Ap p r) y - main3| + |main3| := by
          have h := abs_add_le (dvg (fieldF3 S Ap p r) y - main3) main3
          rwa [sub_add_cancel] at h
        linarith only [herr, hmain, htri]
      · push_neg at hle
        rw [(differentiableAt_and_dvg_eq_zero_of_eventually_zero
          (eventuallyEq_zero_of_lt_rho hF3_zero hle)).2, abs_zero]
        have hKpos := d.hK_pos
        have hMen0 := b.hMen0
        have hMv0 := b.hMv0
        have hMzP0 := b.hMzP0
        positivity
  refine ⟨hI_dvg3, ?_⟩
  simpa [fieldF3, OneSided.bD, Pi.smul_apply, smul_eq_mul] using
    half_space_divergence δ (fieldF3 S Ap p r) {p} (Set.countable_singleton p) (‖p‖ + 2)
      hF3_cont hF3_diff (fun y _ hy => hF3_zero y (d.hfar hy)) hI_dvg3

private lemma nonneg_and_CS (d : OneCenterData S p Ap K r₁ r) (b : OneCenterBounds S p Ap r₁)
    (hi : OneCenterInt S p Ap r₁ r) :
    0 ≤ S.H Ap p r ∧ 0 ≤ S.D Ap p r ∧ 0 ≤ S.Q Ap p r ∧
      S.E Ap p r ^ 2 ≤ 36 * S.H Ap p r * S.Q Ap p r := by
  have hside_open : IsOpen (side δ) := isOpen_lt continuous_const (continuous_apply 2)
  have hH_nonneg : 0 ≤ S.H Ap p r := by
    unfold OneSided.H
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_side_ne δ p] with y ⟨hyδ, hyp⟩
    by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
    · have hgam0 : 0 ≤ S.gam Ap p y :=
        (d.hgam_pos ⟨⟨hle.trans d.hr2_lt_r12.le, hyδ.le⟩, Set.mem_singleton_iff.not.mpr hyp⟩).le
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hgam0) (sq_nonneg _)
    · push_neg at hle
      simp [wt_eq_zero_of_lt hle]
  have hD_nonneg : 0 ≤ S.D Ap p r := by
    unfold OneSided.D
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem hside_open.measurableSet] with y hyδ
    have hδ : δ < y 2 := hyδ
    by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
    · exact mul_nonneg (pow_nonneg (wt_nonneg _ _ _ _) 3)
        (b.hen_nonneg y ⟨hle.trans d.hr2_lt_r12.le, hδ.le⟩)
    · push_neg at hle
      simp [wt_eq_zero_of_lt hle]
  have hQ_nonneg : 0 ≤ S.Q Ap p r := by
    unfold OneSided.Q
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_side_ne δ p] with y ⟨hyδ, hyp⟩
    by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
    · have hgam0 : 0 ≤ S.gam Ap p y :=
        (d.hgam_pos ⟨⟨hle.trans d.hr2_lt_r12.le, hyδ.le⟩, Set.mem_singleton_iff.not.mpr hyp⟩).le
      exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hgam0)
    · push_neg at hle
      simp [wt_eq_zero_of_lt hle]
  have hCS : S.E Ap p r ^ 2 ≤ 36 * S.H Ap p r * S.Q Ap p r := by
    set E0 : ℝ := ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y
    have hE_eq : S.E Ap p r = 6 * E0 := rfl
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * S.H Ap p r + 2 * t * E0 + S.Q Ap p r := by
      intro t
      have hint : t ^ 2 * S.H Ap p r + 2 * t * E0 + S.Q Ap p r =
          ∫ y in side δ,
            ((t ^ 2 * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) +
              (2 * t) * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y)) +
              wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y)) := by
        have h1 : IntegrableOn (fun y => t ^ 2 * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2))
            (side δ) := hi.hI_H.const_mul (t ^ 2)
        have h2 : IntegrableOn (fun y => (2 * t) * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y))
            (side δ) := hi.hI_E.const_mul (2 * t)
        have h12 : IntegrableOn (fun y =>
            t ^ 2 * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) +
              (2 * t) * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y)) (side δ) := h1.add h2
        rw [integral_add h12 hi.hI_Q, integral_add h1 h2, integral_const_mul, integral_const_mul]
        rfl
      rw [hint]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_side_ne δ p] with y ⟨hyδ, hyp⟩
      by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
      · have hgp : 0 < S.gam Ap p y :=
          d.hgam_pos ⟨⟨hle.trans d.hr2_lt_r12.le, hyδ.le⟩, Set.mem_singleton_iff.not.mpr hyp⟩
        have hsq : t ^ 2 * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) +
            2 * t * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y) +
            wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y) =
            wt Ap⁻¹ p r y ^ 2 * (t * S.gam Ap p y * S.v y + S.zP Ap p y) ^ 2 / S.gam Ap p y := by
          field_simp [hgp.ne']
          ring
        rw [hsq]
        exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hgp.le
      · push_neg at hle
        simp [wt_eq_zero_of_lt hle]
    have hE0 : E0 ^ 2 ≤ S.H Ap p r * S.Q Ap p r := sq_le_mul_of_quad_nonneg hH_nonneg hquad
    rw [hE_eq]
    calc (6 * E0) ^ 2 = 36 * E0 ^ 2 := by ring
      _ ≤ 36 * (S.H Ap p r * S.Q Ap p r) := by linarith only [hE0]
      _ = 36 * S.H Ap p r * S.Q Ap p r := by ring
  exact ⟨hH_nonneg, hD_nonneg, hQ_nonneg, hCS⟩

private lemma claim_c (d : OneCenterData S p Ap K r₁ r) (hi : OneCenterInt S p Ap r₁ r)
    (hI_dvg2 : IntegrableOn (dvg (fieldF2 S Ap p r)) (side δ))
    (hdiv2 : ∫ y in side δ, dvg (fieldF2 S Ap p r) y = - S.bE Ap p r) :
    |S.E Ap p r - S.D Ap p r - S.bE Ap p r| ≤ (C₀ * K) * r ^ 2 * S.H Ap p r := by
  have hside_open : IsOpen (side δ) := isOpen_lt continuous_const (continuous_apply 2)
  have hae_c : (fun y => (dvg (fieldF2 S Ap p r) y - wt Ap⁻¹ p r y ^ 3 * S.en y) +
      6 * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y))
      =ᵐ[volume.restrict (side δ)] fun y => wt Ap⁻¹ p r y ^ 3 * S.c y * S.v y ^ 2 := by
    filter_upwards [ae_restrict_mem hside_open.measurableSet] with y hyδ
    rw [d.hF2_eq y hyδ]
    ring
  have hI_c : IntegrableOn (fun y => wt Ap⁻¹ p r y ^ 3 * S.c y * S.v y ^ 2) (side δ) :=
    ((hI_dvg2.sub hi.hI_D).add (hi.hI_E.const_mul 6)).congr hae_c
  have hc_int : ∫ y in side δ, wt Ap⁻¹ p r y ^ 3 * S.c y * S.v y ^ 2 =
      S.E Ap p r - S.D Ap p r - S.bE Ap p r := by
    have hsub : IntegrableOn (fun y => dvg (fieldF2 S Ap p r) y - wt Ap⁻¹ p r y ^ 3 * S.en y)
        (side δ) := hI_dvg2.sub hi.hI_D
    have h6E : IntegrableOn (fun y => 6 * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y))
        (side δ) := hi.hI_E.const_mul 6
    rw [← integral_congr_ae hae_c, integral_add hsub h6E,
      integral_sub hI_dvg2 hi.hI_D, integral_const_mul, hdiv2]
    have hD_def : ∫ y in side δ, wt Ap⁻¹ p r y ^ 3 * S.en y = S.D Ap p r := rfl
    have hE_def : 6 * ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y = S.E Ap p r := rfl
    rw [hD_def, hE_def]
    ring
  rw [← hc_int]
  have hbound_c : |∫ y in side δ, wt Ap⁻¹ p r y ^ 3 * S.c y * S.v y ^ 2| ≤
      ∫ y in side δ, (C₀ * K * r ^ 2) * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) := by
    refine abs_integral_le_of_ae_abs_le hI_c (hi.hI_H.const_mul (C₀ * K * r ^ 2)) ?_
    filter_upwards [ae_side_ne δ p] with y ⟨hyδ, hyp⟩
    by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
    · have hle1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := hle.trans d.hr2_lt_r12.le
      have hwr : wt Ap⁻¹ p r y ≤ r ^ 2 := wt_le_sq (d.hrho0 y)
      have hc : |S.c y| ≤ C₀ := S.boundc y (d.hU y hle1 hyδ.le) hyδ
      have hK1g : 1 ≤ K * S.gam Ap p y :=
        d.hKgam_ge1 ⟨⟨hle1, hyδ.le⟩, Set.mem_singleton_iff.not.mpr hyp⟩
      have hC₀ := d.hC₀
      calc |wt Ap⁻¹ p r y ^ 3 * S.c y * S.v y ^ 2|
          = wt Ap⁻¹ p r y ^ 2 * wt Ap⁻¹ p r y * |S.c y| * S.v y ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (wt_nonneg _ _ _ _) 3),
              abs_of_nonneg (sq_nonneg (S.v y))]
            ring
        _ ≤ wt Ap⁻¹ p r y ^ 2 * r ^ 2 * C₀ * S.v y ^ 2 := by
            have h1 : wt Ap⁻¹ p r y ^ 2 * wt Ap⁻¹ p r y ≤ wt Ap⁻¹ p r y ^ 2 * r ^ 2 :=
              mul_le_mul_of_nonneg_left hwr (sq_nonneg _)
            have h2 : wt Ap⁻¹ p r y ^ 2 * wt Ap⁻¹ p r y * |S.c y| ≤
                wt Ap⁻¹ p r y ^ 2 * r ^ 2 * C₀ :=
              mul_le_mul h1 hc (abs_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = (wt Ap⁻¹ p r y ^ 2 * r ^ 2 * C₀ * S.v y ^ 2) * 1 := by ring
        _ ≤ (wt Ap⁻¹ p r y ^ 2 * r ^ 2 * C₀ * S.v y ^ 2) * (K * S.gam Ap p y) :=
            mul_le_mul_of_nonneg_left hK1g (by positivity)
        _ = (C₀ * K * r ^ 2) * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) := by ring
    · push_neg at hle
      simp [wt_eq_zero_of_lt hle]
  rw [integral_const_mul] at hbound_c
  have hH_def : ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2 = S.H Ap p r := rfl
  rwa [hH_def] at hbound_c

private lemma claim_d (d : OneCenterData S p Ap K r₁ r) (hi : OneCenterInt S p Ap r₁ r)
    (hI_dvg1 : IntegrableOn (dvg (fieldF1 S Ap p r)) (side δ))
    (hdiv1 : ∫ y in side δ, dvg (fieldF1 S Ap p r) y = - S.bH Ap p r) :
    ∃ H' : ℝ, HasDerivAt (S.H Ap p) H' r ∧
      |r * H' - 7 * S.H Ap p r - S.E Ap p r / 3 - S.bH Ap p r| ≤ (4 * K ^ 3) * r * S.H Ap p r := by
  have hdH0 := hasDerivAt_weighted δ Ap⁻¹ p (fun y => S.gam Ap p y * S.v y ^ 2) r r₁ 0 d.hr d.hr_lt
    (continuous_rho Ap⁻¹ p) hi.hI_cap_H d.hrho0
  set H' : ℝ := 4 * r * ∫ y in side δ, wt Ap⁻¹ p r y * S.gam Ap p y * S.v y ^ 2
  have hH_fn : (fun r' => ∫ y in side δ, wt Ap⁻¹ p r' y ^ (0 + 2) *
      (S.gam Ap p y * S.v y ^ 2)) = S.H Ap p := by
    funext r'
    unfold OneSided.H
    congr 1; funext y; ring
  rw [hH_fn] at hdH0
  have hdH : HasDerivAt (S.H Ap p) H' r := by
    convert hdH0 using 1
    dsimp only [H']
    push_cast
    rw [show (2 : ℝ) * (0 + 2) * r = 4 * r by ring]
    exact congrArg (fun x => 4 * r * x)
      (integral_congr_ae (Filter.Eventually.of_forall fun y => by
        simp only [zero_add, pow_one]; ring))
  refine ⟨H', hdH, ?_⟩
  have hrH' : r * H' = 4 * S.H Ap p r +
      4 * ∫ y in side δ, wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2 := by
    have h1 : r * H' = ∫ y in side δ, 4 * (r ^ 2 * wt Ap⁻¹ p r y) * S.gam Ap p y * S.v y ^ 2 := by
      dsimp only [H']
      rw [← mul_assoc, show r * (4 * r) = 4 * r ^ 2 by ring, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    have h2 : (fun y => 4 * (r ^ 2 * wt Ap⁻¹ p r y) * S.gam Ap p y * S.v y ^ 2) =
        fun y => 4 * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) +
          4 * (wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2) := by
      funext y
      rw [sq_mul_wt]
      ring
    rw [h1, h2, integral_add (hi.hI_H.const_mul 4) (hi.hI_wρH.const_mul 4),
      integral_const_mul, integral_const_mul]
    rfl
  set err1 : E3 → ℝ := fun y => dvg (fieldF1 S Ap p r) y -
    ((3 * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) +
      2 * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y)) -
      4 * (wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2))
  have hI_err1 : IntegrableOn err1 (side δ) :=
    hI_dvg1.sub (((hi.hI_H.const_mul 3).add (hi.hI_E.const_mul 2)).sub (hi.hI_wρH.const_mul 4))
  have herr1_int : ∫ y in side δ, err1 y =
      r * H' - 7 * S.H Ap p r - S.E Ap p r / 3 - S.bH Ap p r := by
    have h3H : IntegrableOn (fun y => 3 * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2))
        (side δ) := hi.hI_H.const_mul 3
    have h2E : IntegrableOn (fun y => 2 * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y))
        (side δ) := hi.hI_E.const_mul 2
    have h4w : IntegrableOn (fun y => 4 * (wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2))
        (side δ) := hi.hI_wρH.const_mul 4
    have h32 : IntegrableOn (fun y =>
        3 * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) +
          2 * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y)) (side δ) := h3H.add h2E
    have h324 : IntegrableOn (fun y =>
        3 * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) +
          2 * (wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y) -
          4 * (wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2)) (side δ) := h32.sub h4w
    dsimp only [err1]
    rw [integral_sub hI_dvg1 h324, integral_sub h32 h4w, integral_add h3H h2E,
      integral_const_mul, integral_const_mul, integral_const_mul, hdiv1]
    have hH_def : ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2 = S.H Ap p r := rfl
    have hE_def : 6 * ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y = S.E Ap p r := rfl
    linarith only [hrH', hH_def, hE_def]
  rw [← herr1_int]
  have hF1_zero : ∀ y, r ^ 2 < rho Ap⁻¹ p y → fieldF1 S Ap p r y = 0 := fun y hy => by
    simp [fieldF1, wt_eq_zero_of_lt hy]
  have hbound_d : |∫ y in side δ, err1 y| ≤
      ∫ y in side δ, (4 * K ^ 3 * r) * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) := by
    refine abs_integral_le_of_ae_abs_le hI_err1 (hi.hI_H.const_mul (4 * K ^ 3 * r)) ?_
    filter_upwards [ae_side_ne δ p] with y ⟨hyδ, hyp⟩
    by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
    · have hle1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := hle.trans d.hr2_lt_r12.le
      have hyB' : y ∈ capB δ r₁ Ap p \ {p} := ⟨⟨hle1, hyδ.le⟩, Set.mem_singleton_iff.not.mpr hyp⟩
      have hgp := d.hgam_props y hyB'
      have hK1g : 1 ≤ K * S.gam Ap p y := d.hKgam_ge1 hyB'
      have hnorm1 : ‖y - p‖ ≤ 1 := d.hnorm_le1 y hle1
      have hnormKr : ‖y - p‖ ≤ K * r := d.hnorm_le_Kr y hle
      have h1 := (d.hf1 y (d.hU y hle1 hyδ.le) hyδ hyp hnorm1).2
      have hKpos := d.hK_pos
      have hrpos := d.hr
      calc |err1 y|
          = |(dvg (fieldF1 S Ap p r) y - (3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 +
              2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
              4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2)) -
              3 * (S.gam Ap p y - 1) * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2| := by
            dsimp only [err1]; congr 1; ring
        _ ≤ |dvg (fieldF1 S Ap p r) y - (3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 +
              2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
              4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2)| +
              |3 * (S.gam Ap p y - 1) * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2| := abs_sub _ _
        _ ≤ K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 +
              3 * (K * ‖y - p‖) * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 := by
            refine add_le_add h1 ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
              abs_of_nonneg (sq_nonneg (wt Ap⁻¹ p r y)), abs_of_nonneg (sq_nonneg (S.v y))]
            have ha : 3 * |S.gam Ap p y - 1| ≤ 3 * (K * ‖y - p‖) := by linarith only [hgp.2.2.1]
            have hb : 3 * |S.gam Ap p y - 1| * wt Ap⁻¹ p r y ^ 2 ≤
                3 * (K * ‖y - p‖) * wt Ap⁻¹ p r y ^ 2 :=
              mul_le_mul_of_nonneg_right ha (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        _ = 4 * K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 := by ring
        _ ≤ 4 * K * (K * r) * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 := by
            have ha : 4 * K * ‖y - p‖ ≤ 4 * K * (K * r) :=
              mul_le_mul_of_nonneg_left hnormKr (by positivity)
            have hb : 4 * K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 ≤
                4 * K * (K * r) * wt Ap⁻¹ p r y ^ 2 :=
              mul_le_mul_of_nonneg_right ha (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        _ = (4 * K ^ 2 * r * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) * 1 := by ring
        _ ≤ (4 * K ^ 2 * r * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) * (K * S.gam Ap p y) :=
            mul_le_mul_of_nonneg_left hK1g (by positivity)
        _ = (4 * K ^ 3 * r) * (wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) := by ring
    · push_neg at hle
      have hdvg0 := (differentiableAt_and_dvg_eq_zero_of_eventually_zero
        (eventuallyEq_zero_of_lt_rho hF1_zero hle)).2
      simp [err1, hdvg0, wt_eq_zero_of_lt hle]
  rw [integral_const_mul] at hbound_d
  have hH_def : ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2 = S.H Ap p r := rfl
  rwa [hH_def] at hbound_d

private lemma claim_e (d : OneCenterData S p Ap K r₁ r) (b : OneCenterBounds S p Ap r₁)
    (hi : OneCenterInt S p Ap r₁ r)
    (hI_dvg3 : IntegrableOn (dvg (fieldF3 S Ap p r)) (side δ))
    (hdiv3 : ∫ y in side δ, dvg (fieldF3 S Ap p r) y = - S.bD Ap p r) :
    ∃ D' : ℝ, HasDerivAt (S.D Ap p) D' r ∧
      7 * S.D Ap p r + 12 * S.Q Ap p r + S.bD Ap p r -
        K ^ 3 * r * (S.D Ap p r + S.H Ap p r) ≤ r * D' := by
  have hdD0 := hasDerivAt_weighted δ Ap⁻¹ p S.en r r₁ 1 d.hr d.hr_lt
    (continuous_rho Ap⁻¹ p) hi.hI_cap_D d.hrho0
  set D' : ℝ := 6 * r * ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.en y
  have hD_fn : (fun r' => ∫ y in side δ, wt Ap⁻¹ p r' y ^ (1 + 2) * S.en y) = S.D Ap p := rfl
  rw [hD_fn] at hdD0
  have hdD : HasDerivAt (S.D Ap p) D' r := by
    convert hdD0 using 1
    dsimp only [D']
    push_cast
    exact congrArg (fun c => c * ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.en y) (by ring)
  refine ⟨D', hdD, ?_⟩
  have hrD' : r * D' = 6 * S.D Ap p r +
      6 * ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y * S.en y := by
    have h1 : r * D' = ∫ y in side δ, 6 * (r ^ 2 * wt Ap⁻¹ p r y ^ 2) * S.en y := by
      dsimp only [D']
      rw [← mul_assoc, show r * (6 * r) = 6 * r ^ 2 by ring, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    have h2 : (fun y => 6 * (r ^ 2 * wt Ap⁻¹ p r y ^ 2) * S.en y) =
        fun y => 6 * (wt Ap⁻¹ p r y ^ 3 * S.en y) +
          6 * (wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y * S.en y) := by
      funext y
      rw [sq_mul_wt_sq]
      ring
    rw [h1, h2, integral_add (hi.hI_D.const_mul 6) (hi.hI_w2ρD.const_mul 6),
      integral_const_mul, integral_const_mul]
    rfl
  set err3 : E3 → ℝ := fun y => dvg (fieldF3 S Ap p r) y -
    ((wt Ap⁻¹ p r y ^ 3 * S.en y - 6 * (wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y * S.en y)) +
      12 * (wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y)))
  have hI_err3 : IntegrableOn err3 (side δ) :=
    hI_dvg3.sub ((hi.hI_D.sub (hi.hI_w2ρD.const_mul 6)).add (hi.hI_Q.const_mul 12))
  have herr3_int : ∫ y in side δ, err3 y =
      r * D' - (7 * S.D Ap p r + 12 * S.Q Ap p r + S.bD Ap p r) := by
    have h6w : IntegrableOn (fun y => 6 * (wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y * S.en y))
        (side δ) := hi.hI_w2ρD.const_mul 6
    have h12Q : IntegrableOn (fun y => 12 * (wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y)))
        (side δ) := hi.hI_Q.const_mul 12
    have hDw : IntegrableOn (fun y =>
        wt Ap⁻¹ p r y ^ 3 * S.en y - 6 * (wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y * S.en y))
        (side δ) := hi.hI_D.sub h6w
    have hDwQ : IntegrableOn (fun y =>
        wt Ap⁻¹ p r y ^ 3 * S.en y - 6 * (wt Ap⁻¹ p r y ^ 2 * rho Ap⁻¹ p y * S.en y) +
          12 * (wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y))) (side δ) := hDw.add h12Q
    dsimp only [err3]
    rw [integral_sub hI_dvg3 hDwQ, integral_add hDw h12Q, integral_sub hi.hI_D h6w,
      integral_const_mul, integral_const_mul, hdiv3]
    have hD_def : ∫ y in side δ, wt Ap⁻¹ p r y ^ 3 * S.en y = S.D Ap p r := rfl
    have hQ_def : ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y) =
        S.Q Ap p r := rfl
    linarith only [hrD', hD_def, hQ_def]
  have hF3_zero : ∀ y, r ^ 2 < rho Ap⁻¹ p y → fieldF3 S Ap p r y = 0 := fun y hy => by
    simp [fieldF3, wt_eq_zero_of_lt hy]
  have hbound_e : |∫ y in side δ, err3 y| ≤
      ∫ y in side δ, (K ^ 3 * r) *
        (wt Ap⁻¹ p r y ^ 3 * S.en y + wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) := by
    refine abs_integral_le_of_ae_abs_le hI_err3 ((hi.hI_D.add hi.hI_H).const_mul (K ^ 3 * r)) ?_
    filter_upwards [ae_side_ne δ p] with y ⟨hyδ, hyp⟩
    by_cases hle : rho Ap⁻¹ p y ≤ r ^ 2
    · have hle1 : rho Ap⁻¹ p y ≤ r₁ ^ 2 := hle.trans d.hr2_lt_r12.le
      have hyB : y ∈ capB δ r₁ Ap p := ⟨hle1, hyδ.le⟩
      have hyB' : y ∈ capB δ r₁ Ap p \ {p} := ⟨hyB, Set.mem_singleton_iff.not.mpr hyp⟩
      have hen0 : 0 ≤ S.en y := b.hen_nonneg y hyB
      have hK1g : 1 ≤ K * S.gam Ap p y := d.hKgam_ge1 hyB'
      have hnorm1 : ‖y - p‖ ≤ 1 := d.hnorm_le1 y hle1
      have hnormKr : ‖y - p‖ ≤ K * r := d.hnorm_le_Kr y hle
      have h3 := (d.hf3 y (d.hU y hle1 hyδ.le) hyδ hyp hnorm1).2
      have h3_eq : err3 y = dvg (fieldF3 S Ap p r) y - (wt Ap⁻¹ p r y ^ 3 * S.en y -
          6 * wt Ap⁻¹ p r y ^ 2 * (rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y)) := by
        dsimp only [err3]
        rw [mul_div_assoc]
        ring
      rw [h3_eq]
      have hK23 : K ^ 2 ≤ K ^ 3 := by nlinarith only [d.hK1, sq_nonneg K]
      have hw32 : wt Ap⁻¹ p r y ^ 3 ≤ wt Ap⁻¹ p r y ^ 2 := cube_le_sq_of_mem (d.hw_le1 y)
      have hKpos := d.hK_pos
      have hrpos := d.hr
      calc |dvg (fieldF3 S Ap p r) y - (wt Ap⁻¹ p r y ^ 3 * S.en y - 6 * wt Ap⁻¹ p r y ^ 2 *
            (rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y))|
          ≤ K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2) := h3
        _ ≤ K * (K * r) * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2) := by
            have ha : K * ‖y - p‖ ≤ K * (K * r) := mul_le_mul_of_nonneg_left hnormKr hKpos.le
            have hb : K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 ≤ K * (K * r) * wt Ap⁻¹ p r y ^ 3 :=
              mul_le_mul_of_nonneg_right ha (pow_nonneg (wt_nonneg _ _ _ _) 3)
            exact mul_le_mul_of_nonneg_right hb (add_nonneg hen0 (sq_nonneg _))
        _ = K ^ 2 * r * (wt Ap⁻¹ p r y ^ 3 * S.en y) +
              K ^ 2 * r * wt Ap⁻¹ p r y ^ 3 * S.v y ^ 2 := by ring
        _ ≤ K ^ 3 * r * (wt Ap⁻¹ p r y ^ 3 * S.en y) +
              K ^ 2 * r * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 * (K * S.gam Ap p y) := by
            have h1 : K ^ 2 * r * (wt Ap⁻¹ p r y ^ 3 * S.en y) ≤
                K ^ 3 * r * (wt Ap⁻¹ p r y ^ 3 * S.en y) := by
              have ha : K ^ 2 * r ≤ K ^ 3 * r := mul_le_mul_of_nonneg_right hK23 hrpos.le
              exact mul_le_mul_of_nonneg_right ha (mul_nonneg (pow_nonneg (wt_nonneg _ _ _ _) 3) hen0)
            have h2 : K ^ 2 * r * wt Ap⁻¹ p r y ^ 3 * S.v y ^ 2 ≤
                K ^ 2 * r * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 * (K * S.gam Ap p y) := by
              calc K ^ 2 * r * wt Ap⁻¹ p r y ^ 3 * S.v y ^ 2
                  ≤ K ^ 2 * r * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 := by
                    have ha : K ^ 2 * r * wt Ap⁻¹ p r y ^ 3 ≤ K ^ 2 * r * wt Ap⁻¹ p r y ^ 2 :=
                      mul_le_mul_of_nonneg_left hw32 (by positivity)
                    exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
                _ = (K ^ 2 * r * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) * 1 := by ring
                _ ≤ (K ^ 2 * r * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) * (K * S.gam Ap p y) :=
                    mul_le_mul_of_nonneg_left hK1g (by positivity)
            exact add_le_add h1 h2
        _ = (K ^ 3 * r) * (wt Ap⁻¹ p r y ^ 3 * S.en y +
              wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2) := by ring
    · push_neg at hle
      have hdvg0 := (differentiableAt_and_dvg_eq_zero_of_eventually_zero
        (eventuallyEq_zero_of_lt_rho hF3_zero hle)).2
      simp [err3, hdvg0, wt_eq_zero_of_lt hle]
  rw [herr3_int, integral_const_mul, integral_add hi.hI_D hi.hI_H] at hbound_e
  have hD_def : ∫ y in side δ, wt Ap⁻¹ p r y ^ 3 * S.en y = S.D Ap p r := rfl
  have hH_def : ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2 = S.H Ap p r := rfl
  rw [hD_def, hH_def] at hbound_e
  have hlo := (abs_le.1 hbound_e).1
  linarith only [hlo]

end OneCenterData

/-- The identities for one center. `C` depends only on the ellipticity and Lipschitz bounds. -/
theorem one_center {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (δ : ℝ) (U : Set E3) (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3), Center S p Ap →
      ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r₀ →
        (∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → δ ≤ y 2 → y ∈ U) →
        ∀ r : ℝ, 0 < r → r < r₁ →
          0 ≤ S.H Ap p r ∧ 0 ≤ S.D Ap p r ∧ 0 ≤ S.Q Ap p r ∧
          S.E Ap p r ^ 2 ≤ 36 * S.H Ap p r * S.Q Ap p r ∧
          |S.E Ap p r - S.D Ap p r - S.bE Ap p r| ≤ C * r ^ 2 * S.H Ap p r ∧
          (∃ H' : ℝ, HasDerivAt (S.H Ap p) H' r ∧
            |r * H' - 7 * S.H Ap p r - S.E Ap p r / 3 - S.bH Ap p r| ≤ C * r * S.H Ap p r) ∧
          (∃ D' : ℝ, HasDerivAt (S.D Ap p) D' r ∧
            7 * S.D Ap p r + 12 * S.Q Ap p r + S.bD Ap p r -
              C * r * (S.D Ap p r + S.H Ap p r) ≤ r * D') := by
  obtain ⟨Kb, hKb1, hcb⟩ := center_bounds hlam hLam hC₀
  obtain ⟨K1, hK1_pos, hf1⟩ := field_one hlam hLam hC₀
  obtain ⟨K3, hK3_pos, hf3⟩ := field_three hlam hLam hC₀
  set K : ℝ := max Kb (max K1 K3)
  have hKb_le : Kb ≤ K := le_max_left _ _
  have hK1_le : K1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3_le : K3 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK1 : 1 ≤ K := hKb1.trans hKb_le
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hKb_pos : 0 < Kb := lt_of_lt_of_le zero_lt_one hKb1
  set C : ℝ := max (C₀ * K) (4 * K ^ 3)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hCK_le : C₀ * K ≤ C := le_max_left _ _
  have h4K3_le : 4 * K ^ 3 ≤ C := le_max_right _ _
  have hK3_leC : K ^ 3 ≤ C :=
    (by linarith only [pow_nonneg hK_pos.le 3] : K ^ 3 ≤ 4 * K ^ 3).trans h4K3_le
  refine ⟨C, 1 / K, hC_pos, div_pos one_pos hK_pos, div_le_one_of_le₀ hK1 hK_pos.le, ?_⟩
  intro δ U S p Ap hS r₁ hr₁ hr₁_le hU r hr hr_lt
  obtain ⟨_, _, _, _, hrho_b, _, hgam_b⟩ := hcb δ U S p Ap hS
  have hrho0 : ∀ y, 0 ≤ rho Ap⁻¹ p y := fun y => by
    have h := (hrho_b y).1
    have hsq := sq_nonneg ‖y - p‖
    nlinarith only [h, hsq, hKb1]
  have hrho_pos : ∀ y, y ≠ p → 0 < rho Ap⁻¹ p y := fun y hyp => by
    have h := (hrho_b y).1
    have hsq : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hyp))
    nlinarith only [h, hsq, hKb1]
  have hnorm_le1 : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → ‖y - p‖ ≤ 1 := fun y hy => by
    have h1 : ‖y - p‖ ^ 2 ≤ K * rho Ap⁻¹ p y :=
      (hrho_b y).1.trans (mul_le_mul_of_nonneg_right hKb_le (hrho0 y))
    have h2 : K * rho Ap⁻¹ p y ≤ K * r₁ ^ 2 := mul_le_mul_of_nonneg_left hy hK_pos.le
    have h3 : r₁ ^ 2 ≤ (1 / K) ^ 2 := by
      have hpos : 0 < 1 / K := div_pos one_pos hK_pos
      nlinarith only [hr₁, hr₁_le, hpos]
    have h4 : K * (1 / K) ^ 2 = 1 / K := by
      rw [one_div, sq, ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
    have h5 : 1 / K ≤ 1 := div_le_one_of_le₀ hK1 hK_pos.le
    have hsq : ‖y - p‖ ^ 2 ≤ 1 := by nlinarith only [h1, h2, h3, h4, h5, hK_pos]
    nlinarith only [hsq, norm_nonneg (y - p)]
  have hnorm_le_Kr : ∀ y, rho Ap⁻¹ p y ≤ r ^ 2 → ‖y - p‖ ≤ K * r := fun y hy => by
    have h1 : ‖y - p‖ ^ 2 ≤ K * rho Ap⁻¹ p y :=
      (hrho_b y).1.trans (mul_le_mul_of_nonneg_right hKb_le (hrho0 y))
    have h2 : K * rho Ap⁻¹ p y ≤ K * r ^ 2 := mul_le_mul_of_nonneg_left hy hK_pos.le
    have hK2 : K ≤ K ^ 2 := by nlinarith only [hK1]
    have h3 : K * r ^ 2 ≤ (K * r) ^ 2 := by
      calc K * r ^ 2 ≤ K ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg r)
        _ = (K * r) ^ 2 := by ring
    have hsq : ‖y - p‖ ^ 2 ≤ (K * r) ^ 2 := h1.trans (h2.trans h3)
    have hKr0 : 0 ≤ K * r := mul_nonneg hK_pos.le hr.le
    nlinarith only [hsq, norm_nonneg (y - p), hKr0]
  have hgam_props : ∀ y ∈ capB δ r₁ Ap p \ {p},
      K⁻¹ ≤ S.gam Ap p y ∧ S.gam Ap p y ≤ K ∧ |S.gam Ap p y - 1| ≤ K * ‖y - p‖ ∧
        ‖S.X Ap p y‖ ≤ K * ‖y - p‖ := by
    intro y ⟨hyB, hyp⟩
    have hyp' : y ≠ p := Set.mem_singleton_iff.not.mp hyp
    obtain ⟨hlo, hhi, hdiff, hX, _⟩ := hgam_b y (hU y hyB.1 hyB.2) hyB.2 hyp'
    have hinv : K⁻¹ ≤ Kb⁻¹ := by
      have h1 : Kb * K⁻¹ ≤ 1 := by
        calc Kb * K⁻¹ ≤ K * K⁻¹ := mul_le_mul_of_nonneg_right hKb_le (inv_pos.2 hK_pos).le
          _ = 1 := mul_inv_cancel₀ hK_pos.ne'
      calc K⁻¹ = (Kb * Kb⁻¹) * K⁻¹ := by rw [mul_inv_cancel₀ hKb_pos.ne', one_mul]
        _ = Kb⁻¹ * (Kb * K⁻¹) := by ring
        _ ≤ Kb⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hKb_pos).le
        _ = Kb⁻¹ := mul_one _
    refine ⟨hinv.trans hlo, hhi.trans hKb_le,
      hdiff.trans (mul_le_mul_of_nonneg_right hKb_le (norm_nonneg _)),
      hX.trans (mul_le_mul_of_nonneg_right hKb_le (norm_nonneg _))⟩
  have hf1' : ∀ y ∈ U, δ < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
      DifferentiableAt ℝ (fieldF1 S Ap p r) y ∧
        |dvg (fieldF1 S Ap p r) y -
          (3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 + 2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
            4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2)| ≤
          K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 := by
    intro y hyU hyδ hyp hn1
    obtain ⟨hd, hbd⟩ := hf1 δ U S p Ap hS r hr y hyU hyδ hyp hn1
    refine ⟨hd, hbd.trans ?_⟩
    have h0 : 0 ≤ ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    calc K1 * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2
        = K1 * (‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) := by ring
      _ ≤ K * (‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) := mul_le_mul_of_nonneg_right hK1_le h0
      _ = K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 := by ring
  have hf3' : ∀ y ∈ U, δ < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
      DifferentiableAt ℝ (fieldF3 S Ap p r) y ∧
        |dvg (fieldF3 S Ap p r) y -
          (wt Ap⁻¹ p r y ^ 3 * S.en y - 6 * wt Ap⁻¹ p r y ^ 2 *
            (rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y))| ≤
          K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2) := by
    intro y hyU hyδ hyp hn1
    obtain ⟨hd, hbd⟩ := hf3 δ U S p Ap hS r hr y hyU hyδ hyp hn1
    refine ⟨hd, hbd.trans ?_⟩
    have hen0 : 0 ≤ S.en y := by
      have hlow := S.lower y hyU hyδ.le (S.g y)
      have hgg : 0 ≤ S.g y ⬝ᵥ S.g y :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg (S.g y i)
      exact (mul_nonneg hlam.le hgg).trans hlow
    have h0 : 0 ≤ ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (wt_nonneg _ _ _ _) 3))
        (add_nonneg hen0 (sq_nonneg _))
    calc K3 * ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2)
        = K3 * (‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2)) := by ring
      _ ≤ K * (‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2)) :=
          mul_le_mul_of_nonneg_right hK3_le h0
      _ = K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2) := by ring
  have d : OneCenterData S p Ap K r₁ r :=
    ⟨hlam, hC₀, hS, hK1, hr, hr_lt, hr₁_le, hU, hrho0, hrho_pos, hnorm_le1, hnorm_le_Kr,
      hgam_props, hf1', hf3'⟩
  obtain ⟨b⟩ := d.exists_bounds
  have hi := d.integrability b
  obtain ⟨hI_dvg1, hdiv1⟩ := d.div_F1 b
  obtain ⟨hI_dvg2, hdiv2⟩ := d.div_F2 b
  obtain ⟨hI_dvg3, hdiv3⟩ := d.div_F3 b
  obtain ⟨hH_nonneg, hD_nonneg, hQ_nonneg, hCS⟩ := d.nonneg_and_CS b hi
  have hc := d.claim_c hi hI_dvg2 hdiv2
  obtain ⟨H', hdH, hd_bd⟩ := d.claim_d hi hI_dvg1 hdiv1
  obtain ⟨D', hdD, he_bd⟩ := d.claim_e b hi hI_dvg3 hdiv3
  refine ⟨hH_nonneg, hD_nonneg, hQ_nonneg, hCS, ?_, ⟨H', hdH, ?_⟩, ⟨D', hdD, ?_⟩⟩
  · calc |S.E Ap p r - S.D Ap p r - S.bE Ap p r|
        ≤ (C₀ * K) * r ^ 2 * S.H Ap p r := hc
      _ = (C₀ * K) * (r ^ 2 * S.H Ap p r) := by ring
      _ ≤ C * (r ^ 2 * S.H Ap p r) :=
          mul_le_mul_of_nonneg_right hCK_le (mul_nonneg (sq_nonneg r) hH_nonneg)
      _ = C * r ^ 2 * S.H Ap p r := by ring
  · calc |r * H' - 7 * S.H Ap p r - S.E Ap p r / 3 - S.bH Ap p r|
        ≤ (4 * K ^ 3) * r * S.H Ap p r := hd_bd
      _ = (4 * K ^ 3) * (r * S.H Ap p r) := by ring
      _ ≤ C * (r * S.H Ap p r) :=
          mul_le_mul_of_nonneg_right h4K3_le (mul_nonneg hr.le hH_nonneg)
      _ = C * r * S.H Ap p r := by ring
  · have hmul : K ^ 3 * r * (S.D Ap p r + S.H Ap p r) ≤ C * r * (S.D Ap p r + S.H Ap p r) := by
      calc K ^ 3 * r * (S.D Ap p r + S.H Ap p r)
          = K ^ 3 * (r * (S.D Ap p r + S.H Ap p r)) := by ring
        _ ≤ C * (r * (S.D Ap p r + S.H Ap p r)) :=
            mul_le_mul_of_nonneg_right hK3_leC (mul_nonneg hr.le (add_nonneg hD_nonneg hH_nonneg))
        _ = C * r * (S.D Ap p r + S.H Ap p r) := by ring
    linarith only [he_bd, hmul]

end YauNodal.Boundary
