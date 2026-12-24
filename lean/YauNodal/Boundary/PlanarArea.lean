-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.ModelProps

/-!
# Heights and planar integrals
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

/-- `∫ W²` over the part `s > 0` of the planar ball with center `(x, s₀)` and radius `r`. -/
def area {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (x s₀ r : ℝ) : ℝ :=
  ∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s₀]‖ < r}, m.W z ^ 2

private lemma pt_0 (x s : ℝ) : pt x s 0 = x := rfl

private lemma pt_1 (x s : ℝ) : pt x s 1 = 0 := rfl

private lemma pt_2 (x s : ℝ) : pt x s 2 = s := rfl

private lemma proj_0 (y : E3) : proj y 0 = y 0 := rfl

private lemma proj_1 (y : E3) : proj y 1 = y 2 := rfl

private lemma vec2_0 (a b : ℝ) : (![a, b] : E2) 0 = a := rfl

private lemma vec2_1 (a b : ℝ) : (![a, b] : E2) 1 = b := rfl

private lemma succAbove_one_zero : (1 : Fin 3).succAbove 0 = 0 := by decide

private lemma succAbove_one_one : (1 : Fin 3).succAbove 1 = 2 := by decide

private lemma piFinSuccAbove_one_apply (y : E3) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1 y = (y 1, proj y) := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i
  · change y ((1 : Fin 3).succAbove 0) = (![y 0, y 2] : E2) 0
    rw [succAbove_one_zero]; rfl
  · change y ((1 : Fin 3).succAbove 1) = (![y 0, y 2] : E2) 1
    rw [succAbove_one_one]; rfl

private lemma vv_sq_eq {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.vv y ^ 2 = Real.exp (2 * m.k * y 1) * m.W (proj y) ^ 2 := by
  unfold vv
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show m.k * y 1 + m.k * y 1 = 2 * m.k * y 1 by ring]

private lemma isOpen_planarHalfBall (x s r : ℝ) :
    IsOpen {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r} :=
  (isOpen_lt continuous_const (continuous_apply (1 : Fin 2))).inter
    (isOpen_lt (continuous_sub_right (![x, s] : E2)).norm continuous_const)

private lemma halfBall_eq_preimage (x s r : ℝ) (hr : 0 < r) :
    {y : E3 | 0 < y 2 ∧ ‖y - pt x s‖ < r} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1) ⁻¹'
        (Ioo (-r) r ×ˢ {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r}) := by
  ext y
  rw [mem_preimage, piFinSuccAbove_one_apply, mem_prod, mem_Ioo]
  simp only [mem_setOf_eq, pi_norm_lt_iff hr, Pi.sub_apply, Real.norm_eq_abs]
  have h3 : (∀ i : Fin 3, |y i - pt x s i| < r) ↔
      |y 0 - x| < r ∧ |y 1| < r ∧ |y 2 - s| < r := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := h 0; rwa [pt_0] at this
      · have := h 1; rwa [pt_1, sub_zero] at this
      · have := h 2; rwa [pt_2] at this
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · change |y 0 - pt x s 0| < r; rwa [pt_0]
      · change |y 1 - pt x s 1| < r; rwa [pt_1, sub_zero]
      · change |y 2 - pt x s 2| < r; rwa [pt_2]
  have h2 : (∀ i : Fin 2, |proj y i - ![x, s] i| < r) ↔
      |y 0 - x| < r ∧ |y 2 - s| < r := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := h 0; rwa [proj_0, vec2_0] at this
      · have := h 1; rwa [proj_1, vec2_1] at this
    · rintro ⟨h0, h2⟩ i
      fin_cases i
      · change |proj y 0 - (![x, s] : E2) 0| < r; rwa [proj_0, vec2_0]
      · change |proj y 1 - (![x, s] : E2) 1| < r; rwa [proj_1, vec2_1]
  have h1 : |y 1| < r ↔ -r < y 1 ∧ y 1 < r := abs_lt
  rw [h3, h2, proj_1, h1]
  tauto

private lemma mass_eq_mul_area {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    (x s r : ℝ) (hr : 0 < r) :
    m.mass 0 x s r = (∫ t in Ioo (-r) r, Real.exp (2 * m.k * t)) * m.area x s r := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  let B : Set E2 := {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r}
  let f : ℝ → ℝ := fun t => Real.exp (2 * m.k * t)
  let g : E2 → ℝ := fun z => m.W z ^ 2
  have hS_meas : MeasurableSet (Ioo (-r) r ×ˢ B) :=
    measurableSet_Ioo.prod (isOpen_planarHalfBall x s r).measurableSet
  have hpre : {y : E3 | 0 < y 2 ∧ ‖y - pt x s‖ < r} = e ⁻¹' (Ioo (-r) r ×ˢ B) :=
    halfBall_eq_preimage x s r hr
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  unfold mass area
  rw [hpre]
  have hvv : (fun y : E3 => m.vv y ^ 2) = (fun y : E3 => f (e y).1 * g (e y).2) := by
    ext y
    rw [vv_sq_eq, piFinSuccAbove_one_apply]
  rw [hvv]
  have hpre_meas : MeasurableSet (e ⁻¹' (Ioo (-r) r ×ˢ B)) := e.measurable hS_meas
  rw [← integral_indicator hpre_meas]
  have hind :
      (fun y : E3 => (e ⁻¹' (Ioo (-r) r ×ˢ B)).indicator (fun y => f (e y).1 * g (e y).2) y) =
        fun y : E3 => (Ioo (-r) r ×ˢ B).indicator (fun p : ℝ × E2 => f p.1 * g p.2) (e y) := by
    ext y
    by_cases hy : e y ∈ Ioo (-r) r ×ˢ B <;> simp [Set.indicator, hy]
  rw [hind]
  have hmap :
      ∫ y : E3, (Ioo (-r) r ×ˢ B).indicator (fun p : ℝ × E2 => f p.1 * g p.2) (e y) =
        ∫ p : ℝ × E2, (Ioo (-r) r ×ˢ B).indicator (fun p : ℝ × E2 => f p.1 * g p.2) p := by
    rw [← hmp.map_eq, e.measurableEmbedding.integral_map]
  rw [hmap, integral_indicator hS_meas]
  change ∫ p in Ioo (-r) r ×ˢ B, f p.1 * g p.2 ∂((volume : Measure ℝ).prod (volume : Measure E2)) =
    (∫ t in Ioo (-r) r, f t) * ∫ z in B, g z
  rw [setIntegral_prod_mul]

/-- The integral in the direction `t` only gives a factor. -/
theorem mass_area {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (x s r : ℝ) (hr : 0 < r) :
    2 * r * Real.exp (-(2 * m.k * r)) * m.area x s r ≤ m.mass 0 x s r ∧
      m.mass 0 x s r ≤ 2 * r * Real.exp (2 * m.k * r) * m.area x s r := by
  rw [mass_eq_mul_area m x s r hr]
  have harea : 0 ≤ m.area x s r := integral_nonneg fun z => sq_nonneg (m.W z)
  have hvol : (volume (Ioo (-r) r)).toReal = 2 * r := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hconst (c : ℝ) : ∫ _ in Ioo (-r) r, c = 2 * r * c := by
    rw [setIntegral_const, smul_eq_mul]
    change (volume (Ioo (-r) r)).toReal * c = 2 * r * c
    rw [hvol]
  have hInt_const (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioo (-r) r) :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ => c) (Icc (-r) r)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hInt_exp : IntegrableOn (fun t : ℝ => Real.exp (2 * m.k * t)) (Ioo (-r) r) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn :
      ContinuousOn (fun t : ℝ => Real.exp (2 * m.k * t)) (Icc (-r) r)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hlo : 2 * r * Real.exp (-(2 * m.k * r)) ≤ ∫ t in Ioo (-r) r, Real.exp (2 * m.k * t) := by
    rw [← hconst (Real.exp (-(2 * m.k * r)))]
    refine setIntegral_mono_on (hInt_const _) hInt_exp measurableSet_Ioo fun t ht => ?_
    exact Real.exp_le_exp.mpr (by nlinarith [ht.1, m.k_nonneg])
  have hhi : ∫ t in Ioo (-r) r, Real.exp (2 * m.k * t) ≤ 2 * r * Real.exp (2 * m.k * r) := by
    rw [← hconst (Real.exp (2 * m.k * r))]
    refine setIntegral_mono_on hInt_exp (hInt_const _) measurableSet_Ioo fun t ht => ?_
    exact Real.exp_le_exp.mpr (by nlinarith [ht.2, m.k_nonneg])
  exact ⟨mul_le_mul_of_nonneg_right hlo harea, mul_le_mul_of_nonneg_right hhi harea⟩

private lemma area_mono {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {x s r₁ r₂ : ℝ} (hr₁₂ : r₁ ≤ r₂)
    (hxR : |x| + r₂ < R) (hsR : s + r₂ < R) :
    m.area x s r₁ ≤ m.area x s r₂ := by
  let B₁ : Set E2 := {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r₁}
  let B₂ : Set E2 := {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r₂}
  let C : Set E2 := Metric.closedBall (![x, s] : E2) r₂ ∩ {z : E2 | 0 ≤ z 1}
  have hB₁₂ : B₁ ⊆ B₂ := fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 hr₁₂⟩
  have hB₂C : B₂ ⊆ C := fun z hz =>
    ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt hz.2, le_of_lt hz.1⟩
  have hC_sub : C ⊆ box R ∩ {z : E2 | 0 ≤ z 1} := by
    intro z hz
    have hle : ‖z - ![x, s]‖ ≤ r₂ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz.1
    refine ⟨⟨?_, ?_⟩, hz.2⟩
    · have h0 : |z 0 - x| ≤ r₂ := by
        have := norm_le_pi_norm (z - ![x, s]) (0 : Fin 2)
        rw [Pi.sub_apply, vec2_0, Real.norm_eq_abs] at this
        exact this.trans hle
      rw [abs_le] at h0
      rw [abs_lt]
      exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    · have h1 : |z 1 - s| ≤ r₂ := by
        have := norm_le_pi_norm (z - ![x, s]) (1 : Fin 2)
        rw [Pi.sub_apply, vec2_1, Real.norm_eq_abs] at this
        exact this.trans hle
      rw [abs_le] at h1
      rw [abs_of_nonneg hz.2]
      linarith
  have hC_compact : IsCompact C :=
    (isCompact_closedBall (![x, s] : E2) r₂).inter_right
      (isClosed_le continuous_const (continuous_apply (1 : Fin 2)))
  have hW2_cont : ContinuousOn (fun z => m.W z ^ 2) C :=
    (m.cont_W.pow 2).mono hC_sub
  have hInt₂ : IntegrableOn (fun z => m.W z ^ 2) B₂ :=
    (hW2_cont.integrableOn_compact hC_compact).mono_set hB₂C
  have hInt₁ : IntegrableOn (fun z => m.W z ^ 2) B₁ := hInt₂.mono_set hB₁₂
  have hB₁_meas : MeasurableSet B₁ := (isOpen_planarHalfBall x s r₁).measurableSet
  have hB₂_meas : MeasurableSet B₂ := (isOpen_planarHalfBall x s r₂).measurableSet
  unfold area
  rw [← integral_indicator hB₁_meas, ← integral_indicator hB₂_meas]
  refine integral_mono ((integrable_indicator_iff hB₁_meas).mpr hInt₁)
    ((integrable_indicator_iff hB₂_meas).mpr hInt₂) fun z => ?_
  by_cases h1 : z ∈ B₁
  · simp [Set.indicator, h1, hB₁₂ h1]
  · by_cases h2 : z ∈ B₂ <;> simp [Set.indicator, h1, h2, sq_nonneg]

/-- Heights are comparable with planar integrals. -/
theorem ht_area (hlam : 0 < lam) (hLam : lam ≤ Lam) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ K r₀ : ℝ, 1 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (R : ℝ) (m : HalfModel R lam Lam C₀) (x s r : ℝ), 0 ≤ s → 0 < r → r ≤ r₀ →
        |x| + K * r < R → s + K * r < R →
          K⁻¹ * r ^ 5 * Real.exp (-(K * m.k * r)) * m.area x s (r / K) ≤ m.ht x s r ∧
          m.ht x s r ≤ K * r ^ 5 * Real.exp (K * m.k * r) * m.area x s (K * r) := by
  obtain ⟨K₀, r₀, hK₀, hr₀_pos, hr₀_le, hht⟩ := ht_mass hlam hLam hC₀
  refine ⟨2 * K₀ ^ 2, r₀, by nlinarith, hr₀_pos, hr₀_le, ?_⟩
  intro R m x s r hs hr hr_le hxR hsR
  set K : ℝ := 2 * K₀ ^ 2
  have hK₀_pos : 0 < K₀ := by linarith
  have hK₀sq : 1 ≤ K₀ ^ 2 := by nlinarith
  have hK₀cu : 1 ≤ K₀ ^ 2 * K₀ := by nlinarith
  have hK_ge1 : 1 ≤ K := by dsimp [K]; nlinarith
  have hK_pos : 0 < K := by linarith
  have hK₀_le_K : K₀ ≤ K := by dsimp [K]; nlinarith
  have hK₀r_le_Kr : K₀ * r ≤ K * r := mul_le_mul_of_nonneg_right hK₀_le_K (le_of_lt hr)
  have hxR₀ : |x| + K₀ * r < R := by linarith
  have hsR₀ : s + K₀ * r < R := by linarith
  obtain ⟨hlo_mass, hhi_mass, _⟩ := hht R m x s r hs hr hr_le hxR₀ hsR₀
  have hr_div_K₀_pos : 0 < r / K₀ := div_pos hr hK₀_pos
  have hK₀r_pos : 0 < K₀ * r := mul_pos hK₀_pos hr
  have hmass_lo := (mass_area m x s (r / K₀) hr_div_K₀_pos).1
  have hmass_hi := (mass_area m x s (K₀ * r) hK₀r_pos).2
  have harea_nonneg (ρ : ℝ) : 0 ≤ m.area x s ρ :=
    integral_nonneg fun z => sq_nonneg (m.W z)
  constructor
  · have hr_div_le : r / K ≤ r / K₀ := by
      rw [div_le_div_iff₀ hK_pos hK₀_pos]
      nlinarith
    have hr_div_le_mul : r / K₀ ≤ K₀ * r := by
      rw [div_le_iff₀ hK₀_pos]
      have hmul : r * 1 ≤ r * K₀ ^ 2 := mul_le_mul_of_nonneg_left hK₀sq (le_of_lt hr)
      have heq : r * K₀ ^ 2 = K₀ * r * K₀ := by ring
      linarith
    have hxR_div : |x| + r / K₀ < R := by linarith
    have hsR_div : s + r / K₀ < R := by linarith
    have harea_le : m.area x s (r / K) ≤ m.area x s (r / K₀) :=
      area_mono m hr_div_le hxR_div hsR_div
    have hexp_le : Real.exp (-(K * m.k * r)) ≤ Real.exp (-(2 * m.k * (r / K₀))) := by
      apply Real.exp_le_exp.mpr
      have h2K : 2 / K₀ ≤ K := by
        rw [div_le_iff₀ hK₀_pos]
        have heq : K * K₀ = 2 * (K₀ ^ 2 * K₀) := by dsimp [K]; ring
        linarith
      have hmul : (2 / K₀) * (m.k * r) ≤ K * (m.k * r) :=
        mul_le_mul_of_nonneg_right h2K (mul_nonneg m.k_nonneg (le_of_lt hr))
      have heq1 : 2 * m.k * (r / K₀) = (2 / K₀) * (m.k * r) := by ring
      have heq2 : K * m.k * r = K * (m.k * r) := by ring
      linarith
    have hcoeff_le : K⁻¹ ≤ 2 / K₀ ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hK_pos (sq_pos_of_pos hK₀_pos)]
      dsimp [K]
      nlinarith
    have hstep1 :
        K⁻¹ * r ^ 5 * Real.exp (-(K * m.k * r)) * m.area x s (r / K) ≤
          (2 / K₀ ^ 2) * r ^ 5 * Real.exp (-(2 * m.k * (r / K₀))) * m.area x s (r / K₀) := by
      have h1 : K⁻¹ * r ^ 5 ≤ (2 / K₀ ^ 2) * r ^ 5 :=
        mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
      have h2 : K⁻¹ * r ^ 5 * Real.exp (-(K * m.k * r)) ≤
          (2 / K₀ ^ 2) * r ^ 5 * Real.exp (-(2 * m.k * (r / K₀))) :=
        mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
      exact mul_le_mul h2 harea_le (harea_nonneg _) (by positivity)
    have hstep2 :
        (2 / K₀ ^ 2) * r ^ 5 * Real.exp (-(2 * m.k * (r / K₀))) * m.area x s (r / K₀) =
          K₀⁻¹ * r ^ 4 * (2 * (r / K₀) * Real.exp (-(2 * m.k * (r / K₀))) * m.area x s (r / K₀)) := by
      have hcoeff : (2 / K₀ ^ 2) * r ^ 5 = K₀⁻¹ * r ^ 4 * (2 * (r / K₀)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, sq, _root_.mul_inv_rev]
        ring
      calc (2 / K₀ ^ 2) * r ^ 5 * Real.exp (-(2 * m.k * (r / K₀))) * m.area x s (r / K₀)
          = K₀⁻¹ * r ^ 4 * (2 * (r / K₀)) * Real.exp (-(2 * m.k * (r / K₀))) *
              m.area x s (r / K₀) := by rw [hcoeff]
        _ = K₀⁻¹ * r ^ 4 *
              (2 * (r / K₀) * Real.exp (-(2 * m.k * (r / K₀))) * m.area x s (r / K₀)) := by ring
    have hstep3 :
        K₀⁻¹ * r ^ 4 * (2 * (r / K₀) * Real.exp (-(2 * m.k * (r / K₀))) * m.area x s (r / K₀)) ≤
          K₀⁻¹ * r ^ 4 * m.mass 0 x s (r / K₀) :=
      mul_le_mul_of_nonneg_left hmass_lo (by positivity)
    exact hstep1.trans (hstep2.le.trans (hstep3.trans hlo_mass))
  · have harea_le : m.area x s (K₀ * r) ≤ m.area x s (K * r) :=
      area_mono m hK₀r_le_Kr hxR hsR
    have hexp_le : Real.exp (2 * m.k * (K₀ * r)) ≤ Real.exp (K * m.k * r) := by
      apply Real.exp_le_exp.mpr
      have h2K : 2 * K₀ ≤ K := by dsimp [K]; nlinarith
      have hmul : (2 * K₀) * (m.k * r) ≤ K * (m.k * r) :=
        mul_le_mul_of_nonneg_right h2K (mul_nonneg m.k_nonneg (le_of_lt hr))
      have heq1 : 2 * m.k * (K₀ * r) = (2 * K₀) * (m.k * r) := by ring
      have heq2 : K * m.k * r = K * (m.k * r) := by ring
      linarith
    have hstep1 :
        K₀ * r ^ 4 * m.mass 0 x s (K₀ * r) ≤
          K₀ * r ^ 4 * (2 * (K₀ * r) * Real.exp (2 * m.k * (K₀ * r)) * m.area x s (K₀ * r)) :=
      mul_le_mul_of_nonneg_left hmass_hi (by positivity)
    have hstep2 :
        K₀ * r ^ 4 * (2 * (K₀ * r) * Real.exp (2 * m.k * (K₀ * r)) * m.area x s (K₀ * r)) =
          K * r ^ 5 * Real.exp (2 * m.k * (K₀ * r)) * m.area x s (K₀ * r) := by
      dsimp [K]
      ring
    have hstep3 :
        K * r ^ 5 * Real.exp (2 * m.k * (K₀ * r)) * m.area x s (K₀ * r) ≤
          K * r ^ 5 * Real.exp (K * m.k * r) * m.area x s (K * r) := by
      have h1 : K * r ^ 5 * Real.exp (2 * m.k * (K₀ * r)) ≤
          K * r ^ 5 * Real.exp (K * m.k * r) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      exact mul_le_mul h1 harea_le (harea_nonneg _) (by positivity)
    exact hhi_mass.trans (hstep1.trans (hstep2.le.trans hstep3))

end YauNodal.Boundary.HalfModel
