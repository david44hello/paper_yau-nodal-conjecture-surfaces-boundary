-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.EngineDefs

/-!
# The divergence theorem on a half space, and the derivative of a weighted integral
-/

@[expose] public section


open MeasureTheory Set Matrix
open scoped Topology

noncomputable section

namespace YauNodal.Boundary

private lemma volume_plane_eq_zero (δ : ℝ) : volume {y : E3 | y 2 = δ} = 0 := by
  have heq : {y : E3 | y 2 = δ} =
      Set.univ.pi (fun i : Fin 3 => if i = 2 then {δ} else Set.univ) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i = 2
      · subst hi; simpa using h
      · simp [hi]
    · intro h
      simpa using h 2
  rw [heq]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) (by simp)

private lemma insertNth_two_eq_onPlane (δ : ℝ) (z : Fin 2 → ℝ) :
    (2 : Fin 3).insertNth δ z = onPlane δ z := by
  let f : E3 := (2 : Fin 3).insertNth δ z
  show f = onPlane δ z
  ext i
  fin_cases i
  · have h : (2 : Fin 3).succAbove 0 = 0 := by decide
    have h0 : f ((2 : Fin 3).succAbove 0) = z 0 := by
      dsimp only [f]
      rw [Fin.insertNth_apply_succAbove]
    rw [h] at h0
    simpa [onPlane] using h0
  · have h : (2 : Fin 3).succAbove 1 = 1 := by decide
    have h1 : f ((2 : Fin 3).succAbove 1) = z 1 := by
      dsimp only [f]
      rw [Fin.insertNth_apply_succAbove]
    rw [h] at h1
    simpa [onPlane] using h1
  · have h2 : f 2 = δ := by
      dsimp only [f]
      rw [Fin.insertNth_apply_same]
    simpa [onPlane] using h2

private lemma box_divergence {a b : E3} (hab : a ≤ b) {F : E3 → E3} {T : Set E3}
    (hT : T.Countable) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ y ∈ (Set.univ.pi fun i => Ioo (a i) (b i)) \ T, HasFDerivAt F (fderiv ℝ F y) y)
    (hi : IntegrableOn (dvg F) (Icc a b)) :
    ∫ y in Icc a b, dvg F y =
      ∑ i : Fin 3,
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) x) i) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) x) i) := by
  have hi' : IntegrableOn (fun y : E3 => ∑ i : Fin 3, fderiv ℝ F y (Pi.single i 1) i) (Icc a b) :=
    hi
  have h := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hab F (fderiv ℝ F)
    T hT hc hd (by convert hi' <;> simp)
  change (∫ y in Icc a b, ∑ i : Fin 3, fderiv ℝ F y (Pi.single i 1) i) = _
  convert h <;> simp

/-- Divergence theorem on a half space, for a field that is continuous up to the plane, vanishes
far away and is differentiable inside except at countably many points. -/
theorem half_space_divergence (δ : ℝ) (F : E3 → E3) (T : Set E3) (hT : T.Countable) (R : ℝ)
    (hc : ContinuousOn F {y | δ ≤ y 2})
    (hd : ∀ y, δ < y 2 → y ∉ T → DifferentiableAt ℝ F y)
    (h0 : ∀ y, δ ≤ y 2 → R ≤ ‖y‖ → F y = 0)
    (hi : IntegrableOn (dvg F) (side δ)) :
    ∫ y in side δ, dvg F y = - ∫ z : Fin 2 → ℝ, F (onPlane δ z) 2 := by
  let R' : ℝ := max R |δ| + 1
  have hRR' : R < R' := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hδR' : |δ| < R' := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hR'_pos : 0 < R' := lt_of_le_of_lt (abs_nonneg δ) hδR'
  have hδ_lt : δ < R' := lt_of_le_of_lt (le_abs_self δ) hδR'
  let a : E3 := ![-R', -R', δ]
  let b : E3 := ![R', R', R']
  have hab : a ≤ b := by
    intro i
    fin_cases i <;> simp [a, b] <;> linarith
  have hbox_sub : Icc a b ⊆ {y : E3 | δ ≤ y 2} := fun y hy => by
    simpa [a] using hy.1 2
  have hc_box : ContinuousOn F (Icc a b) := hc.mono hbox_sub
  have hd_box : ∀ y ∈ (Set.univ.pi fun i => Ioo (a i) (b i)) \ T,
      HasFDerivAt F (fderiv ℝ F y) y := by
    rintro y ⟨hy_open, hyT⟩
    have hy2 : δ < y 2 := by
      have h2 := hy_open 2 (mem_univ 2)
      simpa [a] using h2.1
    exact (hd y hy2 hyT).hasFDerivAt
  have hae : (Icc a b : Set E3) =ᵐ[volume] Icc a b ∩ side δ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun y hy => ?_) (volume_plane_eq_zero δ), ?_⟩
    · have hge : δ ≤ y 2 := by simpa [a] using hy.1.1 2
      have hle : y 2 ≤ δ := not_lt.mp fun hlt => hy.2 ⟨hy.1, hlt⟩
      exact le_antisymm hle hge
    · rw [Set.diff_eq_empty.mpr inter_subset_left, measure_empty]
  have hrestrict : volume.restrict (Icc a b) = volume.restrict (Icc a b ∩ side δ) :=
    Measure.restrict_congr_set hae
  have hi_box : IntegrableOn (dvg F) (Icc a b) := by
    rw [IntegrableOn, hrestrict]
    exact hi.mono_set inter_subset_right
  have hside_eq_box : ∫ y in side δ, dvg F y = ∫ y in Icc a b, dvg F y := by
    have h1 : ∫ y in side δ, dvg F y = ∫ y in Icc a b ∩ side δ, dvg F y := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero
        (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
        inter_subset_right ?_
      rintro y ⟨hy_side, hy_not⟩
      have hy2 : δ < y 2 := hy_side
      have hy_nbox : y ∉ Icc a b := fun h => hy_not ⟨h, hy_side⟩
      have hnorm : R' < ‖y‖ := by
        by_contra hle
        push_neg at hle
        apply hy_nbox
        have habs : ∀ i : Fin 3, |y i| ≤ R' := fun i => by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm y i).trans hle
        refine ⟨fun i => ?_, fun i => ?_⟩
        · fin_cases i
          · simp [a]; exact (abs_le.mp (habs 0)).1
          · simp [a]; exact (abs_le.mp (habs 1)).1
          · simp [a]; exact hy2.le
        · fin_cases i
          · simp [b]; exact (abs_le.mp (habs 0)).2
          · simp [b]; exact (abs_le.mp (habs 1)).2
          · simp [b]; exact (abs_le.mp (habs 2)).2
      have hR_lt : R < ‖y‖ := lt_trans hRR' hnorm
      have hV_open : IsOpen ({z : E3 | δ < z 2} ∩ {z : E3 | R < ‖z‖}) :=
        (isOpen_lt continuous_const (continuous_apply 2)).inter
          (isOpen_lt continuous_const continuous_norm)
      have hFeq : F =ᶠ[𝓝 y] fun _ => (0 : E3) := by
        filter_upwards [hV_open.mem_nhds ⟨hy2, hR_lt⟩] with z hz
        exact h0 z hz.1.le hz.2.le
      have hfd : fderiv ℝ F y = 0 :=
        ((hasFDerivAt_const (0 : E3) y).congr_of_eventuallyEq hFeq).fderiv
      simp [dvg, hfd]
    rw [h1, hrestrict]
  have hdiv := box_divergence hab hT hc_box hd_box hi_box
  have hface : ∀ (i : Fin 3) (c : ℝ), R' ≤ |c| → (i = 2 → δ ≤ c) →
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth c x) i = 0 := by
    intro i c hc_abs hc2
    have hzero : EqOn (fun x => F (i.insertNth c x) i) (fun _ => (0 : ℝ))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
      intro x hx
      have hnorm : R ≤ ‖(i.insertNth c x : E3)‖ := by
        let g : E3 := i.insertNth c x
        have hi_val : g i = c := by simp [g, Fin.insertNth_apply_same]
        calc R ≤ R' := hRR'.le
          _ ≤ |c| := hc_abs
          _ = ‖g i‖ := by rw [hi_val, Real.norm_eq_abs]
          _ ≤ ‖g‖ := norm_le_pi_norm g i
      have hy2 : δ ≤ (i.insertNth c x : E3) 2 := by
        fin_cases i
        · have h1 : a ((0 : Fin 3).succAbove 1) ≤ x 1 := hx.1 1
          have hs1 : (0 : Fin 3).succAbove 1 = 2 := by decide
          let g : E3 := (0 : Fin 3).insertNth c x
          have h2 : g ((0 : Fin 3).succAbove 1) = x 1 := by
            dsimp only [g]
            rw [Fin.insertNth_apply_succAbove]
          show δ ≤ g 2
          rw [← hs1, h2]
          rw [hs1] at h1
          simpa [a] using h1
        · have h1 : a ((1 : Fin 3).succAbove 1) ≤ x 1 := hx.1 1
          have hs1 : (1 : Fin 3).succAbove 1 = 2 := by decide
          let g : E3 := (1 : Fin 3).insertNth c x
          have h2 : g ((1 : Fin 3).succAbove 1) = x 1 := by
            dsimp only [g]
            rw [Fin.insertNth_apply_succAbove]
          show δ ≤ g 2
          rw [← hs1, h2]
          rw [hs1] at h1
          simpa [a] using h1
        · let g : E3 := (2 : Fin 3).insertNth c x
          have h2 : g 2 = c := by
            dsimp only [g]
            rw [Fin.insertNth_apply_same]
          show δ ≤ g 2
          rw [h2]
          exact hc2 rfl
      have hFz : F (i.insertNth c x) = 0 := h0 (i.insertNth c x) hy2 hnorm
      change F (i.insertNth c x) i = 0
      rw [hFz]
      rfl
    rw [setIntegral_congr_fun isClosed_Icc.measurableSet hzero, integral_zero]
  have h2_bot :
      ∫ x in Icc (a ∘ (2 : Fin 3).succAbove) (b ∘ (2 : Fin 3).succAbove),
        F ((2 : Fin 3).insertNth (a 2) x) 2 =
      ∫ z : Fin 2 → ℝ, F (onPlane δ z) 2 := by
    have ha2 : a 2 = δ := by simp [a]
    have heq_fun : (fun x : Fin 2 → ℝ => F ((2 : Fin 3).insertNth (a 2) x) 2) =
        fun z => F (onPlane δ z) 2 := by
      ext z
      rw [ha2, insertNth_two_eq_onPlane]
    rw [heq_fun]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have hs0 : (2 : Fin 3).succAbove 0 = 0 := by decide
    have hs1 : (2 : Fin 3).succAbove 1 = 1 := by decide
    have hnorm : R ≤ ‖onPlane δ z‖ := by
      have hlt : R' < ‖onPlane δ z‖ := by
        by_contra hle
        push_neg at hle
        apply hz
        have habs : ∀ k : Fin 2, |z k| ≤ R' := fun k => by
          have hk : onPlane δ z ((2 : Fin 3).succAbove k) = z k := by
            fin_cases k
            · change onPlane δ z ((2 : Fin 3).succAbove 0) = z 0; rw [hs0]; rfl
            · change onPlane δ z ((2 : Fin 3).succAbove 1) = z 1; rw [hs1]; rfl
          rw [← hk, ← Real.norm_eq_abs]
          exact (norm_le_pi_norm (onPlane δ z) _).trans hle
        refine ⟨fun k => ?_, fun k => ?_⟩
        · fin_cases k
          · change a ((2 : Fin 3).succAbove 0) ≤ z 0
            rw [hs0]; simp [a]; exact (abs_le.mp (habs 0)).1
          · change a ((2 : Fin 3).succAbove 1) ≤ z 1
            rw [hs1]; simp [a]; exact (abs_le.mp (habs 1)).1
        · fin_cases k
          · change z 0 ≤ b ((2 : Fin 3).succAbove 0)
            rw [hs0]; simp [b]; exact (abs_le.mp (habs 0)).2
          · change z 1 ≤ b ((2 : Fin 3).succAbove 1)
            rw [hs1]; simp [b]; exact (abs_le.mp (habs 1)).2
      exact le_of_lt (lt_trans hRR' hlt)
    have hFz : F (onPlane δ z) = 0 := h0 (onPlane δ z) (by simp [onPlane]) hnorm
    rw [hFz]
    rfl
  rw [hside_eq_box, hdiv, Fin.sum_univ_three]
  rw [hface 0 (b 0) (by simp [b, abs_of_pos hR'_pos]) (by intro h; exact absurd h (by decide)),
      hface 0 (a 0) (by simp [a, abs_of_pos hR'_pos]) (by intro h; exact absurd h (by decide)),
      hface 1 (b 1) (by simp [b, abs_of_pos hR'_pos]) (by intro h; exact absurd h (by decide)),
      hface 1 (a 1) (by simp [a, abs_of_pos hR'_pos]) (by intro h; exact absurd h (by decide)),
      hface 2 (b 2) (by simp [b, abs_of_pos hR'_pos]) (by intro _; simp [b]; exact hδ_lt.le),
      h2_bot]
  ring

private lemma hasDerivAt_max_zero_pow (j : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => max u 0 ^ (j + 2)) (((j : ℝ) + 2) * max t 0 ^ (j + 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hzero : ((j : ℝ) + 2) * max t 0 ^ (j + 1) = 0 := by
      rw [max_eq_right ht.le, zero_pow (by omega : j + 1 ≠ 0), mul_zero]
    rw [hzero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with u hu
    rw [max_eq_right hu.le, zero_pow (by omega : j + 2 ≠ 0)]
  · have hzero : ((j : ℝ) + 2) * max (0 : ℝ) 0 ^ (j + 1) = 0 := by
      rw [max_self, zero_pow (by omega : j + 1 ≠ 0), mul_zero]
    rw [hzero]
    rw [hasDerivAt_iff_tendsto]
    simp only [sub_zero, smul_zero, max_self, zero_pow (by omega : j + 2 ≠ 0)]
    refine squeeze_zero' (Filter.Eventually.of_forall fun u => by positivity) ?_
      (by simpa using (continuous_norm.tendsto (0 : ℝ)))
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    by_cases hpos : 0 < u
    · rw [max_eq_left hpos.le, Real.norm_of_nonneg hpos.le,
          Real.norm_of_nonneg (pow_nonneg hpos.le _)]
      have hpow : u ^ (j + 2) = u * u ^ (j + 1) := by rw [pow_succ']
      rw [hpow, inv_mul_cancel_left₀ hpos.ne']
      have hu1 : u ≤ 1 := by rwa [Real.norm_of_nonneg hpos.le] at hu
      simpa [abs_of_pos hpos] using pow_le_pow_of_le_one hpos.le hu1 (by omega : 1 ≤ j + 1)
    · rw [max_eq_right (not_lt.mp hpos), zero_pow (by omega : j + 2 ≠ 0), norm_zero, mul_zero]
      positivity
  · have hval : ((j : ℝ) + 2) * max t 0 ^ (j + 1) = ((j + 2 : ℕ) : ℝ) * t ^ (j + 1) := by
      rw [max_eq_left ht.le]
      push_cast
      ring
    rw [hval]
    refine (hasDerivAt_pow (j + 2) t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [max_eq_left hu.le]

/-- Derivative in `r` of a weighted integral. -/
theorem hasDerivAt_weighted (δ : ℝ) (M : Mat3) (p : E3) (f : E3 → ℝ) (r r₁ : ℝ) (j : ℕ)
    (hr : 0 < r) (hr₁ : r < r₁) (hM : Continuous fun y => rho M p y)
    (hf : IntegrableOn f (side δ ∩ {y | rho M p y ≤ r₁ ^ 2}))
    (hM0 : ∀ y, 0 ≤ rho M p y) :
    HasDerivAt (fun r => ∫ y in side δ, wt M p r y ^ (j + 2) * f y)
      (2 * (j + 2) * r * ∫ y in side δ, wt M p r y ^ (j + 1) * f y) r := by
  let S₁ : Set E3 := side δ ∩ {y | rho M p y ≤ r₁ ^ 2}
  have hr₁_pos : 0 < r₁ := lt_trans hr hr₁
  have hwt_cont : ∀ x : ℝ, Continuous (fun y => wt M p x y) := fun x =>
    (continuous_const.sub hM).max continuous_const
  have hwt_nonneg : ∀ x y, 0 ≤ wt M p x y := fun x y => le_max_right _ _
  have hwt_le : ∀ x y, wt M p x y ≤ x ^ 2 := fun x y =>
    max_le (sub_le_self (x ^ 2) (hM0 y)) (sq_nonneg x)
  have hS₁_eq : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → x ≤ r₁ →
      ∫ y in side δ, wt M p x y ^ (k + 1) * f y = ∫ y in S₁, wt M p x y ^ (k + 1) * f y := by
    intro k x hx0 hxr₁
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero
      (isOpen_lt continuous_const (continuous_apply 2)).measurableSet inter_subset_left ?_
    rintro y ⟨hy_side, hy_not⟩
    have hgt : r₁ ^ 2 < rho M p y := by
      by_contra hle
      exact hy_not ⟨hy_side, not_lt.mp hle⟩
    have hsq : x ^ 2 ≤ r₁ ^ 2 := sq_le_sq' (by linarith) hxr₁
    have hwt0 : wt M p x y = 0 := max_eq_right (by linarith)
    rw [hwt0, zero_pow (by omega : k + 1 ≠ 0), zero_mul]
  let ε : ℝ := min (r / 2) ((r₁ - r) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hball_bounds : ∀ x ∈ Metric.ball r ε, 0 < x ∧ x < r₁ := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hε1 : ε ≤ r / 2 := min_le_left _ _
    have hε2 : ε ≤ (r₁ - r) / 2 := min_le_right _ _
    constructor <;> linarith
  have hderiv : ∀ x y, HasDerivAt (fun u => wt M p u y ^ (j + 2) * f y)
      (2 * ((j : ℝ) + 2) * x * (wt M p x y ^ (j + 1) * f y)) x := by
    intro x y
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - rho M p y) (2 * x) x := by
      convert (hasDerivAt_pow 2 x).sub_const (rho M p y) using 1
      norm_num
    have h2 := (hasDerivAt_max_zero_pow j (x ^ 2 - rho M p y)).comp x h1
    have heq : 2 * ((j : ℝ) + 2) * x * (wt M p x y ^ (j + 1) * f y) =
        ((j : ℝ) + 2) * wt M p x y ^ (j + 1) * (2 * x) * f y := by ring
    rw [heq]
    exact h2.mul_const (f y)
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (fun y => wt M p x y ^ (j + 2) * f y)
      (volume.restrict S₁) := fun x =>
    ((hwt_cont x).pow (j + 2)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hF_int : Integrable (fun y => wt M p r y ^ (j + 2) * f y) (volume.restrict S₁) := by
    refine (hf.norm.const_mul ((r ^ 2) ^ (j + 2))).mono' (hF_meas r)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (hwt_nonneg r y)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hwt_nonneg r y) (hwt_le r y) _) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable
      (fun y => 2 * ((j : ℝ) + 2) * r * (wt M p r y ^ (j + 1) * f y)) (volume.restrict S₁) :=
    (((hwt_cont r).pow (j + 1)).aestronglyMeasurable.mul hf.aestronglyMeasurable).const_mul _
  have hbound_int : Integrable
      (fun y => 2 * ((j : ℝ) + 2) * r₁ * ((r₁ ^ 2) ^ (j + 1) * ‖f y‖)) (volume.restrict S₁) :=
    (hf.norm.const_mul ((r₁ ^ 2) ^ (j + 1))).const_mul (2 * ((j : ℝ) + 2) * r₁)
  have hbound : ∀ᵐ y ∂(volume.restrict S₁), ∀ x ∈ Metric.ball r ε,
      ‖2 * ((j : ℝ) + 2) * x * (wt M p x y ^ (j + 1) * f y)‖ ≤
      2 * ((j : ℝ) + 2) * r₁ * ((r₁ ^ 2) ^ (j + 1) * ‖f y‖) := by
    refine Filter.Eventually.of_forall fun y x hx => ?_
    obtain ⟨hx0, hxr₁⟩ := hball_bounds x hx
    have hcoeff_nn : 0 ≤ 2 * ((j : ℝ) + 2) * x := by positivity
    have hcoeff_le : 2 * ((j : ℝ) + 2) * x ≤ 2 * ((j : ℝ) + 2) * r₁ := by
      have : 0 ≤ 2 * ((j : ℝ) + 2) := by positivity
      exact mul_le_mul_of_nonneg_left hxr₁.le this
    have hwt_r₁ : wt M p x y ≤ r₁ ^ 2 :=
      (hwt_le x y).trans (sq_le_sq' (by linarith) hxr₁.le)
    rw [norm_mul, Real.norm_of_nonneg hcoeff_nn, norm_mul, norm_pow,
        Real.norm_of_nonneg (hwt_nonneg x y)]
    refine mul_le_mul hcoeff_le ?_
      (mul_nonneg (pow_nonneg (hwt_nonneg x y) _) (norm_nonneg _)) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hwt_nonneg x y) hwt_r₁ _) (norm_nonneg _)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r hε)
    (Filter.Eventually.of_forall hF_meas)
    hF_int
    hF'_meas
    hbound
    hbound_int
    (Filter.Eventually.of_forall fun y x _ => hderiv x y)
  have hcongr : (fun x => ∫ y in side δ, wt M p x y ^ (j + 2) * f y) =ᶠ[𝓝 r]
      fun x => ∫ y in S₁, wt M p x y ^ (j + 2) * f y := by
    filter_upwards [Metric.ball_mem_nhds r hε] with x hx
    obtain ⟨hx0, hxr₁⟩ := hball_bounds x hx
    exact hS₁_eq (j + 1) x hx0.le hxr₁.le
  have hres := hmain.2.congr_of_eventuallyEq hcongr
  rw [integral_const_mul, ← hS₁_eq j r hr.le hr₁.le] at hres
  exact hres

end YauNodal.Boundary
