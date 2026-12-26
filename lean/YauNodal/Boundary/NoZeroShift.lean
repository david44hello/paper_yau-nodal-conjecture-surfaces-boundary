-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroWeak
public import YauNodal.Boundary.NoZeroAffine

/-!
# Difference quotients in the direction of the boundary are bounded by the derivative
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

theorem hasDerivAt_shift (z : E2) (t : ℝ) :
    HasDerivAt (fun t : ℝ => z + (Pi.single 0 t : E2)) (Pi.single 0 1) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using (hasDerivAt_id' t).const_add (z 0)
  · simpa using hasDerivAt_const t (z 1)

theorem continuous_shift (z : E2) : Continuous (fun t : ℝ => z + (Pi.single 0 t : E2)) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_shift z t).continuousAt

theorem measurable_single0 : Measurable (fun t : ℝ => (Pi.single 0 t : E2)) := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · simpa using measurable_id'
  · simp

/-- Tonelli's theorem for shifts. -/
theorem lintegral_shifts {q : E2 → ENNReal} (mq : Measurable q) {v : ℝ → E2} (mv : Measurable v)
    {h : ℝ} :
    ∫⁻ z, ∫⁻ t in Ioc 0 h, q (z + v t) = ENNReal.ofReal h * ∫⁻ z, q z := by
  have mjoint : Measurable (Function.uncurry fun (z : E2) (t : ℝ) => q (z + v t)) :=
    mq.comp (measurable_fst.add (mv.comp measurable_snd))
  rw [lintegral_lintegral_swap mjoint.aemeasurable]
  have h1 : ∀ t, ∫⁻ z, q (z + v t) = ∫⁻ z, q z := fun t => lintegral_add_right_eq_self q (v t)
  simp only [h1]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, mul_comm]

/-- The pointwise bound of a difference quotient. -/
theorem dq_pointwise {T' : Set E2} {u : E2 → ℝ} {g : E2 → E2} {h : ℝ} (hh : 0 < h) {z : E2}
    (hz : ∀ t ∈ Icc 0 h, z + Pi.single 0 t ∈ T')
    (hd : ∀ z ∈ T', HasFDerivAt u (lin (g z)) z) (hc : ContinuousOn (fun z => g z 0) T') :
    ENNReal.ofReal ((h⁻¹ * (u (z + Pi.single 0 h) - u z)) ^ 2) ≤
      ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioc 0 h,
        T'.indicator (fun z => ENNReal.ofReal (g z 0 ^ 2)) (z + Pi.single 0 t) := by
  have cS : ContinuousOn (fun t => g (z + Pi.single 0 t) 0 ^ 2) (Icc 0 h) :=
    (hc.comp (continuous_shift z).continuousOn hz).pow 2
  have iS : IntegrableOn (fun t => g (z + Pi.single 0 t) 0 ^ 2) (Ioc 0 h) :=
    (cS.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have dS : ∀ t ∈ Icc 0 h, HasDerivAt (fun t => u (z + Pi.single 0 t))
      (g (z + Pi.single 0 t) 0) t := by
    intro t ht
    have := (hd _ (hz t ht)).comp_hasDerivAt t (hasDerivAt_shift z t)
    rwa [lin_single] at this
  have key := ftc_sq (f := fun t => u (z + Pi.single 0 t))
    (f' := fun t => g (z + Pi.single 0 t) 0) (S := fun t => g (z + Pi.single 0 t) 0 ^ 2)
    (fun t ht => (dS t ht).continuousAt.continuousWithinAt)
    (fun t ht => dS t ⟨ht.1.le, ht.2.le⟩) iS (Eventually.of_forall fun t => le_rfl)
    h ⟨hh.le, le_rfl⟩ 0 ⟨le_rfl, hh.le⟩
  simp only [Pi.single_zero, add_zero, sub_zero] at key
  have e1 : ∫⁻ t in Ioc 0 h,
      T'.indicator (fun z => ENNReal.ofReal (g z 0 ^ 2)) (z + Pi.single 0 t) =
      ENNReal.ofReal (∫ t in Ioc 0 h, g (z + Pi.single 0 t) 0 ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal iS (Eventually.of_forall fun z => sq_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    exact indicator_of_mem (hz t ⟨ht.1.le, ht.2⟩) _
  rw [e1, ← ENNReal.ofReal_mul (inv_nonneg.2 hh.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_pow]
  calc h⁻¹ ^ 2 * (u (z + Pi.single 0 h) - u z) ^ 2 ≤
      h⁻¹ ^ 2 * (h * ∫ t in Ioc 0 h, g (z + Pi.single 0 t) 0 ^ 2) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg _)
    _ = _ := by field_simp

theorem measurable_indicator_sq {T' : Set E2} (mT' : MeasurableSet T') {f : E2 → ℝ}
    (hc : ContinuousOn f T') : Measurable (T'.indicator fun z => ENNReal.ofReal (f z ^ 2)) := by
  classical
  have h1 : Measurable (T'.piecewise f (fun _ => 0)) :=
    hc.measurable_piecewise continuousOn_const mT'
  have h2 : (T'.indicator fun z => ENNReal.ofReal (f z ^ 2)) =
      fun z => ENNReal.ofReal ((T'.piecewise f (fun _ => 0)) z ^ 2) := by
    ext z
    by_cases hz : z ∈ T'
    · simp [hz]
    · simp [hz]
  rw [h2]
  exact (h1.pow_const 2).ennreal_ofReal

/-- Difference quotients are bounded in `L²` by the derivative. -/
theorem dq_sq {T T' : Set E2} (mT' : MeasurableSet T') {u : E2 → ℝ} {g : E2 → E2} {h : ℝ}
    (hh : 0 < h) (hsub : ∀ z ∈ T, ∀ t ∈ Icc 0 h, z + Pi.single 0 t ∈ T')
    (mT : MeasurableSet T)
    (hd : ∀ z ∈ T', HasFDerivAt u (lin (g z)) z) (hc : ContinuousOn (fun z => g z 0) T')
    (hi : IntegrableOn (fun z => g z 0 ^ 2) T') :
    ∫ z in T, (h⁻¹ * (u (z + Pi.single 0 h) - u z)) ^ 2 ≤ ∫ z in T', g z 0 ^ 2 := by
  have hR : 0 ≤ ∫ z in T', g z 0 ^ 2 := integral_nonneg fun z => sq_nonneg _
  by_cases hint : IntegrableOn (fun z => (h⁻¹ * (u (z + Pi.single 0 h) - u z)) ^ 2) T
  swap
  · rw [integral_undef hint]; exact hR
  rw [← ENNReal.ofReal_le_ofReal_iff hR,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => sq_nonneg _),
    ← lintegral_indicator mT']
  have mq := measurable_indicator_sq mT' hc
  have h1 := setLIntegral_mono' (μ := volume) mT
    fun z hz => dq_pointwise hh (hsub z hz) hd hc
  refine h1.trans ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_shifts mq measurable_single0,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hh.le), inv_mul_cancel₀ hh.ne',
    ENNReal.ofReal_one, one_mul]

end YauNodal.Boundary
