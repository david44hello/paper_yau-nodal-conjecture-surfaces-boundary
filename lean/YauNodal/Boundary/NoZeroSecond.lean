-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroDiffEnergy

/-!
# Square integrable second derivatives up to the boundary, uniformly in the Robin parameter
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

namespace HalfModel

variable {lam Lam : ℝ}

/-- From a bound of the lower integral to integrability. -/
theorem integrable_sq_of_lintegral {S : Set E2} {f : E2 → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (h : ∫⁻ z in S, ENNReal.ofReal (f z ^ 2) ≤ ENNReal.ofReal B) :
    IntegrableOn (fun z => f z ^ 2) S ∧ ∫ z in S, f z ^ 2 ≤ B := by
  have h1 : IntegrableOn (fun z => f z ^ 2) S := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h1, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB,
    ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun z => sq_nonneg _)]
  exact h

theorem measurable_second (m : HalfModel 1 lam Lam 1) (v : E2) (i : Fin 2) :
    Measurable fun z => fderiv ℝ m.G z v i :=
  (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ m.G v)

/-- Fatou's lemma for squares. -/
theorem fatou_sq {S : Set E2} (mS : MeasurableSet S) {F : ℕ → E2 → ℝ} {f : E2 → ℝ} {B : ENNReal}
    (hm : ∀ n, AEMeasurable (F n) (volume.restrict S))
    (hl : ∀ z ∈ S, Tendsto (fun n => F n z) atTop (𝓝 (f z)))
    (hb : ∀ n, ∫⁻ z in S, ENNReal.ofReal (F n z ^ 2) ≤ B) :
    ∫⁻ z in S, ENNReal.ofReal (f z ^ 2) ≤ B := by
  have h1 : ∫⁻ z in S, ENNReal.ofReal (f z ^ 2) =
      ∫⁻ z in S, liminf (fun n => ENNReal.ofReal (F n z ^ 2)) atTop := by
    refine setLIntegral_congr_fun mS fun z hz => ?_
    exact (((ENNReal.continuous_ofReal.tendsto _).comp ((hl z hz).pow 2)).liminf_eq).symm
  rw [h1]
  refine (lintegral_liminf_le' fun n => ((hm n).pow_const 2).ennreal_ofReal).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb' => ?_
  obtain ⟨n, hn⟩ := hb'.exists
  exact hn.trans (hb n)

theorem exists_steps : ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ (∀ n, t n ≤ 1 / 16) ∧
    Tendsto t atTop (𝓝[>] 0) := by
  have h0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 16) := fun n => by positivity
  refine ⟨fun n => 1 / ((n : ℝ) + 16), h0, fun n =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]),
    tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall h0⟩⟩
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) + 16) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact h3.inv_tendsto_atTop.congr fun n => by simp [one_div]

/-- The difference quotients converge to the derivative. -/
theorem tendsto_quot (m : HalfModel 1 lam Lam 1) {z : E2} (hz1 : z ∈ box 1) (h0 : 0 < z 1)
    (i : Fin 2) {t : ℕ → ℝ} (hlim : Tendsto t atTop (𝓝[>] 0)) :
    Tendsto (fun n => (t n)⁻¹ * (m.G (z + Pi.single 0 (t n)) i - m.G z i)) atTop
      (𝓝 (fderiv ℝ m.G z (Pi.single 0 1) i)) := by
  have h4 : HasFDerivAt m.G (fderiv ℝ m.G z) (z + (Pi.single 0 (0 : ℝ) : E2)) := by
    rw [Pi.single_zero, add_zero]; exact (m.diff_G z hz1 h0).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => m.G (z + Pi.single 0 t) i)
      (fderiv ℝ m.G z (Pi.single 0 1) i) 0 :=
    hasDerivAt_pi.1 (h4.comp_hasDerivAt 0 (hasDerivAt_shift z 0)) i
  refine ((hd.tendsto_slope_zero_right).comp hlim).congr fun n => ?_
  simp

theorem aemeasurable_quot (m : HalfModel 1 lam Lam 1) (i : Fin 2) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1 / 16) : AEMeasurable (fun z => t⁻¹ * (m.G (z + Pi.single 0 t) i - m.G z i))
      (volume.restrict (bx (1 / 4))) := by
  have hc := (m.halfC1.diffQuot h0).contg
  have hsub : bx (1 / 4) ⊆ box (1 - t) ∩ {z | 0 ≤ z 1} := fun z hz =>
    ⟨⟨hz.1.1.trans (by linarith), hz.1.2.trans (by linarith)⟩, hz.2.le⟩
  have hc' : ContinuousOn (fun z => t⁻¹ * (m.G (z + Pi.single 0 t) i - m.G z i))
      (bx (1 / 4)) := (continuousOn_pi.1 hc i).mono hsub
  exact hc'.aemeasurable (measurableSet_bx _)

theorem lintegral_tangential (m : HalfModel 1 lam Lam 1) (i : Fin 2) (B : ENNReal)
    (h2 : ∀ h, 0 < h → h ≤ 1 / 16 →
      ∫⁻ z in bx (1 / 4),
        ENNReal.ofReal ((h⁻¹ * (m.G (z + Pi.single 0 h) i - m.G z i)) ^ 2) ≤ B) :
    ∫⁻ z in bx (1 / 4), ENNReal.ofReal (fderiv ℝ m.G z (Pi.single 0 1) i ^ 2) ≤ B := by
  obtain ⟨t, ht0, ht1, hlim⟩ := exists_steps
  exact fatou_sq (measurableSet_bx _) (fun n => m.aemeasurable_quot i (ht0 n) (ht1 n))
    (fun z hz => m.tendsto_quot ⟨hz.1.1.trans (by norm_num), hz.1.2.trans (by norm_num)⟩ hz.2
      i hlim)
    (fun n => h2 _ (ht0 n) (ht1 n))

/-- The derivatives of the gradient in the direction of the boundary. -/
theorem second_tangential (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ →
      ∫ z in bx (1 / 4), m.G z ⬝ᵥ m.G z ≤ K * ∫ z in bx (1 / 2), m.W z ^ 2 ∧
      ∀ i : Fin 2, IntegrableOn (fun z => fderiv ℝ m.G z (Pi.single 0 1) i ^ 2) (bx (1 / 4)) ∧
        ∫ z in bx (1 / 4), fderiv ℝ m.G z (Pi.single 0 1) i ^ 2 ≤
          K * ∫ z in bx (1 / 2), m.W z ^ 2 := by
  obtain ⟨K, hK, hall⟩ := diff_energy hlam hLam κ
  refine ⟨K, hK, fun m hk => ?_⟩
  obtain ⟨h1, h2⟩ := hall m hk
  refine ⟨h1, fun i => ?_⟩
  have hM0 : 0 ≤ ∫ z in bx (1 / 2), m.W z ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hKM : 0 ≤ K * ∫ z in bx (1 / 2), m.W z ^ 2 := mul_nonneg hK.le hM0
  exact integrable_sq_of_lintegral (m.measurable_second _ i) hKM
    (m.lintegral_tangential i _ fun h hh hh1 => h2 h hh hh1 i)

/-- The second derivative in the direction normal to the boundary, from the equation. -/
theorem second_normal (hlam : 0 < lam) (hLam : lam ≤ Lam) {κ : ℝ} (m : HalfModel 1 lam Lam 1)
    (hk : m.k ≤ κ) {z : E2} (hz : z ∈ box 1) (h0 : 0 < z 1) :
    fderiv ℝ m.G z (Pi.single 1 1) 1 ^ 2 ≤ 5 / lam ^ 2 * ((1 + Lam * κ ^ 2) ^ 2 * m.W z ^ 2 +
      4 * (m.G z ⬝ᵥ m.G z) + Lam ^ 2 * fderiv ℝ m.G z (Pi.single 0 1) 0 ^ 2 +
      4 * Lam ^ 2 * fderiv ℝ m.G z (Pi.single 0 1) 1 ^ 2) := by
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  have heq := m.eqn_expanded hz h0
  have hf := m.abs_dvg_flux hz h0 hlam.le hk
  have hsym := m.fderiv_G_symm hz h0
  have hasym := m.a_symm hz h0.le
  have hda := fun i j l => m.bound_da z hz h0 i j l
  have ha00 := m.a_bound hz h0.le hlam.le 0 0
  have ha01 := m.a_bound hz h0.le hlam.le 0 1
  have ha11 := (m.a_diag hz h0.le 1).1
  simp only [Fin.sum_univ_two, hsym, hasym] at heq
  rw [dot2]
  set N : ℝ := 1 + Lam * κ ^ 2
  set y := fderiv ℝ m.G z (Pi.single 1 1) 1
  set p := fderiv ℝ m.G z (Pi.single 0 1) 0
  set q := fderiv ℝ m.G z (Pi.single 0 1) 1
  set f := dvg2 m.flux z
  have t1 : ∀ i j l l', |fderiv ℝ (fun z => m.a z i j) z (Pi.single l 1) * m.G z l'| ≤
      |m.G z l'| := by
    intro i j l l'
    rw [abs_mul]
    calc _ ≤ 1 * |m.G z l'| := mul_le_mul_of_nonneg_right (hda i j l) (abs_nonneg _)
      _ = _ := one_mul _
  have t2 : |m.a z 0 0 * p| ≤ Lam * |p| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha00 (abs_nonneg _)
  have t3 : |m.a z 0 1 * q| ≤ Lam * |q| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha01 (abs_nonneg _)
  have t4 : |m.a z 1 1 * y| ≤ N * |m.W z| + 2 * |m.G z 0| + 2 * |m.G z 1| + Lam * |p| +
      2 * Lam * |q| := by
    have s1 := abs_le.1 (t1 0 0 0 0)
    have s2 := abs_le.1 (t1 0 1 0 1)
    have s3 := abs_le.1 (t1 1 0 1 0)
    have s4 := abs_le.1 (t1 1 1 1 1)
    have s5 := abs_le.1 t2
    have s6 := abs_le.1 t3
    have s7 := abs_le.1 hf
    rw [abs_le]
    constructor
    · linarith [s1.2, s2.2, s3.2, s4.2, s5.2, s6.2, s7.1]
    · linarith [s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.2]
  have t5 : lam * |y| ≤ N * |m.W z| + 2 * |m.G z 0| + 2 * |m.G z 1| + Lam * |p| +
      2 * Lam * |q| := by
    refine le_trans ?_ t4
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha11.trans (le_abs_self _)) (abs_nonneg _)
  have t6 := pow_le_pow_left₀ (by positivity) t5 2
  have five : ∀ a b c d e : ℝ, (a + b + c + d + e) ^ 2 ≤
      5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
    intro a b c d e
    linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
      sq_nonneg (c - e), sq_nonneg (d - e)]
  have t7 := t6.trans (five _ _ _ _ _)
  simp only [mul_pow, sq_abs] at t7
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Second derivatives in `L²` up to the boundary, uniformly in `α`. -/
theorem second_derivatives_aux (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ → ∀ i j : Fin 2,
      IntegrableOn (fun z => fderiv ℝ m.G z (Pi.single j 1) i ^ 2) (bx (1 / 4)) ∧
      ∫ z in bx (1 / 4), fderiv ℝ m.G z (Pi.single j 1) i ^ 2 ≤
        C * ∫ z in bx (1 / 2), m.W z ^ 2 := by
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  obtain ⟨K, hK, hall⟩ := second_tangential hlam hLam κ
  set N : ℝ := 1 + Lam * κ ^ 2 with hN
  refine ⟨K + 5 / lam ^ 2 * (N ^ 2 + 4 * K + Lam ^ 2 * K + 4 * Lam ^ 2 * K), by positivity,
    fun m hk => ?_⟩
  obtain ⟨hG, hT⟩ := hall m hk
  set M : ℝ := ∫ z in bx (1 / 2), m.W z ^ 2 with hM
  have hM0 : 0 ≤ M := integral_nonneg fun z => sq_nonneg _
  have hKM : 0 ≤ K * M := by positivity
  have hrest : 0 ≤ 5 / lam ^ 2 * (N ^ 2 + 4 * K + Lam ^ 2 * K + 4 * Lam ^ 2 * K) * M := by
    positivity
  have hb1 : ∀ z ∈ bx (1 / 4), z ∈ box 1 := fun z hz =>
    ⟨hz.1.1.trans (by norm_num), hz.1.2.trans (by norm_num)⟩
  intro i j
  have case0 : ∀ i : Fin 2,
      IntegrableOn (fun z => fderiv ℝ m.G z (Pi.single 0 1) i ^ 2) (bx (1 / 4)) ∧
      ∫ z in bx (1 / 4), fderiv ℝ m.G z (Pi.single 0 1) i ^ 2 ≤
        (K + 5 / lam ^ 2 * (N ^ 2 + 4 * K + Lam ^ 2 * K + 4 * Lam ^ 2 * K)) * M := fun i =>
    ⟨(hT i).1, (hT i).2.trans (by linarith)⟩
  have case1 : ∀ i : Fin 2,
      IntegrableOn (fun z => fderiv ℝ m.G z (Pi.single 1 1) i ^ 2) (bx (1 / 4)) ∧
      ∫ z in bx (1 / 4), fderiv ℝ m.G z (Pi.single 1 1) i ^ 2 ≤
        (K + 5 / lam ^ 2 * (N ^ 2 + 4 * K + Lam ^ 2 * K + 4 * Lam ^ 2 * K)) * M := by
    rw [Fin.forall_fin_two]
    constructor
    · have hcongr : EqOn (fun z => fderiv ℝ m.G z (Pi.single 0 1) 1 ^ 2)
          (fun z => fderiv ℝ m.G z (Pi.single 1 1) 0 ^ 2) (bx (1 / 4)) := fun z hz => by
        simp only [m.fderiv_G_symm (hb1 z hz) hz.2]
      refine ⟨(case0 1).1.congr_fun hcongr (measurableSet_bx _), ?_⟩
      rw [← setIntegral_congr_fun (measurableSet_bx _) hcongr]
      exact (case0 1).2
    · have iW : IntegrableOn (fun z => m.W z ^ 2) (bx (1 / 4)) := m.integrable_W_sq (by norm_num)
      have iG : IntegrableOn (fun z => m.G z ⬝ᵥ m.G z) (bx (1 / 4)) :=
        integrableOn_bx (by norm_num) m.cont_GG
      have i1 : IntegrableOn (fun z => N ^ 2 * m.W z ^ 2 + 4 * (m.G z ⬝ᵥ m.G z)) (bx (1 / 4)) :=
        (iW.const_mul (N ^ 2)).add (iG.const_mul 4)
      have i2 : IntegrableOn (fun z => N ^ 2 * m.W z ^ 2 + 4 * (m.G z ⬝ᵥ m.G z) +
          Lam ^ 2 * fderiv ℝ m.G z (Pi.single 0 1) 0 ^ 2) (bx (1 / 4)) :=
        i1.add ((hT 0).1.const_mul (Lam ^ 2))
      have i3 : IntegrableOn (fun z => N ^ 2 * m.W z ^ 2 + 4 * (m.G z ⬝ᵥ m.G z) +
          Lam ^ 2 * fderiv ℝ m.G z (Pi.single 0 1) 0 ^ 2 +
          4 * Lam ^ 2 * fderiv ℝ m.G z (Pi.single 0 1) 1 ^ 2) (bx (1 / 4)) :=
        i2.add ((hT 1).1.const_mul (4 * Lam ^ 2))
      have hpt : ∀ z ∈ bx (1 / 4), fderiv ℝ m.G z (Pi.single 1 1) 1 ^ 2 ≤
          5 / lam ^ 2 * (N ^ 2 * m.W z ^ 2 + 4 * (m.G z ⬝ᵥ m.G z) +
          Lam ^ 2 * fderiv ℝ m.G z (Pi.single 0 1) 0 ^ 2 +
          4 * Lam ^ 2 * fderiv ℝ m.G z (Pi.single 0 1) 1 ^ 2) := fun z hz =>
        m.second_normal hlam hLam hk (hb1 z hz) hz.2
      have hi : IntegrableOn (fun z => fderiv ℝ m.G z (Pi.single 1 1) 1 ^ 2) (bx (1 / 4)) := by
        refine (i3.const_mul (5 / lam ^ 2)).mono'
          ((m.measurable_second _ 1).pow_const 2).aestronglyMeasurable ?_
        refine (ae_restrict_iff' (measurableSet_bx _)).2 (Eventually.of_forall fun z hz => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt z hz
      refine ⟨hi, ?_⟩
      refine (setIntegral_mono_on hi (i3.const_mul (5 / lam ^ 2)) (measurableSet_bx _)
        hpt).trans ?_
      rw [integral_const_mul, integral_add i2 ((hT 1).1.const_mul (4 * Lam ^ 2)),
        integral_add i1 ((hT 0).1.const_mul (Lam ^ 2)),
        integral_add (iW.const_mul (N ^ 2)) (iG.const_mul 4), integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul]
      have hWM : ∫ z in bx (1 / 4), m.W z ^ 2 ≤ M :=
        setIntegral_mono_set (m.integrable_W_sq (by norm_num))
          (Eventually.of_forall fun z => sq_nonneg _) (bx_mono (by norm_num)).eventuallyLE
      have hsum : N ^ 2 * (∫ z in bx (1 / 4), m.W z ^ 2) +
          4 * (∫ z in bx (1 / 4), m.G z ⬝ᵥ m.G z) +
          Lam ^ 2 * (∫ z in bx (1 / 4), fderiv ℝ m.G z (Pi.single 0 1) 0 ^ 2) +
          4 * Lam ^ 2 * (∫ z in bx (1 / 4), fderiv ℝ m.G z (Pi.single 0 1) 1 ^ 2) ≤
          N ^ 2 * M + 4 * (K * M) + Lam ^ 2 * (K * M) + 4 * Lam ^ 2 * (K * M) := by
        have := (hT 0).2
        have := (hT 1).2
        gcongr
      have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 5 / lam ^ 2 by positivity)
      linarith
  revert j
  rw [Fin.forall_fin_two]
  exact ⟨case0 i, case1 i⟩

end HalfModel

end YauNodal.Boundary
