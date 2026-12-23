-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroEnergy

/-!
# Masses of the lift as products, for Lemma 4.5
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

namespace HalfModel

/-- Integrals of products over `ℝ³`. -/
theorem integral_e3 (S : Set E2) (T : Set ℝ) (f : E2 → ℝ) (g : ℝ → ℝ) :
    ∫ y in {y : E3 | y 1 ∈ T ∧ proj y ∈ S}, g (y 1) * f (proj y) =
      (∫ t in T, g t) * ∫ z in S, f z := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun p : ℝ × (Fin 2 → ℝ) => g p.1 * f p.2) (T ×ˢ S)
  have h2 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure E2)) g f T S
  rw [← h2]
  refine Eq.trans ?_ h
  have he : ∀ y : E3, MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1 y = (y 1, proj y) := by
    intro y
    refine Prod.ext rfl ?_
    ext j
    fin_cases j <;> rfl
  have hset : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1) ⁻¹' (T ×ˢ S) =
      {y : E3 | y 1 ∈ T ∧ proj y ∈ S} := by
    ext y
    rw [mem_preimage, he]
    exact Iff.rfl
  rw [hset]
  simp only [he]

variable {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)

theorem vv_sq (y : E3) : m.vv y ^ 2 = Real.exp (2 * m.k * y 1) * m.W (proj y) ^ 2 := by
  unfold vv
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The mass around the origin is a product. -/
theorem mass_eq (δ : ℝ) {r : ℝ} (hr : 0 < r) :
    m.mass δ 0 0 r = (∫ t in Ioo (-r) r, Real.exp (2 * m.k * t)) *
      ∫ z in {z ∈ box r | δ < z 1}, m.W z ^ 2 := by
  rw [← integral_e3]
  unfold mass
  have hset : {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < r} =
      {y : E3 | y 1 ∈ Ioo (-r) r ∧ proj y ∈ {z ∈ box r | δ < z 1}} := by
    ext y
    have h0 : y - pt 0 0 = y := by
      ext i; fin_cases i <;> simp [pt]
    simp only [mem_ofPred_eq, h0, pi_norm_lt_iff hr, Fin.forall_fin_succ,
      Real.norm_eq_abs, mem_Ioo, box, proj, cons_val_zero, cons_val_one, ← abs_lt]
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩
      exact ⟨h3, ⟨h2, h4⟩, h1⟩
    · rintro ⟨h3, ⟨h2, h4⟩, h1⟩
      exact ⟨h1, h2, h3, h4, fun i => i.elim0⟩
  rw [hset]
  simp only [vv_sq]

theorem exp_integrable (k r : ℝ) : IntegrableOn (fun t => Real.exp (2 * k * t)) (Ioo (-r) r) :=
  ((by fun_prop : Continuous fun t => Real.exp (2 * k * t)).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem exp_nonneg (k r : ℝ) : 0 ≤ ∫ t in Ioo (-r) r, Real.exp (2 * k * t) :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem exp_mono (k : ℝ) {r r' : ℝ} (h : r ≤ r') :
    ∫ t in Ioo (-r) r, Real.exp (2 * k * t) ≤ ∫ t in Ioo (-r') r', Real.exp (2 * k * t) :=
  setIntegral_mono_set (exp_integrable k r') (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Ioo_subset_Ioo (by linarith) h).eventuallyLE

theorem exp_lower {k : ℝ} (hk : 0 ≤ k) :
    Real.exp (-k) ≤ ∫ t in Ioo (-(1 / 2) : ℝ) (1 / 2), Real.exp (2 * k * t) := by
  have h1 : ∫ _ in Ioo (-(1 / 2) : ℝ) (1 / 2), Real.exp (-k) = Real.exp (-k) := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  rw [← h1]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (exp_integrable k _)
    measurableSet_Ioo fun t ht => Real.exp_le_exp.2 ?_
  nlinarith [ht.1]

theorem exp_upper {k κ r : ℝ} (hk : 0 ≤ k) (hκ : k ≤ κ) (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    ∫ t in Ioo (-r) r, Real.exp (2 * k * t) ≤ 2 * Real.exp (2 * κ) := by
  have h1 : ∫ _ in Ioo (-r) r, Real.exp (2 * κ) = 2 * r * Real.exp (2 * κ) := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring
  have h2 : ∫ t in Ioo (-r) r, Real.exp (2 * k * t) ≤ ∫ _ in Ioo (-r) r, Real.exp (2 * κ) := by
    refine setIntegral_mono_on (exp_integrable k _) (integrableOn_const (by simp))
      measurableSet_Ioo fun t ht => Real.exp_le_exp.2 ?_
    nlinarith [ht.2]
  rw [h1] at h2
  have := Real.exp_pos (2 * κ)
  nlinarith

theorem mass_nonneg (δ x s r : ℝ) : 0 ≤ m.mass δ x s r := integral_nonneg fun _ => sq_nonneg _

/-- Masses are monotone in the ball and in the level. -/
theorem mass_mono {δ δ' r r' : ℝ} (hδ : 0 ≤ δ') (hδδ : δ' ≤ δ) (hr : 0 < r) (hrr : r ≤ r')
    (hR : r' < R) : m.mass δ 0 0 r ≤ m.mass δ' 0 0 r' := by
  rw [m.mass_eq δ hr, m.mass_eq δ' (hr.trans_le hrr)]
  have hi : IntegrableOn (fun z => m.W z ^ 2) {z ∈ box r' | δ' < z 1} :=
    (m.integrable_W_sq hR).mono_set fun z hz => ⟨hz.1, hδ.trans_lt hz.2⟩
  refine mul_le_mul (exp_mono _ hrr) ?_ (integral_nonneg fun _ => sq_nonneg _) (exp_nonneg _ _)
  have hsub : {z ∈ box r | δ < z 1} ⊆ {z ∈ box r' | δ' < z 1} := fun z hz =>
    ⟨⟨hz.1.1.trans_le hrr, hz.1.2.trans_le hrr⟩, hδδ.trans_lt hz.2⟩
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE

/-- The planar integral is bounded by the mass. -/
theorem planar_le_mass {κ : ℝ} (hκ : m.k ≤ κ) :
    ∫ z in bx (1 / 2), m.W z ^ 2 ≤ Real.exp κ * m.mass 0 0 0 (1 / 2) := by
  rw [m.mass_eq 0 (by norm_num)]
  have h1 := exp_lower m.k_nonneg
  have h2 : 0 ≤ ∫ z in bx (1 / 2), m.W z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h3 : 1 ≤ Real.exp κ * ∫ t in Ioo (-(1 / 2) : ℝ) (1 / 2), Real.exp (2 * m.k * t) := by
    calc (1 : ℝ) = Real.exp m.k * Real.exp (-m.k) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.2 hκ) h1 (Real.exp_pos _).le (Real.exp_pos _).le
  have h4 := mul_le_mul_of_nonneg_right h3 h2
  rw [one_mul, mul_assoc] at h4
  exact h4

/-- The part of a mass below a level. -/
theorem mass_layer {κ ρ s : ℝ} (hκ : m.k ≤ κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 8) (hR : 1 / 8 < R)
    (hs : 0 ≤ s) :
    m.mass 0 0 0 ρ ≤ m.mass s 0 0 ρ + 2 * Real.exp (2 * κ) *
      ∫ z in {z ∈ bx (1 / 8) | z 1 ≤ s}, m.W z ^ 2 := by
  rw [m.mass_eq 0 hρ, m.mass_eq s hρ]
  set E := ∫ t in Ioo (-ρ) ρ, Real.exp (2 * m.k * t) with hE
  have hE0 : 0 ≤ E := exp_nonneg _ _
  have hE1 : E ≤ 2 * Real.exp (2 * κ) := exp_upper m.k_nonneg hκ hρ.le (by linarith)
  have hi : IntegrableOn (fun z => m.W z ^ 2) (bx (1 / 8)) := m.integrable_W_sq hR
  have hsub : {z ∈ box ρ | 0 < z 1} ⊆ bx (1 / 8) := bx_mono hρ1
  have mA : MeasurableSet {z : E2 | z 1 ≤ s} := measurableSet_le (measurable_pi_apply 1) measurable_const
  have h1 : ∫ z in {z ∈ box ρ | 0 < z 1}, m.W z ^ 2 =
      (∫ z in {z ∈ box ρ | 0 < z 1} ∩ {z | z 1 ≤ s}, m.W z ^ 2) +
        ∫ z in {z ∈ box ρ | 0 < z 1} \ {z | z 1 ≤ s}, m.W z ^ 2 :=
    (integral_inter_add_sdiff mA (hi.mono_set hsub)).symm
  have h2 : {z ∈ box ρ | 0 < z 1} \ {z | z 1 ≤ s} = {z ∈ box ρ | s < z 1} := by
    ext z
    exact ⟨fun h => ⟨h.1.1, not_le.1 h.2⟩, fun h => ⟨⟨h.1, hs.trans_lt h.2⟩, not_le.2 h.2⟩⟩
  have h3 : ∫ z in {z ∈ box ρ | 0 < z 1} ∩ {z | z 1 ≤ s}, m.W z ^ 2 ≤
      ∫ z in {z ∈ bx (1 / 8) | z 1 ≤ s}, m.W z ^ 2 := by
    have hsub' : {z ∈ box ρ | 0 < z 1} ∩ {z | z 1 ≤ s} ⊆ {z ∈ bx (1 / 8) | z 1 ≤ s} :=
      fun z hz => ⟨hsub hz.1, hz.2⟩
    exact setIntegral_mono_set (hi.mono_set fun z hz => hz.1)
      (Eventually.of_forall fun _ => sq_nonneg _) hsub'.eventuallyLE
  have h4 : 0 ≤ ∫ z in {z ∈ bx (1 / 8) | z 1 ≤ s}, m.W z ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [h1, h2, mul_add]
  have h5 := mul_le_mul_of_nonneg_left h3 hE0
  have h6 := mul_le_mul_of_nonneg_right hE1 h4
  linarith

end HalfModel

end YauNodal.Boundary
