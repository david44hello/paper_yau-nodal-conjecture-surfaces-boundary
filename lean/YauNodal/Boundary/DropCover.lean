-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.CauchySpread
public import YauNodal.Boundary.Tree

/-!
# The thin layer is covered by small balls on which `v` is small
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

private lemma div_mul_left_eq (a b c : ℝ) : a / (b * c) = (a / c) / b := by
  rw [div_eq_mul_inv, _root_.mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma div_le_div_left_pos {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b) :
    a / b ≤ a / c := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have hbc : 0 < b * c := mul_pos hb hc
  refine le_of_mul_le_mul_right ?_ hbc
  have h1 : a / b * (b * c) = a * c := by field_simp
  have h2 : a / c * (b * c) = a * b := by field_simp
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hcb ha

private lemma div_lt_div_of_mul {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hbd : 0 < b * d := mul_pos hb hd
  refine lt_of_mul_lt_mul_right ?_ hbd.le
  have h1 : a / b * (b * d) = a * d := by field_simp
  have h2 : c / d * (b * d) = c * b := by field_simp
  rw [h1, h2]
  exact h

private lemma pow_four_le_pow_four {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 4 ≤ b ^ 4 := by
  have h2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith

private lemma one_le_two_pow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    linarith

private lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma abs_coord_le_norm (y : E3) (i : Fin 3) : |y i| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm y i

private lemma pt_zero_zero : pt 0 0 = (0 : E3) := by
  ext i
  fin_cases i <;> simp [pt]

private lemma norm_pt_le (x s : ℝ) : ‖pt x s‖ ≤ |x| + |s| := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · simpa [pt, Real.norm_eq_abs] using le_add_of_nonneg_right (abs_nonneg s)
  · simp [pt]
    positivity
  · simpa [pt, Real.norm_eq_abs] using le_add_of_nonneg_left (abs_nonneg x)

private lemma isOpen_halfBall_pt (p : E3) (r : ℝ) :
    IsOpen {y : E3 | 0 < y 2 ∧ ‖y - p‖ < r} :=
  (isOpen_lt continuous_const (continuous_apply 2)).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

private lemma integrableOn_vv_sq_of_box {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {s : Set E3} {Mx Ms : ℝ} (Mt : ℝ)
    (hMx : Mx < R) (hMs : Ms < R)
    (hs : ∀ y ∈ s, |y 0| ≤ Mx ∧ |y 1| ≤ Mt ∧ 0 ≤ y 2 ∧ y 2 ≤ Ms) :
    IntegrableOn (fun y => m.vv y ^ 2) s := by
  let Kbox : Set E3 := Set.Icc ![-Mx, -Mt, 0] ![Mx, Mt, Ms]
  have hs_sub : s ⊆ Kbox := by
    intro y hy
    rcases hs y hy with ⟨h0, h1, h20, h2s⟩
    constructor <;> intro i <;> fin_cases i
    · simpa using (abs_le.mp h0).1
    · simpa using (abs_le.mp h1).1
    · simpa using h20
    · simpa using (abs_le.mp h0).2
    · simpa using (abs_le.mp h1).2
    · simpa using h2s
  have hK_sub : Kbox ⊆ liftU R ∩ {y : E3 | 0 ≤ y 2} := by
    intro y hy
    have h0 : |y 0| ≤ Mx := abs_le.mpr ⟨by simpa using hy.1 0, by simpa using hy.2 0⟩
    have h20 : 0 ≤ y 2 := by simpa using hy.1 2
    have h2s : y 2 ≤ Ms := by simpa using hy.2 2
    refine ⟨⟨lt_of_le_of_lt h0 hMx, ?_⟩, h20⟩
    rw [abs_of_nonneg h20]
    exact lt_of_le_of_lt h2s hMs
  have hcont : ContinuousOn (fun y => m.vv y ^ 2) Kbox :=
    ((m.lift 0 le_rfl).contv.mono hK_sub).pow 2
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set hs_sub

private lemma mass_mono_ball {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {x₁ s₁ r₁ x₂ s₂ r₂ : ℝ}
    (hx₂ : |x₂| + r₂ < R) (hs₂R : s₂ + r₂ < R)
    (hsub : {y : E3 | 0 < y 2 ∧ ‖y - pt x₁ s₁‖ < r₁} ⊆
      {y : E3 | 0 < y 2 ∧ ‖y - pt x₂ s₂‖ < r₂}) :
    m.mass 0 x₁ s₁ r₁ ≤ m.mass 0 x₂ s₂ r₂ := by
  unfold mass
  apply setIntegral_mono_set
  · refine integrableOn_vv_sq_of_box m r₂ hx₂ hs₂R ?_
    intro y hy
    have h0 : |y 0 - x₂| ≤ r₂ := by
      have := abs_coord_le_norm (y - pt x₂ s₂) 0
      simpa [pt] using le_trans this hy.2.le
    have h1 : |y 1| ≤ r₂ := by
      have := abs_coord_le_norm (y - pt x₂ s₂) 1
      simpa [pt] using le_trans this hy.2.le
    have h2 : |y 2 - s₂| ≤ r₂ := by
      have := abs_coord_le_norm (y - pt x₂ s₂) 2
      simpa [pt] using le_trans this hy.2.le
    refine ⟨?_, h1, hy.1.le, ?_⟩
    · have htri : |y 0| ≤ |y 0 - x₂| + |x₂| := by
        simpa using abs_sub_le (y 0) x₂ 0
      linarith
    · linarith [(abs_le.mp h2).2]
  · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
  · exact Filter.Eventually.of_forall fun _ hy => hsub hy

private lemma integral_shift_dir1 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    (x t s ρ : ℝ) :
    ∫ y in {y : E3 | 0 < y 2 ∧ ‖y - ![x, t, s]‖ < ρ}, m.vv y ^ 2 =
      Real.exp (2 * m.k * t) * m.mass 0 x s ρ := by
  let e : E3 := ![0, t, 0]
  let S₁ : Set E3 := {y : E3 | 0 < y 2 ∧ ‖y - pt x s‖ < ρ}
  let S₂ : Set E3 := {y : E3 | 0 < y 2 ∧ ‖y - ![x, t, s]‖ < ρ}
  have hS₁ : MeasurableSet S₁ := (isOpen_halfBall_pt (pt x s) ρ).measurableSet
  have hS₂ : MeasurableSet S₂ := (isOpen_halfBall_pt ![x, t, s] ρ).measurableSet
  have hpt_add : pt x s + e = ![x, t, s] := by
    ext i
    fin_cases i <;> simp [pt, e]
  have hmem : ∀ y : E3, y + e ∈ S₂ ↔ y ∈ S₁ := by
    intro y
    have hy2 : (y + e) 2 = y 2 := by simp [e]
    have hsub : y + e - ![x, t, s] = y - pt x s := by
      rw [← hpt_add]
      abel
    simp only [S₁, S₂, Set.mem_setOf_eq, hy2, hsub]
  have hvv : ∀ y : E3, m.vv (y + e) ^ 2 = Real.exp (2 * m.k * t) * m.vv y ^ 2 := by
    intro y
    have hproj : proj (y + e) = proj y := by
      ext i
      fin_cases i <;> simp [proj, e]
    have hy1 : (y + e) 1 = y 1 + t := by simp [e]
    unfold vv
    rw [hproj, hy1, mul_add, Real.exp_add]
    have hexp2 : Real.exp (m.k * t) ^ 2 = Real.exp (2 * m.k * t) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc (Real.exp (m.k * y 1) * Real.exp (m.k * t) * m.W (proj y)) ^ 2
        = Real.exp (m.k * t) ^ 2 * (Real.exp (m.k * y 1) * m.W (proj y)) ^ 2 := by ring
      _ = Real.exp (2 * m.k * t) * (Real.exp (m.k * y 1) * m.W (proj y)) ^ 2 := by rw [hexp2]
  change ∫ y in S₂, m.vv y ^ 2 = Real.exp (2 * m.k * t) * ∫ y in S₁, m.vv y ^ 2
  rw [← integral_indicator hS₂, ← integral_indicator hS₁, ← integral_const_mul]
  rw [← integral_add_right_eq_self (S₂.indicator fun z => m.vv z ^ 2) e]
  congr 1
  funext y
  by_cases hy : y ∈ S₁
  · have hy2 : y + e ∈ S₂ := (hmem y).mpr hy
    simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hy2, hvv]
  · have hy2 : y + e ∉ S₂ := fun h => hy ((hmem y).mp h)
    simp [Set.indicator, hy, hy2]

private lemma setIntegral_le_sum_of_subset_biUnion {ι : Type*} (s : Finset ι)
    {A : Set E3} {B : ι → Set E3} {f : E3 → ℝ}
    (hA_meas : MeasurableSet A)
    (hB_meas : ∀ i ∈ s, MeasurableSet (B i))
    (hf_nonneg : ∀ y, 0 ≤ f y)
    (hA_int : IntegrableOn f A)
    (hB_int : ∀ i ∈ s, IntegrableOn f (B i))
    (hcov : A ⊆ ⋃ i ∈ s, B i) :
    ∫ y in A, f y ≤ ∑ i ∈ s, ∫ y in B i, f y := by
  rw [← integral_indicator hA_meas]
  have hint : ∀ i ∈ s, Integrable ((B i).indicator f) volume := fun i hi =>
    (integrable_indicator_iff (hB_meas i hi)).mpr (hB_int i hi)
  have hsum_eq : ∑ i ∈ s, ∫ y in B i, f y = ∫ y, ∑ i ∈ s, (B i).indicator f y := by
    rw [integral_finset_sum s hint]
    exact Finset.sum_congr rfl fun i hi => (integral_indicator (hB_meas i hi)).symm
  rw [hsum_eq]
  apply integral_mono
  · exact (integrable_indicator_iff hA_meas).mpr hA_int
  · exact integrable_finset_sum s hint
  · intro y
    have hterm_nonneg : ∀ k ∈ s, 0 ≤ (B k).indicator f y := fun k _ => by
      by_cases hk : y ∈ B k <;> simp [Set.indicator, hk, hf_nonneg]
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      rcases Set.mem_iUnion.mp (hcov hy) with ⟨i, hiU⟩
      rcases Set.mem_iUnion.mp hiU with ⟨hi, hyB⟩
      have hle : (B i).indicator f y ≤ ∑ k ∈ s, (B k).indicator f y :=
        Finset.single_le_sum hterm_nonneg hi
      rwa [Set.indicator_of_mem hyB] at hle
    · simp only [Set.indicator, hy, ite_false]
      exact Finset.sum_nonneg hterm_nonneg

private lemma mass_zero_bound {L r₀ ℓ μ N : ℝ} {q : ℕ}
    (hL : 1 ≤ L) (hr₀ : 0 < r₀) (hℓ_pos : 0 < ℓ) (hℓ_r0 : ℓ ≤ r₀ / 2)
    (hLℓ_lt1 : L * ℓ < 1) (hμ_lt1 : μ < 1)
    (hq_pow : L * ℓ / (2 : ℝ) ^ q ≤ μ)
    (m : HalfModel 1 lam Lam 1)
    (hmass :
      ∀ (m : HalfModel 1 lam Lam 1) (x s r : ℝ),
        0 ≤ s → 0 < r → r ≤ r₀ →
        |x| + L * r < 1 → s + L * r < 1 →
          L⁻¹ * r ^ 4 * m.mass 0 x s (r / L) ≤ m.ht x s r ∧
          m.ht x s r ≤ L * r ^ 4 * m.mass 0 x s (L * r) ∧
          (∀ r', 0 < r' → r' ≤ r → m.ht x s r' ≤ m.ht x s r))
    (hht_pos : ∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
      0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r)
    (hlog_q : Real.log (m.ht 0 0 ℓ) -
        Real.log (m.ht 0 0 (ℓ / (2 : ℝ) ^ q)) ≤ (q : ℝ) * N) :
    m.mass 0 0 0 (ℓ / L) ≤ L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 μ := by
  have hL_pos : 0 < L := by linarith
  have hℓ_le_r0 : ℓ ≤ r₀ := by linarith
  have h2q_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_two_pow q
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by linarith
  have hrq_pos : 0 < ℓ / (2 : ℝ) ^ q := div_pos hℓ_pos h2q_pos
  have hrq_le : ℓ / (2 : ℝ) ^ q ≤ ℓ := div_le_self hℓ_pos.le h2q_ge1
  have h1 : L⁻¹ * ℓ ^ 4 * m.mass 0 0 0 (ℓ / L) ≤ m.ht 0 0 ℓ :=
    (hmass m 0 0 ℓ le_rfl hℓ_pos hℓ_le_r0 (by simpa using hLℓ_lt1) (by simpa using hLℓ_lt1)).1
  have hht1 : 0 < m.ht 0 0 ℓ :=
    hht_pos 0 0 ℓ (by simp; linarith) le_rfl hℓ_pos.le hℓ_pos (by linarith)
  have hht2 : 0 < m.ht 0 0 (ℓ / (2 : ℝ) ^ q) :=
    hht_pos 0 0 (ℓ / (2 : ℝ) ^ q) (by simp; linarith) le_rfl hℓ_pos.le hrq_pos (by linarith)
  have h2 : m.ht 0 0 ℓ ≤ m.ht 0 0 (ℓ / (2 : ℝ) ^ q) * Real.exp ((q : ℝ) * N) := by
    have hlog : Real.log (m.ht 0 0 ℓ) ≤
        Real.log (m.ht 0 0 (ℓ / (2 : ℝ) ^ q)) + (q : ℝ) * N := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hht1, Real.exp_add, Real.exp_log hht2] at hexp
    exact hexp
  have hLrq_lt1 : L * (ℓ / (2 : ℝ) ^ q) < 1 := by
    have : L * (ℓ / (2 : ℝ) ^ q) ≤ L * ℓ := mul_le_mul_of_nonneg_left hrq_le hL_pos.le
    linarith
  have h3 : m.ht 0 0 (ℓ / (2 : ℝ) ^ q) ≤
      L * (ℓ / (2 : ℝ) ^ q) ^ 4 * m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q)) :=
    (hmass m 0 0 (ℓ / (2 : ℝ) ^ q) le_rfl hrq_pos (le_trans hrq_le hℓ_le_r0)
      (by simpa using hLrq_lt1) (by simpa using hLrq_lt1)).2.1
  have hmass_le : m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q)) ≤ m.mass 0 0 0 μ := by
    apply mass_mono_ball m (by simpa using hμ_lt1) (by simpa using hμ_lt1)
    intro y hy
    refine ⟨hy.1, lt_of_lt_of_le hy.2 ?_⟩
    rw [← mul_div_assoc]
    exact hq_pow
  have hmass_nonneg : 0 ≤ m.mass 0 0 0 μ := integral_nonneg fun _ => sq_nonneg _
  have h3' : m.ht 0 0 (ℓ / (2 : ℝ) ^ q) ≤ L * ℓ ^ 4 * m.mass 0 0 0 μ := by
    calc m.ht 0 0 (ℓ / (2 : ℝ) ^ q)
        ≤ L * (ℓ / (2 : ℝ) ^ q) ^ 4 * m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q)) := h3
      _ ≤ L * (ℓ / (2 : ℝ) ^ q) ^ 4 * m.mass 0 0 0 μ :=
            mul_le_mul_of_nonneg_left hmass_le (by positivity)
      _ ≤ L * ℓ ^ 4 * m.mass 0 0 0 μ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_four_le_pow_four hrq_pos.le hrq_le) hL_pos.le)
              hmass_nonneg
  have hcomb : L⁻¹ * ℓ ^ 4 * m.mass 0 0 0 (ℓ / L) ≤
      L⁻¹ * ℓ ^ 4 * (L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 μ) := by
    have heq : L⁻¹ * ℓ ^ 4 * (L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 μ) =
        L * ℓ ^ 4 * m.mass 0 0 0 μ * Real.exp ((q : ℝ) * N) := by
      have hL_ne : L ≠ 0 := hL_pos.ne'
      field_simp
    rw [heq]
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3' (Real.exp_pos _).le))
  exact le_of_mul_le_mul_left hcomb (by positivity)

private lemma one_ball_bound {K L r₀ ℓ μ N x s r : ℝ} {J q : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hr₀ : 0 < r₀)
    (hℓ_pos : 0 < ℓ) (hℓ_14 : ℓ ≤ 1 / 4) (hℓ_r0 : ℓ ≤ r₀ / 2)
    (hKℓ : K * ℓ ≤ 1 / 16)
    (hμ_le : μ ≤ ℓ / (8 * L))
    (hD_lt_J : 64 * L ^ 3 < (J : ℝ))
    (hx_bound : |x| ≤ 2 * μ + (ℓ / (J : ℝ)) / 2)
    (hs0 : 0 ≤ s) (hs_le : s ≤ ℓ / (J : ℝ))
    (hr0 : 0 < r) (hr_le : r ≤ ℓ / (J : ℝ))
    (m : HalfModel 1 lam Lam 1)
    (hdecay :
      ∀ (m : HalfModel 1 lam Lam 1) (x s r σ T N : ℝ),
        0 ≤ s → 0 < r → 2 * r ≤ σ → σ < T → T ≤ r₀ →
        |x| + K * T < 1 → s + K * T < 1 →
        |x| + L * T < 1 → s + L * T < 1 →
        0 < m.ht x s T →
        N / 2 < Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r) →
          m.mass 0 x s (σ / L) ≤
            L ^ 2 * (T / σ) ^ 4 *
              Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) *
              m.mass 0 x s (L * T))
    (hht_pos : ∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
      0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r)
    (hlog : N / 2 < Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r))
    (hmass0 : m.mass 0 0 0 (ℓ / L) ≤ L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 μ) :
    m.mass 0 x s (8 * ℓ / (J : ℝ)) ≤
      L ^ 4 * (J : ℝ) ^ 4 * Real.exp ((q : ℝ) * N) *
        Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
        m.mass 0 0 0 μ := by
  have hL_pos : 0 < L := by linarith
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hℓ_ne : ℓ ≠ 0 := hℓ_pos.ne'
  have hD_ge1 : 1 ≤ 64 * L ^ 3 := by
    have : 1 ≤ L ^ 2 := by nlinarith
    nlinarith
  have h64L_lt_J : 64 * L < (J : ℝ) := by
    have : L ≤ L ^ 3 := by nlinarith
    linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by linarith
  have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by linarith
  let σ : ℝ := 8 * L * ℓ / (J : ℝ)
  let T : ℝ := ℓ / (8 * L ^ 2)
  have hT_pos : 0 < T := div_pos hℓ_pos (by positivity)
  have hT_le_ℓ : T ≤ ℓ := div_le_self hℓ_pos.le (by nlinarith)
  have hℓL_pos : 0 < ℓ / L := div_pos hℓ_pos hL_pos
  have hℓL_le : ℓ / L ≤ ℓ := div_le_self hℓ_pos.le hL
  have hℓJ_64 : ℓ / (J : ℝ) ≤ (ℓ / L) / 64 := by
    calc ℓ / (J : ℝ)
        ≤ ℓ / (64 * L) := div_le_div_left_pos hℓ_pos.le (by positivity) h64L_lt_J.le
      _ = (ℓ / L) / 64 := div_mul_left_eq ℓ 64 L
  have hℓJ_le_ℓ : ℓ / (J : ℝ) ≤ ℓ := div_le_self hℓ_pos.le hJ_ge1
  have hx_le_2L : |x| ≤ (ℓ / L) / 2 := by
    have hμ_eq : ℓ / (8 * L) = (ℓ / L) / 8 := div_mul_left_eq ℓ 8 L
    linarith
  have hx_le_half : |x| ≤ ℓ / 2 := by linarith
  have hLT_eq : L * T = (ℓ / L) / 8 := by
    dsimp only [T]
    field_simp
  have h2r_le_σ : 2 * r ≤ σ := by
    have hσ_eq : σ = 8 * L * (ℓ / (J : ℝ)) := by
      dsimp only [σ]
      rw [mul_div_assoc]
    have hℓJ_pos : 0 < ℓ / (J : ℝ) := div_pos hℓ_pos hJ_pos
    nlinarith
  have hσ_lt_T : σ < T := by
    dsimp only [σ, T]
    apply div_lt_div_of_mul hJ_pos (by positivity)
    have hmul : 8 * L * ℓ * (8 * L ^ 2) = ℓ * (64 * L ^ 3) := by ring
    rw [hmul]
    exact mul_lt_mul_of_pos_left hD_lt_J hℓ_pos
  have hT_le_r0 : T ≤ r₀ := by linarith
  have hKT_le : K * T ≤ 1 / 16 := by
    have : K * T ≤ K * ℓ := mul_le_mul_of_nonneg_left hT_le_ℓ (by linarith)
    linarith
  have hxKT : |x| + K * T < 1 := by linarith
  have hsKT : s + K * T < 1 := by linarith
  have hxLT : |x| + L * T < 1 := by linarith
  have hsLT : s + L * T < 1 := by linarith
  have hhtT : 0 < m.ht x s T :=
    hht_pos x s T hx_le_half hs0 (le_trans hs_le hℓJ_le_ℓ) hT_pos (by linarith)
  have hdec := hdecay m x s r σ T N hs0 hr0 h2r_le_σ hσ_lt_T hT_le_r0
    hxKT hsKT hxLT hsLT hhtT hlog
  have hσL : σ / L = 8 * ℓ / (J : ℝ) := by
    dsimp only [σ]
    field_simp
  have hTσ : T / σ = (J : ℝ) / (64 * L ^ 3) := by
    dsimp only [σ, T]
    field_simp
    ring
  have hσT : σ / T = 64 * L ^ 3 / (J : ℝ) := by
    dsimp only [σ, T]
    field_simp
    ring
  have hN_eq : N / (2 * K * Real.log 2) = 1 / (2 * K * Real.log 2) * N := by ring
  rw [hσL, hTσ, hσT, hN_eq] at hdec
  have hmass_sub : m.mass 0 x s (L * T) ≤ m.mass 0 0 0 (ℓ / L) := by
    have hℓL_lt1 : ℓ / L < 1 := by linarith
    apply mass_mono_ball m (by simpa using hℓL_lt1) (by simpa using hℓL_lt1)
    intro y hy
    refine ⟨hy.1, ?_⟩
    rw [pt_zero_zero, sub_zero]
    have htri : ‖y‖ ≤ ‖y - pt x s‖ + ‖pt x s‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - pt x s) (pt x s)
    have hpt : ‖pt x s‖ ≤ |x| + s := by
      simpa [abs_of_nonneg hs0] using norm_pt_le x s
    linarith [hy.2, htri, hpt, hLT_eq, hx_le_2L, hs_le, hℓJ_64, hℓL_pos]
  have hJD4 : ((J : ℝ) / (64 * L ^ 3)) ^ 4 ≤ (J : ℝ) ^ 4 :=
    pow_four_le_pow_four (by positivity) (div_le_self hJ_pos.le hD_ge1)
  have hmass_LT_nonneg : 0 ≤ m.mass 0 x s (L * T) := integral_nonneg fun _ => sq_nonneg _
  have hmass_chain : m.mass 0 x s (L * T) ≤ L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 μ :=
    le_trans hmass_sub hmass0
  have hstep1 :
      L ^ 2 * ((J : ℝ) / (64 * L ^ 3)) ^ 4 *
        Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
        m.mass 0 x s (L * T) ≤
      L ^ 2 * (J : ℝ) ^ 4 *
        Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
        m.mass 0 x s (L * T) := by
    have hcoeff : L ^ 2 * ((J : ℝ) / (64 * L ^ 3)) ^ 4 ≤ L ^ 2 * (J : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hJD4 (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le) hmass_LT_nonneg
  have hstep2 :
      L ^ 2 * (J : ℝ) ^ 4 *
        Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
        m.mass 0 x s (L * T) ≤
      L ^ 2 * (J : ℝ) ^ 4 *
        Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
        (L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 μ) :=
    mul_le_mul_of_nonneg_left hmass_chain (by positivity)
  calc m.mass 0 x s (8 * ℓ / (J : ℝ))
      ≤ L ^ 2 * ((J : ℝ) / (64 * L ^ 3)) ^ 4 *
          Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
          m.mass 0 x s (L * T) := hdec
    _ ≤ L ^ 2 * (J : ℝ) ^ 4 *
          Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
          m.mass 0 x s (L * T) := hstep1
    _ ≤ L ^ 2 * (J : ℝ) ^ 4 *
          Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
          (L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 μ) := hstep2
    _ = L ^ 4 * (J : ℝ) ^ 4 * Real.exp ((q : ℝ) * N) *
          Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
          m.mass 0 0 0 μ := by ring

private lemma layer_covering {ℓ μ : ℝ} {J : ℕ}
    (hℓ_pos : 0 < ℓ) (hμ_pos : 0 < μ) (hμ_8 : μ ≤ ℓ / 8)
    (hJ_ge2 : (2 : ℝ) ≤ (J : ℝ)) (hℓJ_le_μ4 : ℓ / (J : ℝ) ≤ μ / 4)
    (x_of s_of : Fin J → ℝ)
    (hx_wit : ∀ i : Fin J, |x_of i - child 0 ℓ J i| ≤ (ℓ / (J : ℝ)) / 2)
    (hs0_wit : ∀ i : Fin J, 0 ≤ s_of i)
    (hs_wit : ∀ i : Fin J, s_of i ≤ ℓ / (J : ℝ)) :
    {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧ 0 < y 2 ∧ y 2 ≤ 3 * ℓ / (J : ℝ)} ⊆
      ⋃ p ∈ (Finset.univ.filter (fun i : Fin J => |child 0 ℓ J i| ≤ 2 * μ) ×ˢ
              (Finset.univ : Finset (Fin (2 * J + 1)))),
        {y : E3 | 0 < y 2 ∧
          ‖y - ![x_of p.1, ((p.2.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)), s_of p.1]‖ <
            8 * ℓ / (J : ℝ)} := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by linarith only [hJ_ge2]
  have hℓ_ne : ℓ ≠ 0 := hℓ_pos.ne'
  have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
  have hℓJ_pos : 0 < ℓ / (J : ℝ) := div_pos hℓ_pos hJ_pos
  have hℓJ_ne : ℓ / (J : ℝ) ≠ 0 := hℓJ_pos.ne'
  have h3ℓJ_eq : 3 * ℓ / (J : ℝ) = 3 * (ℓ / (J : ℝ)) := mul_div_assoc 3 ℓ (J : ℝ)
  have h8ℓJ_eq : 8 * ℓ / (J : ℝ) = 8 * (ℓ / (J : ℝ)) := mul_div_assoc 8 ℓ (J : ℝ)
  intro y hy
  rcases hy with ⟨hy0, hy1, hy2_pos, hy2_le⟩
  let u : ℝ := (y 0 + ℓ / 2) / (ℓ / (J : ℝ))
  have hu_pos : 0 < u := by
    have hy0_lb : -(ℓ / 8) ≤ y 0 := by linarith only [(abs_le.mp hy0).1, hμ_8]
    exact div_pos (by linarith only [hy0_lb, hℓ_pos]) hℓJ_pos
  have hu_lt_J : u < (J : ℝ) := by
    have hy0_ub : y 0 + ℓ / 2 < ℓ := by linarith only [(abs_le.mp hy0).2, hμ_8, hℓ_pos]
    have hdiv : (y 0 + ℓ / 2) / (ℓ / (J : ℝ)) < ℓ / (ℓ / (J : ℝ)) :=
      div_lt_div_of_pos_right hy0_ub hℓJ_pos
    have heq : ℓ / (ℓ / (J : ℝ)) = (J : ℝ) := by field_simp
    rwa [heq] at hdiv
  let n : ℕ := ⌊u⌋₊
  have hn_le : (n : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hn_lt : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
  have hn_lt_J : n < J := by exact_mod_cast (lt_of_le_of_lt hn_le hu_lt_J)
  let i : Fin J := ⟨n, hn_lt_J⟩
  have hy0_child : |y 0 - child 0 ℓ J i| ≤ (ℓ / (J : ℝ)) / 2 := by
    have hy0_eq : y 0 = u * (ℓ / (J : ℝ)) - ℓ / 2 := by
      dsimp only [u]
      rw [div_mul_cancel₀ _ hℓJ_ne]
      ring
    have hdiff : y 0 - child 0 ℓ J i = (u - (n : ℝ) - 1 / 2) * (ℓ / (J : ℝ)) := by
      unfold child
      rw [hy0_eq]
      dsimp only [i]
      ring
    rw [hdiff, abs_mul, abs_of_pos hℓJ_pos]
    have hmid : |u - (n : ℝ) - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith only [hn_le], by linarith only [hn_lt]⟩
    have hmul := mul_le_mul_of_nonneg_right hmid hℓJ_pos.le
    linarith only [hmul]
  have hi_good : i ∈ Finset.univ.filter (fun i : Fin J => |child 0 ℓ J i| ≤ 2 * μ) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have htri : |child 0 ℓ J i| ≤ |child 0 ℓ J i - y 0| + |y 0| := by
      simpa using abs_sub_le (child 0 ℓ J i) (y 0) 0
    rw [abs_sub_comm] at htri
    linarith only [htri, hy0_child, hy0, hℓJ_le_μ4, hμ_pos]
  let v : ℝ := y 1 / (ℓ / (J : ℝ))
  let j : ℤ := ⌊v⌋
  have hj_le : (j : ℝ) ≤ v := Int.floor_le v
  have hj_lt : v < (j : ℝ) + 1 := Int.lt_floor_add_one v
  have hv_abs : |v| ≤ (J : ℝ) / 8 := by
    have h1 : |y 1| ≤ ℓ / 8 := le_trans hy1 hμ_8
    have hv_eq : |v| = |y 1| / (ℓ / (J : ℝ)) := by
      dsimp only [v]
      rw [abs_div, abs_of_pos hℓJ_pos]
    rw [hv_eq]
    calc |y 1| / (ℓ / (J : ℝ))
        ≤ (ℓ / 8) / (ℓ / (J : ℝ)) := div_le_div_of_nonneg_right h1 hℓJ_pos.le
      _ = (J : ℝ) / 8 := by field_simp
  have hj_upper : j ≤ (J : ℤ) := by
    have : (j : ℝ) ≤ (J : ℝ) := by linarith only [hj_le, (abs_le.mp hv_abs).2, hJ_pos]
    exact_mod_cast this
  have hj_lower : -(J : ℤ) ≤ j := by
    have : -(J : ℝ) ≤ (j : ℝ) := by linarith only [hj_lt, (abs_le.mp hv_abs).1, hJ_ge2]
    exact_mod_cast this
  let m_nat : ℕ := (j + (J : ℤ)).toNat
  have hm_int : (m_nat : ℤ) = j + (J : ℤ) := Int.toNat_of_nonneg (by omega)
  have hm_lt : m_nat < 2 * J + 1 := by omega
  have hm_eq : (m_nat : ℝ) - (J : ℝ) = (j : ℝ) := by
    have hm_real : (m_nat : ℝ) = (j : ℝ) + (J : ℝ) := by exact_mod_cast hm_int
    linarith only [hm_real]
  let k : Fin (2 * J + 1) := ⟨m_nat, hm_lt⟩
  have hy1_t : |y 1 - ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ))| ≤ ℓ / (J : ℝ) := by
    have hy1_eq : y 1 = v * (ℓ / (J : ℝ)) := by
      dsimp only [v]
      rw [div_mul_cancel₀ _ hℓJ_ne]
    have hdiff : y 1 - ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)) = (v - (j : ℝ)) * (ℓ / (J : ℝ)) := by
      dsimp only [k]
      rw [hy1_eq, hm_eq]
      ring
    rw [hdiff, abs_mul, abs_of_pos hℓJ_pos]
    have hfrac : |v - (j : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hj_le], by linarith only [hj_lt]⟩
    have hmul := mul_le_mul_of_nonneg_right hfrac hℓJ_pos.le
    linarith only [hmul]
  have hp_mem :
      (i, k) ∈ Finset.univ.filter (fun i : Fin J => |child 0 ℓ J i| ≤ 2 * μ) ×ˢ
        (Finset.univ : Finset (Fin (2 * J + 1))) :=
    Finset.mem_product.mpr ⟨hi_good, Finset.mem_univ _⟩
  refine Set.mem_iUnion.mpr ⟨(i, k), Set.mem_iUnion.mpr ⟨hp_mem, ?_⟩⟩
  refine ⟨hy2_pos, ?_⟩
  have hnorm0 :
      ‖(y - ![x_of i, ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)), s_of i]) 0‖ < 8 * ℓ / (J : ℝ) := by
    rw [Real.norm_eq_abs]
    have hcoord :
        (y - ![x_of i, ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)), s_of i]) 0 = y 0 - x_of i := by simp
    rw [hcoord]
    have hxc : |child 0 ℓ J i - x_of i| ≤ (ℓ / (J : ℝ)) / 2 := by
      rw [abs_sub_comm]
      exact hx_wit i
    linarith only [abs_sub_le (y 0) (child 0 ℓ J i) (x_of i), hy0_child, hxc, h8ℓJ_eq, hℓJ_pos]
  have hnorm1 :
      ‖(y - ![x_of i, ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)), s_of i]) 1‖ < 8 * ℓ / (J : ℝ) := by
    rw [Real.norm_eq_abs]
    have hcoord :
        (y - ![x_of i, ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)), s_of i]) 1 =
          y 1 - ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)) := by simp
    rw [hcoord]
    linarith only [hy1_t, h8ℓJ_eq, hℓJ_pos]
  have hnorm2 :
      ‖(y - ![x_of i, ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)), s_of i]) 2‖ < 8 * ℓ / (J : ℝ) := by
    rw [Real.norm_eq_abs]
    have hcoord :
        (y - ![x_of i, ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)), s_of i]) 2 = y 2 - s_of i := by simp
    rw [hcoord, abs_lt]
    have hs0 : 0 ≤ s_of i := hs0_wit i
    have hs_le : s_of i ≤ ℓ / (J : ℝ) := hs_wit i
    constructor <;> linarith only [hy2_pos, hy2_le, hs0, hs_le, h3ℓJ_eq, h8ℓJ_eq, hℓJ_pos]
  rw [pi_norm_lt_iff (by positivity)]
  intro a
  fin_cases a
  · exact hnorm0
  · exact hnorm1
  · exact hnorm2

private lemma sum_balls_bound {K L r₀ ℓ μ A N : ℝ} {J q : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hr₀ : 0 < r₀)
    (hℓ_pos : 0 < ℓ) (hℓ_14 : ℓ ≤ 1 / 4) (hℓ_r0 : ℓ ≤ r₀ / 2)
    (hKℓ : K * ℓ ≤ 1 / 16)
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ ℓ / (8 * L)) (hμ_8 : μ ≤ ℓ / 8) (hμ_lt1 : μ < 1)
    (hD_lt_J : 64 * L ^ 3 < (J : ℝ))
    (hJ_ge2 : (2 : ℝ) ≤ (J : ℝ))
    (hℓJ_le_μ4 : ℓ / (J : ℝ) ≤ μ / 4)
    (m : HalfModel 1 lam Lam 1)
    (hdecay :
      ∀ (m : HalfModel 1 lam Lam 1) (x s r σ T N : ℝ),
        0 ≤ s → 0 < r → 2 * r ≤ σ → σ < T → T ≤ r₀ →
        |x| + K * T < 1 → s + K * T < 1 →
        |x| + L * T < 1 → s + L * T < 1 →
        0 < m.ht x s T →
        N / 2 < Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r) →
          m.mass 0 x s (σ / L) ≤
            L ^ 2 * (T / σ) ^ 4 *
              Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) *
              m.mass 0 x s (L * T))
    (hht_pos : ∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
      0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r)
    (hk_le : m.k ≤ A * (1 + N))
    (hmass0 : m.mass 0 0 0 (ℓ / L) ≤ L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 μ)
    (hwit : ∀ i < J, ∃ x s r,
      |x - child 0 ℓ J i| ≤ (ℓ / (J : ℝ)) / 2 ∧
      0 ≤ s ∧ s ≤ ℓ / (J : ℝ) ∧ 0 < r ∧ r ≤ ℓ / (J : ℝ) ∧
      N / 2 < Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r)) :
    ∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧ 0 < y 2 ∧ y 2 ≤ 3 * ℓ / (J : ℝ)}, m.vv y ^ 2 ≤
      (3 * (J : ℝ) ^ 2) *
        (Real.exp (2 * A * (1 + N)) *
          (L ^ 4 * (J : ℝ) ^ 4 * Real.exp ((q : ℝ) * N) *
            Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
            m.mass 0 0 0 μ)) := by
  classical
  have hL_pos : 0 < L := by linarith only [hL]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by linarith only [hJ_ge2]
  have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
  have hℓJ_pos : 0 < ℓ / (J : ℝ) := div_pos hℓ_pos hJ_pos
  have h64L_lt_J : 64 * L < (J : ℝ) := by
    have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL]
    have hL3 : L ≤ L ^ 3 := by nlinarith only [hL, hL2]
    linarith only [hL3, hD_lt_J]
  have hℓL_le : ℓ / L ≤ ℓ := div_le_self hℓ_pos.le hL
  have hℓJ_64 : ℓ / (J : ℝ) ≤ (ℓ / L) / 64 := by
    calc ℓ / (J : ℝ)
        ≤ ℓ / (64 * L) := div_le_div_left_pos hℓ_pos.le (by positivity) h64L_lt_J.le
      _ = (ℓ / L) / 64 := div_mul_left_eq ℓ 64 L
  have h3ℓJ_eq : 3 * ℓ / (J : ℝ) = 3 * (ℓ / (J : ℝ)) := mul_div_assoc 3 ℓ (J : ℝ)
  have h8ℓJ_eq : 8 * ℓ / (J : ℝ) = 8 * (ℓ / (J : ℝ)) := mul_div_assoc 8 ℓ (J : ℝ)
  let wit : (i : Fin J) → {w : ℝ × ℝ × ℝ //
      |w.1 - child 0 ℓ J i| ≤ (ℓ / (J : ℝ)) / 2 ∧
      0 ≤ w.2.1 ∧ w.2.1 ≤ ℓ / (J : ℝ) ∧
      0 < w.2.2 ∧ w.2.2 ≤ ℓ / (J : ℝ) ∧
      N / 2 < Real.log (m.ht w.1 w.2.1 (2 * w.2.2)) - Real.log (m.ht w.1 w.2.1 w.2.2)} :=
    fun i =>
      let h := hwit i.1 i.2
      ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h),
        Classical.choose (Classical.choose_spec (Classical.choose_spec h))),
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))⟩
  let x_of : Fin J → ℝ := fun i => (wit i).1.1
  let s_of : Fin J → ℝ := fun i => (wit i).1.2.1
  let t_of : Fin (2 * J + 1) → ℝ := fun k => ((k.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ))
  let I_good : Finset (Fin J) := Finset.univ.filter (fun i : Fin J => |child 0 ℓ J i| ≤ 2 * μ)
  let P : Finset (Fin J × Fin (2 * J + 1)) := I_good ×ˢ (Finset.univ : Finset (Fin (2 * J + 1)))
  let B_ball : Fin J × Fin (2 * J + 1) → Set E3 := fun p =>
    {y : E3 | 0 < y 2 ∧ ‖y - ![x_of p.1, t_of p.2, s_of p.1]‖ < 8 * ℓ / (J : ℝ)}
  let S_layer : Set E3 :=
    {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧ 0 < y 2 ∧ y 2 ≤ 3 * ℓ / (J : ℝ)}
  have hS_layer_meas : MeasurableSet S_layer := by
    have h0 : MeasurableSet {y : E3 | |y 0| ≤ μ} :=
      (isClosed_le (continuous_apply 0).abs continuous_const).measurableSet
    have h1 : MeasurableSet {y : E3 | |y 1| ≤ μ} :=
      (isClosed_le (continuous_apply 1).abs continuous_const).measurableSet
    have h2 : MeasurableSet {y : E3 | 0 < y 2} :=
      (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
    have h3 : MeasurableSet {y : E3 | y 2 ≤ 3 * ℓ / (J : ℝ)} :=
      (isClosed_le (continuous_apply 2) continuous_const).measurableSet
    exact h0.inter (h1.inter (h2.inter h3))
  have hS_layer_int : IntegrableOn (fun y => m.vv y ^ 2) S_layer := by
    have h3ℓJ_lt1 : 3 * ℓ / (J : ℝ) < 1 := by
      linarith only [h3ℓJ_eq, hℓJ_64, hℓL_le, hℓ_14]
    refine integrableOn_vv_sq_of_box m μ hμ_lt1 h3ℓJ_lt1 ?_
    intro y hy
    exact ⟨hy.1, hy.2.1, hy.2.2.1.le, hy.2.2.2⟩
  have hB_meas : ∀ p ∈ P, MeasurableSet (B_ball p) := fun p _ =>
    (isOpen_halfBall_pt ![x_of p.1, t_of p.2, s_of p.1] (8 * ℓ / (J : ℝ))).measurableSet
  have hx_bound_of_good : ∀ i ∈ I_good, |x_of i| ≤ 2 * μ + (ℓ / (J : ℝ)) / 2 := by
    intro i hi
    have hch : |child 0 ℓ J i| ≤ 2 * μ := (Finset.mem_filter.mp hi).2
    have hxc : |x_of i - child 0 ℓ J i| ≤ (ℓ / (J : ℝ)) / 2 := (wit i).2.1
    have htri : |x_of i| ≤ |x_of i - child 0 ℓ J i| + |child 0 ℓ J i| := by
      simpa using abs_sub_le (x_of i) (child 0 ℓ J i) 0
    linarith only [htri, hxc, hch]
  have hB_int : ∀ p ∈ P, IntegrableOn (fun y => m.vv y ^ 2) (B_ball p) := by
    intro p hp
    have hp1 : p.1 ∈ I_good := (Finset.mem_product.mp hp).1
    have hxb : |x_of p.1| ≤ 2 * μ + (ℓ / (J : ℝ)) / 2 := hx_bound_of_good p.1 hp1
    have hs_le : s_of p.1 ≤ ℓ / (J : ℝ) := (wit p.1).2.2.2.1
    have hMx : |x_of p.1| + 8 * ℓ / (J : ℝ) < 1 := by
      linarith only [hxb, hμ_8, h8ℓJ_eq, hℓJ_64, hℓL_le, hℓ_14]
    have hMs : s_of p.1 + 8 * ℓ / (J : ℝ) < 1 := by
      linarith only [hs_le, h8ℓJ_eq, hℓJ_64, hℓL_le, hℓ_14]
    refine integrableOn_vv_sq_of_box m (8 * ℓ / (J : ℝ) + |t_of p.2|) hMx hMs ?_
    intro y hy
    have h0 : |y 0 - x_of p.1| ≤ 8 * ℓ / (J : ℝ) := by
      have := abs_coord_le_norm (y - ![x_of p.1, t_of p.2, s_of p.1]) 0
      simpa using le_trans this hy.2.le
    have h1 : |y 1 - t_of p.2| ≤ 8 * ℓ / (J : ℝ) := by
      have := abs_coord_le_norm (y - ![x_of p.1, t_of p.2, s_of p.1]) 1
      simpa using le_trans this hy.2.le
    have h2 : |y 2 - s_of p.1| ≤ 8 * ℓ / (J : ℝ) := by
      have := abs_coord_le_norm (y - ![x_of p.1, t_of p.2, s_of p.1]) 2
      simpa using le_trans this hy.2.le
    refine ⟨?_, ?_, hy.1.le, ?_⟩
    · have htri : |y 0| ≤ |y 0 - x_of p.1| + |x_of p.1| := by
        simpa using abs_sub_le (y 0) (x_of p.1) 0
      linarith only [htri, h0]
    · have htri : |y 1| ≤ |y 1 - t_of p.2| + |t_of p.2| := by
        simpa using abs_sub_le (y 1) (t_of p.2) 0
      linarith only [htri, h1]
    · linarith only [(abs_le.mp h2).2]
  have hcov : S_layer ⊆ ⋃ p ∈ P, B_ball p :=
    layer_covering hℓ_pos hμ_pos hμ_8 hJ_ge2 hℓJ_le_μ4 x_of s_of
      (fun i => (wit i).2.1) (fun i => (wit i).2.2.1) (fun i => (wit i).2.2.2.1)
  let M_ball : ℝ :=
    Real.exp (2 * A * (1 + N)) *
      (L ^ 4 * (J : ℝ) ^ 4 * Real.exp ((q : ℝ) * N) *
        Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
        m.mass 0 0 0 μ)
  have hM_nonneg : 0 ≤ M_ball := by
    have hmass_nonneg : 0 ≤ m.mass 0 0 0 μ := integral_nonneg fun _ => sq_nonneg _
    dsimp only [M_ball]
    positivity
  have hball_le : ∀ p ∈ P, ∫ y in B_ball p, m.vv y ^ 2 ≤ M_ball := by
    intro p hp
    have hp1 : p.1 ∈ I_good := (Finset.mem_product.mp hp).1
    rw [integral_shift_dir1 m (x_of p.1) (t_of p.2) (s_of p.1) (8 * ℓ / (J : ℝ))]
    have ht_le1 : t_of p.2 ≤ 1 := by
      have hk_le' : (p.2.1 : ℝ) ≤ 2 * (J : ℝ) := by
        have : p.2.1 ≤ 2 * J := Nat.lt_succ_iff.mp p.2.2
        exact_mod_cast this
      have hdiff : (p.2.1 : ℝ) - (J : ℝ) ≤ (J : ℝ) := by linarith only [hk_le']
      calc t_of p.2
          = ((p.2.1 : ℝ) - (J : ℝ)) * (ℓ / (J : ℝ)) := rfl
        _ ≤ (J : ℝ) * (ℓ / (J : ℝ)) := mul_le_mul_of_nonneg_right hdiff hℓJ_pos.le
        _ = ℓ := by rw [mul_comm, div_mul_cancel₀ _ hJ_ne]
        _ ≤ 1 := by linarith only [hℓ_14]
    have hexp_t : Real.exp (2 * m.k * t_of p.2) ≤ Real.exp (2 * A * (1 + N)) := by
      apply Real.exp_le_exp.mpr
      have hk0 : 0 ≤ m.k := m.k_nonneg
      have h1 : 2 * m.k * t_of p.2 ≤ 2 * m.k * 1 :=
        mul_le_mul_of_nonneg_left ht_le1 (by linarith only [hk0])
      linarith only [h1, hk_le]
    have hmass_ball :
        m.mass 0 (x_of p.1) (s_of p.1) (8 * ℓ / (J : ℝ)) ≤
          L ^ 4 * (J : ℝ) ^ 4 * Real.exp ((q : ℝ) * N) *
            Real.exp ((1 / (2 * K * Real.log 2) * N - K) * Real.log (64 * L ^ 3 / (J : ℝ))) *
            m.mass 0 0 0 μ :=
      one_ball_bound hK hL hr₀ hℓ_pos hℓ_14 hℓ_r0 hKℓ hμ_le hD_lt_J
        (hx_bound_of_good p.1 hp1) (wit p.1).2.2.1 (wit p.1).2.2.2.1
        (wit p.1).2.2.2.2.1 (wit p.1).2.2.2.2.2.1 m hdecay hht_pos
        (wit p.1).2.2.2.2.2.2 hmass0
    have hmass_nonneg : 0 ≤ m.mass 0 (x_of p.1) (s_of p.1) (8 * ℓ / (J : ℝ)) :=
      integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul hexp_t hmass_ball hmass_nonneg (Real.exp_pos _).le
  have hP_card : (P.card : ℝ) ≤ 3 * (J : ℝ) ^ 2 := by
    have h1 : I_good.card ≤ J := by
      calc I_good.card
          ≤ (Finset.univ : Finset (Fin J)).card := Finset.card_filter_le _ _
        _ = J := by simp
    have h2 : P.card ≤ J * (2 * J + 1) := by
      simp only [P, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ h1
    have h2r : (P.card : ℝ) ≤ (J : ℝ) * (2 * (J : ℝ) + 1) := by exact_mod_cast h2
    nlinarith only [h2r, hJ_ge2]
  calc ∫ y in S_layer, m.vv y ^ 2
      ≤ ∑ p ∈ P, ∫ y in B_ball p, m.vv y ^ 2 :=
        setIntegral_le_sum_of_subset_biUnion P hS_layer_meas hB_meas
          (fun _ => sq_nonneg _) hS_layer_int hB_int hcov
    _ ≤ ∑ _p ∈ P, M_ball := Finset.sum_le_sum hball_le
    _ = (P.card : ℝ) * M_ball := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (J : ℝ) ^ 2) * M_ball := mul_le_mul_of_nonneg_right hP_card hM_nonneg

private lemma final_exp_combine {L A B N E M : ℝ} {J q : ℕ}
    (hL : 1 ≤ L) (hA : 1 ≤ A) (h1_le_N : 1 ≤ N)
    (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hlog_le_B : Real.log (3 * L ^ 4) + 4 * A + (q : ℝ) ≤ B) :
    (3 * (J : ℝ) ^ 2) *
        (Real.exp (2 * A * (1 + N)) *
          (L ^ 4 * (J : ℝ) ^ 4 * Real.exp ((q : ℝ) * N) * E * M)) ≤
      (Real.exp (B * N) * (J : ℝ) ^ (6 : ℝ) * E) * M := by
  have hexp_bound :
      3 * L ^ 4 * Real.exp (2 * A * (1 + N)) * Real.exp ((q : ℝ) * N) ≤ Real.exp (B * N) := by
    have h3L4_pos : 0 < 3 * L ^ 4 := by positivity
    have h3L4_ge1 : 1 ≤ 3 * L ^ 4 := by
      have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL]
      have hL4 : 1 ≤ L ^ 4 := by nlinarith only [hL2]
      linarith only [hL4]
    have hlog_nonneg : 0 ≤ Real.log (3 * L ^ 4) := Real.log_nonneg h3L4_ge1
    rw [← Real.exp_log h3L4_pos, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log (3 * L ^ 4) ≤ Real.log (3 * L ^ 4) * N := by
      nlinarith only [hlog_nonneg, h1_le_N]
    have h2A_le : 2 * A * (1 + N) ≤ 4 * A * N := by nlinarith only [hA, h1_le_N]
    have hBN_le : (Real.log (3 * L ^ 4) + 4 * A + (q : ℝ)) * N ≤ B * N :=
      mul_le_mul_of_nonneg_right hlog_le_B (by linarith only [h1_le_N])
    rw [add_mul, add_mul] at hBN_le
    linarith only [hlog_le, h2A_le, hBN_le]
  have hJ6 : (J : ℝ) ^ (6 : ℕ) = (J : ℝ) ^ (6 : ℝ) := by
    simpa using (Real.rpow_natCast (J : ℝ) 6).symm
  have hfac_nonneg : 0 ≤ (J : ℝ) ^ (6 : ℝ) * E * M := by
    rw [← hJ6]
    positivity
  calc (3 * (J : ℝ) ^ 2) *
          (Real.exp (2 * A * (1 + N)) *
            (L ^ 4 * (J : ℝ) ^ 4 * Real.exp ((q : ℝ) * N) * E * M))
      = (3 * L ^ 4 * Real.exp (2 * A * (1 + N)) * Real.exp ((q : ℝ) * N)) *
          ((J : ℝ) ^ (6 : ℕ) * E * M) := by ring
    _ = (3 * L ^ 4 * Real.exp (2 * A * (1 + N)) * Real.exp ((q : ℝ) * N)) *
          ((J : ℝ) ^ (6 : ℝ) * E * M) := by rw [hJ6]
    _ ≤ Real.exp (B * N) * ((J : ℝ) ^ (6 : ℝ) * E * M) :=
          mul_le_mul_of_nonneg_right hexp_bound hfac_nonneg
    _ = (Real.exp (B * N) * (J : ℝ) ^ (6 : ℝ) * E) * M := by ring

/-- If every part has a center with large doubling, the integral over a thin layer is small. -/
theorem thin_layer_covering_raw_estimate
    (K L r₀ : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (κ : ℝ) (hκ : 0 < κ)
    (hmass :
      ∀ (m : HalfModel 1 lam Lam 1) (x s r : ℝ),
        0 ≤ s → 0 < r → r ≤ r₀ →
        |x| + L * r < 1 → s + L * r < 1 →
          L⁻¹ * r ^ 4 * m.mass 0 x s (r / L) ≤ m.ht x s r ∧
          m.ht x s r ≤ L * r ^ 4 * m.mass 0 x s (L * r) ∧
          (∀ r', 0 < r' → r' ≤ r → m.ht x s r' ≤ m.ht x s r))
    (hdecay :
      ∀ (m : HalfModel 1 lam Lam 1) (x s r σ T N : ℝ),
        0 ≤ s → 0 < r → 2 * r ≤ σ → σ < T → T ≤ r₀ →
        |x| + K * T < 1 → s + K * T < 1 →
        |x| + L * T < 1 → s + L * T < 1 →
        0 < m.ht x s T →
        N / 2 < Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r) →
          m.mass 0 x s (σ / L) ≤
            L ^ 2 * (T / σ) ^ 4 *
              Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) *
              m.mass 0 x s (L * T)) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧
      ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ →
        ∀ A : ℝ, 1 ≤ A →
          ∃ μ B c D : ℝ,
            0 < μ ∧ μ ≤ κ * ℓ ∧ 1 ≤ B ∧ 0 < c ∧ 0 < D ∧
            ∀ (m : HalfModel 1 lam Lam 1) (J : ℕ) (N : ℝ),
              B ≤ J → B ≤ N →
              (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
                0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
              m.k ≤ A * (1 + N) →
              (∀ q : ℕ,
                Real.log (m.ht 0 0 ℓ) -
                    Real.log (m.ht 0 0 (ℓ / (2 : ℝ) ^ q)) ≤
                  (q : ℝ) * N) →
              (∀ i < J, ∃ x s r,
                |x - child 0 ℓ J i| ≤ (ℓ / J) / 2 ∧
                0 ≤ s ∧ s ≤ ℓ / J ∧ 0 < r ∧ r ≤ ℓ / J ∧
                N / 2 < Real.log (m.ht x s (2 * r)) -
                  Real.log (m.ht x s r)) →
              ∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧
                  0 < y 2 ∧ y 2 ≤ 3 * ℓ / J}, m.vv y ^ 2 ≤
                (Real.exp (B * N) * (J : ℝ) ^ (6 : ℝ) *
                  Real.exp ((c * N - K) * Real.log (D / J))) *
                    m.mass 0 0 0 μ := by
  let ℓ₀ : ℝ := min (min (1 / 4) (r₀ / 2)) (min (1 / (16 * K)) (1 / (16 * L ^ 2)))
  have hℓ₀_pos : 0 < ℓ₀ := by
    dsimp only [ℓ₀]
    refine lt_min (lt_min (by norm_num) (by linarith only [hr₀])) (lt_min ?_ ?_)
    · exact div_pos one_pos (by linarith only [hK])
    · exact div_pos one_pos (by positivity)
  have hℓ₀_14 : ℓ₀ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  refine ⟨ℓ₀, hℓ₀_pos, hℓ₀_14, ?_⟩
  intro ℓ hℓ_pos hℓ_le A hA
  have hℓ_14 : ℓ ≤ 1 / 4 := le_trans hℓ_le hℓ₀_14
  have hℓ_r0 : ℓ ≤ r₀ / 2 := le_trans hℓ_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hℓ_K : ℓ ≤ 1 / (16 * K) := le_trans hℓ_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hℓ_L2 : ℓ ≤ 1 / (16 * L ^ 2) :=
    le_trans hℓ_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hKℓ : K * ℓ ≤ 1 / 16 := by
    have h16K : 0 < 16 * K := by linarith only [hK]
    have h1 := mul_le_mul_of_nonneg_left hℓ_K h16K.le
    rw [mul_one_div_cancel h16K.ne'] at h1
    linarith only [h1]
  have hLℓ_lt1 : L * ℓ < 1 := by
    have h16L2 : 0 < 16 * L ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hℓ_L2 h16L2.le
    rw [mul_one_div_cancel h16L2.ne'] at h1
    have hL_le_L2 : L ≤ L ^ 2 := by nlinarith only [hL]
    have h2 : L * ℓ ≤ L ^ 2 * ℓ := mul_le_mul_of_nonneg_right hL_le_L2 hℓ_pos.le
    linarith only [h1, h2]
  let μ : ℝ := min (κ * ℓ) (ℓ / (8 * L))
  let c : ℝ := 1 / (2 * K * Real.log 2)
  let D : ℝ := 64 * L ^ 3
  have hμ_pos : 0 < μ := lt_min (mul_pos hκ hℓ_pos) (div_pos hℓ_pos (by positivity))
  have hμ_κ : μ ≤ κ * ℓ := min_le_left _ _
  have hμ_le : μ ≤ ℓ / (8 * L) := min_le_right _ _
  have hμ_8 : μ ≤ ℓ / 8 := by
    calc μ ≤ ℓ / (8 * L) := hμ_le
      _ = (ℓ / 8) / L := by rw [mul_comm 8 L, div_mul_left_eq]
      _ ≤ ℓ / 8 := div_le_self (by linarith only [hℓ_pos]) hL
  have hμ_lt1 : μ < 1 := by linarith only [hμ_8, hℓ_14]
  have hc_pos : 0 < c :=
    div_pos one_pos (mul_pos (by linarith only [hK]) (Real.log_pos (by norm_num)))
  have hD_pos : 0 < D := by positivity
  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]
    have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL]
    nlinarith only [hL, hL2]
  obtain ⟨q, hq⟩ := exists_nat_gt (L * ℓ / μ)
  have hq_pow : L * ℓ / (2 : ℝ) ^ q ≤ μ := by
    have h2q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hq_lt : L * ℓ / μ < (2 : ℝ) ^ q :=
      lt_trans hq (by exact_mod_cast nat_lt_two_pow q)
    have hmul : L * ℓ < (2 : ℝ) ^ q * μ := by
      have := mul_lt_mul_of_pos_right hq_lt hμ_pos
      rwa [div_mul_cancel₀ _ hμ_pos.ne'] at this
    have hdiv : L * ℓ / (2 : ℝ) ^ q < μ := by
      have := mul_lt_mul_of_pos_left hmul (inv_pos.mpr h2q)
      rw [← div_eq_inv_mul, ← mul_assoc, inv_mul_cancel₀ h2q.ne', one_mul] at this
      exact this
    exact hdiv.le
  let B : ℝ := max (D + 1) (max (4 * ℓ / μ) (Real.log (3 * L ^ 4) + 4 * A + (q : ℝ)))
  have hD1_le_B : D + 1 ≤ B := le_max_left _ _
  have h4ℓμ_le_B : 4 * ℓ / μ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlog_le_B : Real.log (3 * L ^ 4) + 4 * A + (q : ℝ) ≤ B :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hB_ge1 : 1 ≤ B := by linarith only [hD_ge1, hD1_le_B]
  refine ⟨μ, B, c, D, hμ_pos, hμ_κ, hB_ge1, hc_pos, hD_pos, ?_⟩
  intro m J N hBJ hBN hht_pos hk_le hlog_q hwit
  have hD_lt_J : D < (J : ℝ) := by linarith only [hD1_le_B, hBJ]
  have hJ_ge2 : (2 : ℝ) ≤ (J : ℝ) := by linarith only [hD_ge1, hD1_le_B, hBJ]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by linarith only [hJ_ge2]
  have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
  have h1_le_N : 1 ≤ N := le_trans hB_ge1 hBN
  have hℓJ_le_μ4 : ℓ / (J : ℝ) ≤ μ / 4 := by
    have h4ℓμ_le_J : 4 * ℓ / μ ≤ (J : ℝ) := le_trans h4ℓμ_le_B hBJ
    have h1 : 4 * ℓ ≤ (J : ℝ) * μ := by
      have := mul_le_mul_of_nonneg_right h4ℓμ_le_J hμ_pos.le
      rwa [div_mul_cancel₀ _ hμ_pos.ne'] at this
    have h4J : (0 : ℝ) < 4 * (J : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ h4J
    have hl : ℓ / (J : ℝ) * (4 * (J : ℝ)) = 4 * ℓ := by field_simp
    have hr : μ / 4 * (4 * (J : ℝ)) = (J : ℝ) * μ := by ring
    rw [hl, hr]
    exact h1
  have hmass0 : m.mass 0 0 0 (ℓ / L) ≤ L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 μ :=
    mass_zero_bound hL hr₀ hℓ_pos hℓ_r0 hLℓ_lt1 hμ_lt1 hq_pow m hmass hht_pos (hlog_q q)
  have hsum := sum_balls_bound hK hL hr₀ hℓ_pos hℓ_14 hℓ_r0 hKℓ
    hμ_pos hμ_le hμ_8 hμ_lt1 hD_lt_J hJ_ge2 hℓJ_le_μ4 m hdecay hht_pos hk_le hmass0 hwit
  have hmass_nonneg : 0 ≤ m.mass 0 0 0 μ := integral_nonneg fun _ => sq_nonneg _
  exact le_trans hsum
    (final_exp_combine hL hA h1_le_N (Real.exp_pos _).le hmass_nonneg hlog_le_B)

end YauNodal.Boundary.HalfModel
