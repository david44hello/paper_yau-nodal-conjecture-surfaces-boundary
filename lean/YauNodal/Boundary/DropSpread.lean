-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.LayerData
public import YauNodal.Boundary.SpreadHom
public import YauNodal.Boundary.Rescale

/-!
# Smallness in a thin layer spreads to the ball
-/

@[expose] public section


open MeasureTheory Set Matrix
open scoped Pointwise

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

private lemma pt_zero_zero : pt 0 0 = (0 : E3) := by
  ext i
  fin_cases i <;> simp [pt]

private lemma abs_coord_le_norm (y : E3) (i : Fin 3) : |y i| ≤ ‖y‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm y i

private lemma continuousOn_vv_sq {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {K : Set E3} (hK : ∀ y ∈ K, |y 0| < R ∧ 0 ≤ y 2 ∧ y 2 < R) :
    ContinuousOn (fun y => m.vv y ^ 2) K := by
  have hproj_cont : Continuous (proj : E3 → E2) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa [proj] using (continuous_apply (0 : Fin 3) : Continuous fun y : E3 => y 0)
    · simpa [proj] using (continuous_apply (2 : Fin 3) : Continuous fun y : E3 => y 2)
  have hproj_maps : MapsTo proj K (box R ∩ {z : E2 | 0 ≤ z 1}) := by
    intro y hy
    obtain ⟨h0, h2_lo, h2_hi⟩ := hK y hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [proj] using h0
    · simpa [proj, abs_of_nonneg h2_lo] using h2_hi
    · simpa [proj] using h2_lo
  have hW : ContinuousOn (fun y => m.W (proj y)) K :=
    m.cont_W.comp hproj_cont.continuousOn hproj_maps
  have hexp : ContinuousOn (fun y : E3 => Real.exp (m.k * y 1)) K :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 1))).continuousOn
  exact (hexp.mul hW).pow 2

private lemma integrableOn_vv_sq_of_box {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {a b c : ℝ} (ha : a < R) (hc : c < R)
    {S : Set E3} (hS : ∀ y ∈ S, |y 0| ≤ a ∧ |y 1| ≤ b ∧ 0 ≤ y 2 ∧ y 2 ≤ c) :
    IntegrableOn (fun y => m.vv y ^ 2) S := by
  let K : Set E3 := {y : E3 | |y 0| ≤ a ∧ |y 1| ≤ b ∧ 0 ≤ y 2 ∧ y 2 ≤ c}
  have hK_closed : IsClosed K :=
    (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).inter <|
    (isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const).inter <|
    (isClosed_le continuous_const (continuous_apply 2)).inter
    (isClosed_le (continuous_apply 2) continuous_const)
  have hK_sub : K ⊆ Metric.closedBall (0 : E3) (max 0 (max a (max b c))) := by
    intro y ⟨h0, h1, h20, h2c⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact h0.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact h1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · have h2 : |y 2| ≤ c := by rw [abs_of_nonneg h20]; exact h2c
      exact h2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : E3) _).of_isClosed_subset hK_closed hK_sub
  have hcont : ContinuousOn (fun y => m.vv y ^ 2) K :=
    continuousOn_vv_sq m (fun y ⟨h0, _, h20, h2c⟩ =>
      ⟨lt_of_le_of_lt h0 ha, h20, lt_of_le_of_lt h2c hc⟩)
  exact (hcont.integrableOn_compact hK_compact).mono_set hS

private lemma integrableOn_vv_sq_halfBall {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {δ r : ℝ} (hδ : 0 ≤ δ) (hr : r < R) :
    IntegrableOn (fun y => m.vv y ^ 2) {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < r} :=
  integrableOn_vv_sq_of_box m hr hr (fun y ⟨hy2, hyr⟩ => by
    rw [pt_zero_zero, sub_zero] at hyr
    exact ⟨le_of_lt (lt_of_le_of_lt (abs_coord_le_norm y 0) hyr),
      le_of_lt (lt_of_le_of_lt (abs_coord_le_norm y 1) hyr),
      le_of_lt (lt_of_le_of_lt hδ hy2),
      le_of_lt (lt_of_le_of_lt (le_trans (le_abs_self _) (abs_coord_le_norm y 2)) hyr)⟩)

private lemma mass_nonneg {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (δ x s₀ r : ℝ) :
    0 ≤ m.mass δ x s₀ r :=
  integral_nonneg fun y => sq_nonneg (m.vv y)

private lemma mass_mono {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {δ₁ δ₂ r₁ r₂ : ℝ} (hδ₂ : 0 ≤ δ₂) (hδ : δ₂ ≤ δ₁) (hr : r₁ ≤ r₂) (hr₂ : r₂ < R) :
    m.mass δ₁ 0 0 r₁ ≤ m.mass δ₂ 0 0 r₂ := by
  unfold mass
  apply setIntegral_mono_set
  · exact integrableOn_vv_sq_halfBall m hδ₂ hr₂
  · exact Filter.Eventually.of_forall fun y => sq_nonneg (m.vv y)
  · exact Filter.Eventually.of_forall fun y ⟨hy2, hyr⟩ =>
      ⟨lt_of_le_of_lt hδ hy2, lt_of_lt_of_le hyr hr⟩

private lemma measurableSet_layer (a b c : ℝ) :
    MeasurableSet {y : E3 | |y 0| ≤ a ∧ |y 1| ≤ b ∧ 0 < y 2 ∧ y 2 ≤ c} :=
  (measurableSet_le (continuous_abs.comp (continuous_apply 0)).measurable measurable_const).inter <|
  (measurableSet_le (continuous_abs.comp (continuous_apply 1)).measurable measurable_const).inter <|
  (measurableSet_lt measurable_const (continuous_apply 2).measurable).inter
  (measurableSet_le (continuous_apply 2).measurable measurable_const)

private lemma one_le_two_pow_and_le (n : ℕ) :
    (1 : ℝ) ≤ (2 : ℝ) ^ n ∧ (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    constructor <;> linarith

private lemma rpow_le_rpow_pos {a b θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hθ : 0 ≤ θ) :
    a ^ θ ≤ b ^ θ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Real.log_le_log ha hab) hθ)

private lemma rpow_le_mul_rpow {A e θ : ℝ} (hA : 1 ≤ A) (he : 0 < e)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (A * e) ^ θ ≤ A * e ^ θ := by
  have hA_pos : 0 < A := by linarith
  rw [Real.rpow_def_of_pos (mul_pos hA_pos he), Real.rpow_def_of_pos he,
    Real.log_mul hA_pos.ne' he.ne', add_mul, Real.exp_add]
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have h1 : Real.exp (Real.log A * θ) ≤ A := by
    calc Real.exp (Real.log A * θ)
        ≤ Real.exp (Real.log A) := Real.exp_le_exp.mpr (by nlinarith)
      _ = A := Real.exp_log hA_pos
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)

private lemma le_rpow_of_le_one {e θ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hθ1 : θ ≤ 1) :
    e ≤ e ^ θ := by
  rw [Real.rpow_def_of_pos he0]
  have hlog : Real.log e ≤ 0 := Real.log_nonpos he0.le he1
  calc e = Real.exp (Real.log e) := (Real.exp_log he0).symm
    _ ≤ Real.exp (Real.log e * θ) := Real.exp_le_exp.mpr (by nlinarith)

private lemma rescale_vv_zero {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hμC : μ * C₀ ≤ 1) (hx : |(0 : ℝ)| + μ ≤ R) (hC₀ : 0 ≤ C₀)
    (y : E3) :
    (m.rescale 0 μ hμ hμ1 hμC hx hC₀).vv y = m.vv (μ • y) := by
  have hk : (m.rescale 0 μ hμ hμ1 hμC hx hC₀).k * y 1 = m.k * (μ • y) 1 := by
    change (μ * m.k) * y 1 = m.k * (μ * y 1)
    ring
  have hW : (m.rescale 0 μ hμ hμ1 hμC hx hC₀).W (proj y) = m.W (proj (μ • y)) := by
    change m.W ![0 + μ * proj y 0, μ * proj y 1] = m.W (proj (μ • y))
    congr 1
    ext i
    fin_cases i <;> simp [proj]
  simp only [vv, hk, hW]

/-- Step 5: Lower bound on `m.mass 0 0 0 (ρ₂ * μ)` in terms of `m.mass 0 0 0 μ` and the index. -/
private lemma mass_lower_bound {lam Lam : ℝ} (m : HalfModel 1 lam Lam 1)
    {L r₀ ℓ μ ρ₂ N : ℝ} {q : ℕ}
    (hL : 1 ≤ L)
    (hht_mass : ∀ (R : ℝ) (m : HalfModel R lam Lam 1) (x s r : ℝ),
      0 ≤ s → 0 < r → r ≤ r₀ → |x| + L * r < R → s + L * r < R →
        L⁻¹ * r ^ 4 * m.mass 0 x s (r / L) ≤ m.ht x s r ∧
        m.ht x s r ≤ L * r ^ 4 * m.mass 0 x s (L * r) ∧
        (∀ r', 0 < r' → r' ≤ r → m.ht x s r' ≤ m.ht x s r))
    (hℓ_pos : 0 < ℓ) (hℓ_r₀ : ℓ ≤ r₀) (hLℓ : L * ℓ < 1)
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ ℓ / L)
    (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1)
    (hq : L * ℓ / (2 : ℝ) ^ q ≤ ρ₂ * μ)
    (hht_pos : ∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
      0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r)
    (hidx : m.IndexLE 0 ℓ N) :
    0 < m.mass 0 0 0 μ ∧
      m.mass 0 0 0 μ ≤ L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 (ρ₂ * μ) := by
  have hL_pos : 0 < L := by linarith
  have hℓL_lt1 : ℓ / L < 1 := (div_lt_one hL_pos).mpr (by nlinarith)
  have hμ_lt1 : μ < 1 := lt_of_le_of_lt hμ_le hℓL_lt1
  have hρ₂μ_le : ρ₂ * μ ≤ μ := by nlinarith
  have hρ₂μ_lt1 : ρ₂ * μ < 1 := lt_of_le_of_lt hρ₂μ_le hμ_lt1
  have hdoub : ∀ k : ℕ, m.ht 0 0 ℓ ≤ Real.exp ((k : ℝ) * N) * m.ht 0 0 (ℓ / (2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hr_pos : 0 < ℓ / (2 : ℝ) ^ (k + 1) := div_pos hℓ_pos (pow_pos two_pos (k + 1))
      have hr_le : ℓ / (2 : ℝ) ^ (k + 1) ≤ ℓ :=
        div_le_self hℓ_pos.le (one_le_two_pow_and_le (k + 1)).1
      have hrk_pos : 0 < ℓ / (2 : ℝ) ^ k := div_pos hℓ_pos (pow_pos two_pos k)
      have hrk_le : ℓ / (2 : ℝ) ^ k ≤ ℓ :=
        div_le_self hℓ_pos.le (one_le_two_pow_and_le k).1
      have h2r : 2 * (ℓ / (2 : ℝ) ^ (k + 1)) = ℓ / (2 : ℝ) ^ k := by
        rw [pow_succ]
        field_simp
      have hlog := hidx 0 0 (ℓ / (2 : ℝ) ^ (k + 1)) (by simp; linarith) le_rfl hℓ_pos.le
        hr_pos hr_le
      rw [h2r] at hlog
      have hh1 : 0 < m.ht 0 0 (ℓ / (2 : ℝ) ^ k) :=
        hht_pos 0 0 _ (by simp; linarith) le_rfl hℓ_pos.le hrk_pos (by linarith)
      have hh2 : 0 < m.ht 0 0 (ℓ / (2 : ℝ) ^ (k + 1)) :=
        hht_pos 0 0 _ (by simp; linarith) le_rfl hℓ_pos.le hr_pos (by linarith)
      have hstep : m.ht 0 0 (ℓ / (2 : ℝ) ^ k) ≤
          Real.exp N * m.ht 0 0 (ℓ / (2 : ℝ) ^ (k + 1)) := by
        have hexp := Real.exp_le_exp.mpr (show Real.log (m.ht 0 0 (ℓ / (2 : ℝ) ^ k)) ≤
            N + Real.log (m.ht 0 0 (ℓ / (2 : ℝ) ^ (k + 1))) by linarith)
        rwa [Real.exp_log hh1, Real.exp_add, Real.exp_log hh2] at hexp
      calc m.ht 0 0 ℓ
          ≤ Real.exp ((k : ℝ) * N) * m.ht 0 0 (ℓ / (2 : ℝ) ^ k) := ih
        _ ≤ Real.exp ((k : ℝ) * N) * (Real.exp N * m.ht 0 0 (ℓ / (2 : ℝ) ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * N) * m.ht 0 0 (ℓ / (2 : ℝ) ^ (k + 1)) := by
            push_cast
            rw [add_mul, one_mul, Real.exp_add, mul_assoc]
  have hlo : L⁻¹ * ℓ ^ 4 * m.mass 0 0 0 (ℓ / L) ≤ m.ht 0 0 ℓ :=
    (hht_mass 1 m 0 0 ℓ le_rfl hℓ_pos hℓ_r₀ (by simpa using hLℓ) (by simpa using hLℓ)).1
  have hq_pos : 0 < ℓ / (2 : ℝ) ^ q := div_pos hℓ_pos (pow_pos two_pos q)
  have hq_le : ℓ / (2 : ℝ) ^ q ≤ ℓ := div_le_self hℓ_pos.le (one_le_two_pow_and_le q).1
  have hLq_lt1 : L * (ℓ / (2 : ℝ) ^ q) < 1 := by
    have h : L * (ℓ / (2 : ℝ) ^ q) ≤ L * ℓ := mul_le_mul_of_nonneg_left hq_le hL_pos.le
    linarith
  have hhi : m.ht 0 0 (ℓ / (2 : ℝ) ^ q) ≤
      L * (ℓ / (2 : ℝ) ^ q) ^ 4 * m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q)) :=
    (hht_mass 1 m 0 0 (ℓ / (2 : ℝ) ^ q) le_rfl hq_pos (hq_le.trans hℓ_r₀)
      (by simpa using hLq_lt1) (by simpa using hLq_lt1)).2.1
  have hmass_le1 : m.mass 0 0 0 μ ≤ m.mass 0 0 0 (ℓ / L) :=
    mass_mono m le_rfl le_rfl hμ_le hℓL_lt1
  have hL_eq : L * (ℓ / (2 : ℝ) ^ q) = L * ℓ / (2 : ℝ) ^ q := by ring
  have hmass_le2 : m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q)) ≤ m.mass 0 0 0 (ρ₂ * μ) :=
    mass_mono m le_rfl le_rfl (by rw [hL_eq]; exact hq) hρ₂μ_lt1
  have hmass_le3 : m.mass 0 0 0 (ρ₂ * μ) ≤ m.mass 0 0 0 μ :=
    mass_mono m le_rfl le_rfl hρ₂μ_le hμ_lt1
  have hmass_pos : 0 < m.mass 0 0 0 μ := by
    have hhtq_pos : 0 < m.ht 0 0 (ℓ / (2 : ℝ) ^ q) :=
      hht_pos 0 0 _ (by simp; linarith) le_rfl hℓ_pos.le hq_pos (by linarith)
    have hmq_pos : 0 < m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q)) := by
      by_contra hle
      push_neg at hle
      have hnp : L * (ℓ / (2 : ℝ) ^ q) ^ 4 * m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL_pos.le (pow_nonneg hq_pos.le 4)) hle
      linarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hmq_pos hmass_le2) hmass_le3
  refine ⟨hmass_pos, ?_⟩
  have h4 : (ℓ / (2 : ℝ) ^ q) ^ 4 ≤ ℓ ^ 4 := by
    have hsq : (ℓ / (2 : ℝ) ^ q) ^ 2 ≤ ℓ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (ℓ / (2 : ℝ) ^ q)]
  have hstep_hi : L * (ℓ / (2 : ℝ) ^ q) ^ 4 * m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q)) ≤
      L * ℓ ^ 4 * m.mass 0 0 0 (ρ₂ * μ) := by
    calc L * (ℓ / (2 : ℝ) ^ q) ^ 4 * m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q))
        ≤ L * ℓ ^ 4 * m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hL_pos.le)
            (mass_nonneg m _ _ _ _)
      _ ≤ L * ℓ ^ 4 * m.mass 0 0 0 (ρ₂ * μ) :=
          mul_le_mul_of_nonneg_left hmass_le2 (mul_nonneg hL_pos.le (pow_nonneg hℓ_pos.le 4))
  have hchain : L⁻¹ * ℓ ^ 4 * m.mass 0 0 0 μ ≤
      Real.exp ((q : ℝ) * N) * (L * ℓ ^ 4 * m.mass 0 0 0 (ρ₂ * μ)) := by
    calc L⁻¹ * ℓ ^ 4 * m.mass 0 0 0 μ
        ≤ L⁻¹ * ℓ ^ 4 * m.mass 0 0 0 (ℓ / L) :=
          mul_le_mul_of_nonneg_left hmass_le1
            (mul_nonneg (inv_nonneg.mpr hL_pos.le) (pow_nonneg hℓ_pos.le 4))
      _ ≤ m.ht 0 0 ℓ := hlo
      _ ≤ Real.exp ((q : ℝ) * N) * m.ht 0 0 (ℓ / (2 : ℝ) ^ q) := hdoub q
      _ ≤ Real.exp ((q : ℝ) * N) *
            (L * (ℓ / (2 : ℝ) ^ q) ^ 4 * m.mass 0 0 0 (L * (ℓ / (2 : ℝ) ^ q))) :=
          mul_le_mul_of_nonneg_left hhi (Real.exp_nonneg _)
      _ ≤ Real.exp ((q : ℝ) * N) * (L * ℓ ^ 4 * m.mass 0 0 0 (ρ₂ * μ)) :=
          mul_le_mul_of_nonneg_left hstep_hi (Real.exp_nonneg _)
  have hfact : 0 < L⁻¹ * ℓ ^ 4 := mul_pos (inv_pos.mpr hL_pos) (pow_pos hℓ_pos 4)
  have hrhs : Real.exp ((q : ℝ) * N) * (L * ℓ ^ 4 * m.mass 0 0 0 (ρ₂ * μ)) =
      L⁻¹ * ℓ ^ 4 * (L ^ 2 * Real.exp ((q : ℝ) * N) * m.mass 0 0 0 (ρ₂ * μ)) := by
    have hLne : L ≠ 0 := hL_pos.ne'
    field_simp
  rw [hrhs] at hchain
  exact le_of_mul_le_mul_left hchain hfact

/-- Step 2: Change of variables for the layer integral under rescaling by `μ`. -/
private lemma layer_rescale_le {lam Lam : ℝ} (m : HalfModel 1 lam Lam 1)
    {ρ₁ ℓ μ e : ℝ} {J : ℕ}
    (hρ₁_lt : ρ₁ < 1)
    (hμ_pos : 0 < μ) (hμ_lt1 : μ < 1)
    (hJ_pos : (0 : ℝ) < (J : ℝ))
    (h3ℓJ_lt1 : 3 * ℓ / (J : ℝ) < 1)
    (hμC : μ * 1 ≤ 1) (hx : |(0 : ℝ)| + μ ≤ 1)
    (hlayer_hyp : (∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧
        0 < y 2 ∧ y 2 ≤ 3 * ℓ / (J : ℝ)}, m.vv y ^ 2) ≤ e * m.mass 0 0 0 μ) :
    (∫ y in {y : E3 | |y 0| ≤ (1 + ρ₁) / 2 ∧ |y 1| ≤ (1 + ρ₁) / 2 ∧
        0 < y 2 ∧ y 2 ≤ 3 * (ℓ / ((J : ℝ) * μ))},
        (m.rescale 0 μ hμ_pos hμ_lt1.le hμC hx zero_le_one).vv y ^ 2) ≤
      e * (m.rescale 0 μ hμ_pos hμ_lt1.le hμC hx zero_le_one).mass 0 0 0 1 := by
  set m' := m.rescale 0 μ hμ_pos hμ_lt1.le hμC hx zero_le_one
  set δ₁ := ℓ / ((J : ℝ) * μ)
  set ρ' := (1 + ρ₁) / 2
  let Q' : Set E3 := {y : E3 | |y 0| ≤ ρ' ∧ |y 1| ≤ ρ' ∧ 0 < y 2 ∧ y 2 ≤ 3 * δ₁}
  let Q_sc : Set E3 :=
    {z : E3 | |z 0| ≤ μ * ρ' ∧ |z 1| ≤ μ * ρ' ∧ 0 < z 2 ∧ z 2 ≤ 3 * μ * δ₁}
  let Q : Set E3 :=
    {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧ 0 < y 2 ∧ y 2 ≤ 3 * ℓ / (J : ℝ)}
  have hρ'_lt1 : ρ' < 1 := by dsimp only [ρ']; linarith only [hρ₁_lt]
  have h3μδ₁ : 3 * μ * δ₁ = 3 * ℓ / (J : ℝ) := by
    dsimp only [δ₁]
    have hμne : μ ≠ 0 := hμ_pos.ne'
    have hJne : (J : ℝ) ≠ 0 := hJ_pos.ne'
    field_simp
  have hQ_sc_sub : Q_sc ⊆ Q := by
    intro z ⟨h0, h1, h20, h2hi⟩
    have hμρ' : μ * ρ' ≤ μ := mul_le_of_le_one_right hμ_pos.le hρ'_lt1.le
    refine ⟨h0.trans hμρ', h1.trans hμρ', h20, ?_⟩
    rwa [← h3μδ₁]
  have hQ_int : IntegrableOn (fun z => m.vv z ^ 2) Q :=
    integrableOn_vv_sq_of_box m hμ_lt1 h3ℓJ_lt1
      (fun y ⟨h0, h1, h20, h2hi⟩ => ⟨h0, h1, h20.le, h2hi⟩)
  have hQ_sc_int : IntegrableOn (fun z => m.vv z ^ 2) Q_sc := hQ_int.mono_set hQ_sc_sub
  have hQ'_meas : MeasurableSet Q' := measurableSet_layer ρ' ρ' (3 * δ₁)
  have hQ_sc_meas : MeasurableSet Q_sc := measurableSet_layer (μ * ρ') (μ * ρ') (3 * μ * δ₁)
  have hmem_iff : ∀ y : E3, μ • y ∈ Q_sc ↔ y ∈ Q' := by
    intro y
    simp only [Q_sc, Q', mem_setOf_eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hμ_pos]
    have h3 : 3 * μ * δ₁ = μ * (3 * δ₁) := by ring
    rw [h3]
    constructor
    · rintro ⟨h0, h1, h20, h2hi⟩
      exact ⟨le_of_mul_le_mul_left h0 hμ_pos, le_of_mul_le_mul_left h1 hμ_pos,
        pos_of_mul_pos_right h20 hμ_pos.le, le_of_mul_le_mul_left h2hi hμ_pos⟩
    · rintro ⟨h0, h1, h20, h2hi⟩
      exact ⟨mul_le_mul_of_nonneg_left h0 hμ_pos.le, mul_le_mul_of_nonneg_left h1 hμ_pos.le,
        mul_pos hμ_pos h20, mul_le_mul_of_nonneg_left h2hi hμ_pos.le⟩
  have hmap : Measure.map (fun y : E3 => μ • y) (volume : Measure E3) =
      ENNReal.ofReal (μ⁻¹ ^ 3) • (volume : Measure E3) := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul μ).measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun y : E3 => μ • y) ⁻¹' s = μ⁻¹ • s := by
      ext y
      simp only [Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro hy
        exact ⟨μ • y, hy, inv_smul_smul₀ hμ_pos.ne' y⟩
      · rintro ⟨z, hz, rfl⟩
        rwa [smul_inv_smul₀ hμ_pos.ne']
    rw [hpre, (volume : Measure E3).addHaar_smul μ⁻¹ s]
    simp [Module.finrank_fin_fun, abs_pow, abs_of_pos hμ_pos, smul_eq_mul]
  let g : E3 → ℝ := Q_sc.indicator (fun z => m.vv z ^ 2)
  have hg_int : Integrable g (volume : Measure E3) :=
    (integrable_indicator_iff hQ_sc_meas).mpr hQ_sc_int
  have hsubst : ∫ y in Q', m'.vv y ^ 2 = μ⁻¹ ^ 3 * ∫ z in Q_sc, m.vv z ^ 2 := by
    have h1 : ∫ y in Q', m'.vv y ^ 2 = ∫ y, g (μ • y) := by
      rw [← integral_indicator hQ'_meas]
      congr 1
      ext y
      by_cases hy : y ∈ Q'
      · have hμy : μ • y ∈ Q_sc := (hmem_iff y).mpr hy
        simp [g, hy, hμy, m', rescale_vv_zero]
      · have hμy : μ • y ∉ Q_sc := fun h => hy ((hmem_iff y).mp h)
        simp [g, hy, hμy]
    rw [h1]
    have h2 := integral_map (continuous_const_smul μ).measurable.aemeasurable
      (by rw [hmap]; exact hg_int.aestronglyMeasurable.smul_measure _)
    rw [← h2, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hμ_pos.le) 3), smul_eq_mul]
    dsimp only [g]
    rw [integral_indicator hQ_sc_meas]
  have hmono : ∫ z in Q_sc, m.vv z ^ 2 ≤ ∫ z in Q, m.vv z ^ 2 :=
    setIntegral_mono_set hQ_int (Filter.Eventually.of_forall fun z => sq_nonneg (m.vv z))
      (Filter.Eventually.of_forall fun z hz => hQ_sc_sub hz)
  have hmass_eq : m.mass 0 0 0 μ = μ ^ 3 * m'.mass 0 0 0 1 := by
    have h := m.rescale_mass 0 μ hμ_pos hμ_lt1.le hμC hx zero_le_one 0 0 0 1 zero_lt_one
    simpa [m'] using h
  have hinv_nonneg : 0 ≤ μ⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hμ_pos.le) 3
  calc ∫ y in Q', m'.vv y ^ 2
      = μ⁻¹ ^ 3 * ∫ z in Q_sc, m.vv z ^ 2 := hsubst
    _ ≤ μ⁻¹ ^ 3 * ∫ z in Q, m.vv z ^ 2 := mul_le_mul_of_nonneg_left hmono hinv_nonneg
    _ ≤ μ⁻¹ ^ 3 * (e * m.mass 0 0 0 μ) := mul_le_mul_of_nonneg_left hlayer_hyp hinv_nonneg
    _ = e * m'.mass 0 0 0 1 := by
        rw [hmass_eq]
        have hμne : μ ≠ 0 := hμ_pos.ne'
        field_simp

/-- Steps 3 and 4 (case `e₁ ≤ 1`): Upper bound on `m'.mass 0 0 0 ρ₂`. -/
private lemma rescaled_mass_upper_bound {lam Lam : ℝ} (m' : HalfModel 1 lam Lam 1)
    {ρ₁ ρ₂ δ₀ K θ C₁ δ₁ e : ℝ} {J : ℕ}
    (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < ρ₁) (hρ₁_lt : ρ₁ < 1)
    (hK_ge1 : 1 ≤ K) (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hC₁_ge1 : 1 ≤ C₁)
    (hspread : ∀ (m : HalfModel 1 lam Lam 1) (δ e M : ℝ),
      0 ≤ δ → δ ≤ δ₀ → 0 < e → e ≤ 1 → 0 < M →
        (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
          (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z))) ≤ e * M →
        m.mass δ 0 0 ρ₁ ≤ M → m.mass δ 0 0 ρ₂ ≤ K * e ^ θ * M)
    (hlayer : ∀ (m : HalfModel 1 lam Lam 1) (δ₁ : ℝ), 0 < δ₁ → δ₁ ≤ 1 / 4 →
      ∃ δ, δ₁ < δ ∧ δ < 2 * δ₁ ∧
        (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
          (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z))) ≤
          C₁ * (δ₁⁻¹) ^ 3 * ∫ y in {y : E3 | |y 0| ≤ (1 + ρ₁) / 2 ∧ |y 1| ≤ (1 + ρ₁) / 2 ∧
            0 < y 2 ∧ y 2 ≤ 3 * δ₁}, m.vv y ^ 2)
    (hJ_ge1 : (1 : ℝ) ≤ (J : ℝ))
    (he_pos : 0 < e) (he_le1 : e ≤ 1)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 4) (h2δ₁_le : 2 * δ₁ ≤ δ₀)
    (hδ₁_inv_le : δ₁⁻¹ ≤ (J : ℝ))
    (he₁_le1 : C₁ * (δ₁⁻¹) ^ 3 * e ≤ 1)
    (hM_pos : 0 < m'.mass 0 0 0 1)
    (hmass_mono : ∀ δ, 0 < δ → m'.mass δ 0 0 ρ₁ ≤ m'.mass 0 0 0 1)
    (hQ'_le : (∫ y in {y : E3 | |y 0| ≤ (1 + ρ₁) / 2 ∧ |y 1| ≤ (1 + ρ₁) / 2 ∧
        0 < y 2 ∧ y 2 ≤ 3 * δ₁}, m'.vv y ^ 2) ≤
      e * m'.mass 0 0 0 1) :
    m'.mass 0 0 0 ρ₂ ≤
      2 * K * C₁ * (J : ℝ) ^ 3 * e ^ θ * m'.mass 0 0 0 1 := by
  set M := m'.mass 0 0 0 1
  set e₁ := C₁ * (δ₁⁻¹) ^ 3 * e
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by linarith only [hJ_ge1]
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁_ge1]
  have hK_pos : 0 < K := by linarith only [hK_ge1]
  have he₁_pos : 0 < e₁ :=
    mul_pos (mul_pos hC₁_pos (pow_pos (inv_pos.mpr hδ₁_pos) 3)) he_pos
  obtain ⟨δ, hδ_gt, hδ_lt, hδ_cauchy⟩ := hlayer m' δ₁ hδ₁_pos hδ₁_le
  have hδ_pos : 0 < δ := lt_trans hδ₁_pos hδ_gt
  have hδ_le_δ₀ : δ ≤ δ₀ := le_trans hδ_lt.le h2δ₁_le
  have hδ_cauchy' :
      (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
        (m'.vv (onPlane δ z) ^ 2 + m'.gg (onPlane δ z) ⬝ᵥ m'.gg (onPlane δ z))) ≤ e₁ * M := by
    calc (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
            (m'.vv (onPlane δ z) ^ 2 + m'.gg (onPlane δ z) ⬝ᵥ m'.gg (onPlane δ z)))
        ≤ C₁ * (δ₁⁻¹) ^ 3 * ∫ y in {y : E3 | |y 0| ≤ (1 + ρ₁) / 2 ∧ |y 1| ≤ (1 + ρ₁) / 2 ∧
            0 < y 2 ∧ y 2 ≤ 3 * δ₁}, m'.vv y ^ 2 := hδ_cauchy
      _ ≤ C₁ * (δ₁⁻¹) ^ 3 * (e * M) :=
          mul_le_mul_of_nonneg_left hQ'_le
            (mul_nonneg hC₁_pos.le (pow_nonneg (inv_nonneg.mpr hδ₁_pos.le) 3))
      _ = e₁ * M := by ring
  have hmass_δ_le : m'.mass δ 0 0 ρ₁ ≤ M := hmass_mono δ hδ_pos
  have hspread_bound : m'.mass δ 0 0 ρ₂ ≤ K * e₁ ^ θ * M :=
    hspread m' δ e₁ M hδ_pos.le hδ_le_δ₀ he₁_pos he₁_le1 hM_pos hδ_cauchy' hmass_δ_le
  have hδ₁_inv_3 : (δ₁⁻¹) ^ 3 ≤ (J : ℝ) ^ 3 := by
    have h0 : 0 ≤ δ₁⁻¹ := inv_nonneg.mpr hδ₁_pos.le
    have hsq : δ₁⁻¹ * δ₁⁻¹ ≤ (J : ℝ) * (J : ℝ) :=
      mul_le_mul hδ₁_inv_le hδ₁_inv_le h0 hJ_pos.le
    have hcu : δ₁⁻¹ * δ₁⁻¹ * δ₁⁻¹ ≤ (J : ℝ) * (J : ℝ) * (J : ℝ) :=
      mul_le_mul hsq hδ₁_inv_le h0 (mul_nonneg hJ_pos.le hJ_pos.le)
    calc (δ₁⁻¹) ^ 3 = δ₁⁻¹ * δ₁⁻¹ * δ₁⁻¹ := by ring
      _ ≤ (J : ℝ) * (J : ℝ) * (J : ℝ) := hcu
      _ = (J : ℝ) ^ 3 := by ring
  have he₁_le : e₁ ≤ C₁ * (J : ℝ) ^ 3 * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₁_inv_3 hC₁_pos.le) he_pos.le
  have hJ3_ge1 : (1 : ℝ) ≤ (J : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (J : ℝ) * (J : ℝ) := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (J : ℝ) * (J : ℝ) := mul_le_mul hJ_ge1 hJ_ge1 zero_le_one hJ_pos.le
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (J : ℝ) * (J : ℝ) * (J : ℝ) :=
        mul_le_mul h1 hJ_ge1 zero_le_one (mul_nonneg hJ_pos.le hJ_pos.le)
      _ = (J : ℝ) ^ 3 := by ring
  have hCJ_ge1 : 1 ≤ C₁ * (J : ℝ) ^ 3 := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ C₁ * (J : ℝ) ^ 3 := mul_le_mul hC₁_ge1 hJ3_ge1 zero_le_one hC₁_pos.le
  have hK_bound : m'.mass δ 0 0 ρ₂ ≤ K * C₁ * (J : ℝ) ^ 3 * e ^ θ * M := by
    have he₁_pow : e₁ ^ θ ≤ C₁ * (J : ℝ) ^ 3 * e ^ θ :=
      (rpow_le_rpow_pos he₁_pos he₁_le hθ_pos.le).trans
        (rpow_le_mul_rpow hCJ_ge1 he_pos hθ_pos hθ_lt1)
    calc m'.mass δ 0 0 ρ₂
        ≤ K * e₁ ^ θ * M := hspread_bound
      _ ≤ K * (C₁ * (J : ℝ) ^ 3 * e ^ θ) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₁_pow hK_pos.le) hM_pos.le
      _ = K * C₁ * (J : ℝ) ^ 3 * e ^ θ * M := by ring
  let B₀ : Set E3 := {y : E3 | 0 < y 2 ∧ ‖y - pt 0 0‖ < ρ₂}
  let B_lo : Set E3 := {y : E3 | 0 < y 2 ∧ y 2 ≤ δ ∧ ‖y - pt 0 0‖ < ρ₂}
  let B_hi : Set E3 := {y : E3 | δ < y 2 ∧ ‖y - pt 0 0‖ < ρ₂}
  have hB_union : B₀ = B_lo ∪ B_hi := by
    ext y
    simp only [B₀, B_lo, B_hi, mem_setOf_eq, mem_union]
    constructor
    · rintro ⟨hy2, hyr⟩
      rcases le_or_gt (y 2) δ with hle | hgt
      · exact Or.inl ⟨hy2, hle, hyr⟩
      · exact Or.inr ⟨hgt, hyr⟩
    · rintro (⟨hy2, _, hyr⟩ | ⟨hgt, hyr⟩)
      · exact ⟨hy2, hyr⟩
      · exact ⟨lt_trans hδ_pos hgt, hyr⟩
  have hB_disj : Disjoint B_lo B_hi :=
    Set.disjoint_left.mpr fun y ⟨_, hle, _⟩ ⟨hgt, _⟩ => not_lt_of_ge hle hgt
  have hnorm_cont : Continuous (fun y : E3 => ‖y - pt 0 0‖) :=
    (continuous_id.sub continuous_const).norm
  have hB_hi_meas : MeasurableSet B_hi :=
    (measurableSet_lt measurable_const (continuous_apply 2).measurable).inter
      (measurableSet_lt hnorm_cont.measurable measurable_const)
  have hB₀_int : IntegrableOn (fun y => m'.vv y ^ 2) B₀ :=
    integrableOn_vv_sq_halfBall m' le_rfl (lt_trans hρ₂_lt hρ₁_lt)
  have hB_lo_int : IntegrableOn (fun y => m'.vv y ^ 2) B_lo :=
    hB₀_int.mono_set (by rw [hB_union]; exact subset_union_left)
  have hB_hi_int : IntegrableOn (fun y => m'.vv y ^ 2) B_hi :=
    hB₀_int.mono_set (by rw [hB_union]; exact subset_union_right)
  have hsplit : m'.mass 0 0 0 ρ₂ = (∫ y in B_lo, m'.vv y ^ 2) + m'.mass δ 0 0 ρ₂ := by
    change ∫ y in B₀, m'.vv y ^ 2 = (∫ y in B_lo, m'.vv y ^ 2) + ∫ y in B_hi, m'.vv y ^ 2
    rw [hB_union, setIntegral_union hB_disj hB_hi_meas hB_lo_int hB_hi_int]
  let Q' : Set E3 :=
    {y : E3 | |y 0| ≤ (1 + ρ₁) / 2 ∧ |y 1| ≤ (1 + ρ₁) / 2 ∧ 0 < y 2 ∧ y 2 ≤ 3 * δ₁}
  have hQ'_int : IntegrableOn (fun y => m'.vv y ^ 2) Q' :=
    integrableOn_vv_sq_of_box m' (by linarith only [hρ₁_lt]) (by linarith only [hδ₁_le])
      (fun y ⟨h0, h1, h20, h2hi⟩ => ⟨h0, h1, h20.le, h2hi⟩)
  have hB_lo_sub : B_lo ⊆ Q' := by
    intro y ⟨hy2, hyδ, hyr⟩
    rw [pt_zero_zero, sub_zero] at hyr
    refine ⟨?_, ?_, hy2, by linarith only [hyδ, hδ_lt, hδ₁_pos]⟩
    · exact le_of_lt (lt_trans (lt_of_le_of_lt (abs_coord_le_norm y 0) hyr)
        (by linarith only [hρ₂_lt, hρ₁_lt]))
    · exact le_of_lt (lt_trans (lt_of_le_of_lt (abs_coord_le_norm y 1) hyr)
        (by linarith only [hρ₂_lt, hρ₁_lt]))
  have hlo_bound : ∫ y in B_lo, m'.vv y ^ 2 ≤ e ^ θ * M := by
    calc ∫ y in B_lo, m'.vv y ^ 2
        ≤ ∫ y in Q', m'.vv y ^ 2 :=
          setIntegral_mono_set hQ'_int (Filter.Eventually.of_forall fun y => sq_nonneg (m'.vv y))
            (Filter.Eventually.of_forall fun y hy => hB_lo_sub hy)
      _ ≤ e * M := hQ'_le
      _ ≤ e ^ θ * M := mul_le_mul_of_nonneg_right (le_rpow_of_le_one he_pos he_le1 hθ_lt1.le) hM_pos.le
  have hKCJ_ge1 : 1 ≤ K * C₁ * (J : ℝ) ^ 3 := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ K * (C₁ * (J : ℝ) ^ 3) := mul_le_mul hK_ge1 hCJ_ge1 zero_le_one hK_pos.le
      _ = K * C₁ * (J : ℝ) ^ 3 := by ring
  have heθM_nonneg : 0 ≤ e ^ θ * M :=
    mul_nonneg (by rw [Real.rpow_def_of_pos he_pos]; exact Real.exp_nonneg _) hM_pos.le
  calc m'.mass 0 0 0 ρ₂
      = (∫ y in B_lo, m'.vv y ^ 2) + m'.mass δ 0 0 ρ₂ := hsplit
    _ ≤ e ^ θ * M + K * C₁ * (J : ℝ) ^ 3 * e ^ θ * M := add_le_add hlo_bound hK_bound
    _ = (1 + K * C₁ * (J : ℝ) ^ 3) * (e ^ θ * M) := by ring
    _ ≤ (2 * (K * C₁ * (J : ℝ) ^ 3)) * (e ^ θ * M) :=
        mul_le_mul_of_nonneg_right (by linarith only [hKCJ_ge1]) heθM_nonneg
    _ = 2 * K * C₁ * (J : ℝ) ^ 3 * e ^ θ * M := by ring

/-- A function with bounded index cannot be too small in the layer `0 < s ≤ 3ℓ/J`. -/
theorem layer_cauchy_propagation
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ℓ₀ κ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧
      ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ →
        ∀ μ : ℝ, 0 < μ → μ ≤ κ * ℓ →
          ∃ B θ : ℝ, 1 ≤ B ∧ 0 < θ ∧ θ < 1 ∧
            ∀ (m : HalfModel 1 lam Lam 1) (J : ℕ) (N e : ℝ),
              B ≤ J → B ≤ N →
              (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
                0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
              m.IndexLE 0 ℓ N → 0 < e → e ≤ 1 →
              (∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧
                  0 < y 2 ∧ y 2 ≤ 3 * ℓ / J}, m.vv y ^ 2) ≤
                e * m.mass 0 0 0 μ →
              1 ≤ Real.exp (B * N) * (J : ℝ) ^ B * e ^ θ := by
  obtain ⟨ρ₁, ρ₂, δ₀, K, θ, hρ₂_pos, hρ₂_lt, hρ₁_lt, hδ₀_pos, _, hK_ge1, hθ_pos, hθ_lt1,
    hspread⟩ := cauchy_spread_hom hlam hLam
  obtain ⟨C₁, hC₁_ge1, hlayer⟩ :=
    layer_cauchy_data hlam hLam ρ₁ (lt_trans hρ₂_pos hρ₂_lt) hρ₁_lt
  obtain ⟨L, r₀, hL_ge1, hr₀_pos, _, hht_mass⟩ :=
    ht_mass (C₀ := 1) hlam hLam zero_lt_one
  have hL_pos : 0 < L := by linarith only [hL_ge1]
  have hK_pos : 0 < K := by linarith only [hK_ge1]
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁_ge1]
  refine ⟨min (1 / 4) (min r₀ (1 / (4 * L))), min (1 / 4) (1 / (2 * L)),
    ?_, min_le_left _ _, ?_, min_le_left _ _, ?_⟩
  · exact lt_min (by norm_num) (lt_min hr₀_pos (div_pos one_pos (by linarith only [hL_pos])))
  · exact lt_min (by norm_num) (div_pos one_pos (by linarith only [hL_pos]))
  intro ℓ hℓ_pos hℓ_le μ hμ_pos hμ_le
  have hℓ_le14 : ℓ ≤ 1 / 4 := hℓ_le.trans (min_le_left _ _)
  have hℓ_r₀ : ℓ ≤ r₀ := hℓ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hℓ_4L : ℓ ≤ 1 / (4 * L) := hℓ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLℓ_lt1 : L * ℓ < 1 := by
    have h1 : L * ℓ ≤ L * (1 / (4 * L)) := mul_le_mul_of_nonneg_left hℓ_4L hL_pos.le
    have h2 : L * (1 / (4 * L)) = 1 / 4 := by
      have hLne : L ≠ 0 := hL_pos.ne'
      field_simp
    linarith only [h1, h2]
  have hμ_le14 : μ ≤ (1 / 4) * ℓ :=
    hμ_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ_pos.le)
  have hμ_le2L : μ ≤ 1 / (2 * L) * ℓ :=
    hμ_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ_pos.le)
  have hμ_le_ℓ : μ ≤ ℓ := by linarith only [hμ_le14, hℓ_pos]
  have hμ_lt1 : μ < 1 := by linarith only [hμ_le_ℓ, hℓ_le14]
  have hμ_le_ℓL : μ ≤ ℓ / L := by
    rw [le_div_iff₀ hL_pos]
    have h1 : μ * L ≤ (1 / (2 * L) * ℓ) * L := mul_le_mul_of_nonneg_right hμ_le2L hL_pos.le
    have h2 : (1 / (2 * L) * ℓ) * L = ℓ / 2 := by
      have hLne : L ≠ 0 := hL_pos.ne'
      field_simp
    linarith only [h1, h2, hℓ_pos]
  obtain ⟨q, hq_gt⟩ := exists_nat_gt (L * ℓ / (ρ₂ * μ))
  have hq : L * ℓ / (2 : ℝ) ^ q ≤ ρ₂ * μ := by
    have h2q : (q : ℝ) ≤ (2 : ℝ) ^ q := (one_le_two_pow_and_le q).2
    have hρ₂μ : 0 < ρ₂ * μ := mul_pos hρ₂_pos hμ_pos
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos two_pos q
    rw [div_le_iff₀ h2q_pos]
    have hlt : L * ℓ / (ρ₂ * μ) < (2 : ℝ) ^ q := lt_of_lt_of_le hq_gt h2q
    rw [div_lt_iff₀ hρ₂μ] at hlt
    rw [mul_comm (ρ₂ * μ)]
    exact hlt.le
  let B : ℝ := max 3 (max (4 * ℓ / μ) (max (2 * ℓ / (δ₀ * μ))
    ((q : ℝ) + Real.log (2 * K * C₁ * L ^ 2))))
  have hB_ge3 : 3 ≤ B := le_max_left _ _
  have hB_ge1 : 1 ≤ B := by linarith only [hB_ge3]
  have hB_4 : 4 * ℓ / μ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_δ₀ : 2 * ℓ / (δ₀ * μ) ≤ B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB_log : (q : ℝ) + Real.log (2 * K * C₁ * L ^ 2) ≤ B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨B, θ, hB_ge1, hθ_pos, hθ_lt1, ?_⟩
  intro m J N e hBJ hBN hht_pos hidx he_pos he_le1 hlayer_hyp
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by linarith only [hB_ge1, hBJ]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by linarith only [hJ_ge1]
  have hN_ge1 : 1 ≤ N := by linarith only [hB_ge1, hBN]
  have hμC : μ * 1 ≤ 1 := by rw [mul_one]; exact hμ_lt1.le
  have hx : |(0 : ℝ)| + μ ≤ 1 := by simp only [abs_zero, zero_add]; exact hμ_lt1.le
  have h3ℓJ_lt1 : 3 * ℓ / (J : ℝ) < 1 := (div_lt_one hJ_pos).mpr (by linarith only [hℓ_le14, hJ_ge1])
  have hδ₁_pos : 0 < ℓ / ((J : ℝ) * μ) := div_pos hℓ_pos (mul_pos hJ_pos hμ_pos)
  have hδ₁_le : ℓ / ((J : ℝ) * μ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (mul_pos hJ_pos hμ_pos)]
    have h1 : 4 * ℓ / μ ≤ (J : ℝ) := hB_4.trans hBJ
    rw [div_le_iff₀ hμ_pos] at h1
    linarith only [h1]
  have h2δ₁_le : 2 * (ℓ / ((J : ℝ) * μ)) ≤ δ₀ := by
    have h1 : 2 * ℓ / (δ₀ * μ) ≤ (J : ℝ) := hB_δ₀.trans hBJ
    rw [div_le_iff₀ (mul_pos hδ₀_pos hμ_pos)] at h1
    have h2 : 2 * (ℓ / ((J : ℝ) * μ)) = (2 * ℓ) / ((J : ℝ) * μ) := by ring
    rw [h2, div_le_iff₀ (mul_pos hJ_pos hμ_pos)]
    calc 2 * ℓ ≤ (J : ℝ) * (δ₀ * μ) := h1
      _ = δ₀ * ((J : ℝ) * μ) := by ring
  have hδ₁_inv_le : (ℓ / ((J : ℝ) * μ))⁻¹ ≤ (J : ℝ) := by
    rw [inv_div, div_le_iff₀ hℓ_pos]
    exact mul_le_mul_of_nonneg_left hμ_le_ℓ hJ_pos.le
  have hJ_pow : (J : ℝ) ^ 3 ≤ (J : ℝ) ^ B := by
    rw [Real.rpow_def_of_pos hJ_pos]
    have h3 : (J : ℝ) ^ 3 = Real.exp (Real.log (J : ℝ) * 3) := by
      have h : Real.log (J : ℝ) * 3 =
          Real.log (J : ℝ) + (Real.log (J : ℝ) + Real.log (J : ℝ)) := by ring
      rw [h, Real.exp_add, Real.exp_add, Real.exp_log hJ_pos]
      ring
    rw [h3]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB_ge3 (Real.log_nonneg hJ_ge1))
  have hL2 : 1 ≤ L ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ L * L := mul_le_mul hL_ge1 hL_ge1 zero_le_one hL_pos.le
      _ = L ^ 2 := by ring
  have h2KCL_ge1 : 1 ≤ 2 * K * C₁ * L ^ 2 := by
    have hKC : 1 ≤ K * C₁ := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ K * C₁ := mul_le_mul hK_ge1 hC₁_ge1 zero_le_one hK_pos.le
    have hKCL : 1 ≤ K * C₁ * L ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (K * C₁) * L ^ 2 := mul_le_mul hKC hL2 zero_le_one (by linarith only [hKC])
    calc (1 : ℝ) ≤ K * C₁ * L ^ 2 := hKCL
      _ ≤ 2 * (K * C₁ * L ^ 2) := by linarith only [hKCL]
      _ = 2 * K * C₁ * L ^ 2 := by ring
  have hexp_bound : 2 * K * C₁ * L ^ 2 * Real.exp ((q : ℝ) * N) ≤ Real.exp (B * N) := by
    have h2KCL_pos : 0 < 2 * K * C₁ * L ^ 2 := by linarith only [h2KCL_ge1]
    have hlog_nonneg : 0 ≤ Real.log (2 * K * C₁ * L ^ 2) := Real.log_nonneg h2KCL_ge1
    rw [← Real.exp_log h2KCL_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log (2 * K * C₁ * L ^ 2) ≤ Real.log (2 * K * C₁ * L ^ 2) * N := by
      calc Real.log (2 * K * C₁ * L ^ 2)
          = Real.log (2 * K * C₁ * L ^ 2) * 1 := (mul_one _).symm
        _ ≤ Real.log (2 * K * C₁ * L ^ 2) * N := mul_le_mul_of_nonneg_left hN_ge1 hlog_nonneg
    have h2 : ((q : ℝ) + Real.log (2 * K * C₁ * L ^ 2)) * N ≤ B * N :=
      mul_le_mul_of_nonneg_right hB_log (by linarith only [hN_ge1])
    rw [add_mul] at h2
    linarith only [h1, h2]
  have heθ_nonneg : 0 ≤ e ^ θ := by
    rw [Real.rpow_def_of_pos he_pos]
    exact Real.exp_nonneg _
  by_cases he₁ : C₁ * ((ℓ / ((J : ℝ) * μ))⁻¹) ^ 3 * e ≤ 1
  · obtain ⟨hmass_pos, hmass_lb⟩ :=
      mass_lower_bound m hL_ge1 hht_mass hℓ_pos hℓ_r₀ hLℓ_lt1 hμ_pos hμ_le_ℓL
        hρ₂_pos (lt_trans hρ₂_lt hρ₁_lt) hq hht_pos hidx
    set m' := m.rescale 0 μ hμ_pos hμ_lt1.le hμC hx zero_le_one
    have hm1 : m.mass 0 0 0 μ = μ ^ 3 * m'.mass 0 0 0 1 := by
      have h := m.rescale_mass 0 μ hμ_pos hμ_lt1.le hμC hx zero_le_one 0 0 0 1 zero_lt_one
      simpa [m'] using h
    have hm2 : m.mass 0 0 0 (ρ₂ * μ) = μ ^ 3 * m'.mass 0 0 0 ρ₂ := by
      have h := m.rescale_mass 0 μ hμ_pos hμ_lt1.le hμC hx zero_le_one 0 0 0 ρ₂ hρ₂_pos
      have hmul : μ * ρ₂ = ρ₂ * μ := mul_comm μ ρ₂
      simpa [m', hmul] using h
    have hM_pos : 0 < m'.mass 0 0 0 1 := by
      rw [hm1] at hmass_pos
      exact pos_of_mul_pos_right hmass_pos (pow_nonneg hμ_pos.le 3)
    have hM_lb : m'.mass 0 0 0 1 ≤ L ^ 2 * Real.exp ((q : ℝ) * N) * m'.mass 0 0 0 ρ₂ := by
      rw [hm1, hm2] at hmass_lb
      have h' : μ ^ 3 * m'.mass 0 0 0 1 ≤
          μ ^ 3 * (L ^ 2 * Real.exp ((q : ℝ) * N) * m'.mass 0 0 0 ρ₂) := by
        calc μ ^ 3 * m'.mass 0 0 0 1
            ≤ L ^ 2 * Real.exp ((q : ℝ) * N) * (μ ^ 3 * m'.mass 0 0 0 ρ₂) := hmass_lb
          _ = μ ^ 3 * (L ^ 2 * Real.exp ((q : ℝ) * N) * m'.mass 0 0 0 ρ₂) := by ring
      exact le_of_mul_le_mul_left h' (pow_pos hμ_pos 3)
    have hmass_mono : ∀ δ, 0 < δ → m'.mass δ 0 0 ρ₁ ≤ m'.mass 0 0 0 1 := by
      intro δ hδ_pos
      have h1 : m.mass (μ * δ) 0 0 (μ * ρ₁) = μ ^ 3 * m'.mass δ 0 0 ρ₁ := by
        have h := m.rescale_mass 0 μ hμ_pos hμ_lt1.le hμC hx zero_le_one δ 0 0 ρ₁
          (lt_trans hρ₂_pos hρ₂_lt)
        simpa [m'] using h
      have h3 : m.mass (μ * δ) 0 0 (μ * ρ₁) ≤ m.mass 0 0 0 μ :=
        mass_mono m le_rfl (mul_nonneg hμ_pos.le hδ_pos.le)
          (mul_le_of_le_one_right hμ_pos.le hρ₁_lt.le) hμ_lt1
      rw [h1, hm1] at h3
      exact le_of_mul_le_mul_left h3 (pow_pos hμ_pos 3)
    have hQ'_le := layer_rescale_le m hρ₁_lt hμ_pos hμ_lt1 hJ_pos h3ℓJ_lt1 hμC hx hlayer_hyp
    have hM_ub := rescaled_mass_upper_bound m' hρ₂_pos hρ₂_lt hρ₁_lt hK_ge1 hθ_pos hθ_lt1
      hC₁_ge1 hspread hlayer hJ_ge1 he_pos he_le1 hδ₁_pos hδ₁_le h2δ₁_le hδ₁_inv_le
      he₁ hM_pos hmass_mono hQ'_le
    have hcomb : 1 * m'.mass 0 0 0 1 ≤
        (2 * K * C₁ * L ^ 2 * Real.exp ((q : ℝ) * N) * (J : ℝ) ^ 3 * e ^ θ) *
          m'.mass 0 0 0 1 := by
      calc 1 * m'.mass 0 0 0 1
          = m'.mass 0 0 0 1 := one_mul _
        _ ≤ L ^ 2 * Real.exp ((q : ℝ) * N) * m'.mass 0 0 0 ρ₂ := hM_lb
        _ ≤ L ^ 2 * Real.exp ((q : ℝ) * N) *
              (2 * K * C₁ * (J : ℝ) ^ 3 * e ^ θ * m'.mass 0 0 0 1) :=
            mul_le_mul_of_nonneg_left hM_ub (mul_nonneg (sq_nonneg L) (Real.exp_nonneg _))
        _ = (2 * K * C₁ * L ^ 2 * Real.exp ((q : ℝ) * N) * (J : ℝ) ^ 3 * e ^ θ) *
              m'.mass 0 0 0 1 := by ring
    have h1 : 1 ≤ 2 * K * C₁ * L ^ 2 * Real.exp ((q : ℝ) * N) * (J : ℝ) ^ 3 * e ^ θ :=
      le_of_mul_le_mul_right hcomb hM_pos
    calc (1 : ℝ)
        ≤ (2 * K * C₁ * L ^ 2 * Real.exp ((q : ℝ) * N)) * (J : ℝ) ^ 3 * e ^ θ := h1
      _ ≤ Real.exp (B * N) * (J : ℝ) ^ B * e ^ θ := by
          have hmul : (2 * K * C₁ * L ^ 2 * Real.exp ((q : ℝ) * N)) * (J : ℝ) ^ 3 ≤
              Real.exp (B * N) * (J : ℝ) ^ B :=
            mul_le_mul hexp_bound hJ_pow (pow_nonneg hJ_pos.le 3) (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right hmul heθ_nonneg
  · push_neg at he₁
    have hδ₁_inv_3 : ((ℓ / ((J : ℝ) * μ))⁻¹) ^ 3 ≤ (J : ℝ) ^ 3 := by
      have h0 : 0 ≤ (ℓ / ((J : ℝ) * μ))⁻¹ := inv_nonneg.mpr hδ₁_pos.le
      have hsq : (ℓ / ((J : ℝ) * μ))⁻¹ * (ℓ / ((J : ℝ) * μ))⁻¹ ≤ (J : ℝ) * (J : ℝ) :=
        mul_le_mul hδ₁_inv_le hδ₁_inv_le h0 hJ_pos.le
      have hcu : (ℓ / ((J : ℝ) * μ))⁻¹ * (ℓ / ((J : ℝ) * μ))⁻¹ * (ℓ / ((J : ℝ) * μ))⁻¹ ≤
          (J : ℝ) * (J : ℝ) * (J : ℝ) :=
        mul_le_mul hsq hδ₁_inv_le h0 (mul_nonneg hJ_pos.le hJ_pos.le)
      calc ((ℓ / ((J : ℝ) * μ))⁻¹) ^ 3
          = (ℓ / ((J : ℝ) * μ))⁻¹ * (ℓ / ((J : ℝ) * μ))⁻¹ * (ℓ / ((J : ℝ) * μ))⁻¹ := by ring
        _ ≤ (J : ℝ) * (J : ℝ) * (J : ℝ) := hcu
        _ = (J : ℝ) ^ 3 := by ring
    have hgt : 1 < C₁ * (J : ℝ) ^ 3 * e := by
      have h1 : C₁ * ((ℓ / ((J : ℝ) * μ))⁻¹) ^ 3 ≤ C₁ * (J : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hδ₁_inv_3 hC₁_pos.le
      have h2 : C₁ * ((ℓ / ((J : ℝ) * μ))⁻¹) ^ 3 * e ≤ C₁ * (J : ℝ) ^ 3 * e :=
        mul_le_mul_of_nonneg_right h1 he_pos.le
      exact lt_of_lt_of_le he₁ h2
    have hJ3_ge1 : (1 : ℝ) ≤ (J : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (J : ℝ) * (J : ℝ) := by
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (J : ℝ) * (J : ℝ) := mul_le_mul hJ_ge1 hJ_ge1 zero_le_one hJ_pos.le
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (J : ℝ) * (J : ℝ) * (J : ℝ) :=
          mul_le_mul h1 hJ_ge1 zero_le_one (mul_nonneg hJ_pos.le hJ_pos.le)
        _ = (J : ℝ) ^ 3 := by ring
    have hCJ_ge1 : 1 ≤ C₁ * (J : ℝ) ^ 3 := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ C₁ * (J : ℝ) ^ 3 := mul_le_mul hC₁_ge1 hJ3_ge1 zero_le_one hC₁_pos.le
    have h1_le_rpow : 1 ≤ (C₁ * (J : ℝ) ^ 3 * e) ^ θ := by
      rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hgt)]
      exact Real.one_le_exp (mul_nonneg (Real.log_nonneg hgt.le) hθ_pos.le)
    have h1 : 1 ≤ C₁ * (J : ℝ) ^ 3 * e ^ θ :=
      h1_le_rpow.trans (rpow_le_mul_rpow hCJ_ge1 he_pos hθ_pos hθ_lt1)
    have hC₁_le : C₁ ≤ Real.exp (B * N) := by
      have h1exp : 1 ≤ Real.exp ((q : ℝ) * N) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg q) (by linarith only [hN_ge1]))
      have hKL2 : 1 ≤ K * L ^ 2 := by
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ K * L ^ 2 := mul_le_mul hK_ge1 hL2 zero_le_one hK_pos.le
      have hC1_2 : C₁ ≤ 2 * K * C₁ * L ^ 2 := by
        have h1' : C₁ ≤ K * L ^ 2 * C₁ := by
          calc C₁ = 1 * C₁ := (one_mul _).symm
            _ ≤ (K * L ^ 2) * C₁ := mul_le_mul_of_nonneg_right hKL2 hC₁_pos.le
        calc C₁ ≤ K * L ^ 2 * C₁ := h1'
          _ ≤ 2 * (K * L ^ 2 * C₁) := by linarith only [h1', hC₁_pos]
          _ = 2 * K * C₁ * L ^ 2 := by ring
      have hC1_3 : 2 * K * C₁ * L ^ 2 ≤ 2 * K * C₁ * L ^ 2 * Real.exp ((q : ℝ) * N) := by
        calc 2 * K * C₁ * L ^ 2
            = (2 * K * C₁ * L ^ 2) * 1 := (mul_one _).symm
          _ ≤ (2 * K * C₁ * L ^ 2) * Real.exp ((q : ℝ) * N) :=
              mul_le_mul_of_nonneg_left h1exp (by linarith only [h2KCL_ge1])
      exact (hC1_2.trans hC1_3).trans hexp_bound
    calc (1 : ℝ)
        ≤ C₁ * (J : ℝ) ^ 3 * e ^ θ := h1
      _ ≤ Real.exp (B * N) * (J : ℝ) ^ B * e ^ θ := by
          have hmul : C₁ * (J : ℝ) ^ 3 ≤ Real.exp (B * N) * (J : ℝ) ^ B :=
            mul_le_mul hC₁_le hJ_pow (pow_nonneg hJ_pos.le 3) (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right hmul heθ_nonneg

end YauNodal.Boundary.HalfModel
