-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.Coupled

/-!
# Doubling and three balls: up to the boundary, and from small Cauchy data
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  le_trans (abs_add_le (a + b) c) (add_le_add (abs_add_le a b) le_rfl)

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  have : b ^ 2 < a ^ 2 := by nlinarith
  linarith

private lemma sq_le_self_of_nonneg_le_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : a ^ 2 ≤ a := by
  nlinarith

private lemma sq_le_one_of_nonneg_le_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : a ^ 2 ≤ 1 := by
  nlinarith

private lemma pow_three_le_one_of_nonneg_le_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    a ^ 3 ≤ 1 := by
  nlinarith [sq_nonneg a]

private lemma dotProduct_self_nonneg (x : E3) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma sum_abs_sq_le (x : E3) :
    (|x 0| + |x 1| + |x 2|) ^ 2 ≤ 3 * (x ⬝ᵥ x) := by
  simp only [dotProduct, Fin.sum_univ_three]
  have h0 : |x 0| ^ 2 = x 0 ^ 2 := sq_abs (x 0)
  have h1 : |x 1| ^ 2 = x 1 ^ 2 := sq_abs (x 1)
  have h2 : |x 2| ^ 2 = x 2 ^ 2 := sq_abs (x 2)
  nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 2| - |x 0|)]

private lemma mul_sum_abs_le (v : ℝ) (g : E3) :
    |v| * (|g 0| + |g 1| + |g 2|) ≤ 2 * (v ^ 2 + g ⬝ᵥ g) := by
  simp only [dotProduct, Fin.sum_univ_three]
  have hv : |v| ^ 2 = v ^ 2 := sq_abs v
  have h0 : |g 0| ^ 2 = g 0 ^ 2 := sq_abs (g 0)
  have h1 : |g 1| ^ 2 = g 1 ^ 2 := sq_abs (g 1)
  have h2 : |g 2| ^ 2 = g 2 ^ 2 := sq_abs (g 2)
  nlinarith [sq_nonneg (|v| - |g 0|), sq_nonneg (|v| - |g 1|), sq_nonneg (|v| - |g 2|),
    sq_nonneg v, sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]

private lemma coupled_cauchy_schwarz {E₁ E₂ H₁ H₂ Q₁ Q₂ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (h1 : E₁ ^ 2 ≤ 36 * H₁ * Q₁) (h2 : E₂ ^ 2 ≤ 36 * H₂ * Q₂) :
    (E₁ + E₂) ^ 2 ≤ 36 * (H₁ + H₂) * (Q₁ + Q₂) := by
  have hprod : (E₁ * E₂) ^ 2 ≤ (18 * (H₁ * Q₂ + H₂ * Q₁)) ^ 2 := by
    have hm : E₁ ^ 2 * E₂ ^ 2 ≤ (36 * H₁ * Q₁) * (36 * H₂ * Q₂) :=
      mul_le_mul h1 h2 (sq_nonneg E₂) (by positivity)
    have hsq : (E₁ * E₂) ^ 2 = E₁ ^ 2 * E₂ ^ 2 := by ring
    have hamgm : (36 * H₁ * Q₁) * (36 * H₂ * Q₂) ≤ (18 * (H₁ * Q₂ + H₂ * Q₁)) ^ 2 := by
      nlinarith [sq_nonneg (H₁ * Q₂ - H₂ * Q₁)]
    linarith
  have hcross : E₁ * E₂ ≤ 18 * (H₁ * Q₂ + H₂ * Q₁) :=
    le_of_sq_le_sq_nonneg hprod (by positivity)
  have hexp1 : (E₁ + E₂) ^ 2 = E₁ ^ 2 + 2 * (E₁ * E₂) + E₂ ^ 2 := by ring
  have hexp2 : 36 * (H₁ + H₂) * (Q₁ + Q₂) =
      36 * H₁ * Q₁ + 36 * (H₁ * Q₂ + H₂ * Q₁) + 36 * H₂ * Q₂ := by ring
  linarith

private lemma coupled_ED_bound {C₁ C₂ r H₁ H₂ E₁ E₂ D₁ D₂ bE₁ bE₂ T : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (h1 : |E₁ - D₁ - bE₁| ≤ C₁ * r ^ 2 * H₁)
    (h2 : |E₂ - D₂ - bE₂| ≤ C₁ * r ^ 2 * H₂)
    (hbE : bE₁ + bE₂ = T) :
    |(E₁ + E₂) - (D₁ + D₂ + T)| ≤ (C₁ + C₂) * r * (H₁ + H₂ + 0) := by
  have hsplit : (E₁ + E₂) - (D₁ + D₂ + T) = (E₁ - D₁ - bE₁) + (E₂ - D₂ - bE₂) := by
    calc (E₁ + E₂) - (D₁ + D₂ + T)
        = (E₁ - D₁ - bE₁) + (E₂ - D₂ - bE₂) + (bE₁ + bE₂ - T) := by ring
      _ = (E₁ - D₁ - bE₁) + (E₂ - D₂ - bE₂) := by rw [hbE, sub_self, add_zero]
  rw [hsplit]
  have hr2 : r ^ 2 ≤ r := sq_le_self_of_nonneg_le_one (le_of_lt hr0) hr1
  have hC1r : C₁ * r ^ 2 ≤ (C₁ + C₂) * r :=
    le_trans (mul_le_mul_of_nonneg_left hr2 (le_of_lt hC₁))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_of_lt hC₂)) (le_of_lt hr0))
  calc |(E₁ - D₁ - bE₁) + (E₂ - D₂ - bE₂)|
      ≤ |E₁ - D₁ - bE₁| + |E₂ - D₂ - bE₂| := abs_add_le _ _
    _ ≤ C₁ * r ^ 2 * H₁ + C₁ * r ^ 2 * H₂ := add_le_add h1 h2
    _ = C₁ * r ^ 2 * (H₁ + H₂) := by ring
    _ ≤ (C₁ + C₂) * r * (H₁ + H₂) := mul_le_mul_of_nonneg_right hC1r (add_nonneg hH₁ hH₂)
    _ = (C₁ + C₂) * r * (H₁ + H₂ + 0) := by ring

private lemma coupled_H_bound {C₁ C₂ r H₁ H₂ E₁ E₂ H₁' H₂' bH₁ bH₂ : ℝ}
    (hC₂ : 0 < C₂) (hr0 : 0 < r) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (h1 : |r * H₁' - 7 * H₁ - E₁ / 3 - bH₁| ≤ C₁ * r * H₁)
    (h2 : |r * H₂' - 7 * H₂ - E₂ / 3 - bH₂| ≤ C₁ * r * H₂)
    (hbH : bH₁ + bH₂ = 0) :
    |r * (H₁' + H₂') - 7 * (H₁ + H₂) - (E₁ + E₂) / 3| ≤
      (C₁ + C₂) * r * (H₁ + H₂ + 0) := by
  have hsplit : r * (H₁' + H₂') - 7 * (H₁ + H₂) - (E₁ + E₂) / 3 =
      (r * H₁' - 7 * H₁ - E₁ / 3 - bH₁) + (r * H₂' - 7 * H₂ - E₂ / 3 - bH₂) := by
    calc r * (H₁' + H₂') - 7 * (H₁ + H₂) - (E₁ + E₂) / 3
        = (r * H₁' - 7 * H₁ - E₁ / 3 - bH₁) + (r * H₂' - 7 * H₂ - E₂ / 3 - bH₂) +
            (bH₁ + bH₂) := by ring
      _ = (r * H₁' - 7 * H₁ - E₁ / 3 - bH₁) + (r * H₂' - 7 * H₂ - E₂ / 3 - bH₂) := by
            rw [hbH, add_zero]
  rw [hsplit]
  have hC1r : C₁ * r ≤ (C₁ + C₂) * r :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_of_lt hC₂)) (le_of_lt hr0)
  calc |(r * H₁' - 7 * H₁ - E₁ / 3 - bH₁) + (r * H₂' - 7 * H₂ - E₂ / 3 - bH₂)|
      ≤ |r * H₁' - 7 * H₁ - E₁ / 3 - bH₁| + |r * H₂' - 7 * H₂ - E₂ / 3 - bH₂| := abs_add_le _ _
    _ ≤ C₁ * r * H₁ + C₁ * r * H₂ := add_le_add h1 h2
    _ = C₁ * r * (H₁ + H₂) := by ring
    _ ≤ (C₁ + C₂) * r * (H₁ + H₂) := mul_le_mul_of_nonneg_right hC1r (add_nonneg hH₁ hH₂)
    _ = (C₁ + C₂) * r * (H₁ + H₂ + 0) := by ring

private lemma coupled_F_bound {C₁ C₂ r H₁ H₂ D₁ D₂ Q₁ Q₂ D₁' D₂' bD₁ bD₂ T T' : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hr0 : 0 < r)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hT : 0 ≤ T)
    (h1 : 7 * D₁ + 12 * Q₁ + bD₁ - C₁ * r * (D₁ + H₁) ≤ r * D₁')
    (h2 : 7 * D₂ + 12 * Q₂ + bD₂ - C₁ * r * (D₂ + H₂) ≤ r * D₂')
    (hbD : 7 * T - C₂ * r * T ≤ bD₁ + bD₂ + r * T') :
    7 * (D₁ + D₂ + T) + 12 * (Q₁ + Q₂) -
      (C₁ + C₂) * r * (D₁ + D₂ + T + (H₁ + H₂) + 0) ≤ r * (D₁' + D₂' + T') := by
  have hpos1 : 0 ≤ C₁ * r * T :=
    mul_nonneg (mul_nonneg (le_of_lt hC₁) (le_of_lt hr0)) hT
  have hpos2 : 0 ≤ C₂ * r * (D₁ + D₂ + H₁ + H₂) :=
    mul_nonneg (mul_nonneg (le_of_lt hC₂) (le_of_lt hr0))
      (add_nonneg (add_nonneg (add_nonneg hD₁ hD₂) hH₁) hH₂)
  have hsum : (C₁ + C₂) * r * (D₁ + D₂ + T + (H₁ + H₂) + 0) =
      C₁ * r * (D₁ + H₁) + C₁ * r * (D₂ + H₂) + C₂ * r * T + C₁ * r * T +
      C₂ * r * (D₁ + D₂ + H₁ + H₂) := by ring
  have hrf : r * (D₁' + D₂' + T') = r * D₁' + r * D₂' + r * T' := by ring
  linarith only [h1, h2, hbD, hpos1, hpos2, hsum, hrf]

private lemma cauchy_step_bounds
    {C₁ Cb C h₀ r e H E D Q H' D' bH bE bD : ℝ}
    (hC₁ : 0 < C₁) (hCb : 0 < Cb) (hh₀ : 0 < h₀) (hr_gt : h₀ < r) (hr_le_one : r ≤ 1)
    (he : 0 < e) (hC_nonneg : 0 ≤ C) (hC₁_le_C : C₁ ≤ C)
    (h1h₀_le_C : 1 / h₀ ≤ C) (hCbh₀_le_C : Cb / h₀ ≤ C)
    (hH0 : 0 ≤ H) (hD0 : 0 ≤ D)
    (hED : |E - D - bE| ≤ C₁ * r ^ 2 * H)
    (hHe : |r * H' - 7 * H - E / 3 - bH| ≤ C₁ * r * H)
    (hDe : 7 * D + 12 * Q + bD - C₁ * r * (D + H) ≤ r * D')
    (hbH : |bH| ≤ Cb * e) (hbE : |bE| ≤ Cb * e) (hbD : |bD| ≤ Cb * e) :
    e ≤ C * r * (H + e) ∧
    |E - D| ≤ C * r * (H + e) ∧
    |r * H' - 7 * H - E / 3| ≤ C * r * (H + e) ∧
    7 * D + 12 * Q - C * r * (D + H + e) ≤ r * D' := by
  have hr_pos : 0 < r := lt_trans hh₀ hr_gt
  have h1_le : 1 ≤ (1 / h₀) * r := by
    rw [one_div, inv_mul_eq_div, one_le_div hh₀]
    exact le_of_lt hr_gt
  have he_le_re : e ≤ (1 / h₀) * r * e := by
    calc e = 1 * e := (one_mul e).symm
      _ ≤ (1 / h₀) * r * e := mul_le_mul_of_nonneg_right h1_le (le_of_lt he)
  have hCbe_le : Cb * e ≤ C * r * e := by
    have hCb_re : Cb * e ≤ (Cb / h₀) * r * e := by
      have hEq : (Cb / h₀) * r * e = Cb * ((1 / h₀) * r * e) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left he_le_re (le_of_lt hCb)
    exact le_trans hCb_re (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCbh₀_le_C (le_of_lt hr_pos)) (le_of_lt he))
  have hr2 : r ^ 2 ≤ r := sq_le_self_of_nonneg_le_one (le_of_lt hr_pos) hr_le_one
  have hCr_sq : C₁ * r ^ 2 ≤ C * r :=
    le_trans (mul_le_mul_of_nonneg_left hr2 (le_of_lt hC₁))
      (mul_le_mul_of_nonneg_right hC₁_le_C (le_of_lt hr_pos))
  have hCr_lin : C₁ * r ≤ C * r :=
    mul_le_mul_of_nonneg_right hC₁_le_C (le_of_lt hr_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hCre : e ≤ C * r * e :=
      le_trans he_le_re (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1h₀_le_C (le_of_lt hr_pos)) (le_of_lt he))
    have hCrH : 0 ≤ C * r * H :=
      mul_nonneg (mul_nonneg hC_nonneg (le_of_lt hr_pos)) hH0
    have hdist : C * r * (H + e) = C * r * H + C * r * e := by ring
    linarith only [hCre, hCrH, hdist]
  · have hsplit : E - D = (E - D - bE) + bE := by ring
    rw [hsplit]
    calc |(E - D - bE) + bE|
        ≤ |E - D - bE| + |bE| := abs_add_le _ _
      _ ≤ C₁ * r ^ 2 * H + Cb * e := add_le_add hED hbE
      _ ≤ C * r * H + C * r * e :=
            add_le_add (mul_le_mul_of_nonneg_right hCr_sq hH0) hCbe_le
      _ = C * r * (H + e) := by ring
  · have hsplit : r * H' - 7 * H - E / 3 = (r * H' - 7 * H - E / 3 - bH) + bH := by ring
    rw [hsplit]
    calc |(r * H' - 7 * H - E / 3 - bH) + bH|
        ≤ |r * H' - 7 * H - E / 3 - bH| + |bH| := abs_add_le _ _
      _ ≤ C₁ * r * H + Cb * e := add_le_add hHe hbH
      _ ≤ C * r * H + C * r * e :=
            add_le_add (mul_le_mul_of_nonneg_right hCr_lin hH0) hCbe_le
      _ = C * r * (H + e) := by ring
  · have hbD_low : -(Cb * e) ≤ bD := (abs_le.mp hbD).1
    have hCrDH : C₁ * r * (D + H) ≤ C * r * (D + H) :=
      mul_le_mul_of_nonneg_right hCr_lin (add_nonneg hD0 hH0)
    have hdist : C * r * (D + H + e) = C * r * (D + H) + C * r * e := by ring
    linarith only [hDe, hbD_low, hCbe_le, hCrDH, hdist]

private lemma onPlane_two (δ : ℝ) (z : Fin 2 → ℝ) : onPlane δ z 2 = δ := rfl

private lemma continuous_onPlane (δ : ℝ) : Continuous (onPlane δ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply (0 : Fin 2)
  · exact continuous_apply (1 : Fin 2)
  · exact continuous_const

private lemma norm_le_norm_onPlane (δ : ℝ) (z : Fin 2 → ℝ) : ‖z‖ ≤ ‖onPlane δ z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  fin_cases i
  · exact norm_le_pi_norm (onPlane δ z) 0
  · exact norm_le_pi_norm (onPlane δ z) 1

private lemma continuous_rho (M : Mat3) (p : E3) : Continuous (fun y : E3 => rho M p y) := by
  simp only [rho, dotProduct, Matrix.mulVec, Pi.sub_apply]
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).sub continuous_const).mul
      (continuous_finset_sum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).sub continuous_const))

private lemma abs_integral_le_mul_setIntegral
    {B : Set (Fin 2 → ℝ)} {f φ : (Fin 2 → ℝ) → ℝ} {C : ℝ}
    (hB : MeasurableSet B) (hC : 0 ≤ C)
    (hφ0 : ∀ z, 0 ≤ φ z) (hφ_int : IntegrableOn φ B)
    (hf0 : ∀ z, z ∉ B → f z = 0) (hf_le : ∀ z ∈ B, |f z| ≤ C * φ z) :
    |∫ z, f z| ≤ C * ∫ z in B, φ z := by
  by_cases hf : Integrable f
  · have hfeq : f = B.indicator f := by
      funext z
      by_cases hz : z ∈ B
      · simp [Set.indicator, hz]
      · simp [Set.indicator, hz, hf0 z hz]
    have hint_eq : ∫ z, f z = ∫ z in B, f z := by
      rw [← MeasureTheory.integral_indicator hB, ← hfeq]
    rw [hint_eq]
    calc |∫ z in B, f z|
        = ‖∫ z in B, f z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z in B, ‖f z‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ z in B, C * φ z := by
          refine MeasureTheory.setIntegral_mono_on hf.integrableOn.norm (hφ_int.const_mul C) hB ?_
          intro z hz
          simpa [Real.norm_eq_abs] using hf_le z hz
      _ = C * ∫ z in B, φ z := MeasureTheory.integral_const_mul C _
  · rw [MeasureTheory.integral_undef hf, abs_zero]
    exact mul_nonneg hC (MeasureTheory.integral_nonneg hφ0)

private lemma boundary_pointwise_bounds {δ : ℝ} {U : Set E3} {lam Lam C₀ M r r₁ : ℝ}
    {S : OneSided δ U lam Lam C₀} {p : E3} {Ap : Mat3}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM : 1 ≤ M)
    (hr_pos : 0 < r) (hr_lt : r < r₁) (hr₁_le : r₁ ≤ 1)
    (hA : ∀ y ∈ U, δ ≤ y 2 → ∀ i j, |S.A y i j| ≤ M)
    (hrho : ∀ y, ‖y - p‖ ^ 2 ≤ M * rho Ap⁻¹ p y ∧ rho Ap⁻¹ p y ≤ M * ‖y - p‖ ^ 2)
    (hZ : ∀ y, ‖zz Ap⁻¹ p y‖ ≤ M * ‖y - p‖)
    (hgam : ∀ y ∈ U, δ ≤ y 2 → y ≠ p →
      M⁻¹ ≤ S.gam Ap p y ∧ S.gam Ap p y ≤ M ∧ |S.gam Ap p y - 1| ≤ M * ‖y - p‖ ∧
        ‖S.X Ap p y‖ ≤ M * ‖y - p‖ ∧ zz Ap⁻¹ p y ⬝ᵥ S.X Ap p y = rho Ap⁻¹ p y)
    {y : E3} (hyU : y ∈ U) (hyδ : δ ≤ y 2) (hy_rho : rho Ap⁻¹ p y ≤ r₁ ^ 2) :
    |wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 * (S.A y *ᵥ zz Ap⁻¹ p y) 2| ≤
      (Lam * M ^ 2 + 6 * M ^ 3) * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) ∧
    |wt Ap⁻¹ p r y ^ 3 * S.v y * S.P y 2| ≤
      (Lam * M ^ 2 + 6 * M ^ 3) * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) ∧
    |wt Ap⁻¹ p r y ^ 3 * S.Xi Ap p y 2| ≤
      (Lam * M ^ 2 + 6 * M ^ 3) * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
  let Cb : ℝ := Lam * M ^ 2 + 6 * M ^ 3
  have hCb_pos : 0 < Cb := by positivity
  have hM_le_M2 : M ≤ M ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right hM_nonneg hM
  have hM2_le_M3 : M ^ 2 ≤ M ^ 3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg M) hM
  have h3M_le_Cb : 3 * M ^ 3 ≤ Cb := by
    have h1 : 0 ≤ Lam * M ^ 2 := mul_nonneg (le_of_lt hLam_pos) (sq_nonneg M)
    have h2 : 0 ≤ M ^ 3 := pow_nonneg hM_nonneg 3
    dsimp only [Cb]
    linarith only [h1, h2]
  have h2M_le_Cb : 2 * M ≤ Cb := by
    have h1 : 0 ≤ Lam * M ^ 2 := mul_nonneg (le_of_lt hLam_pos) (sq_nonneg M)
    have h2 : M ≤ M ^ 3 := le_trans hM_le_M2 hM2_le_M3
    dsimp only [Cb]
    linarith only [h1, h2, hM_nonneg]
  have hg0 : 0 ≤ S.g y ⬝ᵥ S.g y := dotProduct_self_nonneg (S.g y)
  have hφ0 : 0 ≤ S.v y ^ 2 + S.g y ⬝ᵥ S.g y := add_nonneg (sq_nonneg _) hg0
  have hrho0 : 0 ≤ rho Ap⁻¹ p y :=
    nonneg_of_mul_nonneg_right (le_trans (sq_nonneg ‖y - p‖) (hrho y).1) hM_pos
  have hr_le_one : r ≤ 1 := le_trans (le_of_lt hr_lt) hr₁_le
  have hr_sq_le_one : r ^ 2 ≤ 1 := sq_le_one_of_nonneg_le_one (le_of_lt hr_pos) hr_le_one
  have hr1_sq : r₁ ^ 2 ≤ 1 := sq_le_one_of_nonneg_le_one (le_of_lt (lt_trans hr_pos hr_lt)) hr₁_le
  have hwt0 : 0 ≤ wt Ap⁻¹ p r y := le_max_right _ _
  have hwt1 : wt Ap⁻¹ p r y ≤ 1 := max_le (by linarith only [hr_sq_le_one, hrho0]) zero_le_one
  have hwt2 : wt Ap⁻¹ p r y ^ 2 ≤ 1 := sq_le_one_of_nonneg_le_one hwt0 hwt1
  have hwt3 : wt Ap⁻¹ p r y ^ 3 ≤ 1 := pow_three_le_one_of_nonneg_le_one hwt0 hwt1
  have hyp_sq : ‖y - p‖ ^ 2 ≤ M ^ 2 := by
    have h2 : M * rho Ap⁻¹ p y ≤ M * 1 :=
      mul_le_mul_of_nonneg_left (le_trans hy_rho hr1_sq) hM_nonneg
    rw [mul_one] at h2
    exact le_trans (hrho y).1 (le_trans h2 hM_le_M2)
  have hyp : ‖y - p‖ ≤ M := le_of_sq_le_sq_nonneg hyp_sq hM_nonneg
  have hZ_norm : ‖zz Ap⁻¹ p y‖ ≤ M ^ 2 := by
    have h2 : M * ‖y - p‖ ≤ M * M := mul_le_mul_of_nonneg_left hyp hM_nonneg
    rw [← sq] at h2
    exact le_trans (hZ y) h2
  have hZi : ∀ j : Fin 3, |zz Ap⁻¹ p y j| ≤ M ^ 2 := fun j =>
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (zz Ap⁻¹ p y) j) hZ_norm
  have hAZ : |(S.A y *ᵥ zz Ap⁻¹ p y) 2| ≤ 3 * M ^ 3 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hAZj : ∀ j : Fin 3, |S.A y 2 j * zz Ap⁻¹ p y j| ≤ M ^ 3 := fun j => by
      rw [abs_mul]
      have hM3 : M * M ^ 2 = M ^ 3 := by ring
      exact le_trans (mul_le_mul (hA y hyU hyδ 2 j) (hZi j) (abs_nonneg _) hM_nonneg)
        (le_of_eq hM3)
    linarith only [abs_add3_le (S.A y 2 0 * zz Ap⁻¹ p y 0) (S.A y 2 1 * zz Ap⁻¹ p y 1)
      (S.A y 2 2 * zz Ap⁻¹ p y 2), hAZj 0, hAZj 1, hAZj 2]
  have hP2 : |S.P y 2| ≤ M * (|S.g y 0| + |S.g y 1| + |S.g y 2|) := by
    simp only [OneSided.P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hPj : ∀ j : Fin 3, |S.A y 2 j * S.g y j| ≤ M * |S.g y j| := fun j => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA y hyU hyδ 2 j) (abs_nonneg _)
    have hdist : M * (|S.g y 0| + |S.g y 1| + |S.g y 2|) =
        M * |S.g y 0| + M * |S.g y 1| + M * |S.g y 2| := by ring
    linarith only [abs_add3_le (S.A y 2 0 * S.g y 0) (S.A y 2 1 * S.g y 1) (S.A y 2 2 * S.g y 2),
      hPj 0, hPj 1, hPj 2, hdist]
  have hX_norm : ‖S.X Ap p y‖ ≤ M ^ 2 := by
    by_cases hyp_eq : y = p
    · rw [hyp_eq]
      have hX0 : S.X Ap p p = 0 := by
        rw [OneSided.X, zz, sub_self, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
      rw [hX0, norm_zero]
      exact sq_nonneg M
    · obtain ⟨_, _, _, hXp, _⟩ := hgam y hyU hyδ hyp_eq
      have h2 : M * ‖y - p‖ ≤ M * M := mul_le_mul_of_nonneg_left hyp hM_nonneg
      rw [← sq] at h2
      exact le_trans hXp h2
  have hXi_coord : ∀ j : Fin 3, |S.X Ap p y j| ≤ M ^ 2 := fun j =>
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (S.X Ap p y) j) hX_norm
  have hXg : |S.X Ap p y ⬝ᵥ S.g y| ≤ M ^ 2 * (|S.g y 0| + |S.g y 1| + |S.g y 2|) := by
    simp only [dotProduct, Fin.sum_univ_three]
    have hXgj : ∀ j : Fin 3, |S.X Ap p y j * S.g y j| ≤ M ^ 2 * |S.g y j| := fun j => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hXi_coord j) (abs_nonneg _)
    have hdist : M ^ 2 * (|S.g y 0| + |S.g y 1| + |S.g y 2|) =
        M ^ 2 * |S.g y 0| + M ^ 2 * |S.g y 1| + M ^ 2 * |S.g y 2| := by ring
    linarith only [abs_add3_le (S.X Ap p y 0 * S.g y 0) (S.X Ap p y 1 * S.g y 1)
      (S.X Ap p y 2 * S.g y 2), hXgj 0, hXgj 1, hXgj 2, hdist]
  refine ⟨?_, ?_, ?_⟩
  · calc |wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 * (S.A y *ᵥ zz Ap⁻¹ p y) 2|
        = wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 * |(S.A y *ᵥ zz Ap⁻¹ p y) 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      _ ≤ (1 * S.v y ^ 2) * Cb :=
            mul_le_mul (mul_le_mul_of_nonneg_right hwt2 (sq_nonneg _))
              (le_trans hAZ h3M_le_Cb) (abs_nonneg _) (by positivity)
      _ = Cb * S.v y ^ 2 := by ring
      _ ≤ Cb * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hg0) (le_of_lt hCb_pos)
  · have hvP : |S.v y| * |S.P y 2| ≤ 2 * M * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) := by
      calc |S.v y| * |S.P y 2|
          ≤ |S.v y| * (M * (|S.g y 0| + |S.g y 1| + |S.g y 2|)) :=
              mul_le_mul_of_nonneg_left hP2 (abs_nonneg _)
        _ = M * (|S.v y| * (|S.g y 0| + |S.g y 1| + |S.g y 2|)) := by ring
        _ ≤ M * (2 * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y)) :=
              mul_le_mul_of_nonneg_left (mul_sum_abs_le (S.v y) (S.g y)) hM_nonneg
        _ = 2 * M * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) := by ring
    calc |wt Ap⁻¹ p r y ^ 3 * S.v y * S.P y 2|
        = wt Ap⁻¹ p r y ^ 3 * (|S.v y| * |S.P y 2|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hwt0 3), mul_assoc]
      _ ≤ 1 * (Cb * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y)) :=
            mul_le_mul hwt3 (le_trans hvP (mul_le_mul_of_nonneg_right h2M_le_Cb hφ0))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = Cb * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) := one_mul _
  · have hen0 : 0 ≤ S.en y :=
      le_trans (mul_nonneg (le_of_lt hlam) hg0) (S.lower y hyU hyδ (S.g y))
    have hen_abs : |S.en y| ≤ Lam * (S.g y ⬝ᵥ S.g y) := by
      rw [abs_of_nonneg hen0]
      exact S.upper y hyU hyδ (S.g y)
    have hterm1 : |S.en y * S.X Ap p y 2| ≤ Lam * M ^ 2 * (S.g y ⬝ᵥ S.g y) := by
      rw [abs_mul]
      calc |S.en y| * |S.X Ap p y 2|
          ≤ (Lam * (S.g y ⬝ᵥ S.g y)) * M ^ 2 :=
              mul_le_mul hen_abs (hXi_coord 2) (abs_nonneg _) (by positivity)
        _ = Lam * M ^ 2 * (S.g y ⬝ᵥ S.g y) := by ring
    have hterm2 : |2 * (S.X Ap p y ⬝ᵥ S.g y) * S.P y 2| ≤ 6 * M ^ 3 * (S.g y ⬝ᵥ S.g y) := by
      calc |2 * (S.X Ap p y ⬝ᵥ S.g y) * S.P y 2|
          = 2 * (|S.X Ap p y ⬝ᵥ S.g y| * |S.P y 2|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
        _ ≤ 2 * ((M ^ 2 * (|S.g y 0| + |S.g y 1| + |S.g y 2|)) *
              (M * (|S.g y 0| + |S.g y 1| + |S.g y 2|))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hXg hP2 (abs_nonneg _) (by positivity)) (by norm_num)
        _ = 2 * M ^ 3 * (|S.g y 0| + |S.g y 1| + |S.g y 2|) ^ 2 := by ring
        _ ≤ 2 * M ^ 3 * (3 * (S.g y ⬝ᵥ S.g y)) :=
              mul_le_mul_of_nonneg_left (sum_abs_sq_le (S.g y)) (by positivity)
        _ = 6 * M ^ 3 * (S.g y ⬝ᵥ S.g y) := by ring
    have hXi2 : |S.Xi Ap p y 2| ≤ Cb * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) := by
      simp only [OneSided.Xi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hsub := abs_sub (S.en y * S.X Ap p y 2) (2 * (S.X Ap p y ⬝ᵥ S.g y) * S.P y 2)
      have hCb_g : Lam * M ^ 2 * (S.g y ⬝ᵥ S.g y) + 6 * M ^ 3 * (S.g y ⬝ᵥ S.g y) =
          Cb * (S.g y ⬝ᵥ S.g y) := by simp only [Cb]; ring
      have hCb_v : 0 ≤ Cb * S.v y ^ 2 := mul_nonneg (le_of_lt hCb_pos) (sq_nonneg _)
      have hCb_dist : Cb * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) =
          Cb * S.v y ^ 2 + Cb * (S.g y ⬝ᵥ S.g y) := by ring
      linarith only [hsub, hterm1, hterm2, hCb_g, hCb_v, hCb_dist]
    calc |wt Ap⁻¹ p r y ^ 3 * S.Xi Ap p y 2|
        = wt Ap⁻¹ p r y ^ 3 * |S.Xi Ap p y 2| := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hwt0 3)]
      _ ≤ 1 * (Cb * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y)) :=
            mul_le_mul hwt3 hXi2 (abs_nonneg _) zero_le_one
      _ = Cb * (S.v y ^ 2 + S.g y ⬝ᵥ S.g y) := one_mul _

/-- Doubling and three balls up to a plane with a boundary condition, uniformly in `α`. -/
theorem coupled_slope {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ K r₀ : ℝ, 1 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (U : Set E3) (S : OneSided 0 U lam Lam C₀) (α : ℝ) (b : (Fin 2 → ℝ) → ℝ) (dir : Prop),
      BoundaryCondition S α b dir → ∀ (p : E3) (Ap : Mat3), 0 ≤ p 2 →
      Center S p Ap → Center S (mir p) (mirM Ap) → ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r₀ →
        (∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U) →
        (∀ y, rho (mirM Ap)⁻¹ (mir p) y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U) →
        ∀ r₂ : ℝ, 0 < r₂ → r₂ < r₁ → 0 < S.hh Ap p r₂ → SlopeBound K 0 r₂ (S.hh Ap p) := by
  obtain ⟨C₁, r₀₁, hC₁, hr₀₁_pos, hr₀₁_le, hone⟩ := one_center hlam hLam hC₀
  obtain ⟨C₂, r₀₂, hC₂, hr₀₂_pos, hr₀₂_le, hbdry⟩ := boundary_terms hlam hLam hC₀
  obtain ⟨K, hK, hslope⟩ := slope_of_frequency (C₁ + C₂) (add_nonneg (le_of_lt hC₁) (le_of_lt hC₂))
  refine ⟨K, min r₀₁ r₀₂, hK, lt_min hr₀₁_pos hr₀₂_pos, le_trans (min_le_left _ _) hr₀₁_le, ?_⟩
  intro U S α b dir hbc p Ap hp2 hc1 hc2 r₁ hr₁_pos hr₁_le hU1 hU2 r₂ hr₂_pos hr₂_lt hhh_pos
  have hr₁_le1 : r₁ ≤ r₀₁ := le_trans hr₁_le (min_le_left _ _)
  have hr₁_le2 : r₁ ≤ r₀₂ := le_trans hr₁_le (min_le_right _ _)
  have hr₁_le_one : r₁ ≤ 1 := le_trans hr₁_le1 hr₀₁_le
  have h1 := hone 0 U S p Ap hc1 r₁ hr₁_pos hr₁_le1 hU1
  have h2 := hone 0 U S (mir p) (mirM Ap) hc2 r₁ hr₁_pos hr₁_le1 hU2
  obtain ⟨T, T', hT⟩ := hbdry U S α b dir hbc p Ap hp2 hc1 hc2 r₁ hr₁_pos hr₁_le2 hU1
  let H : ℝ → ℝ := S.hh Ap p
  let E : ℝ → ℝ := fun r => S.E Ap p r + S.E (mirM Ap) (mir p) r
  let Q : ℝ → ℝ := fun r => S.Q Ap p r + S.Q (mirM Ap) (mir p) r
  let F : ℝ → ℝ := fun r => S.D Ap p r + S.D (mirM Ap) (mir p) r + T r
  let H' : ℝ → ℝ := fun r => deriv (S.H Ap p) r + deriv (S.H (mirM Ap) (mir p)) r
  let F' : ℝ → ℝ := fun r => deriv (S.D Ap p) r + deriv (S.D (mirM Ap) (mir p)) r + T' r
  have hcond : ∀ r, 0 < r → r < r₁ →
      0 ≤ H r ∧ 0 ≤ F r ∧ 0 ≤ Q r ∧ E r ^ 2 ≤ 36 * H r * Q r ∧
      0 ≤ (C₁ + C₂) * r * (H r + 0) ∧ |E r - F r| ≤ (C₁ + C₂) * r * (H r + 0) ∧
      HasDerivAt H (H' r) r ∧ |r * H' r - 7 * H r - E r / 3| ≤ (C₁ + C₂) * r * (H r + 0) ∧
      HasDerivAt F (F' r) r ∧
      7 * F r + 12 * Q r - (C₁ + C₂) * r * (F r + H r + 0) ≤ r * F' r := by
    intro r hr_pos hr_lt
    have hr_le_one : r ≤ 1 := le_trans (le_of_lt hr_lt) hr₁_le_one
    obtain ⟨hH1_0, hD1_0, hQ1_0, hEQ1, hED1, ⟨H₁', hH1d, hH1e⟩, ⟨D₁', hD1d, hD1e⟩⟩ :=
      h1 r hr_pos hr_lt
    obtain ⟨hH2_0, hD2_0, hQ2_0, hEQ2, hED2, ⟨H₂', hH2d, hH2e⟩, ⟨D₂', hD2d, hD2e⟩⟩ :=
      h2 r hr_pos hr_lt
    obtain ⟨hT0, hTd, hbH, hbE, hbD⟩ := hT r hr_pos hr_lt
    have hH0 : 0 ≤ H r := add_nonneg hH1_0 hH2_0
    have hF0 : 0 ≤ F r := add_nonneg (add_nonneg hD1_0 hD2_0) hT0
    have hQ0 : 0 ≤ Q r := add_nonneg hQ1_0 hQ2_0
    have hEQ : E r ^ 2 ≤ 36 * H r * Q r :=
      coupled_cauchy_schwarz hH1_0 hH2_0 hQ1_0 hQ2_0 hEQ1 hEQ2
    have he0 : 0 ≤ (C₁ + C₂) * r * (H r + 0) :=
      mul_nonneg (mul_nonneg (add_nonneg (le_of_lt hC₁) (le_of_lt hC₂)) (le_of_lt hr_pos))
        (by rw [add_zero]; exact hH0)
    have hED_err : |E r - F r| ≤ (C₁ + C₂) * r * (H r + 0) := by
      dsimp only [E, F, H, OneSided.hh]
      exact coupled_ED_bound hC₁ hC₂ hr_pos hr_le_one hH1_0 hH2_0 hED1 hED2 hbE
    have hHd : HasDerivAt H (H' r) r := by
      show HasDerivAt (fun x => S.H Ap p x + S.H (mirM Ap) (mir p) x)
        (deriv (S.H Ap p) r + deriv (S.H (mirM Ap) (mir p)) r) r
      rw [hH1d.deriv, hH2d.deriv]
      exact hH1d.add hH2d
    have hH_err : |r * H' r - 7 * H r - E r / 3| ≤ (C₁ + C₂) * r * (H r + 0) := by
      have hH'eq : H' r = H₁' + H₂' := by dsimp only [H']; rw [hH1d.deriv, hH2d.deriv]
      rw [hH'eq]
      dsimp only [H, OneSided.hh, E]
      exact coupled_H_bound hC₂ hr_pos hH1_0 hH2_0 hH1e hH2e hbH
    have hFd : HasDerivAt F (F' r) r := by
      show HasDerivAt (fun x => S.D Ap p x + S.D (mirM Ap) (mir p) x + T x)
        (deriv (S.D Ap p) r + deriv (S.D (mirM Ap) (mir p)) r + T' r) r
      rw [hD1d.deriv, hD2d.deriv]
      exact (hD1d.add hD2d).add hTd
    have hF_err : 7 * F r + 12 * Q r - (C₁ + C₂) * r * (F r + H r + 0) ≤ r * F' r := by
      have hF'eq : F' r = D₁' + D₂' + T' r := by dsimp only [F']; rw [hD1d.deriv, hD2d.deriv]
      rw [hF'eq]
      dsimp only [F, Q, H, OneSided.hh]
      exact coupled_F_bound hC₁ hC₂ hr_pos hH1_0 hH2_0 hD1_0 hD2_0 hT0 hD1e hD2e hbD
    exact ⟨hH0, hF0, hQ0, hEQ, he0, hED_err, hHd, hH_err, hFd, hF_err⟩
  have hsb := hslope 0 r₁ 0 H E F Q H' F' le_rfl hr₁_le_one le_rfl hcond r₂ hr₂_pos hr₂_lt
    (by dsimp only [H]; rw [add_zero]; exact hhh_pos)
  simpa only [add_zero] using hsb

/-- Small Cauchy data on the plane `s = δ`: the same bound for a center on the other side, with the
error `e` that bounds the Cauchy data. `h₀` bounds the radii from below. -/
theorem cauchy_slope {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ h₀ : ℝ, 0 < h₀ → ∃ K : ℝ, 1 ≤ K ∧
      ∀ (δ : ℝ) (U : Set E3) (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3), Center S p Ap →
      ∀ r₁ : ℝ, h₀ < r₁ → r₁ ≤ r₀ → (∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → δ ≤ y 2 → y ∈ U) →
        ∀ e : ℝ, 0 < e →
          (∫ z in {z : Fin 2 → ℝ | rho Ap⁻¹ p (onPlane δ z) ≤ r₁ ^ 2},
            (S.v (onPlane δ z) ^ 2 + S.g (onPlane δ z) ⬝ᵥ S.g (onPlane δ z))) ≤ e →
          ∀ r₂ : ℝ, h₀ < r₂ → r₂ < r₁ → SlopeBound K h₀ r₂ (fun r => S.H Ap p r + e) := by
  obtain ⟨C₁, r₀, hC₁, hr₀_pos, hr₀_le, hone⟩ := one_center hlam hLam hC₀
  obtain ⟨M, hM_ge, hcb⟩ := center_bounds hlam hLam hC₀
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM_ge
  refine ⟨r₀, hr₀_pos, hr₀_le, ?_⟩
  intro h₀ hh₀
  let Cb : ℝ := Lam * M ^ 2 + 6 * M ^ 3
  have hCb_pos : 0 < Cb := by positivity
  let C : ℝ := C₁ + (1 + Cb) / h₀
  have hC_nonneg : 0 ≤ C := by positivity
  have hC₁_le_C : C₁ ≤ C := le_add_of_nonneg_right (by positivity)
  have h1h₀_le_C : 1 / h₀ ≤ C := by
    have hsplit : (1 + Cb) / h₀ = 1 / h₀ + Cb / h₀ := add_div 1 Cb h₀
    have hnonneg : 0 ≤ Cb / h₀ := div_nonneg (le_of_lt hCb_pos) (le_of_lt hh₀)
    dsimp only [C]
    linarith only [hC₁, hsplit, hnonneg]
  have hCbh₀_le_C : Cb / h₀ ≤ C := by
    have hsplit : (1 + Cb) / h₀ = 1 / h₀ + Cb / h₀ := add_div 1 Cb h₀
    have hnonneg : 0 ≤ 1 / h₀ := div_nonneg zero_le_one (le_of_lt hh₀)
    dsimp only [C]
    linarith only [hC₁, hsplit, hnonneg]
  obtain ⟨K, hK, hslope⟩ := slope_of_frequency C hC_nonneg
  refine ⟨K, hK, ?_⟩
  intro δ U S p Ap hc r₁ hr₁_gt hr₁_le hU e he he₀ r₂ hr₂_gt hr₂_lt
  have hr₁_pos : 0 < r₁ := lt_trans hh₀ hr₁_gt
  have hr₁_le_one : r₁ ≤ 1 := le_trans hr₁_le hr₀_le
  have h1 := hone δ U S p Ap hc r₁ hr₁_pos hr₁_le hU
  obtain ⟨_, _, _, hA_bound, hrho_bound, hZ_bound, hgam_bound⟩ := hcb δ U S p Ap hc
  let B : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | rho Ap⁻¹ p (onPlane δ z) ≤ r₁ ^ 2}
  let φ : (Fin 2 → ℝ) → ℝ := fun z =>
    S.v (onPlane δ z) ^ 2 + S.g (onPlane δ z) ⬝ᵥ S.g (onPlane δ z)
  have hB_closed : IsClosed B :=
    isClosed_le ((continuous_rho Ap⁻¹ p).comp (continuous_onPlane δ)) continuous_const
  have hB_meas : MeasurableSet B := hB_closed.measurableSet
  have hB_sub : B ⊆ Metric.closedBall (0 : Fin 2 → ℝ) (M + ‖p‖) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy_rho : rho Ap⁻¹ p (onPlane δ z) ≤ r₁ ^ 2 := hz
    have hr1_sq : r₁ ^ 2 ≤ 1 := sq_le_one_of_nonneg_le_one (le_of_lt hr₁_pos) hr₁_le_one
    have hM_le_M2 : M ≤ M ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_right hM_nonneg hM_ge
    have hsq : ‖onPlane δ z - p‖ ^ 2 ≤ M ^ 2 := by
      have h2 : M * rho Ap⁻¹ p (onPlane δ z) ≤ M * 1 :=
        mul_le_mul_of_nonneg_left (le_trans hy_rho hr1_sq) hM_nonneg
      rw [mul_one] at h2
      exact le_trans (hrho_bound (onPlane δ z)).1 (le_trans h2 hM_le_M2)
    have hdiff : ‖onPlane δ z - p‖ ≤ M := le_of_sq_le_sq_nonneg hsq hM_nonneg
    have hy_norm : ‖onPlane δ z‖ ≤ M + ‖p‖ := by
      have htri := norm_add_le (onPlane δ z - p) p
      rw [sub_add_cancel] at htri
      linarith only [htri, hdiff]
    exact le_trans (norm_le_norm_onPlane δ z) hy_norm
  have hB_compact : IsCompact B :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) (M + ‖p‖)).of_isClosed_subset hB_closed hB_sub
  have hmaps : MapsTo (onPlane δ) B (U ∩ {y | δ ≤ y 2}) := by
    intro z hz
    have hyδ : δ ≤ onPlane δ z 2 := le_of_eq (onPlane_two δ z).symm
    exact ⟨hU (onPlane δ z) hz hyδ, hyδ⟩
  have hφ_cont : ContinuousOn φ B := by
    have hv_cont : ContinuousOn (fun z => S.v (onPlane δ z)) B :=
      S.contv.comp (continuous_onPlane δ).continuousOn hmaps
    have hg_cont : ContinuousOn (fun z => S.g (onPlane δ z)) B :=
      S.contg.comp (continuous_onPlane δ).continuousOn hmaps
    refine (hv_cont.pow 2).add ?_
    simp only [dotProduct]
    refine continuousOn_finset_sum _ fun i _ => ?_
    have hgi : ContinuousOn (fun z => S.g (onPlane δ z) i) B :=
      (continuous_apply i).comp_continuousOn hg_cont
    exact hgi.mul hgi
  have hφ_int : IntegrableOn φ B := hφ_cont.integrableOn_compact hB_compact
  have hφ0 : ∀ z, 0 ≤ φ z := fun z =>
    add_nonneg (sq_nonneg _) (dotProduct_self_nonneg (S.g (onPlane δ z)))
  have hcond : ∀ r, h₀ < r → r < r₁ →
      0 ≤ S.H Ap p r ∧ 0 ≤ S.D Ap p r ∧ 0 ≤ S.Q Ap p r ∧
      S.E Ap p r ^ 2 ≤ 36 * S.H Ap p r * S.Q Ap p r ∧
      e ≤ C * r * (S.H Ap p r + e) ∧ |S.E Ap p r - S.D Ap p r| ≤ C * r * (S.H Ap p r + e) ∧
      HasDerivAt (S.H Ap p) (deriv (S.H Ap p) r) r ∧
      |r * deriv (S.H Ap p) r - 7 * S.H Ap p r - S.E Ap p r / 3| ≤ C * r * (S.H Ap p r + e) ∧
      HasDerivAt (S.D Ap p) (deriv (S.D Ap p) r) r ∧
      7 * S.D Ap p r + 12 * S.Q Ap p r - C * r * (S.D Ap p r + S.H Ap p r + e) ≤
        r * deriv (S.D Ap p) r := by
    intro r hr_gt hr_lt
    have hr_pos : 0 < r := lt_trans hh₀ hr_gt
    have hr_le_one : r ≤ 1 := le_trans (le_of_lt hr_lt) hr₁_le_one
    obtain ⟨hH0, hD0, hQ0, hEQ, hED, ⟨H', hHd, hHe⟩, ⟨D', hDd, hDe⟩⟩ := h1 r hr_pos hr_lt
    have hwt_out : ∀ z, z ∉ B → wt Ap⁻¹ p r (onPlane δ z) = 0 := by
      intro z hz
      have hlt : r₁ ^ 2 < rho Ap⁻¹ p (onPlane δ z) := not_le.mp hz
      have hr_sq : r ^ 2 ≤ r₁ ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul (le_of_lt hr_lt) (le_of_lt hr_lt) (le_of_lt hr_pos) (le_of_lt hr₁_pos)
      exact max_eq_right (sub_nonpos.mpr (le_trans hr_sq (le_of_lt hlt)))
    have hpt : ∀ z ∈ B,
        |wt Ap⁻¹ p r (onPlane δ z) ^ 2 * S.v (onPlane δ z) ^ 2 *
          (S.A (onPlane δ z) *ᵥ zz Ap⁻¹ p (onPlane δ z)) 2| ≤ Cb * φ z ∧
        |wt Ap⁻¹ p r (onPlane δ z) ^ 3 * S.v (onPlane δ z) * S.P (onPlane δ z) 2| ≤ Cb * φ z ∧
        |wt Ap⁻¹ p r (onPlane δ z) ^ 3 * S.Xi Ap p (onPlane δ z) 2| ≤ Cb * φ z := by
      intro z hz
      have hyδ : δ ≤ onPlane δ z 2 := le_of_eq (onPlane_two δ z).symm
      exact boundary_pointwise_bounds hlam hLam hM_ge hr_pos hr_lt hr₁_le_one
        hA_bound hrho_bound hZ_bound hgam_bound (hU (onPlane δ z) hz hyδ) hyδ hz
    have hbH_le : |S.bH Ap p r| ≤ Cb * e :=
      le_trans (abs_integral_le_mul_setIntegral hB_meas (le_of_lt hCb_pos) hφ0 hφ_int
        (fun z hz => by simp [hwt_out z hz]) (fun z hz => (hpt z hz).1))
        (mul_le_mul_of_nonneg_left he₀ (le_of_lt hCb_pos))
    have hbE_le : |S.bE Ap p r| ≤ Cb * e :=
      le_trans (abs_integral_le_mul_setIntegral hB_meas (le_of_lt hCb_pos) hφ0 hφ_int
        (fun z hz => by simp [hwt_out z hz]) (fun z hz => (hpt z hz).2.1))
        (mul_le_mul_of_nonneg_left he₀ (le_of_lt hCb_pos))
    have hbD_le : |S.bD Ap p r| ≤ Cb * e :=
      le_trans (abs_integral_le_mul_setIntegral hB_meas (le_of_lt hCb_pos) hφ0 hφ_int
        (fun z hz => by simp [hwt_out z hz]) (fun z hz => (hpt z hz).2.2))
        (mul_le_mul_of_nonneg_left he₀ (le_of_lt hCb_pos))
    obtain ⟨he_bound, hED_err, hH_err, hD_err⟩ :=
      cauchy_step_bounds hC₁ hCb_pos hh₀ hr_gt hr_le_one he hC_nonneg hC₁_le_C
        h1h₀_le_C hCbh₀_le_C hH0 hD0 hED hHe hDe hbH_le hbE_le hbD_le
    refine ⟨hH0, hD0, hQ0, hEQ, he_bound, hED_err, ?_, ?_, ?_, ?_⟩
    · rw [hHd.deriv]; exact hHd
    · rw [hHd.deriv]; exact hH_err
    · rw [hDd.deriv]; exact hDd
    · rw [hDd.deriv]; exact hD_err
  have hHr₂_pos : 0 < S.H Ap p r₂ + e :=
    add_pos_of_nonneg_of_pos (h1 r₂ (lt_trans hh₀ hr₂_gt) hr₂_lt).1 he
  exact hslope h₀ r₁ e (S.H Ap p) (S.E Ap p) (S.D Ap p) (S.Q Ap p)
    (deriv (S.H Ap p)) (deriv (S.D Ap p)) (le_of_lt hh₀) hr₁_le_one (le_of_lt he)
    hcond r₂ hr₂_gt hr₂_lt hHr₂_pos

end YauNodal.Boundary
