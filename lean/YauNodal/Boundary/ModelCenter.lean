-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.Model

/-!
# The lift of the planar model has centers everywhere and the right boundary condition
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

private lemma forall_fin2_iff {P : Fin 2 → Prop} : (∀ i : Fin 2, P i) ↔ P 0 ∧ P 1 := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

private lemma forall_fin3_iff {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private lemma vec2_0 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
private lemma vec2_1 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl
private lemma vec3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma proj_pt (x s : ℝ) : proj (pt x s) = ![x, s] := by
  ext i
  revert i
  rw [forall_fin2_iff]
  exact ⟨rfl, rfl⟩

private lemma proj_onPlane (δ : ℝ) (z : Fin 2 → ℝ) : proj (onPlane δ z) = ![z 0, δ] := by
  ext i
  revert i
  rw [forall_fin2_iff]
  exact ⟨rfl, rfl⟩

private lemma liftA_00 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.liftA y 0 0 = m.a (proj y) 0 0 := rfl
private lemma liftA_01 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.liftA y 0 1 = 0 := rfl
private lemma liftA_02 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.liftA y 0 2 = m.a (proj y) 0 1 := rfl
private lemma liftA_10 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.liftA y 1 0 = 0 := rfl
private lemma liftA_11 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.liftA y 1 1 = m.d (proj y) := rfl
private lemma liftA_12 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.liftA y 1 2 = 0 := rfl
private lemma liftA_20 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.liftA y 2 0 = m.a (proj y) 1 0 := rfl
private lemma liftA_21 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.liftA y 2 1 = 0 := rfl
private lemma liftA_22 {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (y : E3) :
    m.liftA y 2 2 = m.a (proj y) 1 1 := rfl

private lemma mirM_apply (B : Mat3) (i j : Fin 3) :
    mirM B i j = (![1, 1, -1] : Fin 3 → ℝ) i * B i j * (![1, 1, -1] : Fin 3 → ℝ) j := by
  revert i j
  rw [forall_fin3_iff]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [forall_fin3_iff]; refine ⟨?_, ?_, ?_⟩) <;>
    simp [mirM, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]

private lemma mirM_symm {B : Mat3} (hB : Bᵀ = B) : (mirM B)ᵀ = mirM B := by
  ext i j
  have hij : B j i = B i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hB i) j
  simp only [Matrix.transpose_apply, mirM_apply, hij]
  ring

private lemma mirM_quad (B : Mat3) (ξ : E3) :
    ξ ⬝ᵥ (mirM B *ᵥ ξ) = mir ξ ⬝ᵥ (B *ᵥ mir ξ) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, mirM_apply, mir, vec3_0, vec3_1, vec3_2]
  ring

private lemma mir_dot (ξ : E3) : mir ξ ⬝ᵥ mir ξ = ξ ⬝ᵥ ξ := by
  simp [dotProduct, Fin.sum_univ_three, mir, vec3_0, vec3_1, vec3_2]

private lemma norm_proj_sub_le (y p : E3) : ‖proj y - proj p‖ ≤ ‖y - p‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  rw [forall_fin2_iff]
  refine ⟨?_, ?_⟩
  · have h : (proj y - proj p) 0 = (y - p) 0 := rfl
    rw [h]
    exact norm_le_pi_norm (y - p) 0
  · have h : (proj y - proj p) 1 = (y - p) 2 := rfl
    rw [h]
    exact norm_le_pi_norm (y - p) 2

private lemma convex_combo_lt {a b u v M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < M) (hv : v < M) : a * u + b * v < M := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have h1 : 0 < a * (M - u) := mul_pos ha' (by linarith)
    have h2 : 0 ≤ b * (M - v) := mul_nonneg hb (by linarith)
    have h3 : (a + b) * M = M := by rw [hab, one_mul]
    linarith

private lemma convex_combo_gt {a b u v m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : m < u) (hv : m < v) : m < a * u + b * v := by
  have := convex_combo_lt ha hb hab (neg_lt_neg hu) (neg_lt_neg hv)
  linarith

private lemma convex_open_half_box (R : ℝ) : Convex ℝ (box R ∩ {z : E2 | 0 < z 1}) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨⟨hx0, hx1⟩, hxpos⟩
  rcases hy with ⟨⟨hy0, hy1⟩, hypos⟩
  rcases abs_lt.mp hx0 with ⟨hx0l, hx0u⟩
  rcases abs_lt.mp hx1 with ⟨hx1l, hx1u⟩
  rcases abs_lt.mp hy0 with ⟨hy0l, hy0u⟩
  rcases abs_lt.mp hy1 with ⟨hy1l, hy1u⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [abs_lt]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨convex_combo_gt ha hb hab hx0l hy0l, convex_combo_lt ha hb hab hx0u hy0u⟩
  · rw [abs_lt]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨convex_combo_gt ha hb hab hx1l hy1l, convex_combo_lt ha hb hab hx1u hy1u⟩
  · simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact convex_combo_gt ha hb hab hxpos hypos

private lemma lip_on_half_box {R C₀ : ℝ} (hC₀ : 0 ≤ C₀) (f : E2 → ℝ)
    (hcont : ContinuousOn f (box R ∩ {z | 0 ≤ z 1}))
    (hdiff : ∀ z ∈ box R, 0 < z 1 → DifferentiableAt ℝ f z)
    (hbound : ∀ z ∈ box R, 0 < z 1 → ∀ l, |fderiv ℝ f z (Pi.single l 1)| ≤ C₀)
    {z₁ z₂ : E2} (hz₁ : z₁ ∈ box R) (hz₁s : 0 ≤ z₁ 1)
    (hz₂ : z₂ ∈ box R) (hz₂s : 0 ≤ z₂ 1) :
    |f z₁ - f z₂| ≤ 2 * C₀ * ‖z₁ - z₂‖ := by
  have hbound' : ∀ z ∈ box R ∩ {z : E2 | 0 < z 1}, ‖fderiv ℝ f z‖ ≤ 2 * C₀ := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
    have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : ℝ) + v 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      revert i
      rw [forall_fin2_iff]
      refine ⟨?_, ?_⟩ <;> simp [Pi.single_apply]
    have hLv : fderiv ℝ f z v =
        v 0 * fderiv ℝ f z (Pi.single 0 1) + v 1 * fderiv ℝ f z (Pi.single 1 1) := by
      conv_lhs => rw [hv]
      simp [map_add, map_smul, smul_eq_mul]
    rw [hLv]
    have h0 : |fderiv ℝ f z (Pi.single 0 1)| ≤ C₀ := hbound z hz.1 hz.2 0
    have h1 : |fderiv ℝ f z (Pi.single 1 1)| ≤ C₀ := hbound z hz.1 hz.2 1
    have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
    have htri : ‖v 0 * fderiv ℝ f z (Pi.single 0 1) + v 1 * fderiv ℝ f z (Pi.single 1 1)‖ ≤
        |v 0| * |fderiv ℝ f z (Pi.single 0 1)| + |v 1| * |fderiv ℝ f z (Pi.single 1 1)| := by
      simpa [Real.norm_eq_abs, abs_mul] using
        norm_add_le (v 0 * fderiv ℝ f z (Pi.single 0 1)) (v 1 * fderiv ℝ f z (Pi.single 1 1))
    have hm0 : |v 0| * |fderiv ℝ f z (Pi.single 0 1)| ≤ ‖v‖ * C₀ :=
      mul_le_mul hv0 h0 (abs_nonneg _) (norm_nonneg _)
    have hm1 : |v 1| * |fderiv ℝ f z (Pi.single 1 1)| ≤ ‖v‖ * C₀ :=
      mul_le_mul hv1 h1 (abs_nonneg _) (norm_nonneg _)
    linarith
  have hopen : ∀ w₁ w₂ : E2, w₁ ∈ box R → 0 < w₁ 1 → w₂ ∈ box R → 0 < w₂ 1 →
      |f w₁ - f w₂| ≤ 2 * C₀ * ‖w₁ - w₂‖ := by
    intro w₁ w₂ hw₁ hw₁s hw₂ hw₂s
    have h := (convex_open_half_box R).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hdiff z hz.1 hz.2) hbound' ⟨hw₂, hw₂s⟩ ⟨hw₁, hw₁s⟩
    rwa [Real.norm_eq_abs] at h
  by_contra hlt
  push_neg at hlt
  set ε : ℝ := (|f z₁ - f z₂| - 2 * C₀ * ‖z₁ - z₂‖) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  rcases Metric.continuousWithinAt_iff.mp (hcont z₁ ⟨hz₁, hz₁s⟩) ε hε with ⟨δ₁, hδ₁pos, hδ₁⟩
  rcases Metric.continuousWithinAt_iff.mp (hcont z₂ ⟨hz₂, hz₂s⟩) ε hε with ⟨δ₂, hδ₂pos, hδ₂⟩
  have hz₁u : z₁ 1 < R := (abs_lt.mp hz₁.2).2
  have hz₂u : z₂ 1 < R := (abs_lt.mp hz₂.2).2
  set t : ℝ := min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) / 2
  have ht : 0 < t := by
    dsimp [t]
    have h1 : 0 < min δ₁ δ₂ := lt_min hδ₁pos hδ₂pos
    have h2 : 0 < min (R - z₁ 1) (R - z₂ 1) := lt_min (by linarith) (by linarith)
    have h3 : 0 < min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) := lt_min h1 h2
    linarith
  have htδ₁ : t < δ₁ := by
    have : t * 2 ≤ δ₁ := by
      dsimp [t]
      calc min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) / 2 * 2
          = min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) := by ring
        _ ≤ min δ₁ δ₂ := min_le_left _ _
        _ ≤ δ₁ := min_le_left _ _
    linarith
  have htδ₂ : t < δ₂ := by
    have : t * 2 ≤ δ₂ := by
      dsimp [t]
      calc min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) / 2 * 2
          = min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) := by ring
        _ ≤ min δ₁ δ₂ := min_le_left _ _
        _ ≤ δ₂ := min_le_right _ _
    linarith
  have htR₁ : t < R - z₁ 1 := by
    have : t * 2 ≤ R - z₁ 1 := by
      dsimp [t]
      calc min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) / 2 * 2
          = min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) := by ring
        _ ≤ min (R - z₁ 1) (R - z₂ 1) := min_le_right _ _
        _ ≤ R - z₁ 1 := min_le_left _ _
    linarith
  have htR₂ : t < R - z₂ 1 := by
    have : t * 2 ≤ R - z₂ 1 := by
      dsimp [t]
      calc min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) / 2 * 2
          = min (min δ₁ δ₂) (min (R - z₁ 1) (R - z₂ 1)) := by ring
        _ ≤ min (R - z₁ 1) (R - z₂ 1) := min_le_right _ _
        _ ≤ R - z₂ 1 := min_le_right _ _
    linarith
  set w₁ : E2 := z₁ + ![0, t]
  set w₂ : E2 := z₂ + ![0, t]
  have hw₁s : 0 < w₁ 1 := by simp only [w₁, Pi.add_apply, vec2_1]; linarith
  have hw₂s : 0 < w₂ 1 := by simp only [w₂, Pi.add_apply, vec2_1]; linarith
  have hw₁_box : w₁ ∈ box R := by
    refine ⟨?_, ?_⟩
    · simp only [w₁, Pi.add_apply, vec2_0, add_zero]
      exact hz₁.1
    · rw [abs_of_pos hw₁s]
      simp only [w₁, Pi.add_apply, vec2_1]
      linarith
  have hw₂_box : w₂ ∈ box R := by
    refine ⟨?_, ?_⟩
    · simp only [w₂, Pi.add_apply, vec2_0, add_zero]
      exact hz₂.1
    · rw [abs_of_pos hw₂s]
      simp only [w₂, Pi.add_apply, vec2_1]
      linarith
  have hnorm_shift : ‖(![0, t] : E2)‖ ≤ t := by
    rw [pi_norm_le_iff_of_nonneg (le_of_lt ht)]
    rw [forall_fin2_iff]
    refine ⟨?_, ?_⟩
    · simp [vec2_0, le_of_lt ht]
    · simp [vec2_1, Real.norm_eq_abs, abs_of_pos ht]
  have hw₁_dist : dist w₁ z₁ < δ₁ := by
    rw [dist_eq_norm, show w₁ - z₁ = ![0, t] from add_sub_cancel_left z₁ ![0, t]]
    exact lt_of_le_of_lt hnorm_shift htδ₁
  have hw₂_dist : dist w₂ z₂ < δ₂ := by
    rw [dist_eq_norm, show w₂ - z₂ = ![0, t] from add_sub_cancel_left z₂ ![0, t]]
    exact lt_of_le_of_lt hnorm_shift htδ₂
  have hfw₁ : |f w₁ - f z₁| < ε := by
    simpa [Real.dist_eq] using hδ₁ ⟨hw₁_box, le_of_lt hw₁s⟩ hw₁_dist
  have hfw₂ : |f w₂ - f z₂| < ε := by
    simpa [Real.dist_eq] using hδ₂ ⟨hw₂_box, le_of_lt hw₂s⟩ hw₂_dist
  have hw_sub : w₁ - w₂ = z₁ - z₂ := add_sub_add_right_eq_sub z₁ z₂ ![0, t]
  have hfw₁₂ : |f w₁ - f w₂| ≤ 2 * C₀ * ‖z₁ - z₂‖ := by
    simpa [hw_sub] using hopen w₁ w₂ hw₁_box hw₁s hw₂_box hw₂s
  have htri1 : |f z₁ - f z₂| ≤ |f z₁ - f w₁| + |f w₁ - f z₂| := by
    simpa [Real.dist_eq] using dist_triangle (f z₁) (f w₁) (f z₂)
  have htri2 : |f w₁ - f z₂| ≤ |f w₁ - f w₂| + |f w₂ - f z₂| := by
    simpa [Real.dist_eq] using dist_triangle (f w₁) (f w₂) (f z₂)
  rw [abs_sub_comm (f z₁) (f w₁)] at htri1
  dsimp [ε] at hfw₁ hfw₂
  linarith

/-- The matrix at a point, and its mirror image, approximate the lifted matrix to first order. -/
theorem lift_center {R lam Lam C₀ : ℝ} (hC₀ : 0 ≤ C₀) (m : HalfModel R lam Lam C₀) (δ : ℝ)
    (hδ : 0 ≤ δ) (x s : ℝ) (hx : |x| < R) (hs : 0 ≤ s) (hsR : s < R) :
    Center (m.lift δ hδ) (pt x s) (m.liftA (pt x s)) ∧
      Center (m.lift δ hδ) (pt x (-s)) (mirM (m.liftA (pt x s))) := by
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg x) hx
  have hp_proj : proj (pt x s) = ![x, s] := proj_pt x s
  have hp_box : proj (pt x s) ∈ box R := by
    rw [hp_proj]
    exact ⟨by simpa [vec2_0] using hx, by simp [vec2_1, abs_of_nonneg hs, hsR]⟩
  have hp_s : 0 ≤ proj (pt x s) 1 := by
    rw [hp_proj]
    simpa [vec2_1] using hs
  have h_symm : (m.liftA (pt x s))ᵀ = m.liftA (pt x s) := by
    have hsym := m.symm (proj (pt x s)) hp_box hp_s
    have h10 : m.a (proj (pt x s)) 1 0 = m.a (proj (pt x s)) 0 1 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 1
    ext i j
    revert i j
    rw [forall_fin3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [forall_fin3_iff]; refine ⟨?_, ?_, ?_⟩) <;>
      simp [Matrix.transpose_apply, liftA_00, liftA_01, liftA_02, liftA_10, liftA_11, liftA_12,
        liftA_20, liftA_21, liftA_22, h10]
  have h_lower : ∀ ξ : E3, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (m.liftA (pt x s) *ᵥ ξ) := by
    intro ξ
    let η : E2 := ![ξ 0, ξ 2]
    have hq : ξ ⬝ᵥ (m.liftA (pt x s) *ᵥ ξ) =
        η ⬝ᵥ (m.a (proj (pt x s)) *ᵥ η) + m.d (proj (pt x s)) * (ξ 1 * ξ 1) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, η, vec2_0, vec2_1,
        liftA_00, liftA_01, liftA_02, liftA_10, liftA_11, liftA_12, liftA_20, liftA_21, liftA_22]
      ring
    have hdot : ξ ⬝ᵥ ξ = η ⬝ᵥ η + ξ 1 * ξ 1 := by
      simp [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, η, vec2_0, vec2_1]
      ring
    have ha := m.lower (proj (pt x s)) hp_box hp_s η
    have hd := mul_le_mul_of_nonneg_right (m.d_lower (proj (pt x s)) hp_box hp_s)
      (mul_self_nonneg (ξ 1))
    rw [hq, hdot, mul_add]
    exact add_le_add ha hd
  have h_upper : ∀ ξ : E3, ξ ⬝ᵥ (m.liftA (pt x s) *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ) := by
    intro ξ
    let η : E2 := ![ξ 0, ξ 2]
    have hq : ξ ⬝ᵥ (m.liftA (pt x s) *ᵥ ξ) =
        η ⬝ᵥ (m.a (proj (pt x s)) *ᵥ η) + m.d (proj (pt x s)) * (ξ 1 * ξ 1) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, η, vec2_0, vec2_1,
        liftA_00, liftA_01, liftA_02, liftA_10, liftA_11, liftA_12, liftA_20, liftA_21, liftA_22]
      ring
    have hdot : ξ ⬝ᵥ ξ = η ⬝ᵥ η + ξ 1 * ξ 1 := by
      simp [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, η, vec2_0, vec2_1]
      ring
    have ha := m.upper (proj (pt x s)) hp_box hp_s η
    have hd := mul_le_mul_of_nonneg_right (m.d_upper (proj (pt x s)) hp_box hp_s)
      (mul_self_nonneg (ξ 1))
    rw [hq, hdot, mul_add]
    exact add_le_add ha hd
  have ha_lip : ∀ a b : Fin 2, ∀ z₁ z₂ : E2, z₁ ∈ box R → 0 ≤ z₁ 1 → z₂ ∈ box R → 0 ≤ z₂ 1 →
      |m.a z₁ a b - m.a z₂ a b| ≤ 2 * C₀ * ‖z₁ - z₂‖ :=
    fun a b _ _ hz₁ hz₁s hz₂ hz₂s =>
      lip_on_half_box hC₀ (fun z => m.a z a b) (m.cont_a a b)
        (fun z hz hzs => m.diff_a z hz hzs a b) (fun z hz hzs l => m.bound_da z hz hzs a b l)
        hz₁ hz₁s hz₂ hz₂s
  have hd_lip : ∀ z₁ z₂ : E2, z₁ ∈ box R → 0 ≤ z₁ 1 → z₂ ∈ box R → 0 ≤ z₂ 1 →
      |m.d z₁ - m.d z₂| ≤ 2 * C₀ * ‖z₁ - z₂‖ :=
    fun _ _ hz₁ hz₁s hz₂ hz₂s =>
      lip_on_half_box hC₀ m.d m.cont_d m.diff_d m.bound_dd hz₁ hz₁s hz₂ hz₂s
  refine ⟨?_, ?_⟩
  · refine
      { symm := h_symm
        lower := h_lower
        upper := h_upper
        close := ?_ }
    intro y hy hyδ i j
    have hy_box : proj y ∈ box R :=
      ⟨by simpa [proj, vec2_0] using hy.1, by simpa [proj, vec2_1] using hy.2⟩
    have hy_s : 0 ≤ proj y 1 := by simpa [proj, vec2_1] using le_trans hδ hyδ
    have hnp : ‖proj y - proj (pt x s)‖ ≤ ‖y - pt x s‖ := norm_proj_sub_le y (pt x s)
    have hstep : 2 * C₀ * ‖proj y - proj (pt x s)‖ ≤ 4 * C₀ * ‖y - pt x s‖ := by
      have h1 : 2 * C₀ * ‖proj y - proj (pt x s)‖ ≤ 2 * C₀ * ‖y - pt x s‖ :=
        mul_le_mul_of_nonneg_left hnp (by linarith)
      have h2 : 0 ≤ C₀ * ‖y - pt x s‖ := mul_nonneg hC₀ (norm_nonneg _)
      linarith
    have hzero : (0 : ℝ) ≤ 4 * C₀ * ‖y - pt x s‖ := mul_nonneg (by linarith) (norm_nonneg _)
    revert i j
    rw [forall_fin3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [forall_fin3_iff]; refine ⟨?_, ?_, ?_⟩)
    · simpa [lift, liftA_00] using le_trans (ha_lip 0 0 _ _ hy_box hy_s hp_box hp_s) hstep
    · simpa [lift, liftA_01] using hzero
    · simpa [lift, liftA_02] using le_trans (ha_lip 0 1 _ _ hy_box hy_s hp_box hp_s) hstep
    · simpa [lift, liftA_10] using hzero
    · simpa [lift, liftA_11] using le_trans (hd_lip _ _ hy_box hy_s hp_box hp_s) hstep
    · simpa [lift, liftA_12] using hzero
    · simpa [lift, liftA_20] using le_trans (ha_lip 1 0 _ _ hy_box hy_s hp_box hp_s) hstep
    · simpa [lift, liftA_21] using hzero
    · simpa [lift, liftA_22] using le_trans (ha_lip 1 1 _ _ hy_box hy_s hp_box hp_s) hstep
  · refine
      { symm := mirM_symm h_symm
        lower := by
          intro ξ
          rw [mirM_quad, ← mir_dot ξ]
          exact h_lower (mir ξ)
        upper := by
          intro ξ
          rw [mirM_quad, ← mir_dot ξ]
          exact h_upper (mir ξ)
        close := ?_ }
    intro y hy hyδ i j
    have hy2 : 0 ≤ y 2 := le_trans hδ hyδ
    have hy_box : proj y ∈ box R :=
      ⟨by simpa [proj, vec2_0] using hy.1, by simpa [proj, vec2_1] using hy.2⟩
    have hy_s : 0 ≤ proj y 1 := by simpa [proj, vec2_1] using hy2
    let q : E2 := ![x, 0]
    have hq_box : q ∈ box R := ⟨by simpa [q, vec2_0] using hx, by simp [q, vec2_1, hR]⟩
    have hq_s : 0 ≤ q 1 := by simp [q, vec2_1]
    have hq01 : m.a q 0 1 = 0 := m.block q hq_box (by simp [q, vec2_1])
    have hq10 : m.a q 1 0 = 0 := by
      have hsymq := m.symm q hq_box hq_s
      have h : m.a q 1 0 = m.a q 0 1 := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymq 0) 1
      rw [h, hq01]
    have h0_le : |y 0 - x| ≤ ‖y - pt x (-s)‖ := by
      simpa [pt, vec3_0, Real.norm_eq_abs] using norm_le_pi_norm (y - pt x (-s)) 0
    have h2_le : y 2 + s ≤ ‖y - pt x (-s)‖ := by
      have h := norm_le_pi_norm (y - pt x (-s)) 2
      rw [Real.norm_eq_abs] at h
      have heq : (y - pt x (-s)) 2 = y 2 + s := by simp [pt, vec3_2]
      rw [heq, abs_of_nonneg (by linarith)] at h
      exact h
    have hnp_mir : ‖proj y - proj (pt x s)‖ ≤ ‖y - pt x (-s)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      rw [forall_fin2_iff]
      refine ⟨?_, ?_⟩
      · simp only [Pi.sub_apply, proj, pt, vec2_0, vec3_0, Real.norm_eq_abs]
        exact h0_le
      · simp only [Pi.sub_apply, proj, pt, vec2_1, vec3_2, Real.norm_eq_abs]
        exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) h2_le
    have hny_q : ‖proj y - q‖ ≤ ‖y - pt x (-s)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      rw [forall_fin2_iff]
      refine ⟨?_, ?_⟩
      · simp only [Pi.sub_apply, proj, q, vec2_0, Real.norm_eq_abs]
        exact h0_le
      · simp only [Pi.sub_apply, proj, q, vec2_1, sub_zero, Real.norm_eq_abs, abs_of_nonneg hy2]
        linarith
    have hnp_q : ‖proj (pt x s) - q‖ ≤ ‖y - pt x (-s)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      rw [forall_fin2_iff]
      refine ⟨?_, ?_⟩
      · simp only [Pi.sub_apply, hp_proj, q, vec2_0, sub_self, norm_zero]
        exact norm_nonneg _
      · simp only [Pi.sub_apply, hp_proj, q, vec2_1, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs]
        linarith
    have hstep_diag : 2 * C₀ * ‖proj y - proj (pt x s)‖ ≤ 4 * C₀ * ‖y - pt x (-s)‖ := by
      have h1 : 2 * C₀ * ‖proj y - proj (pt x s)‖ ≤ 2 * C₀ * ‖y - pt x (-s)‖ :=
        mul_le_mul_of_nonneg_left hnp_mir (by linarith)
      have h2 : 0 ≤ C₀ * ‖y - pt x (-s)‖ := mul_nonneg hC₀ (norm_nonneg _)
      linarith
    have hzero : (0 : ℝ) ≤ 4 * C₀ * ‖y - pt x (-s)‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have hoff : ∀ a b : Fin 2, m.a q a b = 0 →
        |m.a (proj y) a b + m.a (proj (pt x s)) a b| ≤ 4 * C₀ * ‖y - pt x (-s)‖ := by
      intro a b hqab
      have h1 : |m.a (proj y) a b - m.a q a b| ≤ 2 * C₀ * ‖proj y - q‖ :=
        ha_lip a b _ _ hy_box hy_s hq_box hq_s
      have h2 : |m.a (proj (pt x s)) a b - m.a q a b| ≤ 2 * C₀ * ‖proj (pt x s) - q‖ :=
        ha_lip a b _ _ hp_box hp_s hq_box hq_s
      rw [hqab, sub_zero] at h1 h2
      have htri : |m.a (proj y) a b + m.a (proj (pt x s)) a b| ≤
          |m.a (proj y) a b| + |m.a (proj (pt x s)) a b| := by
        simpa [Real.norm_eq_abs] using norm_add_le (m.a (proj y) a b) (m.a (proj (pt x s)) a b)
      have h1' : 2 * C₀ * ‖proj y - q‖ ≤ 2 * C₀ * ‖y - pt x (-s)‖ :=
        mul_le_mul_of_nonneg_left hny_q (by linarith)
      have h2' : 2 * C₀ * ‖proj (pt x s) - q‖ ≤ 2 * C₀ * ‖y - pt x (-s)‖ :=
        mul_le_mul_of_nonneg_left hnp_q (by linarith)
      linarith
    revert i j
    rw [forall_fin3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [forall_fin3_iff]; refine ⟨?_, ?_, ?_⟩)
    · simpa [lift, mirM_apply, vec3_0, liftA_00] using
        le_trans (ha_lip 0 0 _ _ hy_box hy_s hp_box hp_s) hstep_diag
    · simpa [lift, mirM_apply, vec3_0, vec3_1, liftA_01] using hzero
    · simpa [lift, mirM_apply, vec3_0, vec3_2, liftA_02] using hoff 0 1 hq01
    · simpa [lift, mirM_apply, vec3_1, vec3_0, liftA_10] using hzero
    · simpa [lift, mirM_apply, vec3_1, liftA_11] using
        le_trans (hd_lip _ _ hy_box hy_s hp_box hp_s) hstep_diag
    · simpa [lift, mirM_apply, vec3_1, vec3_2, liftA_12] using hzero
    · simpa [lift, mirM_apply, vec3_2, vec3_0, liftA_20] using hoff 1 0 hq10
    · simpa [lift, mirM_apply, vec3_2, vec3_1, liftA_21] using hzero
    · simpa [lift, mirM_apply, vec3_2, liftA_22] using
        le_trans (ha_lip 1 1 _ _ hy_box hy_s hp_box hp_s) hstep_diag

/-- The boundary condition of the lift. -/
theorem lift_boundary {R lam Lam C₀ : ℝ} (hC₀ : 0 ≤ C₀) (m : HalfModel R lam Lam C₀) :
    BoundaryCondition (m.lift 0 le_rfl) m.α (fun z => m.b (z 0)) m.dir := by
  refine
    { block := ?_
      tangential := ?_
      alpha_nonneg := m.α_nonneg
      weight_lower := fun z hz => m.b_lower (z 0) (by simpa [liftU, onPlane, vec3_0] using hz.1)
      weight_upper := fun z hz => m.b_upper (z 0) (by simpa [liftU, onPlane, vec3_0] using hz.1)
      weight_lip := ?_
      dirichlet := ?_
      robin := ?_ }
  · intro z hz j
    have hz0 : |z 0| < R := by simpa [liftU, onPlane, vec3_0] using hz.1
    have hR : 0 < R := lt_of_le_of_lt (abs_nonneg (z 0)) hz0
    have hbox : ![z 0, 0] ∈ box R := ⟨by simpa [vec2_0] using hz0, by simp [vec2_1, hR]⟩
    have h01 : m.a ![z 0, 0] 0 1 = 0 := m.block ![z 0, 0] hbox (by simp [vec2_1])
    have h10 : m.a ![z 0, 0] 1 0 = 0 := by
      have hsym := m.symm ![z 0, 0] hbox (by simp [vec2_1])
      have h : m.a ![z 0, 0] 1 0 = m.a ![z 0, 0] 0 1 := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 1
      rw [h, h01]
    have hcs0 : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := rfl
    have hcs1 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
    revert j
    rw [forall_fin2_iff]
    refine ⟨?_, ?_⟩
    · simp [lift, hcs0, liftA_20, liftA_02, proj_onPlane, h10, h01]
    · simp [lift, hcs1, liftA_21, liftA_12]
  · intro z hz
    have hz0 : |z 0| < R := by simpa [liftU, onPlane, vec3_0] using hz.1
    have h1_1d : HasDerivAt (fun t : ℝ => Real.exp (m.k * t))
        (Real.exp (m.k * z 1) * (m.k * 1)) (z 1) :=
      ((hasDerivAt_id (z 1)).const_mul m.k).exp
    have hf₁ := h1_1d.hasFDerivAt.comp z
      (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have hf₂ := (m.grad_W_boundary (z 0) hz0).hasFDerivAt.comp z
      (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have hmul := hf₁.mul hf₂
    convert hmul using 1
    · funext w
      simp only [lift, proj_onPlane]
      simp [onPlane, vec3_1]
    · ext v
      have hcs0 : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := rfl
      have hcs1 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
      simp only [lift, proj_onPlane, Fin.sum_univ_two, hcs0, hcs1]
      simp [onPlane, vec3_0, vec3_1, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply]
      ring
  · intro z z' hz hz'
    have hz0 : |z 0| < R := by simpa [liftU, onPlane, vec3_0] using hz.1
    have hz'0 : |z' 0| < R := by simpa [liftU, onPlane, vec3_0] using hz'.1
    have h1 : |m.b (z 0) - m.b (z' 0)| ≤ C₀ * |z 0 - z' 0| := m.b_lip (z 0) (z' 0) hz0 hz'0
    have h2 : |z 0 - z' 0| ≤ ‖z - z'‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - z') 0
    have h3 : C₀ * |z 0 - z' 0| ≤ C₀ * ‖z - z'‖ := mul_le_mul_of_nonneg_left h2 hC₀
    have h4 : 0 ≤ C₀ * ‖z - z'‖ := mul_nonneg hC₀ (norm_nonneg _)
    linarith
  · intro hdir z hz
    have hz0 : |z 0| < R := by simpa [liftU, onPlane, vec3_0] using hz.1
    simp [lift, proj_onPlane, m.dirichlet hdir (z 0) hz0]
  · intro hndir z hz
    have hz0 : |z 0| < R := by simpa [liftU, onPlane, vec3_0] using hz.1
    have hrob := m.robin hndir (z 0) hz0
    have hP : (m.lift 0 le_rfl).P (onPlane 0 z) 2 =
        Real.exp (m.k * z 1) * (m.a ![z 0, 0] *ᵥ m.G ![z 0, 0]) 1 := by
      simp only [OneSided.P, lift, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        liftA_20, liftA_21, liftA_22, proj_onPlane]
      simp [onPlane, vec3_0, vec3_1, vec3_2]
      ring
    rw [hP, hrob]
    simp only [lift, proj_onPlane]
    simp [onPlane, vec3_1]
    ring

end YauNodal.Boundary.HalfModel
