-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.EngineDefs

/-!
# Size and derivative of the objects at a center: `ρ`, `Z`, `γ`, `X`
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary

/-! ### Elementary inequalities and `E3` norm/inner-product helpers -/

private lemma div_le_of_le_mul_pos {a b c : ℝ} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  rw [div_eq_mul_inv]
  calc a * b⁻¹ ≤ (c * b) * b⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (le_of_lt hb))
    _ = c * (b * b⁻¹) := mul_assoc c b b⁻¹
    _ = c := by rw [mul_inv_cancel₀ (ne_of_gt hb), mul_one]

private lemma le_div_of_mul_le_pos {a b c : ℝ} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  rw [div_eq_mul_inv]
  calc c = c * (b * b⁻¹) := by rw [mul_inv_cancel₀ (ne_of_gt hb), mul_one]
    _ = (c * b) * b⁻¹ := (mul_assoc c b b⁻¹).symm
    _ ≤ a * b⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (le_of_lt hb))

private lemma abs_add_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

private lemma abs_sub_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

private lemma dot_self_nonneg (x : E3) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma abs_coord_le_norm (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

private lemma norm_le_iff_abs {x : E3} {r : ℝ} (hr : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ i, |x i| ≤ r := by
  have h : ‖x‖ ≤ r ↔ ∀ i : Fin 3, ‖x i‖ ≤ r := pi_norm_le_iff_of_nonneg hr
  simpa only [Real.norm_eq_abs] using h

private lemma norm_sq_le_dot_self (x : E3) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have hcoord : ∀ i : Fin 3, |x i| ≤ Real.sqrt (x ⬝ᵥ x) := fun i => by
    have h1 : |x i| ^ 2 ≤ x ⬝ᵥ x := by
      rw [sq_abs, sq]
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    calc |x i| = Real.sqrt (|x i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt (x ⬝ᵥ x) := Real.sqrt_le_sqrt h1
  have hnorm : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) :=
    (norm_le_iff_abs (Real.sqrt_nonneg _)).2 hcoord
  calc ‖x‖ ^ 2 ≤ Real.sqrt (x ⬝ᵥ x) ^ 2 := by
        nlinarith [norm_nonneg x, Real.sqrt_nonneg (x ⬝ᵥ x)]
    _ = x ⬝ᵥ x := Real.sq_sqrt (dot_self_nonneg x)

private lemma dot_self_le_three_norm_sq (x : E3) : x ⬝ᵥ x ≤ 3 * ‖x‖ ^ 2 := by
  have h : ∀ i : Fin 3, x i * x i ≤ ‖x‖ ^ 2 := fun i => by
    have hi := abs_coord_le_norm x i
    rw [← sq, ← sq_abs]
    nlinarith [abs_nonneg (x i), norm_nonneg x]
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

private lemma dot_self_eq_zero_iff (x : E3) : x ⬝ᵥ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : ‖x‖ ^ 2 ≤ 0 := by linarith [norm_sq_le_dot_self x]
    have h2 : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp h2
  · rintro rfl
    simp [dotProduct]

/-! ### Symmetric `3 × 3` matrices and quadratic forms -/

private lemma symm_apply {B : Mat3} (hB : Bᵀ = B) (i j : Fin 3) : B j i = B i j := by
  simpa [Matrix.transpose_apply] using congr_fun (congr_fun hB i) j

private lemma single_dot_mulVec_single (B : Mat3) (i j : Fin 3) :
    Pi.single i (1 : ℝ) ⬝ᵥ (B *ᵥ Pi.single j 1) = B i j := by
  simp [dotProduct, mulVec, Pi.single_apply, mul_ite, ite_mul]

private lemma mulVec_assoc_one {A M : Mat3} (hAM : A * M = 1) (η : E3) :
    A *ᵥ (M *ᵥ η) = η := by
  ext i
  have h1 : ∀ k : Fin 3, ∑ j : Fin 3, A i j * M j k = if i = k then 1 else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hAM i) k
  calc (A *ᵥ (M *ᵥ η)) i
      = ∑ j : Fin 3, A i j * ∑ k : Fin 3, M j k * η k := by simp [Matrix.mulVec, dotProduct]
    _ = ∑ j : Fin 3, ∑ k : Fin 3, (A i j * M j k) * η k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin 3, (∑ j : Fin 3, A i j * M j k) * η k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ =>
            (Finset.sum_mul Finset.univ (fun j : Fin 3 => A i j * M j k) (η k)).symm
    _ = ∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * η k := by
          refine Finset.sum_congr rfl fun k _ => by rw [h1 k]
    _ = η i := by simp [ite_mul]

private lemma quad_cauchy_schwarz {B : Mat3} (hB : Bᵀ = B)
    (hpsd : ∀ ξ : E3, 0 ≤ ξ ⬝ᵥ (B *ᵥ ξ)) (u v : E3) :
    (u ⬝ᵥ (B *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (B *ᵥ u)) * (v ⬝ᵥ (B *ᵥ v)) := by
  have hlin : ∀ a b : ℝ, (a • u + b • v) ⬝ᵥ (B *ᵥ (a • u + b • v)) =
      a ^ 2 * (u ⬝ᵥ (B *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (B *ᵥ v)) + b ^ 2 * (v ⬝ᵥ (B *ᵥ v)) := by
    intro a b
    simp only [dotProduct, mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      symm_apply hB 0 1, symm_apply hB 0 2, symm_apply hB 1 2]
    ring
  set a := u ⬝ᵥ (B *ᵥ u)
  set b := u ⬝ᵥ (B *ᵥ v)
  set c := v ⬝ᵥ (B *ᵥ v)
  have ha : 0 ≤ a := hpsd u
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hb
      have h1 := hpsd ((-(c + 1) / (2 * b)) • u + (1 : ℝ) • v)
      rw [hlin, ha0] at h1
      have h2 : 2 * (-(c + 1) / (2 * b)) * 1 * b = -(c + 1) := by
        calc 2 * (-(c + 1) / (2 * b)) * 1 * b
            = (-(c + 1) / (2 * b)) * (2 * b) := by ring
          _ = -(c + 1) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hb)
      rw [mul_zero, zero_add, h2, one_pow, one_mul] at h1
      linarith
    rw [hb0, ha0]
    norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 := hpsd ((-b) • u + a • v)
    rw [hlin] at h1
    have h2 : 0 ≤ a * (a * c - b ^ 2) := by
      calc 0 ≤ (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c := h1
        _ = a * (a * c - b ^ 2) := by ring
    have h3 : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right h2 hapos
    linarith

private lemma dot_cauchy_schwarz (u v : E3) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := quad_cauchy_schwarz (B := (1 : Mat3)) Matrix.transpose_one
    (fun ξ => by simpa [Matrix.one_mulVec] using dot_self_nonneg ξ) u v
  simpa [Matrix.one_mulVec] using h

private lemma entry_bound_of_symm_quad {B : Mat3} {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hB : Bᵀ = B) (h0 : ∀ ξ : E3, 0 ≤ ξ ⬝ᵥ (B *ᵥ ξ))
    (hU : ∀ ξ : E3, ξ ⬝ᵥ (B *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)) (i j : Fin 3) :
    |B i j| ≤ Lam := by
  have he : ∀ k : Fin 3, Pi.single k (1 : ℝ) ⬝ᵥ Pi.single k 1 = 1 := fun k => by
    simp [dotProduct, Pi.single_apply]
  have hdiag : ∀ k : Fin 3, 0 ≤ B k k ∧ B k k ≤ Lam := fun k => by
    have hk0 := h0 (Pi.single k 1)
    have hk1 := hU (Pi.single k 1)
    rw [single_dot_mulVec_single] at hk0
    rw [single_dot_mulVec_single, he] at hk1
    exact ⟨hk0, by linarith⟩
  have hcs := quad_cauchy_schwarz hB h0 (Pi.single i 1) (Pi.single j 1)
  rw [single_dot_mulVec_single, single_dot_mulVec_single, single_dot_mulVec_single] at hcs
  have hsq : B i j ^ 2 ≤ Lam ^ 2 := by
    calc B i j ^ 2 ≤ B i i * B j j := hcs
      _ ≤ Lam * Lam := mul_le_mul (hdiag i).2 (hdiag j).2 (hdiag j).1 hLam
      _ = Lam ^ 2 := (sq Lam).symm
  rwa [sq_le_sq, abs_of_nonneg hLam] at hsq

private lemma norm_mulVec_le {B : Mat3} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i j, |B i j| ≤ C) (v : E3) :
    ‖B *ᵥ v‖ ≤ 3 * C * ‖v‖ := by
  rw [norm_le_iff_abs (by positivity)]
  intro i
  calc |(B *ᵥ v) i|
      = |∑ j : Fin 3, B i j * v j| := rfl
    _ ≤ ∑ j : Fin 3, |B i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, C * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hB i j) (abs_coord_le_norm v j) (abs_nonneg _) hC
    _ = 3 * C * ‖v‖ := by simp [Fin.sum_univ_three]; ring

/-! ### Inverse properties of an elliptic symmetric matrix -/

private lemma elliptic_inv_props {Ap : Mat3} {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hSymm : Apᵀ = Ap) (hLow : ∀ ξ : E3, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (Ap *ᵥ ξ))
    (hUpp : ∀ ξ : E3, ξ ⬝ᵥ (Ap *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)) :
    (Ap⁻¹)ᵀ = Ap⁻¹ ∧ Ap * Ap⁻¹ = 1 ∧ Ap⁻¹ * Ap = 1 ∧
      (∀ η : E3, η ⬝ᵥ η ≤ Lam * (η ⬝ᵥ (Ap⁻¹ *ᵥ η))) ∧
      (∀ η : E3, η ⬝ᵥ (Ap⁻¹ *ᵥ η) ≤ lam⁻¹ * (η ⬝ᵥ η)) ∧
      (∀ i j, |Ap⁻¹ i j| ≤ lam⁻¹) := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hpsd : ∀ ξ : E3, 0 ≤ ξ ⬝ᵥ (Ap *ᵥ ξ) := fun ξ =>
    le_trans (mul_nonneg (le_of_lt hlam) (dot_self_nonneg ξ)) (hLow ξ)
  have hinj : Function.Injective (Matrix.toLin' Ap) := by
    intro x y hxy
    have h0 : Ap *ᵥ (x - y) = 0 := by
      have h1 : Matrix.toLin' Ap (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      simpa [Matrix.toLin'_apply] using h1
    have hlow := hLow (x - y)
    rw [h0, dotProduct_zero] at hlow
    have hdot : (x - y) ⬝ᵥ (x - y) = 0 := by
      nlinarith [dot_self_nonneg (x - y)]
    exact sub_eq_zero.mp ((dot_self_eq_zero_iff (x - y)).mp hdot)
  have hsurj : Function.Surjective (Matrix.toLin' Ap) :=
    LinearMap.injective_iff_surjective.mp hinj
  choose col hcol using fun j : Fin 3 => hsurj (Pi.single j 1)
  let B : Mat3 := fun i j => col j i
  have hAB : Ap * B = 1 := by
    ext i j
    have hj : (Ap *ᵥ col j) i = (Pi.single j (1 : ℝ) : E3) i := by
      have := congr_fun (hcol j) i
      simpa [Matrix.toLin'_apply] using this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, B] using hj
  have hdet : Ap.det ≠ 0 := by
    have h1 : Ap.det * B.det = 1 := by
      rw [← Matrix.det_mul, hAB, Matrix.det_one]
    intro h0
    rw [h0, zero_mul] at h1
    norm_num at h1
  have hunit : IsUnit Ap.det := isUnit_iff_ne_zero.mpr hdet
  have hmul_r : Ap * Ap⁻¹ = 1 := Matrix.mul_nonsing_inv Ap hunit
  have hmul_l : Ap⁻¹ * Ap = 1 := Matrix.nonsing_inv_mul Ap hunit
  have hsymm_inv : (Ap⁻¹)ᵀ = Ap⁻¹ := by
    have h1 : (Ap⁻¹)ᵀ * Ap = 1 := by
      calc (Ap⁻¹)ᵀ * Ap = (Ap⁻¹)ᵀ * Apᵀ := by rw [hSymm]
        _ = (Ap * Ap⁻¹)ᵀ := (Matrix.transpose_mul Ap Ap⁻¹).symm
        _ = (1 : Mat3)ᵀ := by rw [hmul_r]
        _ = 1 := Matrix.transpose_one
    calc (Ap⁻¹)ᵀ = (Ap⁻¹)ᵀ * 1 := (Matrix.mul_one _).symm
      _ = (Ap⁻¹)ᵀ * (Ap * Ap⁻¹) := by rw [hmul_r]
      _ = ((Ap⁻¹)ᵀ * Ap) * Ap⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Ap⁻¹ := by rw [h1]
      _ = Ap⁻¹ := Matrix.one_mul _
  have hquad_eq : ∀ η : E3, η ⬝ᵥ (Ap⁻¹ *ᵥ η) = (Ap⁻¹ *ᵥ η) ⬝ᵥ (Ap *ᵥ (Ap⁻¹ *ᵥ η)) := fun η => by
    have hξ : Ap *ᵥ (Ap⁻¹ *ᵥ η) = η := mulVec_assoc_one hmul_r η
    rw [hξ, dotProduct_comm]
  have hM_psd : ∀ η : E3, 0 ≤ η ⬝ᵥ (Ap⁻¹ *ᵥ η) := fun η => by
    rw [hquad_eq η]
    exact hpsd (Ap⁻¹ *ᵥ η)
  have hM_low : ∀ η : E3, η ⬝ᵥ η ≤ Lam * (η ⬝ᵥ (Ap⁻¹ *ᵥ η)) := fun η => by
    let ξ := Ap⁻¹ *ᵥ η
    have hξ : Ap *ᵥ ξ = η := mulVec_assoc_one hmul_r η
    have hcs := quad_cauchy_schwarz hSymm hpsd η ξ
    rw [hξ] at hcs
    have hξ_quad : ξ ⬝ᵥ η = η ⬝ᵥ (Ap⁻¹ *ᵥ η) := dotProduct_comm ξ η
    rw [hξ_quad] at hcs
    have hu := hUpp η
    have hm0 := hM_psd η
    have hsq : (η ⬝ᵥ η) ^ 2 ≤ (Lam * (η ⬝ᵥ η)) * (η ⬝ᵥ (Ap⁻¹ *ᵥ η)) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hu hm0)
    by_cases h0 : η ⬝ᵥ η = 0
    · rw [h0]; exact mul_nonneg (le_of_lt hLam_pos) hm0
    · have hpos : 0 < η ⬝ᵥ η := lt_of_le_of_ne (dot_self_nonneg η) (Ne.symm h0)
      have hdiff : 0 ≤ (η ⬝ᵥ η) * (Lam * (η ⬝ᵥ (Ap⁻¹ *ᵥ η)) - η ⬝ᵥ η) := by
        calc 0 ≤ (Lam * (η ⬝ᵥ η)) * (η ⬝ᵥ (Ap⁻¹ *ᵥ η)) - (η ⬝ᵥ η) ^ 2 := sub_nonneg.mpr hsq
          _ = (η ⬝ᵥ η) * (Lam * (η ⬝ᵥ (Ap⁻¹ *ᵥ η)) - η ⬝ᵥ η) := by ring
      have := nonneg_of_mul_nonneg_right hdiff hpos
      linarith
  have hM_upp : ∀ η : E3, η ⬝ᵥ (Ap⁻¹ *ᵥ η) ≤ lam⁻¹ * (η ⬝ᵥ η) := fun η => by
    let ξ := Ap⁻¹ *ᵥ η
    have hξ : Ap *ᵥ ξ = η := mulVec_assoc_one hmul_r η
    have h1 : lam * (ξ ⬝ᵥ ξ) ≤ η ⬝ᵥ ξ := by
      have := hLow ξ
      rw [hξ, dotProduct_comm ξ η] at this
      exact this
    have hcs : (η ⬝ᵥ ξ) ^ 2 ≤ (η ⬝ᵥ η) * (ξ ⬝ᵥ ξ) := dot_cauchy_schwarz η ξ
    have hξ_sq : lam ^ 2 * (ξ ⬝ᵥ ξ) ≤ η ⬝ᵥ η := by
      by_cases h0 : ξ ⬝ᵥ ξ = 0
      · rw [h0, mul_zero]; exact dot_self_nonneg η
      · have hpos : 0 < ξ ⬝ᵥ ξ := lt_of_le_of_ne (dot_self_nonneg ξ) (Ne.symm h0)
        have h0' : 0 ≤ lam * (ξ ⬝ᵥ ξ) := mul_nonneg (le_of_lt hlam) (dot_self_nonneg ξ)
        have h2 : (lam * (ξ ⬝ᵥ ξ)) ^ 2 ≤ (η ⬝ᵥ η) * (ξ ⬝ᵥ ξ) :=
          le_trans (by nlinarith) hcs
        have hdiff : 0 ≤ (ξ ⬝ᵥ ξ) * (η ⬝ᵥ η - lam ^ 2 * (ξ ⬝ᵥ ξ)) := by
          calc 0 ≤ (η ⬝ᵥ η) * (ξ ⬝ᵥ ξ) - (lam * (ξ ⬝ᵥ ξ)) ^ 2 := sub_nonneg.mpr h2
            _ = (ξ ⬝ᵥ ξ) * (η ⬝ᵥ η - lam ^ 2 * (ξ ⬝ᵥ ξ)) := by ring
        have := nonneg_of_mul_nonneg_right hdiff hpos
        linarith
    have h2 : (lam * (η ⬝ᵥ ξ)) ^ 2 ≤ (η ⬝ᵥ η) ^ 2 := by
      calc (lam * (η ⬝ᵥ ξ)) ^ 2 = lam ^ 2 * (η ⬝ᵥ ξ) ^ 2 := by ring
        _ ≤ lam ^ 2 * ((η ⬝ᵥ η) * (ξ ⬝ᵥ ξ)) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg lam)
        _ = (η ⬝ᵥ η) * (lam ^ 2 * (ξ ⬝ᵥ ξ)) := by ring
        _ ≤ (η ⬝ᵥ η) * (η ⬝ᵥ η) :=
              mul_le_mul_of_nonneg_left hξ_sq (dot_self_nonneg η)
        _ = (η ⬝ᵥ η) ^ 2 := by ring
    have h0a : 0 ≤ lam * (η ⬝ᵥ ξ) := mul_nonneg (le_of_lt hlam) (hM_psd η)
    have h0b : 0 ≤ η ⬝ᵥ η := dot_self_nonneg η
    rw [sq_le_sq, abs_of_nonneg h0a, abs_of_nonneg h0b] at h2
    have h4 : η ⬝ᵥ ξ ≤ (η ⬝ᵥ η) / lam :=
      le_div_of_mul_le_pos hlam (by rw [mul_comm]; exact h2)
    simpa [ξ, div_eq_inv_mul] using h4
  have hM_entry : ∀ i j, |Ap⁻¹ i j| ≤ lam⁻¹ :=
    entry_bound_of_symm_quad (inv_nonneg.mpr (le_of_lt hlam)) hsymm_inv hM_psd hM_upp
  exact ⟨hsymm_inv, hmul_r, hmul_l, hM_low, hM_upp, hM_entry⟩

/-! ### Explicit bounds for `ρ`, `Z`, `β`, `γ`, `X` at a center -/

private lemma rho_eq_zz_Ap_zz {Ap : Mat3} (hApM : Ap * Ap⁻¹ = 1) (p y : E3) :
    rho Ap⁻¹ p y = zz Ap⁻¹ p y ⬝ᵥ (Ap *ᵥ zz Ap⁻¹ p y) := by
  unfold rho zz
  rw [mulVec_assoc_one hApM (y - p), dotProduct_comm]

private lemma center_rho_zz_bounds {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {S : OneSided δ U lam Lam C₀} {p : E3} {Ap : Mat3} (hC : Center S p Ap) (y : E3) :
    ‖y - p‖ ^ 2 ≤ Lam * rho Ap⁻¹ p y ∧
      rho Ap⁻¹ p y ≤ (3 / lam) * ‖y - p‖ ^ 2 ∧
      ‖zz Ap⁻¹ p y‖ ≤ (3 / lam) * ‖y - p‖ ∧
      lam * (zz Ap⁻¹ p y ⬝ᵥ zz Ap⁻¹ p y) ≤ rho Ap⁻¹ p y ∧
      rho Ap⁻¹ p y ≤ Lam * (zz Ap⁻¹ p y ⬝ᵥ zz Ap⁻¹ p y) := by
  have ⟨_, hApM, _, hM_low, hM_upp, hM_entry⟩ :=
    elliptic_inv_props hlam hLam hC.symm hC.lower hC.upper
  have h1 : ‖y - p‖ ^ 2 ≤ Lam * rho Ap⁻¹ p y :=
    le_trans (norm_sq_le_dot_self (y - p)) (hM_low (y - p))
  have h2 : rho Ap⁻¹ p y ≤ (3 / lam) * ‖y - p‖ ^ 2 := by
    calc rho Ap⁻¹ p y ≤ lam⁻¹ * ((y - p) ⬝ᵥ (y - p)) := hM_upp (y - p)
      _ ≤ lam⁻¹ * (3 * ‖y - p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (dot_self_le_three_norm_sq (y - p))
              (inv_nonneg.mpr (le_of_lt hlam))
      _ = (3 / lam) * ‖y - p‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  have h3 : ‖zz Ap⁻¹ p y‖ ≤ (3 / lam) * ‖y - p‖ := by
    have h := norm_mulVec_le (inv_nonneg.mpr (le_of_lt hlam)) hM_entry (y - p)
    simpa [zz, div_eq_mul_inv] using h
  have h4 : lam * (zz Ap⁻¹ p y ⬝ᵥ zz Ap⁻¹ p y) ≤ rho Ap⁻¹ p y := by
    rw [rho_eq_zz_Ap_zz hApM p y]
    exact hC.lower (zz Ap⁻¹ p y)
  have h5 : rho Ap⁻¹ p y ≤ Lam * (zz Ap⁻¹ p y ⬝ᵥ zz Ap⁻¹ p y) := by
    rw [rho_eq_zz_Ap_zz hApM p y]
    exact hC.upper (zz Ap⁻¹ p y)
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma center_beta_gam_bounds {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀)
    {S : OneSided δ U lam Lam C₀} {p : E3} {Ap : Mat3} (hC : Center S p Ap)
    {y : E3} (hyU : y ∈ U) (hy2 : δ ≤ y 2) (hyp : y ≠ p) :
    0 < rho Ap⁻¹ p y ∧
      0 < zz Ap⁻¹ p y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y) ∧
      (lam / Lam ^ 2) * ‖y - p‖ ^ 2 ≤ zz Ap⁻¹ p y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y) ∧
      |zz Ap⁻¹ p y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y) - rho Ap⁻¹ p y| ≤
        (9 * C₀ / lam) * ‖y - p‖ * rho Ap⁻¹ p y ∧
      lam / Lam ≤ S.gam Ap p y ∧
      S.gam Ap p y ≤ Lam / lam ∧
      |S.gam Ap p y - 1| ≤ (9 * C₀ / lam) * ‖y - p‖ ∧
      ‖S.A y *ᵥ zz Ap⁻¹ p y‖ ≤ (9 * Lam / lam) * ‖y - p‖ ∧
      ‖S.X Ap p y‖ ≤ (9 * Lam ^ 2 / lam ^ 2) * ‖y - p‖ ∧
      zz Ap⁻¹ p y ⬝ᵥ S.X Ap p y = rho Ap⁻¹ p y := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have ⟨_, hApM, _, _, _, _⟩ := elliptic_inv_props hlam hLam hC.symm hC.lower hC.upper
  have ⟨hrho_low, _, hzz_norm, hzz_low, hzz_upp⟩ := center_rho_zz_bounds hlam hLam hC y
  set Z := zz Ap⁻¹ p y
  set ρ := rho Ap⁻¹ p y
  set β := Z ⬝ᵥ (S.A y *ᵥ Z)
  have hnorm_pos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
  have hρ_pos : 0 < ρ := by
    have : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos hnorm_pos
    nlinarith
  have hβ_low_Z : lam * (Z ⬝ᵥ Z) ≤ β := S.lower y hyU hy2 Z
  have hβ_upp_Z : β ≤ Lam * (Z ⬝ᵥ Z) := S.upper y hyU hy2 Z
  have hβ_low_ρ : (lam / Lam) * ρ ≤ β := by
    have h1 : lam * ρ ≤ Lam * β := by
      calc lam * ρ ≤ lam * (Lam * (Z ⬝ᵥ Z)) :=
            mul_le_mul_of_nonneg_left hzz_upp (le_of_lt hlam)
        _ = Lam * (lam * (Z ⬝ᵥ Z)) := by ring
        _ ≤ Lam * β := mul_le_mul_of_nonneg_left hβ_low_Z (le_of_lt hLam_pos)
    have h2 : lam * ρ / Lam ≤ β := div_le_of_le_mul_pos hLam_pos (by linarith)
    simpa [div_mul_eq_mul_div] using h2
  have hβ_upp_ρ : β ≤ (Lam / lam) * ρ := by
    have h1 : lam * β ≤ Lam * ρ := by
      calc lam * β ≤ lam * (Lam * (Z ⬝ᵥ Z)) :=
            mul_le_mul_of_nonneg_left hβ_upp_Z (le_of_lt hlam)
        _ = Lam * (lam * (Z ⬝ᵥ Z)) := by ring
        _ ≤ Lam * ρ := mul_le_mul_of_nonneg_left hzz_low (le_of_lt hLam_pos)
    have h2 : β ≤ (Lam * ρ) / lam := le_div_of_mul_le_pos hlam (by linarith)
    simpa [div_mul_eq_mul_div] using h2
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_low_ρ
  have hβ_low_norm : (lam / Lam ^ 2) * ‖y - p‖ ^ 2 ≤ β := by
    have h1 : (lam / Lam) * (‖y - p‖ ^ 2 / Lam) ≤ (lam / Lam) * ρ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_of_le_mul_pos hLam_pos (by linarith)
    calc (lam / Lam ^ 2) * ‖y - p‖ ^ 2 = (lam / Lam) * (‖y - p‖ ^ 2 / Lam) := by
          field_simp
      _ ≤ (lam / Lam) * ρ := h1
      _ ≤ β := hβ_low_ρ
  have hβ_sub_ρ : |β - ρ| ≤ (9 * C₀ / lam) * ‖y - p‖ * ρ := by
    have hρ_eq : ρ = Z ⬝ᵥ (Ap *ᵥ Z) := rho_eq_zz_Ap_zz hApM p y
    have hdiff : β - ρ = ∑ i : Fin 3, ∑ j : Fin 3, Z i * (S.A y i j - Ap i j) * Z j := by
      rw [hρ_eq]
      simp only [β, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsum_le : |β - ρ| ≤ 9 * C₀ * ‖y - p‖ * ‖Z‖ ^ 2 := by
      rw [hdiff]
      calc |∑ i : Fin 3, ∑ j : Fin 3, Z i * (S.A y i j - Ap i j) * Z j|
          ≤ ∑ i : Fin 3, |∑ j : Fin 3, Z i * (S.A y i j - Ap i j) * Z j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |Z i * (S.A y i j - Ap i j) * Z j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, C₀ * ‖y - p‖ * ‖Z‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1 := abs_coord_le_norm Z i
            have h2 := abs_coord_le_norm Z j
            have h3 := hC.close y hyU hy2 i j
            have h4 : |Z i * (S.A y i j - Ap i j) * Z j| =
                |Z i| * |S.A y i j - Ap i j| * |Z j| := by
              rw [abs_mul, abs_mul]
            rw [h4]
            calc |Z i| * |S.A y i j - Ap i j| * |Z j|
                ≤ ‖Z‖ * (C₀ * ‖y - p‖) * ‖Z‖ := by
                  have h12 : |Z i| * |S.A y i j - Ap i j| ≤ ‖Z‖ * (C₀ * ‖y - p‖) :=
                    mul_le_mul h1 h3 (abs_nonneg _) (norm_nonneg Z)
                  exact mul_le_mul h12 h2 (abs_nonneg _) (by positivity)
              _ = C₀ * ‖y - p‖ * ‖Z‖ ^ 2 := by ring
        _ = 9 * C₀ * ‖y - p‖ * ‖Z‖ ^ 2 := by simp [Fin.sum_univ_three]; ring
    have hZsq : ‖Z‖ ^ 2 ≤ ρ / lam := by
      have : lam * ‖Z‖ ^ 2 ≤ ρ :=
        le_trans (mul_le_mul_of_nonneg_left (norm_sq_le_dot_self Z) (le_of_lt hlam)) hzz_low
      exact le_div_of_mul_le_pos hlam (by rw [mul_comm]; exact this)
    calc |β - ρ| ≤ 9 * C₀ * ‖y - p‖ * ‖Z‖ ^ 2 := hsum_le
      _ ≤ 9 * C₀ * ‖y - p‖ * (ρ / lam) := mul_le_mul_of_nonneg_left hZsq (by positivity)
      _ = (9 * C₀ / lam) * ‖y - p‖ * ρ := by ring
  have hgam_low : lam / Lam ≤ S.gam Ap p y :=
    le_div_of_mul_le_pos hρ_pos hβ_low_ρ
  have hgam_upp : S.gam Ap p y ≤ Lam / lam :=
    div_le_of_le_mul_pos hρ_pos hβ_upp_ρ
  have hgam_close : |S.gam Ap p y - 1| ≤ (9 * C₀ / lam) * ‖y - p‖ := by
    have h1 : S.gam Ap p y - 1 = (β - ρ) / ρ := by
      simp only [OneSided.gam, β, ρ, Z]
      rw [sub_div, div_self (ne_of_gt hρ_pos)]
    rw [h1, abs_div, abs_of_pos hρ_pos]
    exact div_le_of_le_mul_pos hρ_pos hβ_sub_ρ
  have hA_entry : ∀ i j, |S.A y i j| ≤ Lam :=
    entry_bound_of_symm_quad (le_of_lt hLam_pos) (S.symm y hyU hy2)
      (fun ξ => le_trans (mul_nonneg (le_of_lt hlam) (dot_self_nonneg ξ)) (S.lower y hyU hy2 ξ))
      (S.upper y hyU hy2)
  have hAZ_norm : ‖S.A y *ᵥ Z‖ ≤ (9 * Lam / lam) * ‖y - p‖ := by
    calc ‖S.A y *ᵥ Z‖ ≤ 3 * Lam * ‖Z‖ := norm_mulVec_le (le_of_lt hLam_pos) hA_entry Z
      _ ≤ 3 * Lam * ((3 / lam) * ‖y - p‖) :=
            mul_le_mul_of_nonneg_left hzz_norm (by positivity)
      _ = (9 * Lam / lam) * ‖y - p‖ := by ring
  have hinv_gam_le : (S.gam Ap p y)⁻¹ ≤ Lam / lam := by
    have hgam_pos : 0 < S.gam Ap p y := lt_of_lt_of_le (by positivity) hgam_low
    have h1 : 1 ≤ (Lam / lam) * S.gam Ap p y := by
      calc (1 : ℝ) = (Lam / lam) * (lam / Lam) := by field_simp
        _ ≤ (Lam / lam) * S.gam Ap p y := mul_le_mul_of_nonneg_left hgam_low (by positivity)
    have := div_le_of_le_mul_pos hgam_pos h1
    simpa [one_div] using this
  have hX_norm : ‖S.X Ap p y‖ ≤ (9 * Lam ^ 2 / lam ^ 2) * ‖y - p‖ := by
    have hgam_pos : 0 < S.gam Ap p y := lt_of_lt_of_le (by positivity) hgam_low
    rw [OneSided.X, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgam_pos)]
    calc (S.gam Ap p y)⁻¹ * ‖S.A y *ᵥ Z‖
        ≤ (Lam / lam) * ((9 * Lam / lam) * ‖y - p‖) :=
          mul_le_mul hinv_gam_le hAZ_norm (norm_nonneg _) (by positivity)
      _ = (9 * Lam ^ 2 / lam ^ 2) * ‖y - p‖ := by ring
  have hZX : Z ⬝ᵥ S.X Ap p y = ρ := by
    simp only [OneSided.X, OneSided.gam, dotProduct_smul, smul_eq_mul, inv_div]
    exact div_mul_cancel₀ ρ (ne_of_gt hβ_pos)
  exact ⟨hρ_pos, hβ_pos, hβ_low_norm, hβ_sub_ρ, hgam_low, hgam_upp, hgam_close, hAZ_norm, hX_norm,
    hZX⟩

/-- Size of `ρ`, `Z`, `γ`, `X`. -/
theorem center_bounds {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (δ : ℝ) (U : Set E3) (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3),
      Center S p Ap →
      (Ap⁻¹)ᵀ = Ap⁻¹ ∧ Ap * Ap⁻¹ = 1 ∧ (∀ i j, |Ap⁻¹ i j| ≤ K) ∧
      (∀ y ∈ U, δ ≤ y 2 → ∀ i j, |S.A y i j| ≤ K) ∧
      (∀ y, ‖y - p‖ ^ 2 ≤ K * rho Ap⁻¹ p y ∧ rho Ap⁻¹ p y ≤ K * ‖y - p‖ ^ 2) ∧
      (∀ y, ‖zz Ap⁻¹ p y‖ ≤ K * ‖y - p‖) ∧
      (∀ y ∈ U, δ ≤ y 2 → y ≠ p →
        K⁻¹ ≤ S.gam Ap p y ∧ S.gam Ap p y ≤ K ∧ |S.gam Ap p y - 1| ≤ K * ‖y - p‖ ∧
          ‖S.X Ap p y‖ ≤ K * ‖y - p‖ ∧ zz Ap⁻¹ p y ⬝ᵥ S.X Ap p y = rho Ap⁻¹ p y) := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  let K : ℝ := 1 + Lam + 3 / lam + Lam / lam + 9 * C₀ / lam + 9 * Lam ^ 2 / lam ^ 2
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have : 0 ≤ Lam + 3 / lam + Lam / lam + 9 * C₀ / lam + 9 * Lam ^ 2 / lam ^ 2 := by positivity
    linarith
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hLam_le_K : Lam ≤ K := by
    dsimp only [K]
    have : 0 ≤ 1 + 3 / lam + Lam / lam + 9 * C₀ / lam + 9 * Lam ^ 2 / lam ^ 2 := by positivity
    linarith
  have hinvlam_le_K : lam⁻¹ ≤ K := by
    have h1 : lam⁻¹ ≤ 3 / lam := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlam)
    dsimp only [K]
    have : 0 ≤ 1 + Lam + Lam / lam + 9 * C₀ / lam + 9 * Lam ^ 2 / lam ^ 2 := by positivity
    linarith
  have h3lam_le_K : 3 / lam ≤ K := by
    dsimp only [K]
    have : 0 ≤ 1 + Lam + Lam / lam + 9 * C₀ / lam + 9 * Lam ^ 2 / lam ^ 2 := by positivity
    linarith
  have hratio_le_K : Lam / lam ≤ K := by
    dsimp only [K]
    have : 0 ≤ 1 + Lam + 3 / lam + 9 * C₀ / lam + 9 * Lam ^ 2 / lam ^ 2 := by positivity
    linarith
  have h9C_le_K : 9 * C₀ / lam ≤ K := by
    dsimp only [K]
    have : 0 ≤ 1 + Lam + 3 / lam + Lam / lam + 9 * Lam ^ 2 / lam ^ 2 := by positivity
    linarith
  have h9ratio_le_K : 9 * Lam ^ 2 / lam ^ 2 ≤ K := by
    dsimp only [K]
    have : 0 ≤ 1 + Lam + 3 / lam + Lam / lam + 9 * C₀ / lam := by positivity
    linarith
  refine ⟨K, hK1, fun δ U S p Ap hC => ?_⟩
  have ⟨hsymm_inv, hApM, _, _, _, hM_entry⟩ :=
    elliptic_inv_props hlam hLam hC.symm hC.lower hC.upper
  refine ⟨hsymm_inv, hApM, fun i j => le_trans (hM_entry i j) hinvlam_le_K, ?_, ?_, ?_, ?_⟩
  · intro y hyU hy2 i j
    have hA := entry_bound_of_symm_quad (le_of_lt hLam_pos) (S.symm y hyU hy2)
      (fun ξ => le_trans (mul_nonneg (le_of_lt hlam) (dot_self_nonneg ξ)) (S.lower y hyU hy2 ξ))
      (S.upper y hyU hy2) i j
    exact le_trans hA hLam_le_K
  · intro y
    have ⟨h1, h2, _, h4, _⟩ := center_rho_zz_bounds hlam hLam hC y
    have hρ_nonneg : 0 ≤ rho Ap⁻¹ p y :=
      le_trans (mul_nonneg (le_of_lt hlam) (dot_self_nonneg _)) h4
    refine ⟨le_trans h1 (mul_le_mul_of_nonneg_right hLam_le_K hρ_nonneg),
      le_trans h2 (mul_le_mul_of_nonneg_right h3lam_le_K (sq_nonneg _))⟩
  · intro y
    have ⟨_, _, h3, _, _⟩ := center_rho_zz_bounds hlam hLam hC y
    exact le_trans h3 (mul_le_mul_of_nonneg_right h3lam_le_K (norm_nonneg _))
  · intro y hyU hy2 hyp
    have ⟨_, _, _, _, hgam_low, hgam_upp, hgam_close, _, hX_norm, hZX⟩ :=
      center_beta_gam_bounds hlam hLam hC₀ hC hyU hy2 hyp
    have hKinv_le_gam : K⁻¹ ≤ S.gam Ap p y := by
      have h1 : 1 ≤ K * S.gam Ap p y := by
        calc (1 : ℝ) = (Lam / lam) * (lam / Lam) := by field_simp
          _ ≤ K * S.gam Ap p y := mul_le_mul hratio_le_K hgam_low (by positivity) (le_of_lt hK_pos)
      calc K⁻¹ = K⁻¹ * 1 := (mul_one _).symm
        _ ≤ K⁻¹ * (K * S.gam Ap p y) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hK_pos))
        _ = (K⁻¹ * K) * S.gam Ap p y := (mul_assoc _ _ _).symm
        _ = S.gam Ap p y := by rw [inv_mul_cancel₀ (ne_of_gt hK_pos), one_mul]
    exact ⟨hKinv_le_gam, le_trans hgam_upp hratio_le_K,
      le_trans hgam_close (mul_le_mul_of_nonneg_right h9C_le_K (norm_nonneg _)),
      le_trans hX_norm (mul_le_mul_of_nonneg_right h9ratio_le_K (norm_nonneg _)),
      hZX⟩

/-! ### Calculus helpers for `E3 → ℝ` and `E3 → E3` -/

private lemma fderiv_apply_coord {F : E3 → E3} {y : E3} (hF : DifferentiableAt ℝ F y)
    (v : E3) (i : Fin 3) :
    fderiv ℝ F y v i = fderiv ℝ (fun x => F x i) y v := by
  let pr : E3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have h : HasFDerivAt (fun x => F x i) (pr.comp (fderiv ℝ F y)) y :=
    pr.hasFDerivAt.comp y hF.hasFDerivAt
  exact (congr_arg (fun L => L v) h.fderiv).symm

private lemma fderiv_coord_sub_apply (p y : E3) (j : Fin 3) (v : E3) :
    DifferentiableAt ℝ (fun x : E3 => x j - p j) y ∧
      fderiv ℝ (fun x : E3 => x j - p j) y v = v j := by
  let pr : E3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
  have h : HasFDerivAt (fun x : E3 => x j - p j) (pr - 0) y :=
    pr.hasFDerivAt.sub (hasFDerivAt_const (p j) y)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp [pr]

private lemma fderiv_add_apply {f g : E3 → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (v : E3) :
    DifferentiableAt ℝ (fun x => f x + g x) y ∧
      fderiv ℝ (fun x => f x + g x) y v = fderiv ℝ f y v + fderiv ℝ g y v := by
  have h : HasFDerivAt (fun x => f x + g x) (fderiv ℝ f y + fderiv ℝ g y) y :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply]

private lemma fderiv_mul_apply {f g : E3 → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (v : E3) :
    DifferentiableAt ℝ (fun x => f x * g x) y ∧
      fderiv ℝ (fun x => f x * g x) y v =
        fderiv ℝ f y v * g y + f y * fderiv ℝ g y v := by
  have h : HasFDerivAt (fun x => f x * g x) (f y • fderiv ℝ g y + g y • fderiv ℝ f y) y :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma fderiv_const_mul_apply (c : ℝ) {f : E3 → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f y) (v : E3) :
    DifferentiableAt ℝ (fun x => c * f x) y ∧
      fderiv ℝ (fun x => c * f x) y v = c * fderiv ℝ f y v := by
  have h := fderiv_mul_apply (differentiableAt_const c) hf v
  refine ⟨h.1, ?_⟩
  rw [h.2, (hasFDerivAt_const c y).fderiv]
  simp

private lemma fderiv_sum_fin3_apply {f : Fin 3 → E3 → ℝ} {y : E3}
    (hf : ∀ j, DifferentiableAt ℝ (f j) y) (v : E3) :
    DifferentiableAt ℝ (fun x => ∑ j : Fin 3, f j x) y ∧
      fderiv ℝ (fun x => ∑ j : Fin 3, f j x) y v = ∑ j : Fin 3, fderiv ℝ (f j) y v := by
  have heq : (fun x => ∑ j : Fin 3, f j x) = (fun x => f 0 x + f 1 x + f 2 x) := by
    ext x
    exact Fin.sum_univ_three _
  rw [heq]
  have h01 := fderiv_add_apply (hf 0) (hf 1) v
  have h012 := fderiv_add_apply h01.1 (hf 2) v
  refine ⟨h012.1, ?_⟩
  rw [h012.2, h01.2, Fin.sum_univ_three]

private lemma fderiv_div_apply {f g : E3 → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (hg0 : g y ≠ 0) (v : E3) :
    DifferentiableAt ℝ (fun x => f x / g x) y ∧
      fderiv ℝ (fun x => f x / g x) y v =
        (fderiv ℝ f y v * g y - f y * fderiv ℝ g y v) / g y ^ 2 := by
  have hinv : HasFDerivAt (fun x => (g x)⁻¹) (-(g y ^ 2)⁻¹ • fderiv ℝ g y) y :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt y hg.hasFDerivAt
  have hmul : HasFDerivAt (fun x => f x * (g x)⁻¹)
      (f y • (-(g y ^ 2)⁻¹ • fderiv ℝ g y) + (g y)⁻¹ • fderiv ℝ f y) y :=
    hf.hasFDerivAt.mul hinv
  have heq : (fun x => f x * (g x)⁻¹) = (fun x => f x / g x) := by
    ext x
    rw [div_eq_mul_inv]
  rw [heq] at hmul
  refine ⟨hmul.differentiableAt, ?_⟩
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp <;> ring

/-! ### Derivatives of `Z`, `A Z`, `ρ`, `β`, `γ⁻¹`, `X` -/

private lemma fderiv_zz_coord (M : Mat3) (p y : E3) (j k : Fin 3) :
    DifferentiableAt ℝ (fun x => zz M p x j) y ∧
      fderiv ℝ (fun x => zz M p x j) y (Pi.single k 1) = M j k := by
  have hterm : ∀ m : Fin 3,
      DifferentiableAt ℝ (fun x : E3 => M j m * (x m - p m)) y ∧
        fderiv ℝ (fun x : E3 => M j m * (x m - p m)) y (Pi.single k 1) =
          M j m * (Pi.single k (1 : ℝ) : E3) m := fun m => by
    have h1 := fderiv_coord_sub_apply p y m (Pi.single k 1)
    have h2 := fderiv_const_mul_apply (M j m) h1.1 (Pi.single k 1)
    exact ⟨h2.1, by rw [h2.2, h1.2]⟩
  have hsum := fderiv_sum_fin3_apply (fun m => (hterm m).1) (Pi.single k 1)
  have heq : (fun x => ∑ m : Fin 3, M j m * (x m - p m)) = (fun x => zz M p x j) := by
    ext x
    rfl
  rw [heq] at hsum
  refine ⟨hsum.1, ?_⟩
  rw [hsum.2]
  have hcongr : ∑ m : Fin 3, fderiv ℝ (fun x : E3 => M j m * (x m - p m)) y (Pi.single k 1) =
      ∑ m : Fin 3, M j m * (Pi.single k (1 : ℝ) : E3) m :=
    Finset.sum_congr rfl fun m _ => (hterm m).2
  rw [hcongr]
  simp [Pi.single_apply, mul_ite]

private lemma fderiv_AZ_coord {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀)
    {S : OneSided δ U lam Lam C₀} {p : E3} {Ap : Mat3} (hC : Center S p Ap)
    {y : E3} (hyU : y ∈ U) (hy2 : δ < y 2) (i k : Fin 3) :
    DifferentiableAt ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y ∧
      fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) =
        ∑ j : Fin 3, (fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * zz Ap⁻¹ p y j +
          S.A y i j * Ap⁻¹ j k) ∧
      |fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) -
        (if i = k then 1 else 0)| ≤ (12 * C₀ / lam) * ‖y - p‖ := by
  have ⟨_, hApM, _, _, _, hM_entry⟩ := elliptic_inv_props hlam hLam hC.symm hC.lower hC.upper
  have ⟨_, _, hzz_norm, _, _⟩ := center_rho_zz_bounds hlam hLam hC y
  have hterm : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun x => S.A x i j * zz Ap⁻¹ p x j) y ∧
        fderiv ℝ (fun x => S.A x i j * zz Ap⁻¹ p x j) y (Pi.single k 1) =
          fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * zz Ap⁻¹ p y j +
            S.A y i j * Ap⁻¹ j k := fun j => by
    have hz := fderiv_zz_coord Ap⁻¹ p y j k
    have hm := fderiv_mul_apply (S.diffA y hyU hy2 i j) hz.1 (Pi.single k 1)
    exact ⟨hm.1, by rw [hm.2, hz.2]⟩
  have hsum := fderiv_sum_fin3_apply (fun j => (hterm j).1) (Pi.single k 1)
  have heq : (fun x => ∑ j : Fin 3, S.A x i j * zz Ap⁻¹ p x j) =
      (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) := by
    ext x
    rfl
  rw [heq] at hsum
  have hfderiv : fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) =
      ∑ j : Fin 3, (fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * zz Ap⁻¹ p y j +
        S.A y i j * Ap⁻¹ j k) := by
    rw [hsum.2]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2
  refine ⟨hsum.1, hfderiv, ?_⟩
  rw [hfderiv]
  have hδ : (if i = k then (1 : ℝ) else 0) = ∑ j : Fin 3, Ap i j * Ap⁻¹ j k := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using (congr_fun (congr_fun hApM i) k).symm
  have hdiff : (∑ j : Fin 3, (fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * zz Ap⁻¹ p y j +
      S.A y i j * Ap⁻¹ j k)) - (if i = k then (1 : ℝ) else 0) =
      ∑ j : Fin 3, (fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * zz Ap⁻¹ p y j +
        (S.A y i j - Ap i j) * Ap⁻¹ j k) := by
    rw [hδ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ j : Fin 3, (fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * zz Ap⁻¹ p y j +
        (S.A y i j - Ap i j) * Ap⁻¹ j k)|
      ≤ ∑ j : Fin 3, |fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * zz Ap⁻¹ p y j +
        (S.A y i j - Ap i j) * Ap⁻¹ j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (4 * C₀ / lam) * ‖y - p‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : |fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * zz Ap⁻¹ p y j| ≤
            C₀ * ((3 / lam) * ‖y - p‖) := by
          rw [abs_mul]
          exact mul_le_mul (S.boundDA y hyU hy2 i j k)
            (le_trans (abs_coord_le_norm _ j) hzz_norm) (abs_nonneg _) (le_of_lt hC₀)
        have h2 : |(S.A y i j - Ap i j) * Ap⁻¹ j k| ≤ (C₀ * ‖y - p‖) * lam⁻¹ := by
          rw [abs_mul]
          exact mul_le_mul (hC.close y hyU (le_of_lt hy2) i j) (hM_entry j k)
            (abs_nonneg _) (by positivity)
        have h3 := abs_add_bound h1 h2
        have h4 : C₀ * ((3 / lam) * ‖y - p‖) + (C₀ * ‖y - p‖) * lam⁻¹ =
            (4 * C₀ / lam) * ‖y - p‖ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        linarith
    _ = (12 * C₀ / lam) * ‖y - p‖ := by simp [Fin.sum_univ_three]; ring

private lemma fderiv_rho {M : Mat3} (hMsymm : Mᵀ = M) (p y : E3) (k : Fin 3) :
    DifferentiableAt ℝ (rho M p) y ∧
      fderiv ℝ (rho M p) y (Pi.single k 1) = 2 * zz M p y k := by
  have hterm : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun x => (x i - p i) * zz M p x i) y ∧
        fderiv ℝ (fun x => (x i - p i) * zz M p x i) y (Pi.single k 1) =
          (Pi.single k (1 : ℝ) : E3) i * zz M p y i + (y i - p i) * M i k := fun i => by
    have h1 := fderiv_coord_sub_apply p y i (Pi.single k 1)
    have h2 := fderiv_zz_coord M p y i k
    have hm := fderiv_mul_apply h1.1 h2.1 (Pi.single k 1)
    exact ⟨hm.1, by rw [hm.2, h1.2, h2.2]⟩
  have hsum := fderiv_sum_fin3_apply (fun i => (hterm i).1) (Pi.single k 1)
  have heq : (fun x => ∑ i : Fin 3, (x i - p i) * zz M p x i) = rho M p := by
    ext x
    rfl
  rw [heq] at hsum
  refine ⟨hsum.1, ?_⟩
  rw [hsum.2]
  have hcongr : ∑ i : Fin 3, fderiv ℝ (fun x => (x i - p i) * zz M p x i) y (Pi.single k 1) =
      ∑ i : Fin 3, ((Pi.single k (1 : ℝ) : E3) i * zz M p y i + (y i - p i) * M i k) :=
    Finset.sum_congr rfl fun i _ => (hterm i).2
  rw [hcongr, Finset.sum_add_distrib]
  have hA : ∑ i : Fin 3, (Pi.single k (1 : ℝ) : E3) i * zz M p y i = zz M p y k := by
    simp [Pi.single_apply, ite_mul]
  have hB : ∑ i : Fin 3, (y i - p i) * M i k = zz M p y k := by
    change ∑ i : Fin 3, (y i - p i) * M i k = ∑ i : Fin 3, M k i * (y i - p i)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [symm_apply hMsymm k i, mul_comm]
  rw [hA, hB]
  ring

private lemma fderiv_beta {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀)
    {S : OneSided δ U lam Lam C₀} {p : E3} {Ap : Mat3} (hC : Center S p Ap)
    {y : E3} (hyU : y ∈ U) (hy2 : δ < y 2) (k : Fin 3) :
    DifferentiableAt ℝ (fun x => zz Ap⁻¹ p x ⬝ᵥ (S.A x *ᵥ zz Ap⁻¹ p x)) y ∧
      |fderiv ℝ (fun x => zz Ap⁻¹ p x ⬝ᵥ (S.A x *ᵥ zz Ap⁻¹ p x)) y (Pi.single k 1) -
        2 * zz Ap⁻¹ p y k| ≤ (135 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 := by
  have ⟨hMsymm, hApM, _, _, _, hM_entry⟩ := elliptic_inv_props hlam hLam hC.symm hC.lower hC.upper
  have ⟨_, _, hzz_norm, _, _⟩ := center_rho_zz_bounds hlam hLam hC y
  have hterm : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun x => zz Ap⁻¹ p x i * (S.A x *ᵥ zz Ap⁻¹ p x) i) y ∧
        fderiv ℝ (fun x => zz Ap⁻¹ p x i * (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) =
          Ap⁻¹ i k * (S.A y *ᵥ zz Ap⁻¹ p y) i +
            zz Ap⁻¹ p y i * fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) :=
    fun i => by
      have hz := fderiv_zz_coord Ap⁻¹ p y i k
      have hAZ := fderiv_AZ_coord hlam hLam hC₀ hC hyU hy2 i k
      have hm := fderiv_mul_apply hz.1 hAZ.1 (Pi.single k 1)
      exact ⟨hm.1, by rw [hm.2, hz.2]⟩
  have hsum := fderiv_sum_fin3_apply (fun i => (hterm i).1) (Pi.single k 1)
  have heq : (fun x => ∑ i : Fin 3, zz Ap⁻¹ p x i * (S.A x *ᵥ zz Ap⁻¹ p x) i) =
      (fun x => zz Ap⁻¹ p x ⬝ᵥ (S.A x *ᵥ zz Ap⁻¹ p x)) := by
    ext x
    rfl
  rw [heq] at hsum
  refine ⟨hsum.1, ?_⟩
  have hcongr : fderiv ℝ (fun x => zz Ap⁻¹ p x ⬝ᵥ (S.A x *ᵥ zz Ap⁻¹ p x)) y (Pi.single k 1) =
      ∑ i : Fin 3, (Ap⁻¹ i k * (S.A y *ᵥ zz Ap⁻¹ p y) i +
        zz Ap⁻¹ p y i * fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1)) := by
    rw [hsum.2]
    exact Finset.sum_congr rfl fun i _ => (hterm i).2
  rw [hcongr]
  have hZ_sum1 : ∑ i : Fin 3, Ap⁻¹ i k * (Ap *ᵥ zz Ap⁻¹ p y) i = zz Ap⁻¹ p y k := by
    have hApZ : Ap *ᵥ zz Ap⁻¹ p y = y - p := mulVec_assoc_one hApM (y - p)
    rw [hApZ]
    change ∑ i : Fin 3, Ap⁻¹ i k * (y i - p i) = ∑ i : Fin 3, Ap⁻¹ k i * (y i - p i)
    refine Finset.sum_congr rfl fun i _ => by rw [symm_apply hMsymm k i]
  have hZ_sum2 : ∑ i : Fin 3, zz Ap⁻¹ p y i * (if i = k then (1 : ℝ) else 0) = zz Ap⁻¹ p y k := by
    simp [mul_ite]
  have hdiff : (∑ i : Fin 3, (Ap⁻¹ i k * (S.A y *ᵥ zz Ap⁻¹ p y) i +
      zz Ap⁻¹ p y i * fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1))) -
      2 * zz Ap⁻¹ p y k =
      ∑ i : Fin 3, (Ap⁻¹ i k * ((S.A y *ᵥ zz Ap⁻¹ p y) i - (Ap *ᵥ zz Ap⁻¹ p y) i) +
        zz Ap⁻¹ p y i * (fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) -
          (if i = k then 1 else 0))) := by
    have h2 : 2 * zz Ap⁻¹ p y k =
        ∑ i : Fin 3, (Ap⁻¹ i k * (Ap *ᵥ zz Ap⁻¹ p y) i +
          zz Ap⁻¹ p y i * (if i = k then (1 : ℝ) else 0)) := by
      rw [Finset.sum_add_distrib, hZ_sum1, hZ_sum2]
      ring
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin 3, (Ap⁻¹ i k * ((S.A y *ᵥ zz Ap⁻¹ p y) i - (Ap *ᵥ zz Ap⁻¹ p y) i) +
        zz Ap⁻¹ p y i * (fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) -
          (if i = k then 1 else 0)))|
      ≤ ∑ i : Fin 3, |Ap⁻¹ i k * ((S.A y *ᵥ zz Ap⁻¹ p y) i - (Ap *ᵥ zz Ap⁻¹ p y) i) +
        zz Ap⁻¹ p y i * (fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) -
          (if i = k then 1 else 0))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, (45 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hAZ_diff : |(S.A y *ᵥ zz Ap⁻¹ p y) i - (Ap *ᵥ zz Ap⁻¹ p y) i| ≤
            (9 * C₀ / lam) * ‖y - p‖ ^ 2 := by
          have heq' : (S.A y *ᵥ zz Ap⁻¹ p y) i - (Ap *ᵥ zz Ap⁻¹ p y) i =
              ∑ j : Fin 3, (S.A y i j - Ap i j) * zz Ap⁻¹ p y j := by
            simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [heq']
          calc |∑ j : Fin 3, (S.A y i j - Ap i j) * zz Ap⁻¹ p y j|
              ≤ ∑ j : Fin 3, |(S.A y i j - Ap i j) * zz Ap⁻¹ p y j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin 3, (3 * C₀ / lam) * ‖y - p‖ ^ 2 := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                have h1 := mul_le_mul (hC.close y hyU (le_of_lt hy2) i j)
                  (le_trans (abs_coord_le_norm _ j) hzz_norm) (abs_nonneg _) (by positivity)
                have h2 : (C₀ * ‖y - p‖) * ((3 / lam) * ‖y - p‖) =
                    (3 * C₀ / lam) * ‖y - p‖ ^ 2 := by ring
                linarith
            _ = (9 * C₀ / lam) * ‖y - p‖ ^ 2 := by simp [Fin.sum_univ_three]; ring
        have h1 : |Ap⁻¹ i k * ((S.A y *ᵥ zz Ap⁻¹ p y) i - (Ap *ᵥ zz Ap⁻¹ p y) i)| ≤
            (9 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 := by
          rw [abs_mul]
          calc |Ap⁻¹ i k| * |(S.A y *ᵥ zz Ap⁻¹ p y) i - (Ap *ᵥ zz Ap⁻¹ p y) i|
              ≤ lam⁻¹ * ((9 * C₀ / lam) * ‖y - p‖ ^ 2) :=
                mul_le_mul (hM_entry i k) hAZ_diff (abs_nonneg _) (by positivity)
            _ = (9 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 := by
                field_simp
        have h2 : |zz Ap⁻¹ p y i * (fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y
            (Pi.single k 1) - (if i = k then 1 else 0))| ≤
            (36 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 := by
          rw [abs_mul]
          have hAZ := (fderiv_AZ_coord hlam hLam hC₀ hC hyU hy2 i k).2.2
          calc |zz Ap⁻¹ p y i| * |fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y
                (Pi.single k 1) - (if i = k then 1 else 0)|
              ≤ ((3 / lam) * ‖y - p‖) * ((12 * C₀ / lam) * ‖y - p‖) :=
                mul_le_mul (le_trans (abs_coord_le_norm _ i) hzz_norm) hAZ
                  (abs_nonneg _) (by positivity)
            _ = (36 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 := by ring
        have h3 := abs_add_bound h1 h2
        have h4 : (9 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 + (36 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 =
            (45 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 := by ring
        linarith
    _ = (135 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2 := by simp [Fin.sum_univ_three]; ring

private lemma fderiv_inv_gam {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀)
    {S : OneSided δ U lam Lam C₀} {p : E3} {Ap : Mat3} (hC : Center S p Ap)
    {y : E3} (hyU : y ∈ U) (hy2 : δ < y 2) (hyp : y ≠ p) (k : Fin 3) :
    DifferentiableAt ℝ (fun x => (S.gam Ap p x)⁻¹) y ∧
      |fderiv ℝ (fun x => (S.gam Ap p x)⁻¹) y (Pi.single k 1)| ≤
        567 * C₀ * Lam ^ 4 / lam ^ 5 := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have ⟨hMsymm, _, _, _, _, _⟩ := elliptic_inv_props hlam hLam hC.symm hC.lower hC.upper
  have ⟨_, hρ_upp, hzz_norm, _, _⟩ := center_rho_zz_bounds hlam hLam hC y
  have ⟨hρ_pos, hβ_pos, hβ_low_norm, hβ_sub_ρ, _, _, _, _, _, _⟩ :=
    center_beta_gam_bounds hlam hLam hC₀ hC hyU (le_of_lt hy2) hyp
  let β : E3 → ℝ := fun x => zz Ap⁻¹ p x ⬝ᵥ (S.A x *ᵥ zz Ap⁻¹ p x)
  have heq : (fun x => (S.gam Ap p x)⁻¹) = (fun x => rho Ap⁻¹ p x / β x) := by
    ext x
    simp only [OneSided.gam, inv_div, β]
  rw [heq]
  have hρ_d := fderiv_rho hMsymm p y k
  have hβ_d := fderiv_beta hlam hLam hC₀ hC hyU hy2 k
  have hdiv := fderiv_div_apply hρ_d.1 hβ_d.1 (ne_of_gt hβ_pos) (Pi.single k 1)
  refine ⟨hdiv.1, ?_⟩
  rw [hdiv.2, hρ_d.2, abs_div, abs_of_pos (sq_pos_of_pos hβ_pos)]
  have hnum_eq : 2 * zz Ap⁻¹ p y k * β y - rho Ap⁻¹ p y * fderiv ℝ β y (Pi.single k 1) =
      2 * zz Ap⁻¹ p y k * (β y - rho Ap⁻¹ p y) -
        rho Ap⁻¹ p y * (fderiv ℝ β y (Pi.single k 1) - 2 * zz Ap⁻¹ p y k) := by
    ring
  rw [hnum_eq]
  have hβ_sub_norm : |β y - rho Ap⁻¹ p y| ≤ (27 * C₀ / lam ^ 2) * ‖y - p‖ ^ 3 := by
    calc |β y - rho Ap⁻¹ p y|
        ≤ (9 * C₀ / lam) * ‖y - p‖ * rho Ap⁻¹ p y := hβ_sub_ρ
      _ ≤ (9 * C₀ / lam) * ‖y - p‖ * ((3 / lam) * ‖y - p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hρ_upp (by positivity)
      _ = (27 * C₀ / lam ^ 2) * ‖y - p‖ ^ 3 := by ring
  have ht1 : |2 * zz Ap⁻¹ p y k * (β y - rho Ap⁻¹ p y)| ≤
      (162 * C₀ / lam ^ 3) * ‖y - p‖ ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |zz Ap⁻¹ p y k| * |β y - rho Ap⁻¹ p y|
        ≤ (2 * ((3 / lam) * ‖y - p‖)) * ((27 * C₀ / lam ^ 2) * ‖y - p‖ ^ 3) := by
          have ha : 2 * |zz Ap⁻¹ p y k| ≤ 2 * ((3 / lam) * ‖y - p‖) :=
            mul_le_mul_of_nonneg_left (le_trans (abs_coord_le_norm _ k) hzz_norm) (by norm_num)
          exact mul_le_mul ha hβ_sub_norm (abs_nonneg _) (by positivity)
      _ = (162 * C₀ / lam ^ 3) * ‖y - p‖ ^ 4 := by ring
  have ht2 : |rho Ap⁻¹ p y * (fderiv ℝ β y (Pi.single k 1) - 2 * zz Ap⁻¹ p y k)| ≤
      (405 * C₀ / lam ^ 3) * ‖y - p‖ ^ 4 := by
    rw [abs_mul, abs_of_pos hρ_pos]
    calc rho Ap⁻¹ p y * |fderiv ℝ β y (Pi.single k 1) - 2 * zz Ap⁻¹ p y k|
        ≤ ((3 / lam) * ‖y - p‖ ^ 2) * ((135 * C₀ / lam ^ 2) * ‖y - p‖ ^ 2) :=
          mul_le_mul hρ_upp hβ_d.2 (abs_nonneg _) (by positivity)
      _ = (405 * C₀ / lam ^ 3) * ‖y - p‖ ^ 4 := by ring
  have hnum_le : |2 * zz Ap⁻¹ p y k * (β y - rho Ap⁻¹ p y) -
      rho Ap⁻¹ p y * (fderiv ℝ β y (Pi.single k 1) - 2 * zz Ap⁻¹ p y k)| ≤
      (567 * C₀ / lam ^ 3) * ‖y - p‖ ^ 4 := by
    have := abs_sub_bound ht1 ht2
    have hadd : (162 * C₀ / lam ^ 3) * ‖y - p‖ ^ 4 + (405 * C₀ / lam ^ 3) * ‖y - p‖ ^ 4 =
        (567 * C₀ / lam ^ 3) * ‖y - p‖ ^ 4 := by ring
    linarith
  have hβ_sq_low : (lam ^ 2 / Lam ^ 4) * ‖y - p‖ ^ 4 ≤ β y ^ 2 := by
    have h0 : 0 ≤ (lam / Lam ^ 2) * ‖y - p‖ ^ 2 := by positivity
    have hsq : ((lam / Lam ^ 2) * ‖y - p‖ ^ 2) ^ 2 ≤ β y ^ 2 := by
      calc ((lam / Lam ^ 2) * ‖y - p‖ ^ 2) ^ 2
          = ((lam / Lam ^ 2) * ‖y - p‖ ^ 2) * ((lam / Lam ^ 2) * ‖y - p‖ ^ 2) := sq _
        _ ≤ β y * β y := mul_le_mul hβ_low_norm hβ_low_norm h0 (le_of_lt hβ_pos)
        _ = β y ^ 2 := (sq _).symm
    calc (lam ^ 2 / Lam ^ 4) * ‖y - p‖ ^ 4 = ((lam / Lam ^ 2) * ‖y - p‖ ^ 2) ^ 2 := by ring
      _ ≤ β y ^ 2 := hsq
  have hfinal : |2 * zz Ap⁻¹ p y k * (β y - rho Ap⁻¹ p y) -
      rho Ap⁻¹ p y * (fderiv ℝ β y (Pi.single k 1) - 2 * zz Ap⁻¹ p y k)| ≤
      (567 * C₀ * Lam ^ 4 / lam ^ 5) * β y ^ 2 := by
    calc |2 * zz Ap⁻¹ p y k * (β y - rho Ap⁻¹ p y) -
          rho Ap⁻¹ p y * (fderiv ℝ β y (Pi.single k 1) - 2 * zz Ap⁻¹ p y k)|
        ≤ (567 * C₀ / lam ^ 3) * ‖y - p‖ ^ 4 := hnum_le
      _ = (567 * C₀ * Lam ^ 4 / lam ^ 5) * ((lam ^ 2 / Lam ^ 4) * ‖y - p‖ ^ 4) := by
            field_simp
      _ ≤ (567 * C₀ * Lam ^ 4 / lam ^ 5) * β y ^ 2 :=
            mul_le_mul_of_nonneg_left hβ_sq_low (by positivity)
  exact div_le_of_le_mul_pos (sq_pos_of_pos hβ_pos) hfinal

/-- `DX` is the identity up to an error of the size of `y - p`. -/
theorem center_derivative {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (δ : ℝ) (U : Set E3) (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3),
      Center S p Ap → ∀ y ∈ U, δ < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
      (DifferentiableAt ℝ (fun y => S.A y *ᵥ zz Ap⁻¹ p y) y ∧
        |dvg (fun y => S.A y *ᵥ zz Ap⁻¹ p y) y - 3| ≤ K * ‖y - p‖) ∧
      (DifferentiableAt ℝ (S.X Ap p) y ∧
        ∀ i k, |fderiv ℝ (S.X Ap p) y (Pi.single k 1) i - (if i = k then 1 else 0)| ≤
          K * ‖y - p‖) := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  let K : ℝ := 36 * C₀ / lam + 5103 * C₀ * Lam ^ 5 / lam ^ 6 + 21 * C₀ * Lam / lam ^ 2
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun δ U S p Ap hC y hyU hy2 hyp _hy1 => ?_⟩
  have ⟨_, _, _, _, hgam_low, _, hgam_close, hAZ_norm, _, _⟩ :=
    center_beta_gam_bounds hlam hLam hC₀ hC hyU (le_of_lt hy2) hyp
  have hgam_pos : 0 < S.gam Ap p y := lt_of_lt_of_le (by positivity) hgam_low
  have hAZ_diff : DifferentiableAt ℝ (fun x => S.A x *ᵥ zz Ap⁻¹ p x) y :=
    differentiableAt_pi.mpr fun i => (fderiv_AZ_coord hlam hLam hC₀ hC hyU hy2 i 0).1
  have hdvg_le : |dvg (fun x => S.A x *ᵥ zz Ap⁻¹ p x) y - 3| ≤ K * ‖y - p‖ := by
    have hdvg_eq : dvg (fun x => S.A x *ᵥ zz Ap⁻¹ p x) y - 3 =
        ∑ i : Fin 3, (fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single i 1) - 1) := by
      unfold dvg
      have h3 : (3 : ℝ) = ∑ _i : Fin 3, (1 : ℝ) := by simp [Fin.sum_univ_three]
      rw [h3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_apply_coord hAZ_diff (Pi.single i 1) i]
    rw [hdvg_eq]
    have h1 : |∑ i : Fin 3, (fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y
        (Pi.single i 1) - 1)| ≤ (36 * C₀ / lam) * ‖y - p‖ := by
      calc |∑ i : Fin 3, (fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single i 1) - 1)|
          ≤ ∑ i : Fin 3, |fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single i 1) - 1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, (12 * C₀ / lam) * ‖y - p‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            simpa using (fderiv_AZ_coord hlam hLam hC₀ hC hyU hy2 i i).2.2
        _ = (36 * C₀ / lam) * ‖y - p‖ := by simp [Fin.sum_univ_three]; ring
    have hK_ge : 36 * C₀ / lam ≤ K := by
      dsimp only [K]
      have : 0 ≤ 5103 * C₀ * Lam ^ 5 / lam ^ 6 + 21 * C₀ * Lam / lam ^ 2 := by positivity
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _))
  have hX_coord_eq : ∀ i : Fin 3, (fun x => S.X Ap p x i) =
      fun x => (S.gam Ap p x)⁻¹ * (S.A x *ᵥ zz Ap⁻¹ p x) i := fun i => by
    ext x
    simp only [OneSided.X, Pi.smul_apply, smul_eq_mul]
  have hX_coord_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun x => S.X Ap p x i) y := fun i => by
    rw [hX_coord_eq i]
    exact (fderiv_mul_apply (fderiv_inv_gam hlam hLam hC₀ hC hyU hy2 hyp 0).1
      (fderiv_AZ_coord hlam hLam hC₀ hC hyU hy2 i 0).1 (Pi.single 0 1)).1
  have hX_diff : DifferentiableAt ℝ (S.X Ap p) y := differentiableAt_pi.mpr hX_coord_diff
  refine ⟨⟨hAZ_diff, hdvg_le⟩, ⟨hX_diff, fun i k => ?_⟩⟩
  have hinv_d := fderiv_inv_gam hlam hLam hC₀ hC hyU hy2 hyp k
  have hAZ_d := fderiv_AZ_coord hlam hLam hC₀ hC hyU hy2 i k
  have hmul := fderiv_mul_apply hinv_d.1 hAZ_d.1 (Pi.single k 1)
  rw [fderiv_apply_coord hX_diff (Pi.single k 1) i, hX_coord_eq i, hmul.2]
  set δik : ℝ := if i = k then 1 else 0
  have hsplit : fderiv ℝ (fun x => (S.gam Ap p x)⁻¹) y (Pi.single k 1) *
        (S.A y *ᵥ zz Ap⁻¹ p y) i +
      (S.gam Ap p y)⁻¹ * fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) - δik =
      (fderiv ℝ (fun x => (S.gam Ap p x)⁻¹) y (Pi.single k 1) * (S.A y *ᵥ zz Ap⁻¹ p y) i +
        ((S.gam Ap p y)⁻¹ - 1) * δik) +
      (S.gam Ap p y)⁻¹ * (fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y (Pi.single k 1) - δik) := by
    ring
  rw [hsplit]
  have hinv_le : (S.gam Ap p y)⁻¹ ≤ Lam / lam := by
    have h1 : 1 ≤ (Lam / lam) * S.gam Ap p y := by
      calc (1 : ℝ) = (Lam / lam) * (lam / Lam) := by field_simp
        _ ≤ (Lam / lam) * S.gam Ap p y := mul_le_mul_of_nonneg_left hgam_low (by positivity)
    have := div_le_of_le_mul_pos hgam_pos h1
    simpa [one_div] using this
  have hinv_close : |(S.gam Ap p y)⁻¹ - 1| ≤ (9 * C₀ * Lam / lam ^ 2) * ‖y - p‖ := by
    have heq : (S.gam Ap p y)⁻¹ - 1 = (1 - S.gam Ap p y) / S.gam Ap p y := by
      rw [sub_div, one_div, div_self (ne_of_gt hgam_pos)]
    rw [heq, abs_div, abs_of_pos hgam_pos, abs_sub_comm]
    have h1 : |S.gam Ap p y - 1| ≤ ((9 * C₀ * Lam / lam ^ 2) * ‖y - p‖) * S.gam Ap p y := by
      calc |S.gam Ap p y - 1| ≤ (9 * C₀ / lam) * ‖y - p‖ := hgam_close
        _ = ((9 * C₀ * Lam / lam ^ 2) * ‖y - p‖) * (lam / Lam) := by
              field_simp
        _ ≤ ((9 * C₀ * Lam / lam ^ 2) * ‖y - p‖) * S.gam Ap p y :=
              mul_le_mul_of_nonneg_left hgam_low (by positivity)
    exact div_le_of_le_mul_pos hgam_pos h1
  have hδ_le : |δik| ≤ 1 := by
    dsimp only [δik]
    split_ifs <;> norm_num
  have hT1 : |fderiv ℝ (fun x => (S.gam Ap p x)⁻¹) y (Pi.single k 1) *
      (S.A y *ᵥ zz Ap⁻¹ p y) i| ≤ (5103 * C₀ * Lam ^ 5 / lam ^ 6) * ‖y - p‖ := by
    rw [abs_mul]
    calc |fderiv ℝ (fun x => (S.gam Ap p x)⁻¹) y (Pi.single k 1)| * |(S.A y *ᵥ zz Ap⁻¹ p y) i|
        ≤ (567 * C₀ * Lam ^ 4 / lam ^ 5) * ((9 * Lam / lam) * ‖y - p‖) :=
          mul_le_mul hinv_d.2 (le_trans (abs_coord_le_norm _ i) hAZ_norm)
            (abs_nonneg _) (by positivity)
      _ = (5103 * C₀ * Lam ^ 5 / lam ^ 6) * ‖y - p‖ := by ring
  have hT2 : |((S.gam Ap p y)⁻¹ - 1) * δik| ≤ (9 * C₀ * Lam / lam ^ 2) * ‖y - p‖ := by
    rw [abs_mul]
    calc |(S.gam Ap p y)⁻¹ - 1| * |δik|
        ≤ ((9 * C₀ * Lam / lam ^ 2) * ‖y - p‖) * 1 :=
          mul_le_mul hinv_close hδ_le (abs_nonneg _) (by positivity)
      _ = (9 * C₀ * Lam / lam ^ 2) * ‖y - p‖ := mul_one _
  have hT3 : |(S.gam Ap p y)⁻¹ * (fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y
      (Pi.single k 1) - δik)| ≤ (12 * C₀ * Lam / lam ^ 2) * ‖y - p‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hgam_pos)]
    calc (S.gam Ap p y)⁻¹ * |fderiv ℝ (fun x => (S.A x *ᵥ zz Ap⁻¹ p x) i) y
          (Pi.single k 1) - δik|
        ≤ (Lam / lam) * ((12 * C₀ / lam) * ‖y - p‖) :=
          mul_le_mul hinv_le hAZ_d.2.2 (abs_nonneg _) (by positivity)
      _ = (12 * C₀ * Lam / lam ^ 2) * ‖y - p‖ := by ring
  have hT123 := abs_add_bound (abs_add_bound hT1 hT2) hT3
  have hsum_le : (5103 * C₀ * Lam ^ 5 / lam ^ 6) * ‖y - p‖ +
      (9 * C₀ * Lam / lam ^ 2) * ‖y - p‖ + (12 * C₀ * Lam / lam ^ 2) * ‖y - p‖ ≤
      K * ‖y - p‖ := by
    have hK_ge : 5103 * C₀ * Lam ^ 5 / lam ^ 6 + 9 * C₀ * Lam / lam ^ 2 +
        12 * C₀ * Lam / lam ^ 2 ≤ K := by
      have h1 : 9 * C₀ * Lam / lam ^ 2 + 12 * C₀ * Lam / lam ^ 2 = 21 * C₀ * Lam / lam ^ 2 := by
        ring
      have h2 : 0 ≤ 36 * C₀ / lam := by positivity
      dsimp only [K]
      linarith
    calc (5103 * C₀ * Lam ^ 5 / lam ^ 6) * ‖y - p‖ +
          (9 * C₀ * Lam / lam ^ 2) * ‖y - p‖ + (12 * C₀ * Lam / lam ^ 2) * ‖y - p‖
        = (5103 * C₀ * Lam ^ 5 / lam ^ 6 + 9 * C₀ * Lam / lam ^ 2 +
            12 * C₀ * Lam / lam ^ 2) * ‖y - p‖ := by ring
      _ ≤ K * ‖y - p‖ := mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _)
  exact le_trans hT123 hsum_le

end YauNodal.Boundary
