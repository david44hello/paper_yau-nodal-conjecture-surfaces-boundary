-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.Model

/-!
# Three balls for a planar solution on a disk
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary

private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma abs_coord_le_norm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

private lemma norm_lt_iff_abs {n : ℕ} {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r) :
    ‖x‖ < r ↔ ∀ i : Fin n, |x i| < r := by
  have h : ‖x‖ < r ↔ ∀ i : Fin n, ‖x i‖ < r := pi_norm_lt_iff hr
  simpa [Real.norm_eq_abs] using h

private lemma norm_le_iff_abs {n : ℕ} {x : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i : Fin n, |x i| ≤ r := by
  have h : ‖x‖ ≤ r ↔ ∀ i : Fin n, ‖x i‖ ≤ r := pi_norm_le_iff_of_nonneg hr
  simpa [Real.norm_eq_abs] using h

private lemma ball_eq_norm_sub_lt {n : ℕ} (p : Fin n → ℝ) (t : ℝ) :
    Metric.ball p t = {y : Fin n → ℝ | ‖y - p‖ < t} := by
  ext y
  simp [Metric.mem_ball, dist_eq_norm]

private lemma succAbove_one_zero : (1 : Fin 3).succAbove (0 : Fin 2) = (0 : Fin 3) := by decide

private lemma succAbove_one_one : (1 : Fin 3).succAbove (1 : Fin 2) = (2 : Fin 3) := by decide

/-! ### Shifted coordinates, domain, matrix, and center -/

private def dshift (y₀ : E2) (y : E3) : E2 := ![y 0, y 2 - 2 + y₀ 1]

private def dU (y₀ : E2) (a : ℝ) : Set E3 := {y | |y 0 - y₀ 0| < a ∧ |y 2 - 2| < a}

private def dpt (y₀ : E2) : E3 := ![y₀ 0, 0, 2]

private def dMat (d : E2 → ℝ) (y₀ : E2) (y : E3) : Mat3 :=
  Matrix.diagonal ![1, d (dshift y₀ y), 1]

private def dAp (d : E2 → ℝ) (y₀ : E2) : Mat3 :=
  Matrix.diagonal ![1, d y₀, 1]

private def dprojCLM : E3 →L[ℝ] E2 where
  toFun y := ![y 0, y 2]
  map_add' x y := by
    ext i
    rcases fin2_cases i with rfl | rfl <;> rfl
  map_smul' c x := by
    ext i
    rcases fin2_cases i with rfl | rfl <;> rfl
  cont := by
    refine continuous_pi fun i => ?_
    rcases fin2_cases i with rfl | rfl
    · exact continuous_apply (0 : Fin 3)
    · exact continuous_apply (2 : Fin 3)

private lemma dshift_eq_add (y₀ : E2) :
    dshift y₀ = fun y : E3 => dprojCLM y + ![0, -2 + y₀ 1] := by
  funext y
  ext i
  rcases fin2_cases i with rfl | rfl
  · change y 0 = y 0 + 0; ring
  · change y 2 - 2 + y₀ 1 = y 2 + (-2 + y₀ 1); ring

private lemma continuous_dshift (y₀ : E2) : Continuous (dshift y₀) := by
  rw [dshift_eq_add]
  exact dprojCLM.continuous.add continuous_const

private lemma hasFDerivAt_dshift (y₀ : E2) (y : E3) :
    HasFDerivAt (dshift y₀) dprojCLM y := by
  rw [dshift_eq_add]
  exact dprojCLM.hasFDerivAt.add_const _

private lemma differentiableAt_dshift (y₀ : E2) (y : E3) :
    DifferentiableAt ℝ (dshift y₀) y :=
  (hasFDerivAt_dshift y₀ y).differentiableAt

private lemma dprojCLM_single_zero :
    dprojCLM (Pi.single (0 : Fin 3) (1 : ℝ)) = Pi.single (0 : Fin 2) 1 := by
  ext i
  rcases fin2_cases i with rfl | rfl <;> simp [dprojCLM, Pi.single_apply]

private lemma dprojCLM_single_one :
    dprojCLM (Pi.single (1 : Fin 3) (1 : ℝ)) = 0 := by
  ext i
  rcases fin2_cases i with rfl | rfl <;> simp [dprojCLM, Pi.single_apply]

private lemma dprojCLM_single_two :
    dprojCLM (Pi.single (2 : Fin 3) (1 : ℝ)) = Pi.single (1 : Fin 2) 1 := by
  ext i
  rcases fin2_cases i with rfl | rfl <;> simp [dprojCLM, Pi.single_apply]

private lemma isOpen_dU (y₀ : E2) (a : ℝ) : IsOpen (dU y₀ a) :=
  (isOpen_lt (((continuous_apply (0 : Fin 3)).sub continuous_const).abs) continuous_const).inter
    (isOpen_lt (((continuous_apply (2 : Fin 3)).sub continuous_const).abs) continuous_const)

private lemma dshift_sub_norm_lt {y₀ : E2} {a : ℝ} (ha : 0 < a) {y : E3} (hy : y ∈ dU y₀ a) :
    ‖dshift y₀ y - y₀‖ < a := by
  rw [norm_lt_iff_abs ha]
  intro i
  rcases fin2_cases i with rfl | rfl
  · exact hy.1
  · change |y 2 - 2 + y₀ 1 - y₀ 1| < a
    have h : y 2 - 2 + y₀ 1 - y₀ 1 = y 2 - 2 := by ring
    rw [h]
    exact hy.2

private lemma dshift_sub_norm_le (y₀ : E2) (y : E3) :
    ‖dshift y₀ y - y₀‖ ≤ ‖y - dpt y₀‖ := by
  rw [norm_le_iff_abs (norm_nonneg _)]
  intro i
  rcases fin2_cases i with rfl | rfl
  · simpa [dshift, dpt] using abs_coord_le_norm (y - dpt y₀) 0
  · have h : (dshift y₀ y - y₀) 1 = (y - dpt y₀) 2 := by
      change y 2 - 2 + y₀ 1 - y₀ 1 = y 2 - 2
      ring
    rw [h]
    exact abs_coord_le_norm (y - dpt y₀) 2

private lemma mem_dU_of_norm_sub_lt {y₀ : E2} {a : ℝ} {y : E3} (hy : ‖y - dpt y₀‖ < a) :
    y ∈ dU y₀ a := by
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (by simpa [dpt] using abs_coord_le_norm (y - dpt y₀) 0) hy
  · exact lt_of_le_of_lt (by simpa [dpt] using abs_coord_le_norm (y - dpt y₀) 2) hy

private lemma quad_diag (u : ℝ) (ξ : E3) :
    ξ ⬝ᵥ (Matrix.diagonal ![1, u, 1] *ᵥ ξ) = ξ 0 ^ 2 + u * ξ 1 ^ 2 + ξ 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  change ξ 0 * (1 * ξ 0) + ξ 1 * (u * ξ 1) + ξ 2 * (1 * ξ 2) = _
  ring

private lemma dot_self_fin3 (ξ : E3) : ξ ⬝ᵥ ξ = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three]
  ring

private lemma mirM_dAp (d : E2 → ℝ) (y₀ : E2) : mirM (dAp d y₀) = dAp d y₀ := by
  unfold mirM dAp
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp

private lemma fderiv_apply_coord {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F y) (v : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ F y v i = fderiv ℝ (fun x => F x i) y v := by
  let P : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcomp : (fun x => F x i) = ⇑P ∘ F := by
    funext x
    simp [P]
  have h : HasFDerivAt (fun x => F x i) (P.comp (fderiv ℝ F y)) y := by
    rw [hcomp]
    exact P.hasFDerivAt.comp y hF.hasFDerivAt
  rw [h.fderiv]
  simp [P]

private lemma hasFDerivAt_exp_k (k : ℝ) (y : E3) :
    HasFDerivAt (fun x : E3 => Real.exp (k * x 1))
      ((Real.exp (k * y 1) * k) • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) : E3 →L[ℝ] ℝ))
      y := by
  let P : E3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  have h1 : HasFDerivAt (fun x : E3 => x 1) P y := by
    have hPe : (fun x : E3 => x 1) = ⇑P := by
      funext x
      simp [P]
    rw [hPe]
    exact P.hasFDerivAt
  have h2 : HasFDerivAt (fun x : E3 => k * x 1) (k • P) y :=
    h1.const_mul k
  have h3 := (Real.hasDerivAt_exp (k * y 1)).comp_hasFDerivAt y h2
  simpa [P, Function.comp_def, smul_smul] using h3

private lemma fderiv_exp_mul_comp_dshift (y₀ : E2) (k : ℝ) {h : E2 → ℝ} {y : E3}
    (hh : DifferentiableAt ℝ h (dshift y₀ y)) (v : E3) :
    DifferentiableAt ℝ (fun x : E3 => Real.exp (k * x 1) * h (dshift y₀ x)) y ∧
      fderiv ℝ (fun x : E3 => Real.exp (k * x 1) * h (dshift y₀ x)) y v =
        Real.exp (k * y 1) * fderiv ℝ h (dshift y₀ y) (dprojCLM v) +
          h (dshift y₀ y) * (Real.exp (k * y 1) * k * v 1) := by
  have h1 := hasFDerivAt_exp_k k y
  have h2 : HasFDerivAt (fun x : E3 => h (dshift y₀ x))
      ((fderiv ℝ h (dshift y₀ y)).comp dprojCLM) y :=
    hh.hasFDerivAt.comp y (hasFDerivAt_dshift y₀ y)
  have h12 : HasFDerivAt (fun x : E3 => Real.exp (k * x 1) * h (dshift y₀ x)) _ y :=
    h1.mul h2
  refine ⟨h12.differentiableAt, ?_⟩
  rw [h12.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-! ### Step 1: The `OneSided` solution on `dU y₀ a` -/

private def diskOneSided (P a : ℝ) (hP : 1 ≤ P) (ha : 0 < a)
    (y₀ : E2) (d c W : E2 → ℝ) (G : E2 → E2) (k : ℝ)
    (hd_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
      (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P)
    (hW_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ W z ∧ (∀ i, fderiv ℝ W z (Pi.single i 1) = G z i) ∧
      DifferentiableAt ℝ G z ∧ dvg2 G z + d z * k ^ 2 * W z = c z * W z) :
    OneSided 0 (dU y₀ a) P⁻¹ P (4 * P) where
  A := dMat d y₀
  v := fun y => Real.exp (k * y 1) * W (dshift y₀ y)
  g := fun y => Real.exp (k * y 1) • ![G (dshift y₀ y) 0, k * W (dshift y₀ y), G (dshift y₀ y) 1]
  c := fun y => c (dshift y₀ y)
  isOpen := isOpen_dU y₀ a
  symm _ _ _ := Matrix.diagonal_transpose _
  lower y hy _ ξ := by
    have hz := dshift_sub_norm_lt ha hy
    have hdl : P⁻¹ ≤ d (dshift y₀ y) := (hd_hyp _ hz).2.1
    have hPinv : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
    rw [dMat, quad_diag, dot_self_fin3]
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  upper y hy _ ξ := by
    have hz := dshift_sub_norm_lt ha hy
    have hdu : d (dshift y₀ y) ≤ P := (hd_hyp _ hz).2.2.1
    rw [dMat, quad_diag, dot_self_fin3]
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  contA i j := by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · simp only [dMat, Matrix.diagonal_apply, ↓reduceIte]; exact continuousOn_const
    · simp [dMat]; exact continuousOn_const
    · simp [dMat]; exact continuousOn_const
    · simp [dMat]; exact continuousOn_const
    · intro y hy
      have hz := dshift_sub_norm_lt ha hy.1
      have hcd : ContinuousAt d (dshift y₀ y) := (hd_hyp _ hz).1.continuousAt
      have hcomp : ContinuousAt (fun x => d (dshift y₀ x)) y :=
        hcd.comp (continuous_dshift y₀).continuousAt
      simpa [dMat] using hcomp.continuousWithinAt
    · simp [dMat]; exact continuousOn_const
    · simp [dMat]; exact continuousOn_const
    · simp [dMat]; exact continuousOn_const
    · simp only [dMat, Matrix.diagonal_apply, ↓reduceIte]; exact continuousOn_const
  diffA y hy _ i j := by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · simp only [dMat, Matrix.diagonal_apply, ↓reduceIte]; exact differentiableAt_const _
    · simp [dMat]
    · simp [dMat]
    · simp [dMat]
    · have hz := dshift_sub_norm_lt ha hy
      have heq : (fun x => dMat d y₀ x 1 1) = fun x => d (dshift y₀ x) := by
        funext x; simp [dMat]
      rw [heq]
      have hcomp : HasFDerivAt (fun x => d (dshift y₀ x))
          ((fderiv ℝ d (dshift y₀ y)).comp dprojCLM) y :=
        (hd_hyp _ hz).1.hasFDerivAt.comp y (hasFDerivAt_dshift y₀ y)
      exact hcomp.differentiableAt
    · simp [dMat]
    · simp [dMat]
    · simp [dMat]
    · simp only [dMat, Matrix.diagonal_apply, ↓reduceIte]; exact differentiableAt_const _
  boundDA y hy _ i j l := by
    have h4P : 0 ≤ 4 * P := by linarith
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · simp only [dMat, Matrix.diagonal_apply, ↓reduceIte]
      change |fderiv ℝ (fun _ : E3 => (1 : ℝ)) y (Pi.single l 1)| ≤ 4 * P
      simp [fderiv_const, h4P]
    · simp [dMat, h4P]
    · simp [dMat, h4P]
    · simp [dMat, h4P]
    · have hz := dshift_sub_norm_lt ha hy
      have hdd := (hd_hyp _ hz).1
      have hbd := (hd_hyp _ hz).2.2.2.1
      have hfd : fderiv ℝ (fun x => dMat d y₀ x 1 1) y (Pi.single l 1) =
          fderiv ℝ d (dshift y₀ y) (dprojCLM (Pi.single l 1)) := by
        have hcomp : HasFDerivAt (fun x => d (dshift y₀ x))
            ((fderiv ℝ d (dshift y₀ y)).comp dprojCLM) y :=
          hdd.hasFDerivAt.comp y (hasFDerivAt_dshift y₀ y)
        have heq : (fun x => dMat d y₀ x 1 1) = fun x => d (dshift y₀ x) := by
          funext x; simp [dMat]
        rw [heq, hcomp.fderiv]
        rfl
      rw [hfd]
      rcases fin3_cases l with rfl | rfl | rfl
      · rw [dprojCLM_single_zero]; linarith [hbd 0]
      · rw [dprojCLM_single_one, map_zero, abs_zero]; linarith
      · rw [dprojCLM_single_two]; linarith [hbd 1]
    · simp [dMat, h4P]
    · simp [dMat, h4P]
    · simp [dMat, h4P]
    · simp only [dMat, Matrix.diagonal_apply, ↓reduceIte]
      change |fderiv ℝ (fun _ : E3 => (1 : ℝ)) y (Pi.single l 1)| ≤ 4 * P
      simp [fderiv_const, h4P]
  contv y hy := by
    have hz := dshift_sub_norm_lt ha hy.1
    have hcexp : ContinuousAt (fun x : E3 => Real.exp (k * x 1)) y :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply (1 : Fin 3)))).continuousAt
    have hcW : ContinuousAt (fun x : E3 => W (dshift y₀ x)) y :=
      (hW_hyp _ hz).1.continuousAt.comp (continuous_dshift y₀).continuousAt
    exact (hcexp.mul hcW).continuousWithinAt
  contg y hy := by
    have hz := dshift_sub_norm_lt ha hy.1
    have hcexp : ContinuousAt (fun x : E3 => Real.exp (k * x 1)) y :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply (1 : Fin 3)))).continuousAt
    have hcW : ContinuousAt (fun x : E3 => W (dshift y₀ x)) y :=
      (hW_hyp _ hz).1.continuousAt.comp (continuous_dshift y₀).continuousAt
    have hcG : ContinuousAt (fun x : E3 => G (dshift y₀ x)) y :=
      (hW_hyp _ hz).2.2.1.continuousAt.comp (continuous_dshift y₀).continuousAt
    have hcvec : ContinuousAt (fun x : E3 =>
        ![G (dshift y₀ x) 0, k * W (dshift y₀ x), G (dshift y₀ x) 1]) y := by
      rw [continuousAt_pi]
      intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · exact (continuous_apply (0 : Fin 2)).continuousAt.comp hcG
      · exact continuousAt_const.mul hcW
      · exact (continuous_apply (1 : Fin 2)).continuousAt.comp hcG
    exact (hcexp.smul hcvec).continuousWithinAt
  gradv y hy _ := by
    have hz := dshift_sub_norm_lt ha hy
    have hW := (hW_hyp _ hz).1
    have hWg := (hW_hyp _ hz).2.1
    refine ⟨(fderiv_exp_mul_comp_dshift y₀ k hW 0).1, fun i => ?_⟩
    rw [(fderiv_exp_mul_comp_dshift y₀ k hW (Pi.single i 1)).2]
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [dprojCLM_single_zero, hWg 0]
      have h1 : (Pi.single (0 : Fin 3) (1 : ℝ) : E3) 1 = 0 := by simp [Pi.single_apply]
      rw [h1]
      change Real.exp (k * y 1) * G (dshift y₀ y) 0 + _ = Real.exp (k * y 1) * G (dshift y₀ y) 0
      ring
    · rw [dprojCLM_single_one, map_zero]
      have h1 : (Pi.single (1 : Fin 3) (1 : ℝ) : E3) 1 = 1 := by simp [Pi.single_apply]
      rw [h1]
      change _ = Real.exp (k * y 1) * (k * W (dshift y₀ y))
      ring
    · rw [dprojCLM_single_two, hWg 1]
      have h1 : (Pi.single (2 : Fin 3) (1 : ℝ) : E3) 1 = 0 := by simp [Pi.single_apply]
      rw [h1]
      change Real.exp (k * y 1) * G (dshift y₀ y) 1 + _ = Real.exp (k * y 1) * G (dshift y₀ y) 1
      ring
  diffg y hy _ := by
    have hz := dshift_sub_norm_lt ha hy
    have hW := (hW_hyp _ hz).1
    have hG := (hW_hyp _ hz).2.2.1
    rw [differentiableAt_pi]
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact (fderiv_exp_mul_comp_dshift y₀ k (differentiableAt_pi.mp hG 0) 0).1
    · exact (fderiv_exp_mul_comp_dshift y₀ k (hW.const_mul k) 0).1
    · exact (fderiv_exp_mul_comp_dshift y₀ k (differentiableAt_pi.mp hG 1) 0).1
  eqn y hy _ := by
    have hz := dshift_sub_norm_lt ha hy
    have hd_z := (hd_hyp _ hz).1
    have hW_z := (hW_hyp _ hz).1
    have hG_z := (hW_hyp _ hz).2.2.1
    have h_pde := (hW_hyp _ hz).2.2.2
    let F : E3 → E3 := fun x =>
      dMat d y₀ x *ᵥ
        (Real.exp (k * x 1) • ![G (dshift y₀ x) 0, k * W (dshift y₀ x), G (dshift y₀ x) 1])
    have hF0 : (fun x => F x 0) = fun x => Real.exp (k * x 1) * G (dshift y₀ x) 0 := by
      funext x
      simp [F, dMat, Matrix.mulVec_diagonal]
    have hF1 : (fun x => F x 1) =
        fun x => Real.exp (k * x 1) * (d (dshift y₀ x) * (k * W (dshift y₀ x))) := by
      funext x
      simp only [F, dMat, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      change d (dshift y₀ x) * (Real.exp (k * x 1) * (k * W (dshift y₀ x))) = _
      ring
    have hF2 : (fun x => F x 2) = fun x => Real.exp (k * x 1) * G (dshift y₀ x) 1 := by
      funext x
      simp [F, dMat, Matrix.mulVec_diagonal]
    have hh0 : DifferentiableAt ℝ (fun w => G w 0) (dshift y₀ y) := differentiableAt_pi.mp hG_z 0
    have hh1 : DifferentiableAt ℝ (fun w => d w * (k * W w)) (dshift y₀ y) :=
      hd_z.mul (hW_z.const_mul k)
    have hh2 : DifferentiableAt ℝ (fun w => G w 1) (dshift y₀ y) := differentiableAt_pi.mp hG_z 1
    have hdF0 : DifferentiableAt ℝ (fun x => F x 0) y := by
      rw [hF0]; exact (fderiv_exp_mul_comp_dshift y₀ k hh0 0).1
    have hdF1 : DifferentiableAt ℝ (fun x => F x 1) y := by
      rw [hF1]; exact (fderiv_exp_mul_comp_dshift y₀ k hh1 0).1
    have hdF2 : DifferentiableAt ℝ (fun x => F x 2) y := by
      rw [hF2]; exact (fderiv_exp_mul_comp_dshift y₀ k hh2 0).1
    have hF_diff : DifferentiableAt ℝ F y := by
      rw [differentiableAt_pi]
      intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · exact hdF0
      · exact hdF1
      · exact hdF2
    have hf0 : fderiv ℝ (fun x => F x 0) y (Pi.single 0 1) =
        Real.exp (k * y 1) * fderiv ℝ G (dshift y₀ y) (Pi.single 0 1) 0 := by
      rw [hF0, (fderiv_exp_mul_comp_dshift y₀ k hh0 (Pi.single 0 1)).2, dprojCLM_single_zero,
        ← fderiv_apply_coord hG_z _ 0]
      have h1 : (Pi.single (0 : Fin 3) (1 : ℝ) : E3) 1 = 0 := by simp [Pi.single_apply]
      rw [h1]; ring
    have hf1 : fderiv ℝ (fun x => F x 1) y (Pi.single 1 1) =
        Real.exp (k * y 1) * (d (dshift y₀ y) * k ^ 2 * W (dshift y₀ y)) := by
      rw [hF1, (fderiv_exp_mul_comp_dshift y₀ k hh1 (Pi.single 1 1)).2, dprojCLM_single_one,
        map_zero]
      have h1 : (Pi.single (1 : Fin 3) (1 : ℝ) : E3) 1 = 1 := by simp [Pi.single_apply]
      rw [h1]; ring
    have hf2 : fderiv ℝ (fun x => F x 2) y (Pi.single 2 1) =
        Real.exp (k * y 1) * fderiv ℝ G (dshift y₀ y) (Pi.single 1 1) 1 := by
      rw [hF2, (fderiv_exp_mul_comp_dshift y₀ k hh2 (Pi.single 2 1)).2, dprojCLM_single_two,
        ← fderiv_apply_coord hG_z _ 1]
      have h1 : (Pi.single (2 : Fin 3) (1 : ℝ) : E3) 1 = 0 := by simp [Pi.single_apply]
      rw [h1]; ring
    change dvg F y = c (dshift y₀ y) * (Real.exp (k * y 1) * W (dshift y₀ y))
    unfold dvg
    rw [Fin.sum_univ_three, fderiv_apply_coord hF_diff _ 0, fderiv_apply_coord hF_diff _ 1,
      fderiv_apply_coord hF_diff _ 2, hf0, hf1, hf2]
    have hdvg2 : dvg2 G (dshift y₀ y) =
        fderiv ℝ G (dshift y₀ y) (Pi.single 0 1) 0 + fderiv ℝ G (dshift y₀ y) (Pi.single 1 1) 1 := by
      unfold dvg2; rw [Fin.sum_univ_two]
    calc Real.exp (k * y 1) * fderiv ℝ G (dshift y₀ y) (Pi.single 0 1) 0 +
          Real.exp (k * y 1) * (d (dshift y₀ y) * k ^ 2 * W (dshift y₀ y)) +
          Real.exp (k * y 1) * fderiv ℝ G (dshift y₀ y) (Pi.single 1 1) 1
        = Real.exp (k * y 1) * (dvg2 G (dshift y₀ y) + d (dshift y₀ y) * k ^ 2 * W (dshift y₀ y)) := by
            rw [hdvg2]; ring
      _ = Real.exp (k * y 1) * (c (dshift y₀ y) * W (dshift y₀ y)) := by rw [h_pde]
      _ = c (dshift y₀ y) * (Real.exp (k * y 1) * W (dshift y₀ y)) := by ring
  boundc y hy _ := by
    have hz := dshift_sub_norm_lt ha hy
    linarith [(hd_hyp _ hz).2.2.2.2]

/-! ### Step 2 & 3: Boundary condition and centers -/

private lemma onPlane_not_mem_dU (y₀ : E2) {a : ℝ} (ha1 : a ≤ 1) (z : Fin 2 → ℝ) :
    onPlane 0 z ∉ dU y₀ a := by
  intro hz
  have h2 : |(0 : ℝ) - 2| < a := hz.2
  norm_num at h2
  linarith

private lemma disk_bc (P a : ℝ) (hP : 1 ≤ P) (ha : 0 < a) (ha1 : a ≤ 1)
    (y₀ : E2) (d c W : E2 → ℝ) (G : E2 → E2) (k : ℝ)
    (hd_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
      (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P)
    (hW_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ W z ∧ (∀ i, fderiv ℝ W z (Pi.single i 1) = G z i) ∧
      DifferentiableAt ℝ G z ∧ dvg2 G z + d z * k ^ 2 * W z = c z * W z) :
    BoundaryCondition (diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp) 0 (fun _ => P⁻¹) True where
  block z hz := absurd hz (onPlane_not_mem_dU y₀ ha1 z)
  tangential z hz := absurd hz (onPlane_not_mem_dU y₀ ha1 z)
  alpha_nonneg := le_rfl
  weight_lower z hz := absurd hz (onPlane_not_mem_dU y₀ ha1 z)
  weight_upper z hz := absurd hz (onPlane_not_mem_dU y₀ ha1 z)
  weight_lip z _ hz := absurd hz (onPlane_not_mem_dU y₀ ha1 z)
  dirichlet _ z hz := absurd hz (onPlane_not_mem_dU y₀ ha1 z)
  robin h := absurd trivial h

private lemma disk_lip_d {P a : ℝ} (hP : 1 ≤ P) {y₀ : E2} {d c : E2 → ℝ}
    (hd_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
      (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P)
    {z : E2} (hz : ‖z - y₀‖ < a) :
    |d z - d y₀| ≤ 2 * P * ‖z - y₀‖ := by
  let φ : ℝ → ℝ := fun t => d (y₀ + t • (z - y₀))
  let φ' : ℝ → ℝ := fun t => fderiv ℝ d (y₀ + t • (z - y₀)) (z - y₀)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ‖(y₀ + t • (z - y₀)) - y₀‖ < a := by
    intro t ht
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖z - y₀‖ ≤ 1 * ‖z - y₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖z - y₀‖ := one_mul _
      _ < a := hz
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hγ : HasDerivAt (fun s : ℝ => y₀ + s • (z - y₀)) (z - y₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - y₀)).const_add y₀
    have hdw := (hd_hyp _ (hmem t ht)).1
    simpa [φ, φ', Function.comp_def] using hdw.hasFDerivAt.comp_hasDerivAt t hγ
  have hcont : ContinuousOn φ (Icc 0 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hcont
    (fun t ht => hderiv t (Ioo_subset_Icc_self ht))
  have hφ0 : φ 0 = d y₀ := by simp [φ]
  have hφ1 : φ 1 = d z := by simp [φ]
  have hdiff : d z - d y₀ = φ' ξ := by
    rw [hφ0, hφ1, sub_zero, div_one] at hslope
    exact hslope.symm
  rw [hdiff]
  let w : E2 := y₀ + ξ • (z - y₀)
  have hdecomp : z - y₀ =
      (z 0 - y₀ 0) • Pi.single (0 : Fin 2) (1 : ℝ) +
        (z 1 - y₀ 1) • Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    rcases fin2_cases i with rfl | rfl <;> simp [Pi.single_apply]
  have hbd := (hd_hyp _ (hmem ξ (Ioo_subset_Icc_self hξ))).2.2.2.1
  have hval : φ' ξ = (z 0 - y₀ 0) * fderiv ℝ d w (Pi.single 0 1) +
      (z 1 - y₀ 1) * fderiv ℝ d w (Pi.single 1 1) := by
    change fderiv ℝ d w (z - y₀) = _
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hval]
  have h0 : |(z 0 - y₀ 0) * fderiv ℝ d w (Pi.single 0 1)| ≤ P * ‖z - y₀‖ := by
    rw [abs_mul]
    calc |z 0 - y₀ 0| * |fderiv ℝ d w (Pi.single 0 1)|
        ≤ ‖z - y₀‖ * P := mul_le_mul (abs_coord_le_norm (z - y₀) 0) (hbd 0)
            (abs_nonneg _) (norm_nonneg _)
      _ = P * ‖z - y₀‖ := mul_comm _ _
  have h1 : |(z 1 - y₀ 1) * fderiv ℝ d w (Pi.single 1 1)| ≤ P * ‖z - y₀‖ := by
    rw [abs_mul]
    calc |z 1 - y₀ 1| * |fderiv ℝ d w (Pi.single 1 1)|
        ≤ ‖z - y₀‖ * P := mul_le_mul (abs_coord_le_norm (z - y₀) 1) (hbd 1)
            (abs_nonneg _) (norm_nonneg _)
      _ = P * ‖z - y₀‖ := mul_comm _ _
  calc |(z 0 - y₀ 0) * fderiv ℝ d w (Pi.single 0 1) +
        (z 1 - y₀ 1) * fderiv ℝ d w (Pi.single 1 1)|
      ≤ |(z 0 - y₀ 0) * fderiv ℝ d w (Pi.single 0 1)| +
        |(z 1 - y₀ 1) * fderiv ℝ d w (Pi.single 1 1)| := abs_add_le _ _
    _ ≤ P * ‖z - y₀‖ + P * ‖z - y₀‖ := add_le_add h0 h1
    _ = 2 * P * ‖z - y₀‖ := by ring

private lemma disk_center_p (P a : ℝ) (hP : 1 ≤ P) (ha : 0 < a)
    (y₀ : E2) (d c W : E2 → ℝ) (G : E2 → E2) (k : ℝ)
    (hd_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
      (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P)
    (hW_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ W z ∧ (∀ i, fderiv ℝ W z (Pi.single i 1) = G z i) ∧
      DifferentiableAt ℝ G z ∧ dvg2 G z + d z * k ^ 2 * W z = c z * W z) :
    Center (diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp) (dpt y₀) (dAp d y₀) := by
  have hy0 : ‖y₀ - y₀‖ < a := by simpa using ha
  have hdl : P⁻¹ ≤ d y₀ := (hd_hyp y₀ hy0).2.1
  have hdu : d y₀ ≤ P := (hd_hyp y₀ hy0).2.2.1
  have hPinv : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
  refine ⟨Matrix.diagonal_transpose _, ?_, ?_, ?_⟩
  · intro ξ
    rw [dAp, quad_diag, dot_self_fin3]
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  · intro ξ
    rw [dAp, quad_diag, dot_self_fin3]
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  · intro y hy _ i j
    have hnonneg : 0 ≤ 4 * P * ‖y - dpt y₀‖ := by positivity
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · simp [diskOneSided, dMat, dAp, hnonneg]
    · simp [diskOneSided, dMat, dAp, hnonneg]
    · simp [diskOneSided, dMat, dAp, hnonneg]
    · simp [diskOneSided, dMat, dAp, hnonneg]
    · change |d (dshift y₀ y) - d y₀| ≤ 4 * P * ‖y - dpt y₀‖
      have hz := dshift_sub_norm_lt ha hy
      have hlip := disk_lip_d hP hd_hyp hz
      have hle := dshift_sub_norm_le y₀ y
      nlinarith [norm_nonneg (y - dpt y₀)]
    · simp [diskOneSided, dMat, dAp, hnonneg]
    · simp [diskOneSided, dMat, dAp, hnonneg]
    · simp [diskOneSided, dMat, dAp, hnonneg]
    · simp [diskOneSided, dMat, dAp, hnonneg]

private lemma disk_center_mir (P a : ℝ) (hP : 1 ≤ P) (ha : 0 < a)
    (y₀ : E2) (d c W : E2 → ℝ) (G : E2 → E2) (k : ℝ)
    (hd_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
      (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P)
    (hW_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ W z ∧ (∀ i, fderiv ℝ W z (Pi.single i 1) = G z i) ∧
      DifferentiableAt ℝ G z ∧ dvg2 G z + d z * k ^ 2 * W z = c z * W z) :
    Center (diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp) (mir (dpt y₀)) (mirM (dAp d y₀)) := by
  have hc := disk_center_p P a hP ha y₀ d c W G k hd_hyp hW_hyp
  rw [mirM_dAp]
  refine ⟨hc.symm, hc.lower, hc.upper, ?_⟩
  intro y hy hy2 i j
  have hnonneg : 0 ≤ 4 * P * ‖y - mir (dpt y₀)‖ := by positivity
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · simp [diskOneSided, dMat, dAp, hnonneg]
  · simp [diskOneSided, dMat, dAp, hnonneg]
  · simp [diskOneSided, dMat, dAp, hnonneg]
  · simp [diskOneSided, dMat, dAp, hnonneg]
  · change |d (dshift y₀ y) - d y₀| ≤ 4 * P * ‖y - mir (dpt y₀)‖
    have hz := dshift_sub_norm_lt ha hy
    have hy0 : ‖y₀ - y₀‖ < a := by simpa using ha
    have hPinv : 0 < P⁻¹ := inv_pos.mpr (by linarith)
    have hdl1 : P⁻¹ ≤ d (dshift y₀ y) := (hd_hyp _ hz).2.1
    have hdu1 : d (dshift y₀ y) ≤ P := (hd_hyp _ hz).2.2.1
    have hdl0 : P⁻¹ ≤ d y₀ := (hd_hyp y₀ hy0).2.1
    have hdu0 : d y₀ ≤ P := (hd_hyp y₀ hy0).2.2.1
    have habs : |d (dshift y₀ y) - d y₀| ≤ 2 * P :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm : 2 ≤ ‖y - mir (dpt y₀)‖ := by
      have hcoord : (y - mir (dpt y₀)) 2 = y 2 + 2 := by
        change y 2 - -(2 : ℝ) = y 2 + 2; ring
      have hle := abs_coord_le_norm (y - mir (dpt y₀)) 2
      rw [hcoord, abs_of_nonneg (by linarith)] at hle
      linarith
    nlinarith
  · simp [diskOneSided, dMat, dAp, hnonneg]
  · simp [diskOneSided, dMat, dAp, hnonneg]
  · simp [diskOneSided, dMat, dAp, hnonneg]
  · simp [diskOneSided, dMat, dAp, hnonneg]

/-! ### Step 4: Continuity, support conditions, and `hh = H` -/

private lemma continuous_mulVec_mat (M : Mat3) : Continuous (fun x : E3 => M *ᵥ x) := by
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma continuous_dotProduct {f g : E3 → E3} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => f y ⬝ᵥ g y) := by
  simp only [dotProduct]
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

private lemma continuous_zz (M : Mat3) (p : E3) : Continuous (zz M p) :=
  (continuous_mulVec_mat M).comp (continuous_id.sub continuous_const)

private lemma continuous_rho (M : Mat3) (p : E3) : Continuous (rho M p) :=
  continuous_dotProduct (continuous_id.sub continuous_const) (continuous_zz M p)

private lemma continuous_wt (M : Mat3) (p : E3) (r : ℝ) : Continuous (wt M p r) :=
  (continuous_const.sub (continuous_rho M p)).max continuous_const

private lemma restrict_diff_singleton (s : Set E3) (p : E3) :
    volume.restrict (s \ {p}) = volume.restrict s := by
  refine Measure.restrict_congr_set ?_
  change ∀ᵐ y ∂(volume : Measure E3), (y ∈ s \ {p}) = (y ∈ s)
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) (measure_singleton p)
  change y = p
  by_contra hne
  apply hy
  exact propext ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩

private lemma disk_support_and_hh
    {P a K₁ r₁' : ℝ} (hP : 1 ≤ P) (ha : 0 < a) (ha1 : a ≤ 1) (hK₁ : 1 ≤ K₁)
    (hr₁'_pos : 0 < r₁') (hr₁'_le : r₁' ≤ a / (8 * K₁))
    (y₀ : E2) (d c W : E2 → ℝ) (G : E2 → E2) (k : ℝ)
    (hd_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
      (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P)
    (hW_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ W z ∧ (∀ i, fderiv ℝ W z (Pi.single i 1) = G z i) ∧
      DifferentiableAt ℝ G z ∧ dvg2 G z + d z * k ^ 2 * W z = c z * W z)
    (hrho_p : ∀ y, ‖y - dpt y₀‖ ^ 2 ≤ K₁ * rho (dAp d y₀)⁻¹ (dpt y₀) y)
    (hrho_mir : ∀ y, ‖y - mir (dpt y₀)‖ ^ 2 ≤ K₁ * rho (mirM (dAp d y₀))⁻¹ (mir (dpt y₀)) y) :
    let S := diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp
    (∀ y, rho (dAp d y₀)⁻¹ (dpt y₀) y ≤ r₁' ^ 2 → 0 ≤ y 2 → y ∈ dU y₀ a) ∧
    (∀ y, rho (mirM (dAp d y₀))⁻¹ (mir (dpt y₀)) y ≤ r₁' ^ 2 → 0 ≤ y 2 → y ∈ dU y₀ a) ∧
    (∀ r, 0 < r → r ≤ r₁' → S.hh (dAp d y₀) (dpt y₀) r = S.H (dAp d y₀) (dpt y₀) r) := by
  have hKr₁' : K₁ * r₁' ≤ a / 8 := by
    have h1 : K₁ * r₁' ≤ K₁ * (a / (8 * K₁)) := mul_le_mul_of_nonneg_left hr₁'_le (by linarith)
    have h2 : K₁ * (a / (8 * K₁)) = a / 8 := by
      have hK₁_ne : K₁ ≠ 0 := by linarith
      field_simp <;> ring
    linarith
  have hmir_false : ∀ y : E3, rho (mirM (dAp d y₀))⁻¹ (mir (dpt y₀)) y ≤ r₁' ^ 2 → 0 ≤ y 2 → False := by
    intro y hrho hy2
    have hsq : ‖y - mir (dpt y₀)‖ ^ 2 ≤ (K₁ * r₁') ^ 2 := by
      have h1 : K₁ * rho (mirM (dAp d y₀))⁻¹ (mir (dpt y₀)) y ≤ K₁ * r₁' ^ 2 :=
        mul_le_mul_of_nonneg_left hrho (by linarith)
      have h2 : K₁ * r₁' ^ 2 ≤ K₁ ^ 2 * r₁' ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg r₁')
      nlinarith [hrho_mir y]
    have hnorm_le : ‖y - mir (dpt y₀)‖ ≤ K₁ * r₁' := by
      nlinarith [norm_nonneg (y - mir (dpt y₀)), mul_nonneg (show 0 ≤ K₁ by linarith) hr₁'_pos.le]
    have hnorm_ge : 2 ≤ ‖y - mir (dpt y₀)‖ := by
      have hcoord : (y - mir (dpt y₀)) 2 = y 2 + 2 := by
        change y 2 - -(2 : ℝ) = y 2 + 2; ring
      have hle := abs_coord_le_norm (y - mir (dpt y₀)) 2
      rw [hcoord, abs_of_nonneg (by linarith)] at hle
      linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro y hrho _
    have hsq : ‖y - dpt y₀‖ ^ 2 ≤ (K₁ * r₁') ^ 2 := by
      have h1 : K₁ * rho (dAp d y₀)⁻¹ (dpt y₀) y ≤ K₁ * r₁' ^ 2 :=
        mul_le_mul_of_nonneg_left hrho (by linarith)
      have h2 : K₁ * r₁' ^ 2 ≤ K₁ ^ 2 * r₁' ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg r₁')
      nlinarith [hrho_p y]
    have hnorm_le : ‖y - dpt y₀‖ ≤ K₁ * r₁' := by
      nlinarith [norm_nonneg (y - dpt y₀), mul_nonneg (show 0 ≤ K₁ by linarith) hr₁'_pos.le]
    exact mem_dU_of_norm_sub_lt (by linarith)
  · intro y hrho hy2
    exact False.elim (hmir_false y hrho hy2)
  · intro r hr hrr₁'
    unfold OneSided.hh
    have hHmir : (diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp).H
        (mirM (dAp d y₀)) (mir (dpt y₀)) r = 0 := by
      unfold OneSided.H
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hgt : r ^ 2 < rho (mirM (dAp d y₀))⁻¹ (mir (dpt y₀)) y := by
        by_contra hle
        push_neg at hle
        have hle' : rho (mirM (dAp d y₀))⁻¹ (mir (dpt y₀)) y ≤ r₁' ^ 2 := by
          have : r ^ 2 ≤ r₁' ^ 2 := by nlinarith
          linarith
        exact hmir_false y hle' hy.le
      have hwt : wt (mirM (dAp d y₀))⁻¹ (mir (dpt y₀)) r y = 0 := by
        unfold wt
        exact max_eq_right (by linarith)
      simp [hwt]
    rw [hHmir, add_zero]

/-! ### Step 5: Comparison of `H(r)` with the planar integral `I(t)` -/

private lemma integral_v_sq_factor (y₀ : E2) (W : E2 → ℝ) (k t : ℝ) (ht : 0 < t) :
    (∫ y in {y : E3 | ‖y - dpt y₀‖ < t}, (Real.exp (k * y 1) * W (dshift y₀ y)) ^ 2) =
      (∫ τ in Ioo (-t) t, Real.exp (2 * k * τ)) *
        ∫ z in {z : E2 | ‖z - y₀‖ < t}, W z ^ 2 := by
  let e : E3 ≃ᵐ ℝ × E2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (1 : Fin 3)
  let shift2 : E2 := ![0, -2 + y₀ 1]
  let f₁ : ℝ → ℝ := (Ioo (-t) t).indicator (fun τ => Real.exp (2 * k * τ))
  let f₂ : E2 → ℝ := fun w => ({z : E2 | ‖z - y₀‖ < t}).indicator (fun z => W z ^ 2) (w + shift2)
  have hS3 : MeasurableSet {y : E3 | ‖y - dpt y₀‖ < t} :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hS2 : MeasurableSet {z : E2 | ‖z - y₀‖ < t} :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have he_shift : ∀ y : E3, (e y).2 + shift2 = dshift y₀ y := by
    intro y
    ext i
    rcases fin2_cases i with rfl | rfl
    · change y ((1 : Fin 3).succAbove (0 : Fin 2)) + 0 = y 0
      rw [succAbove_one_zero, add_zero]
    · change y ((1 : Fin 3).succAbove (1 : Fin 2)) + (-2 + y₀ 1) = y 2 - 2 + y₀ 1
      rw [succAbove_one_one]; ring
  have hmem_iff : ∀ y : E3, ‖y - dpt y₀‖ < t ↔
      (e y).1 ∈ Ioo (-t) t ∧ (e y).2 + shift2 ∈ {z : E2 | ‖z - y₀‖ < t} := by
    intro y
    rw [he_shift y, norm_lt_iff_abs ht, mem_setOf_eq, norm_lt_iff_abs ht]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h1 : |y 1| < t := by simpa [dpt] using h 1
        exact abs_lt.mp h1
      · intro i
        rcases fin2_cases i with rfl | rfl
        · simpa [dshift, dpt] using h 0
        · have h2 := h 2
          change |y 2 - 2 + y₀ 1 - y₀ 1| < t
          have heq : y 2 - 2 + y₀ 1 - y₀ 1 = y 2 - 2 := by ring
          rw [heq]
          simpa [dpt] using h2
    · rintro ⟨h1, h2⟩ i
      rcases fin3_cases i with rfl | rfl | rfl
      · simpa [dshift, dpt] using h2 0
      · change |y 1 - 0| < t
        rw [sub_zero]
        exact abs_lt.mpr h1
      · have h2' := h2 1
        change |y 2 - 2| < t
        have heq : (dshift y₀ y - y₀) 1 = y 2 - 2 := by
          change y 2 - 2 + y₀ 1 - y₀ 1 = y 2 - 2; ring
        rw [← heq]
        exact h2'
  have hind_eq : ∀ y : E3,
      ({y : E3 | ‖y - dpt y₀‖ < t}).indicator
        (fun y => (Real.exp (k * y 1) * W (dshift y₀ y)) ^ 2) y =
      f₁ (e y).1 * f₂ (e y).2 := by
    intro y
    by_cases hy : y ∈ {y : E3 | ‖y - dpt y₀‖ < t}
    · have h12 := (hmem_iff y).mp hy
      rw [indicator_of_mem hy]
      dsimp only [f₁, f₂]
      rw [indicator_of_mem h12.1, indicator_of_mem h12.2, he_shift y]
      change (Real.exp (k * y 1) * W (dshift y₀ y)) ^ 2 = Real.exp (2 * k * y 1) * W (dshift y₀ y) ^ 2
      rw [mul_pow, sq (Real.exp (k * y 1)), ← Real.exp_add]
      ring_nf
    · rw [indicator_of_notMem hy]
      have hnot : ¬ ((e y).1 ∈ Ioo (-t) t ∧ (e y).2 + shift2 ∈ {z : E2 | ‖z - y₀‖ < t}) :=
        fun h => hy ((hmem_iff y).mpr h)
      by_cases h1 : (e y).1 ∈ Ioo (-t) t
      · have h2 : (e y).2 + shift2 ∉ {z : E2 | ‖z - y₀‖ < t} := fun h2 => hnot ⟨h1, h2⟩
        dsimp only [f₁, f₂]
        rw [indicator_of_notMem h2, mul_zero]
      · dsimp only [f₁, f₂]
        rw [indicator_of_notMem h1, zero_mul]
  have he : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) (1 : Fin 3)
  rw [← integral_indicator hS3]
  have h1 : (∫ y : E3, ({y : E3 | ‖y - dpt y₀‖ < t}).indicator
      (fun y => (Real.exp (k * y 1) * W (dshift y₀ y)) ^ 2) y) =
      ∫ y : E3, f₁ (e y).1 * f₂ (e y).2 := by
    congr 1; funext y; exact hind_eq y
  rw [h1]
  have hcomp : (∫ y : E3, f₁ (e y).1 * f₂ (e y).2) = ∫ q : ℝ × E2, f₁ q.1 * f₂ q.2 := by
    symm
    rw [← he.map_eq, e.measurableEmbedding.integral_map]
  rw [hcomp]
  have hprod : (∫ q : ℝ × E2, f₁ q.1 * f₂ q.2) = (∫ τ : ℝ, f₁ τ) * ∫ w : E2, f₂ w :=
    integral_prod_mul f₁ f₂
  rw [hprod]
  have hf1 : (∫ τ : ℝ, f₁ τ) = ∫ τ in Ioo (-t) t, Real.exp (2 * k * τ) :=
    integral_indicator measurableSet_Ioo
  have hf2 : (∫ w : E2, f₂ w) = ∫ z in {z : E2 | ‖z - y₀‖ < t}, W z ^ 2 := by
    dsimp only [f₂]
    rw [integral_add_right_eq_self
      (fun z : E2 => ({z : E2 | ‖z - y₀‖ < t}).indicator (fun z => W z ^ 2) z) shift2]
    exact integral_indicator hS2
  rw [hf1, hf2]

private lemma integral_exp_Ioo_bounds {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t) :
    2 * t * Real.exp (-2 * k * t) ≤ (∫ τ in Ioo (-t) t, Real.exp (2 * k * τ)) ∧
      (∫ τ in Ioo (-t) t, Real.exp (2 * k * τ)) ≤ 2 * t * Real.exp (2 * k * t) := by
  have hvol : (volume (Ioo (-t) t)).toReal = 2 * t := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hconst : ∀ c : ℝ, (∫ _ in Ioo (-t) t, c) = 2 * t * c := by
    intro c
    rw [setIntegral_const, smul_eq_mul]
    change (volume (Ioo (-t) t)).toReal * c = 2 * t * c
    rw [hvol]
  have hint_const : ∀ c : ℝ, IntegrableOn (fun _ : ℝ => c) (Ioo (-t) t) := fun c =>
    (ContinuousOn.integrableOn_compact isCompact_Icc continuousOn_const).mono_set Ioo_subset_Icc_self
  have hcont : Continuous (fun τ : ℝ => Real.exp (2 * k * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint : IntegrableOn (fun τ : ℝ => Real.exp (2 * k * τ)) (Ioo (-t) t) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc hcont.continuousOn).mono_set Ioo_subset_Icc_self
  refine ⟨?_, ?_⟩
  · calc 2 * t * Real.exp (-2 * k * t)
        = ∫ _ in Ioo (-t) t, Real.exp (-2 * k * t) := (hconst _).symm
      _ ≤ ∫ τ in Ioo (-t) t, Real.exp (2 * k * τ) :=
          setIntegral_mono_on (hint_const _) hint measurableSet_Ioo fun τ hτ =>
            Real.exp_le_exp.mpr (by nlinarith [hτ.1, hk])
  · calc (∫ τ in Ioo (-t) t, Real.exp (2 * k * τ))
        ≤ ∫ _ in Ioo (-t) t, Real.exp (2 * k * t) :=
          setIntegral_mono_on hint (hint_const _) measurableSet_Ioo fun τ hτ =>
            Real.exp_le_exp.mpr (by nlinarith [hτ.2, hk])
      _ = 2 * t * Real.exp (2 * k * t) := hconst _

private lemma continuousAt_gam_disk
    {P a K₁ : ℝ} (hP : 1 ≤ P) (ha : 0 < a) (hK₁ : 1 ≤ K₁)
    (y₀ : E2) (d c W : E2 → ℝ) (G : E2 → E2) (k : ℝ)
    (hd_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
      (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P)
    (hW_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ W z ∧ (∀ i, fderiv ℝ W z (Pi.single i 1) = G z i) ∧
      DifferentiableAt ℝ G z ∧ dvg2 G z + d z * k ^ 2 * W z = c z * W z)
    (hrho_low : ∀ y, ‖y - dpt y₀‖ ^ 2 ≤ K₁ * rho (dAp d y₀)⁻¹ (dpt y₀) y)
    {y : E3} (hyU : y ∈ dU y₀ a) (hyp : y ≠ dpt y₀) :
    ContinuousAt ((diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp).gam (dAp d y₀) (dpt y₀)) y := by
  have heq : (diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp).gam (dAp d y₀) (dpt y₀) =
      fun x => (zz (dAp d y₀)⁻¹ (dpt y₀) x 0 ^ 2 +
        d (dshift y₀ x) * zz (dAp d y₀)⁻¹ (dpt y₀) x 1 ^ 2 +
        zz (dAp d y₀)⁻¹ (dpt y₀) x 2 ^ 2) / rho (dAp d y₀)⁻¹ (dpt y₀) x := by
    funext x
    unfold OneSided.gam
    change (zz (dAp d y₀)⁻¹ (dpt y₀) x ⬝ᵥ (dMat d y₀ x *ᵥ zz (dAp d y₀)⁻¹ (dpt y₀) x)) /
      rho (dAp d y₀)⁻¹ (dpt y₀) x = _
    rw [dMat, quad_diag]
  rw [heq]
  have hcz : ∀ i : Fin 3, ContinuousAt (fun x => zz (dAp d y₀)⁻¹ (dpt y₀) x i) y := fun i =>
    ((continuous_apply i).comp (continuous_zz _ _)).continuousAt
  have hcd : ContinuousAt (fun x => d (dshift y₀ x)) y :=
    (hd_hyp _ (dshift_sub_norm_lt ha hyU)).1.continuousAt.comp (continuous_dshift y₀).continuousAt
  have hnum : ContinuousAt (fun x => zz (dAp d y₀)⁻¹ (dpt y₀) x 0 ^ 2 +
      d (dshift y₀ x) * zz (dAp d y₀)⁻¹ (dpt y₀) x 1 ^ 2 +
      zz (dAp d y₀)⁻¹ (dpt y₀) x 2 ^ 2) y :=
    (((hcz 0).pow 2).add (hcd.mul ((hcz 1).pow 2))).add ((hcz 2).pow 2)
  have hden_ne : rho (dAp d y₀)⁻¹ (dpt y₀) y ≠ 0 := by
    have hpos : 0 < ‖y - dpt y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
    have hsq : 0 < ‖y - dpt y₀‖ ^ 2 := sq_pos_of_pos hpos
    have h1 := hrho_low y
    nlinarith
  exact hnum.div (continuous_rho _ _).continuousAt hden_ne

private lemma integrableOn_W_sq_ball {a t : ℝ} (ht : 0 < t) (hta : t < a)
    {y₀ : E2} {W : E2 → ℝ} (hW_diff : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ W z) :
    IntegrableOn (fun z : E2 => W z ^ 2) {z : E2 | ‖z - y₀‖ < t} := by
  rw [← ball_eq_norm_sub_lt]
  have hcont : ContinuousOn (fun z : E2 => W z ^ 2) (Metric.closedBall y₀ t) := by
    intro z hz
    have hza : ‖z - y₀‖ < a := lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz) hta
    exact ((hW_diff z hza).continuousAt.pow 2).continuousWithinAt
  exact (ContinuousOn.integrableOn_compact (isCompact_closedBall y₀ t) hcont).mono_set
    Metric.ball_subset_closedBall

private lemma disk_H_bounds
    {P a K₁ r₁' s : ℝ} (hP : 1 ≤ P) (ha : 0 < a) (ha1 : a ≤ 1) (hK₁ : 1 ≤ K₁)
    (hr₁'_pos : 0 < r₁') (hr₁'_le : r₁' ≤ a / (8 * K₁))
    (hs : 0 < s) (hs_le : s ≤ r₁')
    (y₀ : E2) (d c W : E2 → ℝ) (G : E2 → E2) (k : ℝ) (hk : 0 ≤ k)
    (hd_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
      (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P)
    (hW_hyp : ∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ W z ∧ (∀ i, fderiv ℝ W z (Pi.single i 1) = G z i) ∧
      DifferentiableAt ℝ G z ∧ dvg2 G z + d z * k ^ 2 * W z = c z * W z)
    (hrho : ∀ y, ‖y - dpt y₀‖ ^ 2 ≤ K₁ * rho (dAp d y₀)⁻¹ (dpt y₀) y ∧
      rho (dAp d y₀)⁻¹ (dpt y₀) y ≤ K₁ * ‖y - dpt y₀‖ ^ 2)
    (hgam : ∀ y ∈ dU y₀ a, 0 ≤ y 2 → y ≠ dpt y₀ →
      K₁⁻¹ ≤ (diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp).gam (dAp d y₀) (dpt y₀) y ∧
      (diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp).gam (dAp d y₀) (dpt y₀) y ≤ K₁) :
    let S := diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp
    let K₂ := 4 * K₁
    let M := 2 * K₂ ^ 2
    M⁻¹ * s ^ 5 * Real.exp (-M * k * s) * (∫ z in {z : E2 | ‖z - y₀‖ < s / K₂}, W z ^ 2) ≤
      S.H (dAp d y₀) (dpt y₀) s ∧
    S.H (dAp d y₀) (dpt y₀) s ≤
      M * s ^ 5 * Real.exp (M * k * s) * (∫ z in {z : E2 | ‖z - y₀‖ < K₂ * s}, W z ^ 2) := by
  let S := diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp
  let p := dpt y₀
  let Ap := dAp d y₀
  let K₂ := 4 * K₁
  let M := 2 * K₂ ^ 2
  have hK₂_ge4 : 4 ≤ K₂ := by dsimp [K₂]; linarith
  have hK₂_pos : 0 < K₂ := by linarith
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hK₂s_le : K₂ * s ≤ a / 2 := by
    have h1 : K₂ * s ≤ K₂ * (a / (8 * K₁)) :=
      mul_le_mul_of_nonneg_left (le_trans hs_le hr₁'_le) hK₂_pos.le
    have h2 : K₂ * (a / (8 * K₁)) = a / 2 := by
      dsimp [K₂]
      have hK₁_ne : K₁ ≠ 0 := by linarith
      field_simp <;> ring
    linarith
  have hK₂s_lt_a : K₂ * s < a := by linarith
  have hs_div_lt_a : s / K₂ < a := by
    have : s / K₂ ≤ K₂ * s := by
      rw [div_le_iff₀ hK₂_pos]
      calc s = 1 * s := (one_mul s).symm
        _ ≤ (K₂ * K₂) * s := mul_le_mul_of_nonneg_right (by nlinarith) hs.le
        _ = K₂ * s * K₂ := by ring
    linarith
  have hball_sub_dU : ∀ {t : ℝ}, t < a → Metric.closedBall p t ⊆ dU y₀ a := by
    intro t hta y hy
    have hnorm : ‖y - p‖ < a :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy) hta
    exact mem_dU_of_norm_sub_lt hnorm
  have hball_sub_side : ∀ {t : ℝ}, t < a → Metric.ball p t ⊆ side 0 := by
    intro t hta y hy
    have hnorm : ‖y - p‖ < a :=
      lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hy) hta
    have h2 : |y 2 - 2| < a := (mem_dU_of_norm_sub_lt hnorm).2
    have h2' := (abs_lt.mp h2).1
    show (0 : ℝ) < y 2
    linarith
  have hv_int_ball : ∀ {t : ℝ}, 0 < t → t < a →
      IntegrableOn (fun y => S.v y ^ 2) (Metric.ball p t) := by
    intro t ht hta
    have hcont : ContinuousOn (fun y => S.v y ^ 2) (Metric.closedBall p t) := by
      intro y hy
      have hyU : y ∈ dU y₀ a := hball_sub_dU hta hy
      have hcexp : ContinuousAt (fun x : E3 => Real.exp (k * x 1)) y :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_apply (1 : Fin 3)))).continuousAt
      have hcW : ContinuousAt (fun x : E3 => W (dshift y₀ x)) y :=
        (hW_hyp _ (dshift_sub_norm_lt ha hyU)).1.continuousAt.comp (continuous_dshift y₀).continuousAt
      exact ((hcexp.mul hcW).pow 2).continuousWithinAt
    exact (ContinuousOn.integrableOn_compact (isCompact_closedBall p t) hcont).mono_set
      Metric.ball_subset_closedBall
  have hrho_nonneg : ∀ y, 0 ≤ rho Ap⁻¹ p y := fun y => by
    have := (hrho y).1
    nlinarith [sq_nonneg ‖y - p‖]
  have hrho_gt_outside : ∀ y, y ∉ Metric.ball p (K₂ * s) → s ^ 2 < rho Ap⁻¹ p y := by
    intro y hy
    have hge : K₂ * s ≤ ‖y - p‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h1 : ‖y - p‖ ^ 2 ≤ K₁ * rho Ap⁻¹ p y := (hrho y).1
    have h2 : (K₂ * s) ^ 2 ≤ ‖y - p‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hK₂_pos.le hs.le) hge 2
    have h3 : K₁ * s ^ 2 < (K₂ * s) ^ 2 := by
      have hK₁_lt : K₁ < K₂ ^ 2 := by dsimp [K₂]; nlinarith
      calc K₁ * s ^ 2 < K₂ ^ 2 * s ^ 2 := mul_lt_mul_of_pos_right hK₁_lt (sq_pos_of_pos hs)
        _ = (K₂ * s) ^ 2 := by ring
    have h4 : K₁ * s ^ 2 < K₁ * rho Ap⁻¹ p y := lt_of_lt_of_le h3 (le_trans h2 h1)
    exact lt_of_mul_lt_mul_left h4 (by linarith)
  let f : E3 → ℝ := fun y => wt Ap⁻¹ p s y ^ 2 * S.gam Ap p y * S.v y ^ 2
  have hf_cont : ContinuousOn f (side 0 \ {p}) := by
    intro y hy
    by_cases hyB : y ∈ Metric.ball p (K₂ * s)
    · have hyU : y ∈ dU y₀ a := hball_sub_dU hK₂s_lt_a (Metric.ball_subset_closedBall hyB)
      have hwt_c : ContinuousAt (fun x => wt Ap⁻¹ p s x ^ 2) y :=
        ((continuous_wt _ _ _).pow 2).continuousAt
      have hgam_c : ContinuousAt (S.gam Ap p) y :=
        continuousAt_gam_disk hP ha hK₁ y₀ d c W G k hd_hyp hW_hyp (fun x => (hrho x).1) hyU hy.2
      have hcexp : ContinuousAt (fun x : E3 => Real.exp (k * x 1)) y :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_apply (1 : Fin 3)))).continuousAt
      have hcW : ContinuousAt (fun x : E3 => W (dshift y₀ x)) y :=
        (hW_hyp _ (dshift_sub_norm_lt ha hyU)).1.continuousAt.comp (continuous_dshift y₀).continuousAt
      exact ((hwt_c.mul hgam_c).mul ((hcexp.mul hcW).pow 2)).continuousWithinAt
    · have hgt : s ^ 2 < rho Ap⁻¹ p y := hrho_gt_outside y hyB
      have hopen : IsOpen {x : E3 | s ^ 2 < rho Ap⁻¹ p x} :=
        isOpen_lt continuous_const (continuous_rho _ _)
      have hfeq : f =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds hgt) fun x hx => ?_
        have hwt0 : wt Ap⁻¹ p s x = 0 := max_eq_right (by linarith [show s ^ 2 < rho Ap⁻¹ p x from hx])
        simp [f, hwt0]
      exact (continuousAt_const.congr hfeq.symm).continuousWithinAt
  have hopen_side : IsOpen (side 0) := isOpen_lt continuous_const (continuous_apply (2 : Fin 3))
  have hf_meas : AEStronglyMeasurable f (volume.restrict (side 0)) := by
    rw [← restrict_diff_singleton (side 0) p]
    exact hf_cont.aestronglyMeasurable (hopen_side.sdiff isClosed_singleton).measurableSet
  have hne_side : ∀ᵐ y ∂(volume.restrict (side 0)), y ≠ p ∧ 0 < y 2 := by
    have hne : ∀ᵐ y ∂(volume : Measure E3), y ≠ p := by
      rw [ae_iff]
      simpa using (measure_singleton p : volume ({p} : Set E3) = 0)
    exact (ae_restrict_of_ae hne).and (ae_restrict_mem hopen_side.measurableSet)
  let g_up : E3 → ℝ := (Metric.ball p (K₂ * s)).indicator (fun y => K₂ * s ^ 4 * S.v y ^ 2)
  let g_lo : E3 → ℝ := (Metric.ball p (s / K₂)).indicator (fun y => K₂⁻¹ * s ^ 4 * S.v y ^ 2)
  have hg_up_int : Integrable g_up (volume.restrict (side 0)) := by
    rw [integrable_indicator_iff measurableSet_ball]
    change Integrable (fun y => K₂ * s ^ 4 * S.v y ^ 2)
      ((volume.restrict (side 0)).restrict (Metric.ball p (K₂ * s)))
    rw [Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (hball_sub_side hK₂s_lt_a)]
    exact (hv_int_ball (mul_pos hK₂_pos hs) hK₂s_lt_a).const_mul (K₂ * s ^ 4)
  have hg_lo_int : Integrable g_lo (volume.restrict (side 0)) := by
    rw [integrable_indicator_iff measurableSet_ball]
    change Integrable (fun y => K₂⁻¹ * s ^ 4 * S.v y ^ 2)
      ((volume.restrict (side 0)).restrict (Metric.ball p (s / K₂)))
    rw [Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (hball_sub_side hs_div_lt_a)]
    exact (hv_int_ball (div_pos hs hK₂_pos) hs_div_lt_a).const_mul (K₂⁻¹ * s ^ 4)
  have hf_nonneg_ae : ∀ᵐ y ∂(volume.restrict (side 0)), 0 ≤ f y := by
    filter_upwards [hne_side] with y ⟨hyp, hy2⟩
    by_cases hyB : y ∈ Metric.ball p (K₂ * s)
    · have hyU : y ∈ dU y₀ a := hball_sub_dU hK₂s_lt_a (Metric.ball_subset_closedBall hyB)
      have hgp : 0 ≤ S.gam Ap p y := le_trans (inv_nonneg.mpr (by linarith)) (hgam y hyU hy2.le hyp).1
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hgp) (sq_nonneg _)
    · have hwt0 : wt Ap⁻¹ p s y = 0 := max_eq_right (by linarith [hrho_gt_outside y hyB])
      simp [f, hwt0]
  have hf_le_up_ae : ∀ᵐ y ∂(volume.restrict (side 0)), f y ≤ g_up y := by
    filter_upwards [hne_side] with y ⟨hyp, hy2⟩
    by_cases hyB : y ∈ Metric.ball p (K₂ * s)
    · rw [show g_up y = K₂ * s ^ 4 * S.v y ^ 2 from indicator_of_mem hyB _]
      have hyU : y ∈ dU y₀ a := hball_sub_dU hK₂s_lt_a (Metric.ball_subset_closedBall hyB)
      have hg_le : S.gam Ap p y ≤ K₂ := le_trans (hgam y hyU hy2.le hyp).2 (by dsimp [K₂]; linarith)
      have hwt_le : wt Ap⁻¹ p s y ≤ s ^ 2 := max_le (by linarith [hrho_nonneg y]) (sq_nonneg s)
      have hwt_sq : wt Ap⁻¹ p s y ^ 2 ≤ s ^ 4 := by
        have hwt0 : 0 ≤ wt Ap⁻¹ p s y := le_max_right _ _
        nlinarith
      have hgam0 : 0 ≤ S.gam Ap p y := le_trans (inv_nonneg.mpr (by linarith)) (hgam y hyU hy2.le hyp).1
      have h1 : wt Ap⁻¹ p s y ^ 2 * S.gam Ap p y ≤ K₂ * s ^ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · rw [show g_up y = 0 from indicator_of_notMem hyB _]
      have hwt0 : wt Ap⁻¹ p s y = 0 := max_eq_right (by linarith [hrho_gt_outside y hyB])
      simp [f, hwt0]
  have hf_ge_lo_ae : ∀ᵐ y ∂(volume.restrict (side 0)), g_lo y ≤ f y := by
    filter_upwards [hne_side] with y ⟨hyp, hy2⟩
    by_cases hyB : y ∈ Metric.ball p (s / K₂)
    · rw [show g_lo y = K₂⁻¹ * s ^ 4 * S.v y ^ 2 from indicator_of_mem hyB _]
      have hyU : y ∈ dU y₀ a := hball_sub_dU hs_div_lt_a (Metric.ball_subset_closedBall hyB)
      have hnorm : ‖y - p‖ < s / K₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
      have hrho_le : rho Ap⁻¹ p y ≤ s ^ 2 / 2 := by
        have h1 := (hrho y).2
        have hsq : ‖y - p‖ ^ 2 ≤ (s / K₂) ^ 2 := by nlinarith [norm_nonneg (y - p)]
        have h2 : K₁ * (s / K₂) ^ 2 = s ^ 2 / (16 * K₁) := by
          dsimp [K₂]
          have hK₁_ne : K₁ ≠ 0 := by linarith
          field_simp <;> ring
        have h3 : s ^ 2 / (16 * K₁) ≤ s ^ 2 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith [sq_nonneg s]
        nlinarith
      have hwt_ge : s ^ 2 / 2 ≤ wt Ap⁻¹ p s y :=
        le_trans (by linarith) (le_max_left (s ^ 2 - rho Ap⁻¹ p y) 0)
      have hwt_sq : s ^ 4 / 4 ≤ wt Ap⁻¹ p s y ^ 2 := by nlinarith [sq_nonneg s]
      have hg_ge : K₁⁻¹ ≤ S.gam Ap p y := (hgam y hyU hy2.le hyp).1
      have hK₂_inv : K₂⁻¹ = K₁⁻¹ / 4 := by
        dsimp [K₂]
        have hK₁_ne : K₁ ≠ 0 := by linarith
        field_simp <;> ring
      have h1 : K₂⁻¹ * s ^ 4 ≤ wt Ap⁻¹ p s y ^ 2 * S.gam Ap p y := by
        rw [hK₂_inv]
        have hK₁_inv_pos : 0 < K₁⁻¹ := inv_pos.mpr (by linarith)
        nlinarith [sq_nonneg s]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · rw [show g_lo y = 0 from indicator_of_notMem hyB _]
      by_cases hyB2 : y ∈ Metric.ball p (K₂ * s)
      · have hyU : y ∈ dU y₀ a := hball_sub_dU hK₂s_lt_a (Metric.ball_subset_closedBall hyB2)
        have hgp : 0 ≤ S.gam Ap p y := le_trans (inv_nonneg.mpr (by linarith)) (hgam y hyU hy2.le hyp).1
        exact mul_nonneg (mul_nonneg (sq_nonneg _) hgp) (sq_nonneg _)
      · have hwt0 : wt Ap⁻¹ p s y = 0 := max_eq_right (by linarith [hrho_gt_outside y hyB2])
        simp [f, hwt0]
  have hf_int : IntegrableOn f (side 0) := by
    refine hg_up_int.mono' hf_meas ?_
    filter_upwards [hf_nonneg_ae, hf_le_up_ae] with y h0 hle
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle
  have hH_upper_3d : S.H Ap p s ≤ K₂ * s ^ 4 * ∫ y in {y : E3 | ‖y - p‖ < K₂ * s}, S.v y ^ 2 := by
    calc S.H Ap p s = ∫ y in side 0, f y := rfl
      _ ≤ ∫ y in side 0, g_up y := integral_mono_ae hf_int hg_up_int hf_le_up_ae
      _ = ∫ y in Metric.ball p (K₂ * s), K₂ * s ^ 4 * S.v y ^ 2 := by
          dsimp only [g_up]
          rw [setIntegral_indicator measurableSet_ball, inter_eq_right.mpr (hball_sub_side hK₂s_lt_a)]
      _ = K₂ * s ^ 4 * ∫ y in {y : E3 | ‖y - p‖ < K₂ * s}, S.v y ^ 2 := by
          rw [integral_const_mul, ball_eq_norm_sub_lt]
  have hH_lower_3d : K₂⁻¹ * s ^ 4 * ∫ y in {y : E3 | ‖y - p‖ < s / K₂}, S.v y ^ 2 ≤ S.H Ap p s := by
    calc K₂⁻¹ * s ^ 4 * ∫ y in {y : E3 | ‖y - p‖ < s / K₂}, S.v y ^ 2
        = ∫ y in Metric.ball p (s / K₂), K₂⁻¹ * s ^ 4 * S.v y ^ 2 := by
          rw [integral_const_mul, ball_eq_norm_sub_lt]
      _ = ∫ y in side 0, g_lo y := by
          dsimp only [g_lo]
          rw [setIntegral_indicator measurableSet_ball, inter_eq_right.mpr (hball_sub_side hs_div_lt_a)]
      _ ≤ ∫ y in side 0, f y := integral_mono_ae hg_lo_int hf_int hf_ge_lo_ae
      _ = S.H Ap p s := rfl
  have hI_lo_nonneg : 0 ≤ ∫ z in {z : E2 | ‖z - y₀‖ < s / K₂}, W z ^ 2 :=
    integral_nonneg fun z => sq_nonneg (W z)
  have hI_up_nonneg : 0 ≤ ∫ z in {z : E2 | ‖z - y₀‖ < K₂ * s}, W z ^ 2 :=
    integral_nonneg fun z => sq_nonneg (W z)
  refine ⟨?_, ?_⟩
  · have hfac := integral_v_sq_factor y₀ W k (s / K₂) (div_pos hs hK₂_pos)
    have hexp := (integral_exp_Ioo_bounds hk (div_pos hs hK₂_pos)).1
    have hcoef_le : M⁻¹ * s ^ 5 * Real.exp (-M * k * s) ≤
        K₂⁻¹ * s ^ 4 * (2 * (s / K₂) * Real.exp (-2 * k * (s / K₂))) := by
      have hexp_le : Real.exp (-M * k * s) ≤ Real.exp (-2 * k * (s / K₂)) := by
        refine Real.exp_le_exp.mpr ?_
        have hks : 0 ≤ k * s := mul_nonneg hk hs.le
        have h2 : 2 / K₂ ≤ M := by
          dsimp [M]
          rw [div_le_iff₀ hK₂_pos]
          nlinarith
        have h3 : 2 * k * (s / K₂) = (2 / K₂) * (k * s) := by ring
        have h4 : M * k * s = M * (k * s) := by ring
        nlinarith
      have hpow_le : M⁻¹ * s ^ 5 ≤ K₂⁻¹ * s ^ 4 * (2 * (s / K₂)) := by
        have h1 : K₂⁻¹ * s ^ 4 * (2 * (s / K₂)) = (2 / K₂ ^ 2) * s ^ 5 := by
          have hK₂_ne : K₂ ≠ 0 := hK₂_pos.ne'
          field_simp <;> ring
        rw [h1]
        have h2 : M⁻¹ ≤ 2 / K₂ ^ 2 := by
          dsimp [M]
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : K₂⁻¹ * s ^ 4 * (2 * (s / K₂) * Real.exp (-2 * k * (s / K₂))) =
          (K₂⁻¹ * s ^ 4 * (2 * (s / K₂))) * Real.exp (-2 * k * (s / K₂)) := by ring
      rw [h4]
      exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
    calc M⁻¹ * s ^ 5 * Real.exp (-M * k * s) * (∫ z in {z : E2 | ‖z - y₀‖ < s / K₂}, W z ^ 2)
        ≤ (K₂⁻¹ * s ^ 4 * (2 * (s / K₂) * Real.exp (-2 * k * (s / K₂)))) *
            (∫ z in {z : E2 | ‖z - y₀‖ < s / K₂}, W z ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef_le hI_lo_nonneg
      _ ≤ (K₂⁻¹ * s ^ 4 * (∫ τ in Ioo (-(s / K₂)) (s / K₂), Real.exp (2 * k * τ))) *
            (∫ z in {z : E2 | ‖z - y₀‖ < s / K₂}, W z ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hI_lo_nonneg
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = K₂⁻¹ * s ^ 4 * ∫ y in {y : E3 | ‖y - p‖ < s / K₂}, S.v y ^ 2 := by
          dsimp only [S, diskOneSided, p]
          rw [hfac]
          ring
      _ ≤ S.H Ap p s := hH_lower_3d
  · have hfac := integral_v_sq_factor y₀ W k (K₂ * s) (mul_pos hK₂_pos hs)
    have hexp := (integral_exp_Ioo_bounds hk (mul_pos hK₂_pos hs)).2
    have hcoef_le : K₂ * s ^ 4 * (2 * (K₂ * s) * Real.exp (2 * k * (K₂ * s))) ≤
        M * s ^ 5 * Real.exp (M * k * s) := by
      have hexp_le : Real.exp (2 * k * (K₂ * s)) ≤ Real.exp (M * k * s) := by
        refine Real.exp_le_exp.mpr ?_
        have hks : 0 ≤ k * s := mul_nonneg hk hs.le
        have h2 : 2 * K₂ ≤ M := by dsimp [M]; nlinarith
        have h3 : 2 * k * (K₂ * s) = (2 * K₂) * (k * s) := by ring
        have h4 : M * k * s = M * (k * s) := by ring
        rw [h3, h4]
        exact mul_le_mul_of_nonneg_right h2 hks
      have hpow_eq : K₂ * s ^ 4 * (2 * (K₂ * s)) = M * s ^ 5 := by dsimp [M]; ring
      calc K₂ * s ^ 4 * (2 * (K₂ * s) * Real.exp (2 * k * (K₂ * s)))
          = (M * s ^ 5) * Real.exp (2 * k * (K₂ * s)) := by rw [← hpow_eq]; ring
        _ ≤ (M * s ^ 5) * Real.exp (M * k * s) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    calc S.H Ap p s
        ≤ K₂ * s ^ 4 * ∫ y in {y : E3 | ‖y - p‖ < K₂ * s}, S.v y ^ 2 := hH_upper_3d
      _ = (K₂ * s ^ 4 * (∫ τ in Ioo (-(K₂ * s)) (K₂ * s), Real.exp (2 * k * τ))) *
            (∫ z in {z : E2 | ‖z - y₀‖ < K₂ * s}, W z ^ 2) := by
          dsimp only [S, diskOneSided, p]
          rw [hfac]
          ring
      _ ≤ (K₂ * s ^ 4 * (2 * (K₂ * s) * Real.exp (2 * k * (K₂ * s)))) *
            (∫ z in {z : E2 | ‖z - y₀‖ < K₂ * s}, W z ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hI_up_nonneg
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ M * s ^ 5 * Real.exp (M * k * s) * (∫ z in {z : E2 | ‖z - y₀‖ < K₂ * s}, W z ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef_le hI_up_nonneg

/-! ### Step 6: Three-ball calculus from `SlopeBound` -/

private lemma disk_slope_calculus
    {K₀ K₂ M r ρ : ℝ} (hK₀ : 1 ≤ K₀) (hK₂ : 4 ≤ K₂) (hM : 1 ≤ M)
    (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ < 1 ∧
      ∀ (k : ℝ) (h : ℝ → ℝ) (I₁ I₂ I₄ : ℝ),
        0 ≤ k → 0 ≤ I₁ → 0 ≤ I₄ →
        SlopeBound K₀ 0 (2 * K₂ * r) h →
        M⁻¹ * (K₂ * r) ^ 5 * Real.exp (-(M * (K₂ * r)) * k) * I₂ ≤ h (K₂ * r) →
        h (ρ / K₂) ≤ M * (ρ / K₂) ^ 5 * Real.exp (M * (ρ / K₂) * k) * I₁ →
        h (2 * K₂ * r) ≤ M * (2 * K₂ * r) ^ 5 * Real.exp (M * (2 * K₂ * r) * k) * I₄ →
        I₂ ≤ Real.exp (C * (1 + k)) * I₁ ^ ϑ * I₄ ^ (1 - ϑ) := by
  let t₁ : ℝ := ρ / K₂
  let t₂ : ℝ := K₂ * r
  let t₄ : ℝ := 2 * K₂ * r
  let β : ℝ := K₀ * Real.log (t₂ / t₁) / Real.log 2
  let ϑ : ℝ := 1 / (1 + β)
  let c₀ : ℝ := ϑ * K₀ ^ 2 * Real.log (t₂ / t₁)
  let A₁ : ℝ := M * t₁ ^ 5
  let A₂ : ℝ := M⁻¹ * t₂ ^ 5
  let A₄ : ℝ := M * t₄ ^ 5
  let B₁ : ℝ := M * t₁
  let B₂ : ℝ := M * t₂
  let B₄ : ℝ := M * t₄
  let D₀ : ℝ := A₂⁻¹ * Real.exp c₀ * A₁ ^ ϑ * A₄ ^ (1 - ϑ)
  let D₁ : ℝ := B₂ + B₁ * ϑ + B₄ * (1 - ϑ)
  let C : ℝ := max (max (Real.log D₀) D₁) 1
  have hK₂_pos : 0 < K₂ := by linarith
  have hM_pos : 0 < M := by linarith
  have ht₁ : 0 < t₁ := div_pos hρ hK₂_pos
  have ht₂ : 0 < t₂ := mul_pos hK₂_pos hr
  have ht₄ : 0 < t₄ := by dsimp [t₄]; positivity
  have ht₁_lt_t₂ : t₁ < t₂ := by
    have h1 : ρ / K₂ ≤ r / K₂ := div_le_div_of_nonneg_right hρr hK₂_pos.le
    have h2 : r / K₂ < K₂ * r := by
      rw [div_lt_iff₀ hK₂_pos]
      calc r = 1 * r := (one_mul r).symm
        _ < (K₂ * K₂) * r := mul_lt_mul_of_pos_right (by nlinarith) hr
        _ = K₂ * r * K₂ := by ring
    exact lt_of_le_of_lt h1 h2
  have ht₄_eq_two : t₄ = 2 * t₂ := by dsimp [t₂, t₄]; ring
  have ht₂_lt_t₄ : t₂ < t₄ := by linarith
  have ht₄_div_t₂ : t₄ / t₂ = 2 := by
    rw [ht₄_eq_two]
    have ht₂_ne : t₂ ≠ 0 := ht₂.ne'
    field_simp <;> ring
  have h1_lt_ratio : 1 < t₂ / t₁ := by
    rw [lt_div_iff₀ ht₁]
    linarith
  have hlog_ratio_pos : 0 < Real.log (t₂ / t₁) := Real.log_pos h1_lt_ratio
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := div_pos (mul_pos (by linarith) hlog_ratio_pos) hlog2_pos
  have h1β_pos : 0 < 1 + β := by linarith
  have hϑ_pos : 0 < ϑ := div_pos zero_lt_one h1β_pos
  have hϑ_lt1 : ϑ < 1 := by
    dsimp [ϑ]
    rw [div_lt_one h1β_pos]
    linarith
  have h1subϑ : 1 - ϑ = β / (1 + β) := by
    dsimp [ϑ]
    have hne : (1 + β) ≠ 0 := h1β_pos.ne'
    field_simp <;> ring
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA₁_pos : 0 < A₁ := mul_pos hM_pos (pow_pos ht₁ 5)
  have hA₂_pos : 0 < A₂ := mul_pos (inv_pos.mpr hM_pos) (pow_pos ht₂ 5)
  have hA₄_pos : 0 < A₄ := mul_pos hM_pos (pow_pos ht₄ 5)
  have hD₀_pos : 0 < D₀ :=
    mul_pos (mul_pos (mul_pos (inv_pos.mpr hA₂_pos) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hA₁_pos _)) (Real.rpow_pos_of_pos hA₄_pos _)
  refine ⟨C, ϑ, hC_pos, hϑ_pos, hϑ_lt1, ?_⟩
  intro k h I₁ I₂ I₄ hk hI₁ hI₄ hSB hlo hup₁ hup₄
  change A₂ * Real.exp (-B₂ * k) * I₂ ≤ h t₂ at hlo
  change h t₁ ≤ A₁ * Real.exp (B₁ * k) * I₁ at hup₁
  change h t₄ ≤ A₄ * Real.exp (B₄ * k) * I₄ at hup₄
  have hht₁ : 0 < h t₁ := hSB.1 t₁ ht₁ (by linarith)
  have hht₂ : 0 < h t₂ := hSB.1 t₂ ht₂ (by linarith)
  have hht₄ : 0 < h t₄ := hSB.1 t₄ ht₄ le_rfl
  have hsl := hSB.2 t₁ t₂ t₂ t₄ ht₁ ht₁_lt_t₂ le_rfl ht₂_lt_t₄ le_rfl
  rw [ht₄_div_t₂] at hsl
  have hmul := (div_le_iff₀ hlog_ratio_pos).mp hsl
  have hrhs_alg : K₀ * (K₀ + (Real.log (h t₄) - Real.log (h t₂)) / Real.log 2) * Real.log (t₂ / t₁) =
      K₀ ^ 2 * Real.log (t₂ / t₁) + β * (Real.log (h t₄) - Real.log (h t₂)) := by
    dsimp only [β]
    ring
  have hlog_bd : Real.log (h t₂) ≤ c₀ + Real.log (h t₁) * ϑ + Real.log (h t₄) * (1 - ϑ) := by
    have h1 : Real.log (h t₂) * (1 + β) ≤
        K₀ ^ 2 * Real.log (t₂ / t₁) + Real.log (h t₁) + β * Real.log (h t₄) := by
      rw [hrhs_alg] at hmul
      linarith [show Real.log (h t₂) * (1 + β) = Real.log (h t₂) + β * Real.log (h t₂) by ring,
                show β * (Real.log (h t₄) - Real.log (h t₂)) = β * Real.log (h t₄) - β * Real.log (h t₂) by ring]
    have h2 : Real.log (h t₂) ≤
        (K₀ ^ 2 * Real.log (t₂ / t₁) + Real.log (h t₁) + β * Real.log (h t₄)) / (1 + β) :=
      (le_div_iff₀ h1β_pos).mpr h1
    have h3 : (K₀ ^ 2 * Real.log (t₂ / t₁) + Real.log (h t₁) + β * Real.log (h t₄)) / (1 + β) =
        c₀ + Real.log (h t₁) * ϑ + Real.log (h t₄) * (1 - ϑ) := by
      rw [h1subϑ]
      dsimp only [c₀, ϑ]
      have hne : (1 + β) ≠ 0 := h1β_pos.ne'
      field_simp <;> ring
    linarith
  have hht2_le : h t₂ ≤ Real.exp c₀ * h t₁ ^ ϑ * h t₄ ^ (1 - ϑ) := by
    calc h t₂ = Real.exp (Real.log (h t₂)) := (Real.exp_log hht₂).symm
      _ ≤ Real.exp (c₀ + Real.log (h t₁) * ϑ + Real.log (h t₄) * (1 - ϑ)) :=
          Real.exp_le_exp.mpr hlog_bd
      _ = Real.exp c₀ * Real.exp (Real.log (h t₁) * ϑ) * Real.exp (Real.log (h t₄) * (1 - ϑ)) := by
          rw [Real.exp_add, Real.exp_add]
      _ = Real.exp c₀ * h t₁ ^ ϑ * h t₄ ^ (1 - ϑ) := by
          rw [← Real.rpow_def_of_pos hht₁, ← Real.rpow_def_of_pos hht₄]
  have hpow1 : h t₁ ^ ϑ ≤ A₁ ^ ϑ * Real.exp (B₁ * k * ϑ) * I₁ ^ ϑ := by
    calc h t₁ ^ ϑ ≤ (A₁ * Real.exp (B₁ * k) * I₁) ^ ϑ :=
          Real.rpow_le_rpow hht₁.le hup₁ hϑ_pos.le
      _ = (A₁ * Real.exp (B₁ * k)) ^ ϑ * I₁ ^ ϑ :=
          Real.mul_rpow (mul_nonneg hA₁_pos.le (Real.exp_pos _).le) hI₁
      _ = A₁ ^ ϑ * (Real.exp (B₁ * k)) ^ ϑ * I₁ ^ ϑ := by
          rw [Real.mul_rpow hA₁_pos.le (Real.exp_pos _).le]
      _ = A₁ ^ ϑ * Real.exp (B₁ * k * ϑ) * I₁ ^ ϑ := by
          rw [Real.rpow_def_of_pos (Real.exp_pos (B₁ * k)), Real.log_exp]
  have hpow4 : h t₄ ^ (1 - ϑ) ≤ A₄ ^ (1 - ϑ) * Real.exp (B₄ * k * (1 - ϑ)) * I₄ ^ (1 - ϑ) := by
    calc h t₄ ^ (1 - ϑ) ≤ (A₄ * Real.exp (B₄ * k) * I₄) ^ (1 - ϑ) :=
          Real.rpow_le_rpow hht₄.le hup₄ (sub_nonneg.mpr hϑ_lt1.le)
      _ = (A₄ * Real.exp (B₄ * k)) ^ (1 - ϑ) * I₄ ^ (1 - ϑ) :=
          Real.mul_rpow (mul_nonneg hA₄_pos.le (Real.exp_pos _).le) hI₄
      _ = A₄ ^ (1 - ϑ) * (Real.exp (B₄ * k)) ^ (1 - ϑ) * I₄ ^ (1 - ϑ) := by
          rw [Real.mul_rpow hA₄_pos.le (Real.exp_pos _).le]
      _ = A₄ ^ (1 - ϑ) * Real.exp (B₄ * k * (1 - ϑ)) * I₄ ^ (1 - ϑ) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos (B₄ * k)), Real.log_exp]
  have hcomb : A₂ * Real.exp (-B₂ * k) * I₂ ≤
      Real.exp c₀ * (A₁ ^ ϑ * Real.exp (B₁ * k * ϑ) * I₁ ^ ϑ) *
        (A₄ ^ (1 - ϑ) * Real.exp (B₄ * k * (1 - ϑ)) * I₄ ^ (1 - ϑ)) := by
    have hnonneg1 : 0 ≤ A₁ ^ ϑ * Real.exp (B₁ * k * ϑ) * I₁ ^ ϑ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hA₁_pos.le _) (Real.exp_pos _).le)
        (Real.rpow_nonneg hI₁ _)
    have hnonneg4 : 0 ≤ h t₄ ^ (1 - ϑ) := Real.rpow_nonneg hht₄.le _
    calc A₂ * Real.exp (-B₂ * k) * I₂ ≤ h t₂ := hlo
      _ ≤ Real.exp c₀ * h t₁ ^ ϑ * h t₄ ^ (1 - ϑ) := hht2_le
      _ ≤ Real.exp c₀ * (A₁ ^ ϑ * Real.exp (B₁ * k * ϑ) * I₁ ^ ϑ) * h t₄ ^ (1 - ϑ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow1 (Real.exp_pos _).le) hnonneg4
      _ ≤ Real.exp c₀ * (A₁ ^ ϑ * Real.exp (B₁ * k * ϑ) * I₁ ^ ϑ) *
            (A₄ ^ (1 - ϑ) * Real.exp (B₄ * k * (1 - ϑ)) * I₄ ^ (1 - ϑ)) :=
          mul_le_mul_of_nonneg_left hpow4 (mul_nonneg (Real.exp_pos _).le hnonneg1)
  have hmul2 := mul_le_mul_of_nonneg_left hcomb
    (mul_nonneg (inv_nonneg.mpr hA₂_pos.le) (Real.exp_pos (B₂ * k)).le)
  have hlhs : (A₂⁻¹ * Real.exp (B₂ * k)) * (A₂ * Real.exp (-B₂ * k) * I₂) = I₂ := by
    have hexp : Real.exp (B₂ * k) * Real.exp (-B₂ * k) = 1 := by
      rw [← Real.exp_add, show B₂ * k + -B₂ * k = 0 by ring, Real.exp_zero]
    calc (A₂⁻¹ * Real.exp (B₂ * k)) * (A₂ * Real.exp (-B₂ * k) * I₂)
        = (A₂⁻¹ * A₂) * (Real.exp (B₂ * k) * Real.exp (-B₂ * k)) * I₂ := by ring
      _ = 1 * 1 * I₂ := by rw [inv_mul_cancel₀ hA₂_pos.ne', hexp]
      _ = I₂ := by ring
  have hrhs_eq : (A₂⁻¹ * Real.exp (B₂ * k)) *
      (Real.exp c₀ * (A₁ ^ ϑ * Real.exp (B₁ * k * ϑ) * I₁ ^ ϑ) *
        (A₄ ^ (1 - ϑ) * Real.exp (B₄ * k * (1 - ϑ)) * I₄ ^ (1 - ϑ))) =
      D₀ * Real.exp (D₁ * k) * I₁ ^ ϑ * I₄ ^ (1 - ϑ) := by
    have hexp : Real.exp (B₂ * k) * Real.exp (B₁ * k * ϑ) * Real.exp (B₄ * k * (1 - ϑ)) =
        Real.exp (D₁ * k) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [D₁]
      ring
    dsimp only [D₀]
    calc (A₂⁻¹ * Real.exp (B₂ * k)) *
          (Real.exp c₀ * (A₁ ^ ϑ * Real.exp (B₁ * k * ϑ) * I₁ ^ ϑ) *
            (A₄ ^ (1 - ϑ) * Real.exp (B₄ * k * (1 - ϑ)) * I₄ ^ (1 - ϑ)))
        = (A₂⁻¹ * Real.exp c₀ * A₁ ^ ϑ * A₄ ^ (1 - ϑ)) *
            (Real.exp (B₂ * k) * Real.exp (B₁ * k * ϑ) * Real.exp (B₄ * k * (1 - ϑ))) *
            I₁ ^ ϑ * I₄ ^ (1 - ϑ) := by ring
      _ = (A₂⁻¹ * Real.exp c₀ * A₁ ^ ϑ * A₄ ^ (1 - ϑ)) * Real.exp (D₁ * k) *
            I₁ ^ ϑ * I₄ ^ (1 - ϑ) := by rw [hexp]
  rw [hlhs, hrhs_eq] at hmul2
  have hD₀_le : D₀ ≤ Real.exp C := by
    calc D₀ = Real.exp (Real.log D₀) := (Real.exp_log hD₀_pos).symm
      _ ≤ Real.exp C := Real.exp_le_exp.mpr (le_trans (le_max_left _ _) (le_max_left _ _))
  have hD₁_le : D₁ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcoef : D₀ * Real.exp (D₁ * k) ≤ Real.exp (C * (1 + k)) := by
    calc D₀ * Real.exp (D₁ * k)
        ≤ Real.exp C * Real.exp (C * k) :=
          mul_le_mul hD₀_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD₁_le hk))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (C + C * k) := (Real.exp_add C (C * k)).symm
      _ = Real.exp (C * (1 + k)) := by congr 1; ring
  calc I₂ ≤ D₀ * Real.exp (D₁ * k) * I₁ ^ ϑ * I₄ ^ (1 - ϑ) := hmul2
    _ = (D₀ * Real.exp (D₁ * k)) * (I₁ ^ ϑ * I₄ ^ (1 - ϑ)) := by ring
    _ ≤ Real.exp (C * (1 + k)) * (I₁ ^ ϑ * I₄ ^ (1 - ϑ)) :=
        mul_le_mul_of_nonneg_right hcoef
          (mul_nonneg (Real.rpow_nonneg hI₁ _) (Real.rpow_nonneg hI₄ _))
    _ = Real.exp (C * (1 + k)) * I₁ ^ ϑ * I₄ ^ (1 - ϑ) := by ring

/-- Three balls (in the maximum norm) for `ΔW + d k² W = c W` on the ball of radius `a`. -/
theorem disk_three (P a : ℝ) (hP : 1 ≤ P) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ K r₁ : ℝ, 1 ≤ K ∧ 0 < r₁ ∧ K * r₁ ≤ a / 2 ∧ ∀ r, 0 < r → r ≤ r₁ → ∀ ρ, 0 < ρ → ρ ≤ r →
      ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ < 1 ∧
        ∀ (y₀ : E2) (d c W : E2 → ℝ) (G : E2 → E2) (k : ℝ), 0 ≤ k →
          (∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
            (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P) →
          (∀ z, ‖z - y₀‖ < a → DifferentiableAt ℝ W z ∧ (∀ i, fderiv ℝ W z (Pi.single i 1) = G z i) ∧
            DifferentiableAt ℝ G z ∧ dvg2 G z + d z * k ^ 2 * W z = c z * W z) →
          ∫ z in {z | ‖z - y₀‖ < r}, W z ^ 2 ≤ Real.exp (C * (1 + k)) *
            (∫ z in {z | ‖z - y₀‖ < ρ}, W z ^ 2) ^ ϑ *
              (∫ z in {z | ‖z - y₀‖ < K * r}, W z ^ 2) ^ (1 - ϑ) := by
  have hlam : 0 < P⁻¹ := inv_pos.mpr (by linarith)
  have hLam : P⁻¹ ≤ P := le_trans (inv_le_one_of_one_le₀ hP) hP
  have hC₀ : 0 < 4 * P := by linarith
  obtain ⟨K₀, r₀, hK₀, hr₀_pos, _, hslope⟩ := coupled_slope hlam hLam hC₀
  obtain ⟨K₁, hK₁, hcb⟩ := center_bounds hlam hLam hC₀
  let K₂ : ℝ := 4 * K₁
  let M : ℝ := 2 * K₂ ^ 2
  let r₁' : ℝ := min r₀ (a / (8 * K₁))
  let K : ℝ := 2 * K₂ ^ 2
  let r₁ : ℝ := min (a / (4 * K₂ ^ 2)) (r₁' / (4 * K₂))
  have hK₂_ge4 : 4 ≤ K₂ := by dsimp [K₂]; linarith
  have hK₂_pos : 0 < K₂ := by linarith
  have hM_ge1 : 1 ≤ M := by dsimp [M]; nlinarith
  have hr₁'_pos : 0 < r₁' := lt_min hr₀_pos (div_pos ha (by linarith))
  have hr₁'_le_r₀ : r₁' ≤ r₀ := min_le_left _ _
  have hr₁'_le_a : r₁' ≤ a / (8 * K₁) := min_le_right _ _
  have hK_ge1 : 1 ≤ K := by dsimp [K]; nlinarith
  have hr₁_pos : 0 < r₁ := lt_min (div_pos ha (by positivity)) (div_pos hr₁'_pos (by positivity))
  have hKr₁_le : K * r₁ ≤ a / 2 := by
    have h1 : r₁ ≤ a / (4 * K₂ ^ 2) := min_le_left _ _
    have h2 : K * (a / (4 * K₂ ^ 2)) = a / 2 := by
      dsimp [K]
      have hne : K₂ ≠ 0 := hK₂_pos.ne'
      field_simp <;> ring
    calc K * r₁ ≤ K * (a / (4 * K₂ ^ 2)) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = a / 2 := h2
  refine ⟨K, r₁, hK_ge1, hr₁_pos, hKr₁_le, ?_⟩
  intro r hr hrr₁ ρ hρ hρr
  obtain ⟨C, ϑ, hC_pos, hϑ_pos, hϑ_lt1, hcalc_imp⟩ :=
    disk_slope_calculus hK₀ hK₂_ge4 hM_ge1 hr hρ hρr
  refine ⟨C, ϑ, hC_pos, hϑ_pos, hϑ_lt1, ?_⟩
  intro y₀ d c W G k hk hd_hyp hW_hyp
  let S := diskOneSided P a hP ha y₀ d c W G k hd_hyp hW_hyp
  let p := dpt y₀
  let Ap := dAp d y₀
  have hbc := disk_bc P a hP ha ha1 y₀ d c W G k hd_hyp hW_hyp
  have hcp := disk_center_p P a hP ha y₀ d c W G k hd_hyp hW_hyp
  have hcmir := disk_center_mir P a hP ha y₀ d c W G k hd_hyp hW_hyp
  have hcbp := hcb 0 (dU y₀ a) S p Ap hcp
  have hcbm := hcb 0 (dU y₀ a) S (mir p) (mirM Ap) hcmir
  have hsup := disk_support_and_hh hP ha ha1 hK₁ hr₁'_pos hr₁'_le_a y₀ d c W G k hd_hyp hW_hyp
    (fun y => (hcbp.2.2.2.2.1 y).1) (fun y => (hcbm.2.2.2.2.1 y).1)
  obtain ⟨hsup_p, hsup_mir, h_hh_eq⟩ := hsup
  have hgam_bd : ∀ y ∈ dU y₀ a, 0 ≤ y 2 → y ≠ p → K₁⁻¹ ≤ S.gam Ap p y ∧ S.gam Ap p y ≤ K₁ :=
    fun y hyU hy2 hyp => ⟨(hcbp.2.2.2.2.2.2 y hyU hy2 hyp).1, (hcbp.2.2.2.2.2.2 y hyU hy2 hyp).2.1⟩
  let t₁ : ℝ := ρ / K₂
  let t₂ : ℝ := K₂ * r
  let t₄ : ℝ := 2 * K₂ * r
  have ht₁_pos : 0 < t₁ := div_pos hρ hK₂_pos
  have ht₂_pos : 0 < t₂ := mul_pos hK₂_pos hr
  have ht₄_pos : 0 < t₄ := by dsimp [t₄]; positivity
  have ht₄_lt : t₄ < r₁' := by
    have h1 : r ≤ r₁' / (4 * K₂) := le_trans hrr₁ (min_le_right _ _)
    have h2 : 2 * K₂ * r ≤ 2 * K₂ * (r₁' / (4 * K₂)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * K₂ * (r₁' / (4 * K₂)) = r₁' / 2 := by
      have hne : K₂ ≠ 0 := hK₂_pos.ne'
      field_simp <;> ring
    dsimp [t₄]
    linarith
  have ht₂_le_t₄ : t₂ ≤ t₄ := by
    have h : t₄ = 2 * t₂ := by dsimp [t₂, t₄]; ring
    linarith
  have ht₁_le : t₁ ≤ r₁' := by
    have h1 : t₁ ≤ t₂ := by
      dsimp [t₁, t₂]
      rw [div_le_iff₀ hK₂_pos]
      calc ρ ≤ r := hρr
        _ = 1 * r := (one_mul r).symm
        _ ≤ (K₂ * K₂) * r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
        _ = K₂ * r * K₂ := by ring
    linarith
  have ht₂_le : t₂ ≤ r₁' := by linarith
  have hH_bd1 := disk_H_bounds hP ha ha1 hK₁ hr₁'_pos hr₁'_le_a ht₁_pos ht₁_le y₀ d c W G k hk
    hd_hyp hW_hyp hcbp.2.2.2.2.1 hgam_bd
  have hH_bd2 := disk_H_bounds hP ha ha1 hK₁ hr₁'_pos hr₁'_le_a ht₂_pos ht₂_le y₀ d c W G k hk
    hd_hyp hW_hyp hcbp.2.2.2.2.1 hgam_bd
  have hH_bd4 := disk_H_bounds hP ha ha1 hK₁ hr₁'_pos hr₁'_le_a ht₄_pos ht₄_lt.le y₀ d c W G k hk
    hd_hyp hW_hyp hcbp.2.2.2.2.1 hgam_bd
  have hIρ_nonneg : 0 ≤ ∫ z in {z : E2 | ‖z - y₀‖ < ρ}, W z ^ 2 :=
    integral_nonneg fun z => sq_nonneg (W z)
  have hIKr_nonneg : 0 ≤ ∫ z in {z : E2 | ‖z - y₀‖ < K * r}, W z ^ 2 :=
    integral_nonneg fun z => sq_nonneg (W z)
  by_cases hpos : 0 < S.H Ap p t₄
  · have hpos_hh : 0 < S.hh Ap p t₄ := by
      rwa [h_hh_eq t₄ ht₄_pos ht₄_lt.le]
    have hp2 : 0 ≤ p 2 := by change (0 : ℝ) ≤ 2; norm_num
    have hSB_hh : SlopeBound K₀ 0 t₄ (S.hh Ap p) :=
      hslope (dU y₀ a) S 0 (fun _ => P⁻¹) True hbc p Ap hp2 hcp hcmir
        r₁' hr₁'_pos hr₁'_le_r₀ hsup_p hsup_mir t₄ ht₄_pos ht₄_lt hpos_hh
    have hSB_H : SlopeBound K₀ 0 t₄ (S.H Ap p) := by
      refine ⟨fun s hs hs4 => ?_, fun a₁ b₁ c₁ d₁ ha₁ hab hbc' hcd hd4 => ?_⟩
      · rw [← h_hh_eq s hs (le_trans hs4 ht₄_lt.le)]
        exact hSB_hh.1 s hs hs4
      · rw [← h_hh_eq a₁ ha₁ (le_trans (by linarith) ht₄_lt.le),
            ← h_hh_eq b₁ (by linarith) (le_trans (by linarith) ht₄_lt.le),
            ← h_hh_eq c₁ (by linarith) (le_trans (by linarith) ht₄_lt.le),
            ← h_hh_eq d₁ (by linarith) (le_trans hd4 ht₄_lt.le)]
        exact hSB_hh.2 a₁ b₁ c₁ d₁ ha₁ hab hbc' hcd hd4
    have hK2t1 : K₂ * t₁ = ρ := by
      dsimp [t₁]; exact mul_div_cancel₀ ρ hK₂_pos.ne'
    have ht2div : t₂ / K₂ = r := by
      dsimp [t₂]; exact mul_div_cancel_left₀ r hK₂_pos.ne'
    have hK2t4 : K₂ * t₄ = K * r := by
      dsimp [t₄, K]; ring
    have hlo2 : M⁻¹ * t₂ ^ 5 * Real.exp (-(M * t₂) * k) *
        (∫ z in {z : E2 | ‖z - y₀‖ < r}, W z ^ 2) ≤ S.H Ap p t₂ := by
      have h : M⁻¹ * t₂ ^ 5 * Real.exp (-M * k * t₂) *
          (∫ z in {z : E2 | ‖z - y₀‖ < t₂ / K₂}, W z ^ 2) ≤ S.H Ap p t₂ := hH_bd2.1
      rw [ht2div] at h
      have heq : -(M * t₂) * k = -M * k * t₂ := by ring
      rw [heq]
      exact h
    have hup1 : S.H Ap p t₁ ≤
        M * t₁ ^ 5 * Real.exp (M * t₁ * k) * (∫ z in {z : E2 | ‖z - y₀‖ < ρ}, W z ^ 2) := by
      have h : S.H Ap p t₁ ≤ M * t₁ ^ 5 * Real.exp (M * k * t₁) *
          (∫ z in {z : E2 | ‖z - y₀‖ < K₂ * t₁}, W z ^ 2) := hH_bd1.2
      rw [hK2t1] at h
      have heq : M * t₁ * k = M * k * t₁ := by ring
      rw [heq]
      exact h
    have hup4 : S.H Ap p t₄ ≤
        M * t₄ ^ 5 * Real.exp (M * t₄ * k) * (∫ z in {z : E2 | ‖z - y₀‖ < K * r}, W z ^ 2) := by
      have h : S.H Ap p t₄ ≤ M * t₄ ^ 5 * Real.exp (M * k * t₄) *
          (∫ z in {z : E2 | ‖z - y₀‖ < K₂ * t₄}, W z ^ 2) := hH_bd4.2
      rw [hK2t4] at h
      have heq : M * t₄ * k = M * k * t₄ := by ring
      rw [heq]
      exact h
    exact hcalc_imp k (S.H Ap p)
      (∫ z in {z : E2 | ‖z - y₀‖ < ρ}, W z ^ 2)
      (∫ z in {z : E2 | ‖z - y₀‖ < r}, W z ^ 2)
      (∫ z in {z : E2 | ‖z - y₀‖ < K * r}, W z ^ 2)
      hk hIρ_nonneg hIKr_nonneg hSB_H hlo2 hup1 hup4
  · push_neg at hpos
    have hcoef_pos : 0 < M⁻¹ * t₄ ^ 5 * Real.exp (-M * k * t₄) :=
      mul_pos (mul_pos (inv_pos.mpr (by linarith)) (pow_pos ht₄_pos 5)) (Real.exp_pos _)
    have hI4_le : ∫ z in {z : E2 | ‖z - y₀‖ < t₄ / K₂}, W z ^ 2 ≤ 0 := by
      have h1 : M⁻¹ * t₄ ^ 5 * Real.exp (-M * k * t₄) *
          (∫ z in {z : E2 | ‖z - y₀‖ < t₄ / K₂}, W z ^ 2) ≤ 0 := le_trans hH_bd4.1 hpos
      by_contra hgt
      push_neg at hgt
      linarith [mul_pos hcoef_pos hgt]
    have ht4div : t₄ / K₂ = 2 * r := by
      dsimp [t₄]
      have hne : K₂ ≠ 0 := hK₂_pos.ne'
      field_simp <;> ring
    rw [ht4div] at hI4_le
    have h2r_lt_a : 2 * r < a := by
      have h2K : 2 ≤ K := by dsimp [K]; nlinarith
      have h1 : 2 * r ≤ K * r := mul_le_mul_of_nonneg_right h2K hr.le
      have h2 : K * r ≤ K * r₁ := mul_le_mul_of_nonneg_left hrr₁ (by linarith)
      linarith
    have hIr_le : ∫ z in {z : E2 | ‖z - y₀‖ < r}, W z ^ 2 ≤
        ∫ z in {z : E2 | ‖z - y₀‖ < 2 * r}, W z ^ 2 := by
      refine setIntegral_mono_set
        (integrableOn_W_sq_ball (by linarith) h2r_lt_a (fun z hz => (hW_hyp z hz).1))
        (Filter.Eventually.of_forall fun z => sq_nonneg (W z))
        (Filter.Eventually.of_forall fun z (hz : ‖z - y₀‖ < r) => show ‖z - y₀‖ < 2 * r by linarith)
    refine le_trans (le_trans hIr_le hI4_le) ?_
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hIρ_nonneg _))
      (Real.rpow_nonneg hIKr_nonneg _)

end YauNodal.Boundary
