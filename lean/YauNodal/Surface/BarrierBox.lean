-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.ChartDefs

/-!
# A barrier in straightened coordinates

`BdryChart.barrier`: let `W ≤ 1` solve `div (a ∇W) + λ d W = 0` in a half box, with a Dirichlet or
Robin condition at `s = 0`. If `W ≤ 1 - m` on a segment at height `ρ` and `λ ≤ ε m`, then `W < 1`
near the origin. The constants `r, ρ, ε` depend only on the chart. The barrier is
`m/4 · (1 + s + K s² - 4 x²/r²)`, and the proof is the classical maximum principle.
-/

@[expose] public section


open MeasureTheory Set
open scoped Topology

noncomputable section

namespace YauNodal.Surface

open YauNodal.Boundary (E2 dvg2 box)

/-- A positive semidefinite symmetric matrix `a` with `a₀₀ > 0`, against a matrix whose quadratic
form is not negative. -/
lemma trace_nonneg {a00 a01 a11 P00 P01 P10 P11 : ℝ} (h0 : 0 < a00) (hdet : 0 ≤ a00 * a11 - a01 ^ 2)
    (hP : ∀ v0 v1 : ℝ, 0 ≤ v0 * v0 * P00 + v0 * v1 * P01 + v1 * v0 * P10 + v1 * v1 * P11) :
    0 ≤ a00 * P00 + a01 * P01 + a01 * P10 + a11 * P11 := by
  have h1 := hP a00 a01
  have h2 := hP 0 1
  have h3 : 0 ≤ (a00 * a11 - a01 ^ 2) * P11 := mul_nonneg hdet (by linarith)
  have h4 : 0 ≤ a00 * (a00 * P00 + a01 * P01 + a01 * P10 + a11 * P11) := by nlinarith
  exact nonneg_of_mul_nonneg_right h4 h0

/-- Second derivative test in one variable, necessary condition at a minimum. -/
lemma second_deriv_nonneg {g h : ℝ → ℝ} {h' : ℝ} (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (h t) t)
    (h0 : h 0 = 0) (hh : HasDerivAt h h' 0) (hmin : IsLocalMin g 0) : 0 ≤ h' := by
  by_contra hneg
  push Not at hneg
  have hd : deriv g =ᶠ[𝓝 0] h := by
    filter_upwards [hg] with t ht using ht.deriv
  have h2 : deriv (deriv g) 0 = h' := by rw [hd.deriv_eq, hh.deriv]
  have h1 : deriv g 0 = 0 := by rw [hd.eq_of_nhds, h0]
  have hmax : IsLocalMax g 0 :=
    isLocalMax_of_deriv_deriv_neg (by rw [h2]; exact hneg) h1 hg.self_of_nhds.continuousAt
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmin, hmax] with t h3 h4 using le_antisymm h4 h3
  have h5 : deriv g =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq, deriv_const]
  have h6 : deriv (deriv g) 0 = 0 := by rw [h5.deriv_eq, deriv_const]
  linarith

/-- A function that is not smaller than its value at the left end has no negative limit of
derivatives there. -/
lemma left_end_deriv {g h : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hgc : ContinuousOn g (Icc 0 ρ))
    (hhc : ContinuousOn h (Icc 0 ρ)) (hg : ∀ t ∈ Ioo 0 ρ, HasDerivAt g (h t) t)
    (hmin : ∀ t ∈ Icc 0 ρ, g 0 ≤ g t) : 0 ≤ h 0 := by
  by_contra hneg
  push Not at hneg
  have hev : ∀ᶠ t in 𝓝[Icc 0 ρ] 0, h t < 0 :=
    (hhc 0 (left_mem_Icc.2 hρ.le)).eventually (gt_mem_nhds hneg)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t₀ := min (δ / 2) (ρ / 2) with ht₀
  have ht0 : 0 < t₀ := lt_min (by linarith) (by linarith)
  have h1 : t₀ ≤ δ / 2 := min_le_left _ _
  have h2 : t₀ ≤ ρ / 2 := min_le_right _ _
  have hanti : StrictAntiOn g (Icc 0 t₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hgc.mono (Icc_subset_Icc_right (by linarith)))
    intro t ht
    rw [interior_Icc] at ht
    rw [(hg t ⟨ht.1, by linarith [ht.2]⟩).deriv]
    apply hsub
    refine ⟨?_, ht.1.le, by linarith [ht.2]⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    linarith [ht.2]
  have h3 := hanti (left_mem_Icc.2 ht0.le) (right_mem_Icc.2 ht0.le) ht0
  have h4 := hmin t₀ ⟨ht0.le, by linarith⟩
  linarith

/-- The divergence of `a G` in coordinates. -/
lemma dvg2_mulVec {a : E2 → Matrix (Fin 2) (Fin 2) ℝ} {G : E2 → E2} {z : E2}
    (ha : ∀ i j, DifferentiableAt ℝ (fun z => a z i j) z) (hG : DifferentiableAt ℝ G z) :
    dvg2 (fun z => (a z).mulVec (G z)) z = ∑ i, ∑ j,
      (fderiv ℝ (fun z => a z i j) z (Pi.single i 1) * G z j +
        a z i j * fderiv ℝ G z (Pi.single i 1) j) := by
  have hGj : ∀ j, HasFDerivAt (fun z => G z j) ((ContinuousLinearMap.proj j).comp (fderiv ℝ G z)) z :=
    fun j => (hasFDerivAt_pi'.1 hG.hasFDerivAt) j
  have hi : ∀ i, HasFDerivAt (fun z => (a z).mulVec (G z) i)
      (∑ j, (a z i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
        (fderiv ℝ G z)) + G z j • fderiv ℝ (fun z => a z i j) z)) z := by
    intro i
    have := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => ((ha i j).hasFDerivAt.mul (hGj j)))
    exact this
  have hall : HasFDerivAt (fun z => (a z).mulVec (G z)) (ContinuousLinearMap.pi fun i =>
      (∑ j, (a z i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
        (fderiv ℝ G z)) + G z j • fderiv ℝ (fun z => a z i j) z))) z :=
    hasFDerivAt_pi.2 hi
  unfold dvg2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hall.fderiv]
  simp only [ContinuousLinearMap.coe_pi', sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

/-- Entries of a symmetric elliptic matrix. -/
lemma entries_of_elliptic {a : Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} (hl : 0 < lam)
    (hs : a.transpose = a) (hlo : ∀ ξ : E2, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ a.mulVec ξ)
    (hup : ∀ ξ : E2, ξ ⬝ᵥ a.mulVec ξ ≤ Lam * (ξ ⬝ᵥ ξ)) :
    a 1 0 = a 0 1 ∧ lam ≤ a 0 0 ∧ a 0 0 ≤ Lam ∧ lam ≤ a 1 1 ∧ 0 ≤ a 0 0 * a 1 1 - a 0 1 ^ 2 := by
  have h10 : a 1 0 = a 0 1 := by
    have := congrFun (congrFun hs 0) 1
    simpa [Matrix.transpose_apply] using this
  have e1 := hlo ![1, 0]
  have e2 := hup ![1, 0]
  have e3 := hlo ![0, 1]
  have e4 := hlo ![a 0 1, -a 0 0]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h10] at e1 e2 e3 e4
  have h00 : lam ≤ a 0 0 := by linarith
  refine ⟨h10, h00, by linarith, by linarith, ?_⟩
  have h5 : 0 ≤ a 0 0 * (a 0 0 * a 1 1 - a 0 1 ^ 2) := by
    have : 0 ≤ lam * (a 0 1 * a 0 1 + -a 0 0 * -a 0 0) := by
      apply mul_nonneg hl.le
      nlinarith [sq_nonneg (a 0 1), sq_nonneg (a 0 0)]
    nlinarith
  exact nonneg_of_mul_nonneg_right h5 (by linarith)

/-- A vector of the plane in terms of the unit vectors. -/
lemma vec_eq (v : E2) : v = v 0 • (Pi.single 0 1 : E2) + v 1 • (Pi.single 1 1 : E2) := by
  ext i
  fin_cases i <;> simp

/-- A linear map on a vector of the plane. -/
lemma clm_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E2 →L[ℝ] F) (v : E2) :
    L v = v 0 • L (Pi.single 0 1) + v 1 • L (Pi.single 1 1) := by
  conv_lhs => rw [vec_eq v]
  rw [map_add, map_smul, map_smul]

/-- The conditions at an interior minimum of `1 - W - m β`, where
`β = (1 + s + K s² - 4 x² / r²) / 4`. -/
lemma interior_min {W : E2 → ℝ} {G : E2 → E2} {m K r : ℝ} {z : E2}
    (hW : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ W y ∧ ∀ i, fderiv ℝ W y (Pi.single i 1) = G y i)
    (hG : DifferentiableAt ℝ G z)
    (hmin : IsLocalMin (fun y : E2 => 1 - W y - m * ((1 + y 1 + K * y 1 ^ 2 - 4 * y 0 ^ 2 / r ^ 2) / 4)) z) :
    G z 0 = 2 * m * z 0 / r ^ 2 ∧ G z 1 = -(m * (1 + 2 * K * z 1) / 4) ∧
    ∀ v0 v1 : ℝ, 0 ≤ v0 * v0 * (-fderiv ℝ G z (Pi.single 0 1) 0 + 2 * m / r ^ 2) +
      v0 * v1 * (-fderiv ℝ G z (Pi.single 0 1) 1) + v1 * v0 * (-fderiv ℝ G z (Pi.single 1 1) 0) +
      v1 * v1 * (-fderiv ℝ G z (Pi.single 1 1) 1 - m * K / 2) := by
  have hline : ∀ (v : E2) (t : ℝ), HasDerivAt (fun t : ℝ => z + t • v) v t := by
    intro v t
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hcoord : ∀ (v : E2) (i : Fin 2) (t : ℝ), HasDerivAt (fun t : ℝ => (z + t • v) i) (v i) t :=
    fun v i t => (hasDerivAt_pi.1 (hline v t)) i
  have hct : ∀ v : E2, Filter.Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    intro v
    have : ContinuousAt (fun t : ℝ => z + t • v) 0 := (hline v 0).continuousAt
    simpa [ContinuousAt] using this
  -- the function along a line, and its derivative
  have hfirst : ∀ v : E2, ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt
      (fun t : ℝ => 1 - W (z + t • v) - m * ((1 + (z + t • v) 1 + K * (z + t • v) 1 ^ 2 -
        4 * (z + t • v) 0 ^ 2 / r ^ 2) / 4))
      (-(v 0 * G (z + t • v) 0 + v 1 * G (z + t • v) 1) - m * ((v 1 + K * (2 * (z + t • v) 1 * v 1) -
        4 * (2 * (z + t • v) 0 * v 0) / r ^ 2) / 4)) t := by
    intro v
    filter_upwards [(hct v).eventually hW] with t ht
    have h1 : HasDerivAt (fun t : ℝ => W (z + t • v)) (v 0 * G (z + t • v) 0 + v 1 * G (z + t • v) 1) t := by
      have h := ht.1.hasFDerivAt.comp_hasDerivAt t (hline v t)
      have h2 : fderiv ℝ W (z + t • v) v = v 0 * G (z + t • v) 0 + v 1 * G (z + t • v) 1 := by
        rw [clm_vec, ht.2, ht.2, smul_eq_mul, smul_eq_mul]
      rw [h2] at h
      exact h
    have h3 : HasDerivAt (fun t : ℝ => (z + t • v) 1 ^ 2) (2 * (z + t • v) 1 * v 1) t := by
      have h := (hcoord v 1 t).fun_pow 2
      simpa using h
    have h4 : HasDerivAt (fun t : ℝ => (z + t • v) 0 ^ 2) (2 * (z + t • v) 0 * v 0) t := by
      have h := (hcoord v 0 t).fun_pow 2
      simpa using h
    have h5 := ((((hcoord v 1 t).const_add 1).add (h3.const_mul K)).sub
      ((h4.const_mul 4).div_const (r ^ 2))).div_const 4
    exact (h1.const_sub 1).sub (h5.const_mul m)
  have hminv : ∀ v : E2, IsLocalMin (fun t : ℝ => 1 - W (z + t • v) - m * ((1 + (z + t • v) 1 +
      K * (z + t • v) 1 ^ 2 - 4 * (z + t • v) 0 ^ 2 / r ^ 2) / 4)) 0 := by
    intro v
    have := (hct v).eventually hmin
    filter_upwards [this] with t ht
    simpa using ht
  have hzero : ∀ v : E2, -(v 0 * G z 0 + v 1 * G z 1) - m * ((v 1 + K * (2 * z 1 * v 1) -
      4 * (2 * z 0 * v 0) / r ^ 2) / 4) = 0 := by
    intro v
    have h := (hminv v).hasDerivAt_eq_zero (hfirst v).self_of_nhds
    simpa using h
  have hG0 : G z 0 = 2 * m * z 0 / r ^ 2 := by
    have h := hzero ![1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    linear_combination -h
  have hG1 : G z 1 = -(m * (1 + 2 * K * z 1) / 4) := by
    have h := hzero ![0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    linear_combination -h
  refine ⟨hG0, hG1, fun v0 v1 => ?_⟩
  set v : E2 := ![v0, v1] with hv
  have hv0 : v 0 = v0 := rfl
  have hv1 : v 1 = v1 := rfl
  have hGl : ∀ j, HasDerivAt (fun t : ℝ => G (z + t • v) j) (fderiv ℝ G z v j) 0 := by
    intro j
    have h1 : HasFDerivAt G (fderiv ℝ G z) (z + (0 : ℝ) • v) := by simpa using hG.hasFDerivAt
    exact (hasDerivAt_pi.1 (h1.comp_hasDerivAt 0 (hline v 0))) j
  have hsecond : HasDerivAt (fun t : ℝ => -(v 0 * G (z + t • v) 0 + v 1 * G (z + t • v) 1) -
      m * ((v 1 + K * (2 * (z + t • v) 1 * v 1) - 4 * (2 * (z + t • v) 0 * v 0) / r ^ 2) / 4))
      (-(v 0 * fderiv ℝ G z v 0 + v 1 * fderiv ℝ G z v 1) -
        m * ((K * (2 * v 1 * v 1) - 4 * (2 * v 0 * v 0) / r ^ 2) / 4)) 0 := by
    have h1 := (((hGl 0).const_mul (v 0)).add ((hGl 1).const_mul (v 1))).neg
    have h2 := (((((hcoord v 1 0).const_mul 2).mul_const (v 1)).const_mul K).const_add (v 1)).sub
      (((((hcoord v 0 0).const_mul 2).mul_const (v 0)).const_mul 4).div_const (r ^ 2))
    exact h1.sub ((h2.div_const 4).const_mul m)
  have hnn := second_deriv_nonneg (hfirst v) (by simpa using hzero v) hsecond (hminv v)
  have hlin : ∀ j, fderiv ℝ G z v j = v0 * fderiv ℝ G z (Pi.single 0 1) j +
      v1 * fderiv ℝ G z (Pi.single 1 1) j := by
    intro j
    rw [clm_vec]
    simp [hv0, hv1]
  rw [hlin, hlin, hv0, hv1] at hnn
  have e : v0 * v0 * (-fderiv ℝ G z (Pi.single 0 1) 0 + 2 * m / r ^ 2) +
      v0 * v1 * (-fderiv ℝ G z (Pi.single 0 1) 1) + v1 * v0 * (-fderiv ℝ G z (Pi.single 1 1) 0) +
      v1 * v1 * (-fderiv ℝ G z (Pi.single 1 1) 1 - m * K / 2) =
      -(v0 * (v0 * fderiv ℝ G z (Pi.single 0 1) 0 + v1 * fderiv ℝ G z (Pi.single 1 1) 0) +
        v1 * (v0 * fderiv ℝ G z (Pi.single 0 1) 1 + v1 * fderiv ℝ G z (Pi.single 1 1) 1)) -
        m * ((K * (2 * v1 * v1) - 4 * (2 * v0 * v0) / r ^ 2) / 4) := by ring
  rw [e]
  exact hnn

/-- The arithmetic at an interior minimum. -/
lemma interior_arith {lam Lam C₀ K r ρ m ev d W x s : ℝ} {a00 a01 a11 G0 G1 H00 H01 H10 H11
    D000 D001 D110 D111 : ℝ} (hC : 0 < C₀) (hr : 0 < r) (hm : 0 < m)
    (hK : 0 < K) (hKeq : K * lam = 1 + 2 * C₀ + 16 * C₀ / r + 8 * Lam / r ^ 2)
    (hρ : ρ * (4 * C₀) ≤ lam) (hx : |x| ≤ r) (hs0 : 0 ≤ s) (hsρ : s ≤ ρ)
    (hG0 : G0 = 2 * m * x / r ^ 2) (hG1 : G1 = -(m * (1 + 2 * K * s) / 4))
    (h00 : a00 ≤ Lam) (h11 : lam ≤ a11)
    (hD1 : |D000| ≤ C₀) (hD2 : |D001| ≤ C₀) (hD3 : |D110| ≤ C₀) (hD4 : |D111| ≤ C₀)
    (heq : (D000 * G0 + a00 * H00 + (D001 * G1 + a01 * H01)) +
      (D110 * G0 + a01 * H10 + (D111 * G1 + a11 * H11)) + ev * d * W = 0)
    (htr : 0 ≤ a00 * (-H00 + 2 * m / r ^ 2) + a01 * (-H01) + a01 * (-H10) + a11 * (-H11 - m * K / 2)) :
    m / 4 ≤ ev * d * W := by
  have e1 : (D000 + D110) * G0 ≤ m * (4 * C₀ / r) := by
    have hG0' : |G0| ≤ 2 * m / r := by
      rw [hG0, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * m), abs_of_pos (by positivity : 0 < r ^ 2),
        div_le_div_iff₀ (by positivity) hr]
      nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * m * r)]
    have h1 : |D000 + D110| ≤ 2 * C₀ := (abs_add_le _ _).trans (by linarith)
    calc (D000 + D110) * G0 ≤ |(D000 + D110) * G0| := le_abs_self _
      _ = |D000 + D110| * |G0| := abs_mul _ _
      _ ≤ 2 * C₀ * (2 * m / r) := mul_le_mul h1 hG0' (abs_nonneg _) (by linarith)
      _ = m * (4 * C₀ / r) := by ring
  have e2 : (D001 + D111) * G1 ≤ m * (C₀ / 2 + K * lam / 4) := by
    have hKs : 0 ≤ K * s := mul_nonneg hK.le hs0
    have hG1' : |G1| = m * (1 + 2 * K * s) / 4 := by
      rw [hG1, abs_neg, abs_of_nonneg]
      have : 0 ≤ 1 + 2 * K * s := by linarith
      positivity
    have h1 : |D001 + D111| ≤ 2 * C₀ := (abs_add_le _ _).trans (by linarith)
    have h2 : C₀ * (K * s) ≤ K * lam / 4 := by
      have h3 : s * (4 * C₀) ≤ lam := (mul_le_mul_of_nonneg_right hsρ (by linarith)).trans hρ
      nlinarith [mul_le_mul_of_nonneg_left h3 hK.le]
    calc (D001 + D111) * G1 ≤ |(D001 + D111) * G1| := le_abs_self _
      _ = |D001 + D111| * |G1| := abs_mul _ _
      _ ≤ 2 * C₀ * (m * (1 + 2 * K * s) / 4) := by
          rw [hG1']
          apply mul_le_mul_of_nonneg_right h1
          have : 0 ≤ 1 + 2 * K * s := by linarith
          positivity
      _ = m * (C₀ / 2 + C₀ * (K * s)) := by ring
      _ ≤ m * (C₀ / 2 + K * lam / 4) := by
          apply mul_le_mul_of_nonneg_left _ hm.le
          linarith
  have e3 : a00 * (2 * m / r ^ 2) ≤ m * (2 * Lam / r ^ 2) := by
    calc a00 * (2 * m / r ^ 2) ≤ Lam * (2 * m / r ^ 2) := mul_le_mul_of_nonneg_right h00 (by positivity)
      _ = m * (2 * Lam / r ^ 2) := by ring
  have e4 : m * (K * lam / 2) ≤ a11 * (m * K / 2) := by
    calc m * (K * lam / 2) = lam * (m * K / 2) := by ring
      _ ≤ a11 * (m * K / 2) := mul_le_mul_of_nonneg_right h11 (by positivity)
  have e5 : m * (4 * C₀ / r) + m * (C₀ / 2 + K * lam / 4) + m * (2 * Lam / r ^ 2) - m * (K * lam / 2) =
      -(m / 4) := by
    rw [hKeq]; ring
  nlinarith

open OAI.SharpNodal (Plane)
open scoped ContDiff Manifold Bundle

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S]
  [Bundle.RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

lemma mem_halfBox_of {R r ρ : ℝ} (hr : r < R) (hρ : ρ < R) {z : E2} (h0 : |z 0| ≤ r)
    (h1 : 0 ≤ z 1) (h2 : z 1 ≤ ρ) : z ∈ halfBox R :=
  ⟨⟨lt_of_le_of_lt h0 hr, by rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 hρ⟩, h1⟩

lemma vec2_eq {z : E2} {s : ℝ} (h : z 1 = s) : z = ![z 0, s] := by
  ext i
  fin_cases i <;> simp [h]

/-- The barrier in a boundary chart. -/
theorem BdryChart.barrier {M : Set S} {V σ τ : S → ℝ} (B : BdryChart M V σ τ) :
    ∃ r ρ ε : ℝ, 0 < r ∧ r < B.R ∧ 0 < ρ ∧ ρ < B.R ∧ 0 < ε ∧
      ∀ (W : E2 → ℝ) (G : E2 → E2) (ev m : ℝ), 0 < ev → 0 < m → m ≤ 1 → ev ≤ ε * m →
        ContinuousOn W (halfBox B.R) → ContinuousOn G (halfBox B.R) →
        (∀ z ∈ halfBox B.R, 0 < z 1 → DifferentiableAt ℝ W z ∧
          ∀ i, fderiv ℝ W z (Pi.single i 1) = G z i) →
        (∀ z ∈ halfBox B.R, 0 < z 1 → DifferentiableAt ℝ G z) →
        (∀ z ∈ halfBox B.R, 0 < z 1 →
          dvg2 (fun z => (B.a z).mulVec (G z)) z + ev * B.d z * W z = 0) →
        ((∀ x, |x| < B.R → W ![x, 0] = 0) ∨ ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |x| < B.R →
          ((B.a ![x, 0]).mulVec (G ![x, 0])) 1 = A * B.b x * W ![x, 0]) →
        (∀ z ∈ halfBox B.R, W z ≤ 1) →
        (∀ x, |x| ≤ r → W ![x, ρ] ≤ 1 - m) →
        ∀ z : E2, |z 0| ≤ r / 4 → 0 ≤ z 1 → z 1 ≤ ρ → W z < 1 := by
  have hR := B.R_pos
  have hl := B.lam_pos
  have hLam : 0 < B.Lam := hl.trans_le B.lam_le
  have hC := B.C₀_pos
  set r := B.R / 2 with hr
  have hr0 : 0 < r := by positivity
  set K := (1 + 2 * B.C₀ + 16 * B.C₀ / r + 8 * B.Lam / r ^ 2) / B.lam with hK
  have hK0 : 0 < K := by positivity
  have hKeq : K * B.lam = 1 + 2 * B.C₀ + 16 * B.C₀ / r + 8 * B.Lam / r ^ 2 := by
    rw [hK]; field_simp
  set ρ := min (B.R / 2) (min (B.lam / (4 * B.C₀)) (1 / (1 + K))) with hρ
  have hρ0 : 0 < ρ := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρ1 : ρ ≤ B.R / 2 := min_le_left _ _
  have hρ2 : ρ * (4 * B.C₀) ≤ B.lam :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ * (1 + K) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hρ4 : ρ ≤ 1 := by nlinarith
  have hrR : r < B.R := by rw [hr]; linarith
  have hρR : ρ < B.R := by linarith
  refine ⟨r, ρ, 1 / (8 * B.Lam), hr0, hrR, hρ0, hρR, by positivity, ?_⟩
  intro W G ev m hev hm hm1 hevm hWc hGc hWd hGd heqn hbc hW1 htop z₀ hz₀ hz₀1 hz₀2
  by_contra hcon
  push Not at hcon
  -- the barrier
  set β : E2 → ℝ := fun y => (1 + y 1 + K * y 1 ^ 2 - 4 * y 0 ^ 2 / r ^ 2) / 4 with hβ
  set f : E2 → ℝ := fun y => 1 - W y - m * β y with hf
  set D : Set E2 := Icc (![-r, 0] : E2) ![r, ρ] with hD
  have hmem : ∀ y : E2, y ∈ D ↔ |y 0| ≤ r ∧ 0 ≤ y 1 ∧ y 1 ≤ ρ := by
    intro y
    rw [hD, mem_Icc, Pi.le_def, Pi.le_def]
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_le]
    tauto
  have hDsub : D ⊆ halfBox B.R := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := (hmem y).1 hy
    exact mem_halfBox_of hrR hρR h1 h2 h3
  have hβc : Continuous β := by
    rw [hβ]; fun_prop
  have hfc : ContinuousOn f D :=
    (continuousOn_const.sub (hWc.mono hDsub)).sub (continuousOn_const.mul hβc.continuousOn)
  -- bounds of the barrier
  have hs2 : ∀ s : ℝ, 0 ≤ s → s ≤ ρ → s + K * s ^ 2 ≤ 1 := by
    intro s h0 h1
    have h2 : s ^ 2 ≤ s := by nlinarith
    have h3 : s * (1 + K) ≤ ρ * (1 + K) := mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 hK0.le]
  have hβup : ∀ y ∈ D, β y ≤ 1 / 2 := by
    intro y hy
    obtain ⟨-, h2, h3⟩ := (hmem y).1 hy
    have h4 := hs2 _ h2 h3
    have h5 : 0 ≤ 4 * y 0 ^ 2 / r ^ 2 := by positivity
    simp only [hβ]
    linarith
  have hz₀D : z₀ ∈ D := (hmem z₀).2 ⟨hz₀.trans (by linarith), hz₀1, hz₀2⟩
  have hβz₀ : 0 < β z₀ := by
    have h1 : 4 * z₀ 0 ^ 2 / r ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : z₀ 0 ^ 2 ≤ (r / 4) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hz₀).1]) (abs_le.1 hz₀).2
      nlinarith
    have h2 : 0 ≤ K * z₀ 1 ^ 2 := by positivity
    simp only [hβ]
    linarith
  have hfz₀ : f z₀ < 0 := by
    have := mul_pos hm hβz₀
    simp only [hf]
    linarith
  obtain ⟨z, hzD, hzmin⟩ := (isCompact_Icc : IsCompact D).exists_isMinOn ⟨z₀, hz₀D⟩ hfc
  have hfz : f z < 0 := (hzmin hz₀D).trans_lt hfz₀
  obtain ⟨hz0, hz1, hz2⟩ := (hmem z).1 hzD
  have hzbox : z ∈ halfBox B.R := hDsub hzD
  have hβz := hβup z hzD
  have hmβ : m * β z ≤ m / 2 := by nlinarith
  have hWpos : 0 < W z := by
    simp only [hf] at hfz
    linarith
  -- not on the top
  have hz2' : z 1 < ρ := by
    refine lt_of_le_of_ne hz2 fun h => ?_
    have h1 := htop (z 0) hz0
    rw [← vec2_eq h] at h1
    simp only [hf] at hfz
    linarith
  -- not on the sides
  have hz0' : |z 0| < r := by
    refine lt_of_le_of_ne hz0 fun h => ?_
    have h1 : z 0 ^ 2 = r ^ 2 := by rw [← sq_abs, h]
    have h2 : 4 * z 0 ^ 2 / r ^ 2 = 4 := by rw [h1]; field_simp
    have h3 := hs2 _ hz1 hz2
    have h4 : β z ≤ 0 := by
      simp only [hβ]
      linarith
    have h5 : m * β z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le h4
    have h6 := hW1 z hzbox
    simp only [hf] at hfz
    linarith
  obtain ⟨a10, a00l, a00u, a11l, adet⟩ := entries_of_elliptic hl (B.symm z hzbox) (B.lower z hzbox)
    (B.upper z hzbox)
  rcases hz1.eq_or_lt with hz1 | hz1
  · -- the point is on the boundary
    have hz1 : z 1 = 0 := hz1.symm
    have hzv : z = ![z 0, 0] := vec2_eq hz1
    have hpt : ∀ s : ℝ, 0 ≤ s → s ≤ ρ → (![z 0, s] : E2) ∈ D := fun s h0 h1 =>
      (hmem _).2 ⟨by simpa using hz0, by simpa using h0, by simpa using h1⟩
    have hcurve : Continuous fun s : ℝ => (![z 0, s] : E2) := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    have hmaps : MapsTo (fun s : ℝ => (![z 0, s] : E2)) (Icc 0 ρ) D := fun s hs => hpt s hs.1 hs.2
    have hder : 0 ≤ -G ![z 0, 0] 1 - m * ((1 + K * (2 * 0)) / 4) := by
      refine left_end_deriv (g := fun s => f ![z 0, s])
        (h := fun s => -G ![z 0, s] 1 - m * ((1 + K * (2 * s)) / 4)) hρ0
        (hfc.comp hcurve.continuousOn hmaps) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (by fun_prop)
        exact ((continuous_apply (1 : Fin 2)).comp_continuousOn
          ((hGc.mono hDsub).comp hcurve.continuousOn hmaps)).neg
      · intro s hs
        have hsb : (![z 0, s] : E2) ∈ halfBox B.R := hDsub (hpt s hs.1.le hs.2.le)
        obtain ⟨h1, h2⟩ := hWd _ hsb (by simpa using hs.1)
        have h3 : HasDerivAt (fun s : ℝ => (![z 0, s] : E2)) (Pi.single 1 1) s := by
          refine hasDerivAt_pi.2 fun i => ?_
          fin_cases i
          · simpa using hasDerivAt_const s (z 0)
          · simpa using hasDerivAt_id' s
        have h4 : HasDerivAt (fun s : ℝ => W ![z 0, s]) (G ![z 0, s] 1) s := by
          rw [← h2 1]
          exact h1.hasFDerivAt.comp_hasDerivAt s h3
        have h5 : HasDerivAt (fun s : ℝ => (1 + s + K * s ^ 2 - 4 * z 0 ^ 2 / r ^ 2) / 4)
            ((1 + K * (2 * s)) / 4) s := by
          have h6 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
            simpa using (hasDerivAt_id s).fun_pow 2
          exact ((((hasDerivAt_id s).const_add 1).add (h6.const_mul K)).sub_const _).div_const 4
        have h7 := (h4.const_sub 1).sub (h5.const_mul m)
        convert! h7 using 1
      · intro s hs
        have := hzmin (hpt s hs.1 hs.2)
        rw [hzv] at this
        simpa using this
    have hG1 : G z 1 < 0 := by
      rw [← hzv] at hder
      linarith
    have hzR : |z 0| < B.R := hz0'.trans hrR
    rcases hbc with hbc | ⟨A, hA, hbc⟩
    · have := hbc (z 0) hzR
      rw [← hzv] at this
      linarith
    · have h1 := hbc (z 0) hzR
      rw [← hzv] at h1
      have h2 : ((B.a z).mulVec (G z)) 1 = B.a z 1 1 * G z 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a10, B.block z hzbox hz1]
      rw [h2] at h1
      have h3 : 0 ≤ A * B.b (z 0) * W z :=
        mul_nonneg (mul_nonneg hA (hl.le.trans (B.b_lower _ hzR))) hWpos.le
      have h4 : B.a z 1 1 * G z 1 < 0 := mul_neg_of_pos_of_neg (by linarith) hG1
      linarith
  · -- the point is inside
    have hnhds : ∀ᶠ y : E2 in 𝓝 z, |y 0| < r ∧ 0 < y 1 ∧ y 1 < ρ := by
      have c0 : Continuous fun y : E2 => |y 0| := by fun_prop
      have c1 : Continuous fun y : E2 => y 1 := by fun_prop
      exact ((c0.tendsto z).eventually (gt_mem_nhds hz0')).and
        (((c1.tendsto z).eventually (lt_mem_nhds hz1)).and
          ((c1.tendsto z).eventually (gt_mem_nhds hz2')))
    have hmin : IsLocalMin f z := by
      filter_upwards [hnhds] with y hy
      exact hzmin ((hmem y).2 ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩)
    have hWe : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ W y ∧
        ∀ i, fderiv ℝ W y (Pi.single i 1) = G y i := by
      filter_upwards [hnhds] with y hy
      exact hWd y (mem_halfBox_of hrR hρR hy.1.le hy.2.1.le hy.2.2.le) hy.2.1
    obtain ⟨hG0, hG1, hquad⟩ := interior_min hWe (hGd z hzbox hz1) hmin
    have htr := trace_nonneg (hl.trans_le a00l) adet hquad
    have heq := heqn z hzbox hz1
    rw [dvg2_mulVec (B.diff_a z hzbox hz1) (hGd z hzbox hz1)] at heq
    simp only [Fin.sum_univ_two, a10] at heq
    have hbd := B.bound_da z hzbox hz1
    have hfin := interior_arith hC hr0 hm hK0 hKeq hρ2 hz0 hz1.le hz2 hG0 hG1 a00u a11l
      (hbd 0 0 0) (hbd 0 1 0) (hbd 1 0 1) (hbd 1 1 1) heq htr
    have hd0 : 0 < B.d z := hl.trans_le (B.d_lower z hzbox)
    have h1 : ev * B.d z * W z ≤ ev * B.Lam := by
      have h2 : ev * B.d z ≤ ev * B.Lam := mul_le_mul_of_nonneg_left (B.d_upper z hzbox) hev.le
      have h3 : ev * B.d z * W z ≤ ev * B.d z * 1 :=
        mul_le_mul_of_nonneg_left (hW1 z hzbox) (by positivity)
      linarith
    have h4 : ev * B.Lam ≤ m / 8 := by
      have h5 := mul_le_mul_of_nonneg_right hevm hLam.le
      have h6 : 1 / (8 * B.Lam) * m * B.Lam = m / 8 := by field_simp
      linarith
    linarith

end YauNodal.Surface
