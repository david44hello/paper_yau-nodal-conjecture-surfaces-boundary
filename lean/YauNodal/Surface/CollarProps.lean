-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Collar

/-!
# The collar map near the base point (plane part)

All properties hold for `z` in a neighbourhood of `0`: the coefficients are Lipschitz and elliptic,
the potential is bounded, the map is bi-Lipschitz and open, and `s > 0` corresponds to the side
`y₁ > f(y₀)`.
-/

@[expose] public section


open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane coordPartial)
open YauNodal.Boundary (E2 dvg2 box)

lemma abs_apply_single_le (T : E2 →L[ℝ] ℝ) (l : Fin 2) : |T (Pi.single l 1)| ≤ ‖T‖ := by
  have h := T.le_opNorm (Pi.single l 1)
  rwa [Pi.norm_single, norm_one, mul_one] at h

/-- A family of symmetric matrices `(p, q; q, r)` that is continuous at a point and positive
definite there is uniformly elliptic nearby. -/
lemma eventually_elliptic {X : Type*} [TopologicalSpace X] {x : X} {p q r : X → ℝ}
    (hp : ContinuousAt p x) (hq : ContinuousAt q x) (hr : ContinuousAt r x) (h1 : 0 < r x)
    (h2 : 0 < p x * r x - q x ^ 2) : ∃ lam Lam : ℝ, 0 < lam ∧ ∀ᶠ y in 𝓝 x, ∀ s t : ℝ,
      lam * (s * s + t * t) ≤ p y * s ^ 2 + 2 * q y * s * t + r y * t ^ 2 ∧
      p y * s ^ 2 + 2 * q y * s * t + r y * t ^ 2 ≤ Lam * (s * s + t * t) := by
  have hp0 : 0 < p x := by
    by_contra h
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) h1.le
    nlinarith [sq_nonneg (q x)]
  set D := p x * r x - q x ^ 2 with hD
  set T := p x + r x with hT
  have hT0 : 0 < T := add_pos hp0 h1
  have e1 : ∀ᶠ y in 𝓝 x, p y + r y < T + 1 := (hp.add hr).eventually_lt_const (lt_add_one _)
  have e2 : ∀ᶠ y in 𝓝 x, D / 2 < p y * r y - q y ^ 2 :=
    ((hp.mul hr).sub (hq.pow 2)).eventually_const_lt (half_lt_self h2)
  have e3 : ∀ᶠ y in 𝓝 x, 0 < r y := hr.eventually_const_lt h1
  have e4 : ∀ᶠ y in 𝓝 x, 0 < p y := hp.eventually_const_lt hp0
  refine ⟨D / 2 / (T + 1), T + 1, div_pos (half_pos h2) (by linarith), ?_⟩
  filter_upwards [e1, e2, e3, e4] with y y1 y2 y3 y4 s t
  have hD2 : 0 < D / 2 := half_pos h2
  set Q := p y * s ^ 2 + 2 * q y * s * t + r y * t ^ 2 with hQ
  have key : (p y + r y) * Q = (p y * r y - q y ^ 2) * (s * s + t * t) +
      ((p y * s + q y * t) ^ 2 + (q y * s + r y * t) ^ 2) := by rw [hQ]; ring
  have hst : 0 ≤ s * s + t * t := add_nonneg (mul_self_nonneg s) (mul_self_nonneg t)
  have k1 : D / 2 * (s * s + t * t) ≤ (p y + r y) * Q := by
    rw [key]
    have := mul_le_mul_of_nonneg_right y2.le hst
    have h3 := sq_nonneg (p y * s + q y * t)
    have h4 := sq_nonneg (q y * s + r y * t)
    linarith
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ (p y + r y) * Q := le_trans (mul_nonneg hD2.le hst) k1
    exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right y1.le hQ0
    linarith
  · have k2 : 0 ≤ r y * s ^ 2 - 2 * q y * s * t + p y * t ^ 2 := by
      have k3 : p y * (r y * s ^ 2 - 2 * q y * s * t + p y * t ^ 2) =
        (p y * t - q y * s) ^ 2 + (p y * r y - q y ^ 2) * s ^ 2 := by ring
      refine (mul_nonneg_iff_of_pos_left y4).1 ?_
      rw [k3]
      have : 0 ≤ p y * r y - q y ^ 2 := by linarith
      positivity
    have k4 : Q ≤ (p y + r y) * (s * s + t * t) := by rw [hQ]; nlinarith [k2]
    exact k4.trans (mul_le_mul_of_nonneg_right y1.le hst)

namespace Collar

variable {a b c : Plane → ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {τ₀ : ℝ → ℝ} {φ₀ φ₁ ψ : E2 → ℝ}
  (h : Collar a b c f x₀ τ₀ φ₀ φ₁ ψ)
include h

lemma base : pt2 (φ₀ 0) (φ₁ 0) = pt2 x₀ (f x₀) := by
  rw [← line_zero, h.val₀, h.val₁, add_zero]

lemma contDiff_Y : ContDiff ℝ 1 fun z => pt2 (φ₀ z) (φ₁ z) := contDiff_pt2 h.c1₀ h.c1₁

lemma tendsto_Y : Tendsto (fun z => pt2 (φ₀ z) (φ₁ z)) (𝓝 0) (𝓝 (pt2 x₀ (f x₀))) := by
  have := h.contDiff_Y.continuous.tendsto 0
  rwa [h.base] at this

variable (hm : ∀ᶠ y in 𝓝 (pt2 x₀ (f x₀)), MetAt a b c y)
include hm

lemma metAt : ∀ᶠ z in 𝓝 (0 : E2), MetAt a b c (pt2 (φ₀ z) (φ₁ z)) := h.tendsto_Y.eventually hm

lemma metAt_zero : MetAt a b c (pt2 (φ₀ 0) (φ₁ 0)) := (h.metAt hm).self_of_nhds

lemma jac_zero : 0 < jac φ₀ φ₁ 0 := by
  have hm0 := h.metAt_zero hm
  rw [h.base] at hm0
  have e0 := h.ds₀.self_of_nhds
  have e1 := h.ds₁.self_of_nhds
  have h1 := hm0.form_pos (deriv f x₀)
  rw [← line_zero, jac, e0, e1, h.dx₀, h.dx₁, add_zero]
  refine h1.trans_le (le_of_eq ?_)
  ring

lemma metA_zero : 0 < metA a b c φ₀ φ₁ 0 := by
  have hm0 := h.metAt_zero hm
  have h1 := hm0.form_pos (deriv f x₀)
  rw [metA, ← line_zero, h.dx₀, h.dx₁, add_zero, line_zero]
  refine h1.trans_le (le_of_eq ?_)
  ring

lemma metC_zero : 0 < metC a b c φ₀ φ₁ 0 := by
  have hm0 := h.metAt_zero hm
  have e0 := h.ds₀.self_of_nhds
  have e1 := h.ds₁.self_of_nhds
  rw [metC, h.base, ← line_zero, e0, e1, add_zero]
  rw [h.base] at hm0
  refine (mul_pos hm0.dpos (hm0.form_pos (deriv f x₀))).trans_le (le_of_eq ?_)
  ring

lemma lipNear_mets : LipNear (metA a b c φ₀ φ₁) 0 ∧ LipNear (metB a b c φ₀ φ₁) 0 ∧
    LipNear (metC a b c φ₀ φ₁) 0 ∧ LipNear (jac φ₀ φ₁) 0 ∧ LipNear (rho a b c φ₀ φ₁) 0 :=
  lipNear_met (h.metAt_zero hm) h.c1₀ h.c1₁ h.lip₀ h.lip₁

lemma good : ∀ᶠ z in 𝓝 (0 : E2), 0 < z 1 → GoodAt a b c φ₀ φ₁ ψ z := by
  have hj := (h.lipNear_mets hm).2.2.2.1.continuousAt.eventually_const_lt (h.jac_zero hm)
  filter_upwards [h.metAt hm, hj] with z h1 h2 hz
  exact ⟨h.c2₀ z hz, h.c2₁ z hz, h.c2ψ z hz, h1.ca, h1.cb, h1.cc, h1.dpos, h2⟩

/-- Positivity of the densities, also for `s ≤ 0`. -/
lemma dens_ne : ∀ᶠ z in 𝓝 (0 : E2), jac φ₀ φ₁ z ≠ 0 ∧ dens a b c (pt2 (φ₀ z) (φ₁ z)) ≠ 0 := by
  have hj := (h.lipNear_mets hm).2.2.2.1.continuousAt.eventually_ne (h.jac_zero hm).ne'
  filter_upwards [h.metAt hm, hj] with z h1 h2
  exact ⟨h2, (Real.sqrt_pos.2 h1.dpos).ne'⟩

lemma rho_zero : 0 < rho a b c φ₀ φ₁ 0 :=
  mul_pos (h.jac_zero hm) (Real.sqrt_pos.2 (h.metAt_zero hm).dpos)

omit hm in
lemma lipNear_E : LipNear (fun z => Real.exp (-ψ z) ^ 2) 0 :=
  ((LipNear.of_contDiffAt h.c1ψ.contDiffAt).neg.exp).pow 2

lemma lipNear_coefA (i j : Fin 2) : LipNear (fun z => coefA a b c φ₀ φ₁ ψ z i j) 0 := by
  obtain ⟨h1, h2, h3, -, h4⟩ := h.lipNear_mets hm
  have h5 := (h.rho_zero hm).ne'
  have hE := h.lipNear_E
  have hB := (hE.mul (h2.div h4 h5)).neg
  fin_cases i <;> fin_cases j
  · exact hE.mul (h3.div h4 h5)
  · exact hB
  · exact hB
  · exact hE.mul (h1.div h4 h5)

lemma lipNear_coefD : LipNear (coefD a b c φ₀ φ₁ ψ) 0 :=
  h.lipNear_E.mul (h.lipNear_mets hm).2.2.2.2

lemma lipNear_gaugeFlux (i : Fin 2) : LipNear (fun z => gaugeFlux a b c φ₀ φ₁ ψ z i) 0 := by
  obtain ⟨h1, h2, h3, -, h4⟩ := h.lipNear_mets hm
  have h5 := (h.rho_zero hm).ne'
  have s0 := lipNear_pd h.lipψ 0 0
  have s1 := lipNear_pd h.lipψ 1 0
  fin_cases i
  · exact ((h3.mul s0).sub (h2.mul s1)).div h4 h5
  · exact ((h1.mul s1).sub (h2.mul s0)).div h4 h5

lemma cont_coef : ∀ᶠ z in 𝓝 (0 : E2),
    (∀ i j, ContinuousAt (fun z => coefA a b c φ₀ φ₁ ψ z i j) z) ∧
      ContinuousAt (coefD a b c φ₀ φ₁ ψ) z :=
  (eventually_all.2 fun i => eventually_all.2 fun j =>
    (h.lipNear_coefA hm i j).eventually_continuousAt).and
    (h.lipNear_coefD hm).eventually_continuousAt

lemma bound_coef : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0 : E2), (∀ i j l,
    |fderiv ℝ (fun z => coefA a b c φ₀ φ₁ ψ z i j) z (Pi.single l 1)| ≤ C) ∧
      ∀ l, |fderiv ℝ (coefD a b c φ₀ φ₁ ψ) z (Pi.single l 1)| ≤ C := by
  choose C hC0 hC using fun i j => (h.lipNear_coefA hm i j).eventually_fderiv
  obtain ⟨C', hC'0, hC'⟩ := (h.lipNear_coefD hm).eventually_fderiv
  have hsum : ∀ i j, C i j ≤ ∑ i, ∑ j, C i j := fun i j =>
    (Finset.single_le_sum (f := fun j => C i j) (fun j _ => (hC0 i j).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C i j)
        (fun i _ => Finset.sum_nonneg fun j _ => (hC0 i j).le) (Finset.mem_univ i))
  have hs0 : 0 ≤ ∑ i, ∑ j, C i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hC0 i j).le
  refine ⟨(∑ i, ∑ j, C i j) + C', by positivity, ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => hC i j, hC'] with z h1 h2
  exact ⟨fun i j l => (abs_apply_single_le _ l).trans ((h1 i j).trans (by linarith [hsum i j])),
    fun l => (abs_apply_single_le _ l).trans (h2.trans (by linarith))⟩

lemma elliptic : ∃ lam Lam : ℝ, 0 < lam ∧ ∀ᶠ z in 𝓝 (0 : E2), ∀ ξ : E2,
    lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (coefA a b c φ₀ φ₁ ψ z).mulVec ξ ∧
      ξ ⬝ᵥ (coefA a b c φ₀ φ₁ ψ z).mulVec ξ ≤ Lam * (ξ ⬝ᵥ ξ) := by
  have hE : 0 < Real.exp (-ψ 0) ^ 2 := by positivity
  have hr := h.rho_zero hm
  have h1 : 0 < coefA a b c φ₀ φ₁ ψ 0 1 1 := mul_pos hE (div_pos (h.metA_zero hm) hr)
  have h2 : 0 < coefA a b c φ₀ φ₁ ψ 0 0 0 * coefA a b c φ₀ φ₁ ψ 0 1 1 -
      coefA a b c φ₀ φ₁ ψ 0 0 1 ^ 2 := by
    have hd : metA a b c φ₀ φ₁ 0 * metC a b c φ₀ φ₁ 0 - metB a b c φ₀ φ₁ 0 ^ 2 =
        jac φ₀ φ₁ 0 ^ 2 * (a (pt2 (φ₀ 0) (φ₁ 0)) * c (pt2 (φ₀ 0) (φ₁ 0)) -
          b (pt2 (φ₀ 0) (φ₁ 0)) ^ 2) := by
      simp only [metA, metB, metC, jac]; ring
    have hd' : 0 < metA a b c φ₀ φ₁ 0 * metC a b c φ₀ φ₁ 0 - metB a b c φ₀ φ₁ 0 ^ 2 := by
      rw [hd]; exact mul_pos (pow_pos (h.jac_zero hm) 2) (h.metAt_zero hm).dpos
    have h3 : 0 < Real.exp (-ψ 0) ^ 2 * Real.exp (-ψ 0) ^ 2 * ((metA a b c φ₀ φ₁ 0 *
        metC a b c φ₀ φ₁ 0 - metB a b c φ₀ φ₁ 0 ^ 2) / rho a b c φ₀ φ₁ 0 ^ 2) := by positivity
    refine h3.trans_le (le_of_eq ?_)
    simp only [coefA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  obtain ⟨lam, Lam, hl, he⟩ := eventually_elliptic (h.lipNear_coefA hm 0 0).continuousAt
    (h.lipNear_coefA hm 0 1).continuousAt (h.lipNear_coefA hm 1 1).continuousAt h1 h2
  refine ⟨lam, Lam, hl, he.mono fun z hz ξ => ?_⟩
  have h3 : ξ ⬝ᵥ (coefA a b c φ₀ φ₁ ψ z).mulVec ξ = coefA a b c φ₀ φ₁ ψ z 0 0 * ξ 0 ^ 2 +
      2 * coefA a b c φ₀ φ₁ ψ z 0 1 * ξ 0 * ξ 1 + coefA a b c φ₀ φ₁ ψ z 1 1 * ξ 1 ^ 2 := by
    have h4 : coefA a b c φ₀ φ₁ ψ z 1 0 = coefA a b c φ₀ φ₁ ψ z 0 1 := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h4]
    ring
  have h5 : ξ ⬝ᵥ ξ = ξ 0 * ξ 0 + ξ 1 * ξ 1 := by simp [dotProduct, Fin.sum_univ_two]
  rw [h3, h5]
  exact hz _ _

lemma bound_coefD : ∃ lam Lam : ℝ, 0 < lam ∧ ∀ᶠ z in 𝓝 (0 : E2),
    lam ≤ coefD a b c φ₀ φ₁ ψ z ∧ coefD a b c φ₀ φ₁ ψ z ≤ Lam := by
  have h1 : 0 < coefD a b c φ₀ φ₁ ψ 0 := mul_pos (by positivity) (h.rho_zero hm)
  have h2 := (h.lipNear_coefD hm).continuousAt
  refine ⟨coefD a b c φ₀ φ₁ ψ 0 / 2, coefD a b c φ₀ φ₁ ψ 0 + 1, half_pos h1, ?_⟩
  filter_upwards [h2.eventually_const_lt (half_lt_self h1),
    h2.eventually_lt_const (lt_add_one _)] with z h3 h4 using ⟨h3.le, h4.le⟩

lemma bound_coefQ {pot : E2 → ℝ} {P : ℝ} (hP : ∀ᶠ z in 𝓝 (0 : E2), 0 < z 1 → |pot z| ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0 : E2), |coefQ a b c φ₀ φ₁ ψ pot z| ≤ C := by
  obtain ⟨C1, h10, h1⟩ := h.lipNear_E.eventually_bound
  obtain ⟨C2, h20, h2⟩ := (h.lipNear_mets hm).2.2.2.2.eventually_bound
  obtain ⟨C3, h30, h3⟩ := (h.lipNear_gaugeFlux hm 0).eventually_fderiv
  obtain ⟨C4, h40, h4⟩ := (h.lipNear_gaugeFlux hm 1).eventually_fderiv
  obtain ⟨C5, h50, h5⟩ := (((lipNear_pd h.lipψ 0 0).mul (h.lipNear_gaugeFlux hm 0)).add
    ((lipNear_pd h.lipψ 1 0).mul (h.lipNear_gaugeFlux hm 1))).eventually_bound
  refine ⟨C1 * (C2 * |P| + (C3 + C4) + C5), by positivity, ?_⟩
  filter_upwards [h1, h2, h3, h4, h5, hP, h.good hm] with z z1 z2 z3 z4 z5 z6 z7
  unfold coefQ
  split_ifs with hz
  · rw [abs_mul]
    refine mul_le_mul z1 ?_ (abs_nonneg _) h10.le
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) z5)
    · rw [abs_mul]
      exact mul_le_mul z2 ((z6 hz).trans (le_abs_self P)) (abs_nonneg _) h20.le
    · rw [dvg2_eq (z7 hz).diff_gaugeFlux]
      exact (abs_add_le _ _).trans (add_le_add ((abs_apply_single_le _ _).trans z3)
        ((abs_apply_single_le _ _).trans z4))
  · rw [abs_zero]; positivity

omit hm in
/-- The normal derivative is orthogonal to the boundary. -/
lemma metB_line : ∀ᶠ x in 𝓝 (0 : ℝ), metB a b c φ₀ φ₁ ![x, 0] = 0 := by
  filter_upwards [h.ds₀, h.ds₁] with x h1 h2
  rw [metB, h1, h2, h.dx₀, h.dx₁, h.val₀, h.val₁]
  ring

end Collar

end YauNodal.Surface
