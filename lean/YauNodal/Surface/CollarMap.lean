-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.CollarProps

/-!
# The collar map is a bi-Lipschitz homeomorphism near `0` that respects the two sides
-/

@[expose] public section


open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane coordPartial)
open YauNodal.Boundary (E2 dvg2 box)

lemma clm_apply_eq (T : E2 →L[ℝ] ℝ) (v : E2) :
    T v = v 0 * T (Pi.single 0 1) + v 1 * T (Pi.single 1 1) := by
  have h : v = v 0 • (Pi.single 0 1 : E2) + v 1 • (Pi.single 1 1 : E2) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [h]
  simp

/-- A linear map of the plane with nonzero determinant is invertible. -/
lemma exists_equiv (S T : E2 →L[ℝ] ℝ)
    (hd : S (Pi.single 0 1) * T (Pi.single 1 1) - S (Pi.single 1 1) * T (Pi.single 0 1) ≠ 0) :
    ∃ L : E2 ≃L[ℝ] Plane, (L : E2 →L[ℝ] Plane) =
      S.smulRight (EuclideanSpace.single 0 1 : Plane) +
        T.smulRight (EuclideanSpace.single 1 1 : Plane) := by
  set D : E2 →L[ℝ] Plane := S.smulRight (EuclideanSpace.single 0 1 : Plane) +
        T.smulRight (EuclideanSpace.single 1 1 : Plane) with hD
  have h0 : ∀ v, D v 0 = S v := fun v => by simp [hD]
  have h1 : ∀ v, D v 1 = T v := fun v => by simp [hD]
  have hinj : Function.Injective D.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have e0 : S v = 0 := by rw [← h0]; exact congrArg (fun y : Plane => y 0) hv
    have e1 : T v = 0 := by rw [← h1]; exact congrArg (fun y : Plane => y 1) hv
    rw [clm_apply_eq] at e0 e1
    ext i
    fin_cases i
    · have k : (S (Pi.single 0 1) * T (Pi.single 1 1) -
          S (Pi.single 1 1) * T (Pi.single 0 1)) * v 0 = 0 := by
        linear_combination T (Pi.single 1 1) * e0 - S (Pi.single 1 1) * e1
      exact (mul_eq_zero.1 k).resolve_left hd
    · have k : (S (Pi.single 0 1) * T (Pi.single 1 1) -
          S (Pi.single 1 1) * T (Pi.single 0 1)) * v 1 = 0 := by
        linear_combination S (Pi.single 0 1) * e1 - T (Pi.single 0 1) * e0
      exact (mul_eq_zero.1 k).resolve_left hd
  have hfr : Module.finrank ℝ E2 = Module.finrank ℝ Plane := by simp
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hinj hfr).toContinuousLinearEquiv,
    by ext v; rfl⟩

namespace Collar

variable {a b c : Plane → ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {τ₀ : ℝ → ℝ} {φ₀ φ₁ ψ : E2 → ℝ}
  (h : Collar a b c f x₀ τ₀ φ₀ φ₁ ψ)
  (hm : ∀ᶠ y in 𝓝 (pt2 x₀ (f x₀)), MetAt a b c y)
include h hm

/-- The map `(φ₀, φ₁)` is bi-Lipschitz near `0` and open at `0`. -/
lemma bilip_open : (∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 (0 : E2), ∀ z ∈ U, ∀ z' ∈ U,
      ‖pt2 (φ₀ z) (φ₁ z) - pt2 (φ₀ z') (φ₁ z')‖ ≤ K * ‖z - z'‖ ∧
      ‖z - z'‖ ≤ K * ‖pt2 (φ₀ z) (φ₁ z) - pt2 (φ₀ z') (φ₁ z')‖) ∧
    map (fun z => pt2 (φ₀ z) (φ₁ z)) (𝓝 0) = 𝓝 (pt2 x₀ (f x₀)) := by
  have hj := (h.jac_zero hm).ne'
  obtain ⟨L, hL⟩ := exists_equiv (fderiv ℝ φ₀ 0) (fderiv ℝ φ₁ 0) hj
  have hd : HasStrictFDerivAt (fun z => pt2 (φ₀ z) (φ₁ z)) (L : E2 →L[ℝ] Plane) 0 := by
    have h1 := h.contDiff_Y.contDiffAt.hasStrictFDerivAt (x := 0) one_ne_zero
    have h2 := hasFDerivAt_pt2 (h.c1₀.differentiable one_ne_zero 0).hasFDerivAt
      (h.c1₁.differentiable one_ne_zero 0).hasFDerivAt
    rw [h2.fderiv] at h1
    rwa [hL]
  constructor
  · obtain ⟨K, U, hU, hK⟩ := hd.exists_lipschitzOnWith
    obtain ⟨K', U', hU', hK'⟩ := hd.to_localInverse.exists_lipschitzOnWith
    have hc := h.contDiff_Y.continuous.continuousAt (x := (0 : E2)) hU'
    refine ⟨K + K' + 1, by positivity, U ∩ ((fun z => pt2 (φ₀ z) (φ₁ z)) ⁻¹' U' ∩
      {z | hd.localInverse _ _ _ (pt2 (φ₀ z) (φ₁ z)) = z}),
      inter_mem hU (inter_mem hc hd.eventually_left_inverse), ?_⟩
    rintro z ⟨z1, z2, z3⟩ z' ⟨z1', z2', z3'⟩
    have k0 : (0 : ℝ) ≤ K := K.coe_nonneg
    have k1 : (0 : ℝ) ≤ K' := K'.coe_nonneg
    constructor
    · have := hK.dist_le_mul z z1 z' z1'
      rw [dist_eq_norm, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · have := hK'.dist_le_mul _ z2 _ z2'
      rw [dist_eq_norm, dist_eq_norm] at this
      erw [z3, z3'] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · have := hd.map_nhds_eq_of_equiv
    rwa [h.base] at this

/-- `s > 0` is the side `y₁ > f(y₀)`, and `s < 0` the other one. -/
lemma sign (hf : ContDiff ℝ 1 f) : ∀ᶠ z in 𝓝 (0 : E2),
    (0 < z 1 → f (φ₀ z) < φ₁ z) ∧ (z 1 < 0 → φ₁ z < f (φ₀ z)) := by
  set gg : E2 → ℝ := fun z => φ₁ z - f (φ₀ z) with hg
  have hgc : ContDiff ℝ 1 gg := h.c1₁.sub (hf.comp h.c1₀)
  have hg0 : ∀ x, gg ![x, 0] = 0 := fun x => by rw [hg]; simp only [h.val₀, h.val₁, sub_self]
  have hd0 : 0 < pd gg 1 0 := by
    have e : pd gg 1 0 = pd φ₁ 1 0 - deriv f (φ₀ 0) * pd φ₀ 1 0 := by
      have k1 := (h.c1₁.differentiable one_ne_zero 0).hasFDerivAt
      have k2 := (hf.differentiable one_ne_zero (φ₀ 0)).hasDerivAt.comp_hasFDerivAt (0 : E2)
        (h.c1₀.differentiable one_ne_zero 0).hasFDerivAt
      unfold pd
      rw [show gg = φ₁ - f ∘ φ₀ from rfl, (k1.sub k2).fderiv]
      simp
    have hj := h.jac_zero hm
    have e2 : jac φ₀ φ₁ 0 = pd gg 1 0 := by
      have a0 := h.dx₀ 0
      have a1 := h.dx₁ 0
      have a2 := h.val₀ 0
      rw [line_zero] at a0 a1 a2
      rw [e, jac, a0, a1, a2]
      ring
    rwa [← e2]
  have hc : Continuous (pd gg 1) :=
    (hgc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.continuousAt.eventually_const_lt hd0)
  filter_upwards [Metric.ball_mem_nhds (0 : E2) hr] with z hz
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at hz
  have hmono : StrictMonoOn (fun s : ℝ => gg ![z 0, s]) (Ioo (-r) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · exact (hgc.continuous.comp (by fun_prop)).continuousOn
    · intro s hs
      rw [interior_Ioo] at hs
      have hmem : (![z 0, s] : E2) ∈ Metric.ball (0 : E2) r := by
        rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
        intro i; fin_cases i
        · exact hz 0
        · simpa [abs_lt] using hs
      have hl : HasDerivAt (fun s : ℝ => (![z 0, s] : E2)) (Pi.single 1 1) s := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa using hasDerivAt_const s (z 0)
        · simpa using hasDerivAt_id' s
      have := ((hgc.differentiable one_ne_zero ![z 0, s]).hasFDerivAt).comp_hasDerivAt s hl
      rw [show (fun s : ℝ => gg ![z 0, s]) = gg ∘ fun s => ![z 0, s] from rfl, this.deriv]
      exact hball _ hmem
  have hz1 : z 1 ∈ Ioo (-r) r := abs_lt.1 (hz 1)
  have h00 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
  have hzz : (![z 0, z 1] : E2) = z := by ext i; fin_cases i <;> rfl
  constructor
  · intro hs
    have := hmono h00 hz1 hs
    simp only [hg0, hzz] at this
    exact sub_pos.1 this
  · intro hs
    have := hmono hz1 h00 hs
    simp only [hg0, hzz] at this
    exact sub_neg.1 this

end Collar

end YauNodal.Surface
