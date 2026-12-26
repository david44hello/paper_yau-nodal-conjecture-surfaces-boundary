-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.ChartGraph
public import YauNodal.Surface.CollarMap

/-!
# Eigenfunctions in straightened coordinates

`Setup`: the graph chart at a boundary point together with a collar map. `Setup.model`: an
eigenfunction becomes a solution of the model equation with the boundary condition of the model.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Filter
open scoped ContDiff Topology NNReal

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane coordPartial laplaceBeltrami)
open OAI.SharpNodal.Geometry
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

/-- An entry of the metric in the chart `e`. -/
def gm (e : OpenPartialHomeomorph S Plane) (i j : Fin 2) (y : Plane) : ℝ :=
  pullMetric (e.symm : Plane → S) y i j

/-- The graph chart at `x₀` and the collar map. -/
structure Setup (M : Set S) (τ : S → ℝ) (x₀ : S) where
  e : OpenPartialHomeomorph S Plane
  f : ℝ → ℝ
  x₁ : ℝ
  φ₀ : E2 → ℝ
  φ₁ : E2 → ℝ
  ψ : E2 → ℝ
  gc : GraphChart M e f
  mem : x₀ ∈ e.source
  base : pt2 x₁ (f x₁) = e x₀
  col : Collar (gm e 0 0) (gm e 0 1) (gm e 1 1) f x₁
    (fun x => τ (e.symm (pt2 (x₁ + x) (f (x₁ + x))))) φ₀ φ₁ ψ

namespace Setup

variable {M : Set S} {τ : S → ℝ} {x₀ : S} (s : Setup M τ x₀)

/-- The plane part of the collar map. -/
def Y (z : E2) : Plane := pt2 (s.φ₀ z) (s.φ₁ z)

/-- The collar map. -/
def Φ (z : E2) : S := s.e.symm (s.Y z)

/-- The coefficient matrix. -/
def a : E2 → Matrix (Fin 2) (Fin 2) ℝ := coefA (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1) s.φ₀ s.φ₁ s.ψ

/-- The weight of the eigenvalue. -/
def d : E2 → ℝ := coefD (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1) s.φ₀ s.φ₁ s.ψ

/-- The potential. -/
def q (V : S → ℝ) : E2 → ℝ :=
  coefQ (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1) s.φ₀ s.φ₁ s.ψ fun z => V (s.Φ z)

/-- The square of the length of the normal vector. -/
def nn (z : E2) : ℝ := metC (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1) s.φ₀ s.φ₁ z

/-- The boundary weight. -/
def b (σ : S → ℝ) (x : ℝ) : ℝ := √(s.nn ![x, 0]) * s.a ![x, 0] 1 1 * σ (s.Φ ![x, 0])

/-- What is needed on the box of size `R`. -/
structure Box (R : ℝ) : Prop where
  tgt : ∀ z ∈ box R, s.Y z ∈ s.e.target
  above : ∀ z ∈ box R, 0 < z 1 → s.f (s.φ₀ z) < s.φ₁ z
  below : ∀ z ∈ box R, z 1 < 0 → s.φ₁ z < s.f (s.φ₀ z)
  good : ∀ z ∈ box R, 0 < z 1 →
    GoodAt (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1) s.φ₀ s.φ₁ s.ψ z
  met : ∀ x, |x| < R → metB (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1) s.φ₀ s.φ₁ ![x, 0] = 0
  nn_pos : ∀ x, |x| < R → 0 < s.nn ![x, 0]
  ds₀ : ∀ x, |x| < R → pd s.φ₀ 1 ![x, 0] = -(gm s.e 1 1 (pt2 (s.x₁ + x) (s.f (s.x₁ + x))) *
    deriv s.f (s.x₁ + x) + gm s.e 0 1 (pt2 (s.x₁ + x) (s.f (s.x₁ + x))))
  ds₁ : ∀ x, |x| < R → pd s.φ₁ 1 ![x, 0] = gm s.e 0 1 (pt2 (s.x₁ + x) (s.f (s.x₁ + x))) *
    deriv s.f (s.x₁ + x) + gm s.e 0 0 (pt2 (s.x₁ + x) (s.f (s.x₁ + x)))
  dsψ : ∀ x, |x| < R → pd s.ψ 1 ![x, 0] =
    -(√(s.nn ![x, 0]) * τ (s.e.symm (pt2 (s.x₁ + x) (s.f (s.x₁ + x)))))

lemma line_mem {R x : ℝ} (hx : |x| < R) : (![x, 0] : E2) ∈ box R := by
  refine ⟨by simpa using hx, ?_⟩
  have := (abs_nonneg x).trans_lt hx
  simpa using this

lemma line_mem_half {R x : ℝ} (hx : |x| < R) : (![x, 0] : E2) ∈ halfBox R :=
  ⟨line_mem hx, le_of_eq (by simp)⟩

lemma eq_line {z : E2} (hz : z 1 = 0) : z = ![z 0, 0] := by
  ext i; fin_cases i
  · rfl
  · exact hz

lemma Y_line (x : ℝ) : s.Y ![x, 0] = pt2 (s.x₁ + x) (s.f (s.x₁ + x)) := by
  rw [Y, s.col.val₀, s.col.val₁]

lemma continuous_Y : Continuous s.Y := s.col.contDiff_Y.continuous

lemma Φ_zero : s.Φ 0 = x₀ := by
  rw [Φ, Y, s.col.base, s.base, s.e.left_inv s.mem]

namespace Box

variable {s} {R : ℝ} (h : s.Box R)
include h

lemma mem_side {z : E2} (hz : z ∈ halfBox R) : s.Y z ∈ side s.e s.f := by
  refine ⟨h.tgt z hz.1, ?_⟩
  rcases hz.2.eq_or_lt with h0 | h0
  · rw [eq_line h0.symm, Y_line]; simp
  · simpa [Y] using (h.above z hz.1 h0).le

lemma mem_M {z : E2} (hz : z ∈ halfBox R) : s.Φ z ∈ M := s.gc.mapsTo (h.mem_side hz)

lemma mem_interior {z : E2} (hz : z ∈ halfBox R) (h0 : 0 < z 1) : s.Φ z ∈ interior M :=
  s.gc.interior_of_lt (h.tgt z hz.1) (by simpa [Y] using h.above z hz.1 h0)

lemma mem_frontier {z : E2} (hz : z ∈ halfBox R) (h0 : z 1 = 0) : s.Φ z ∈ frontier M := by
  refine s.gc.frontier_of_eq (h.tgt z hz.1) ?_
  rw [eq_line h0, Y_line]; simp

lemma nonneg_of_mem {z : E2} (hz : z ∈ box R) (hM : s.Φ z ∈ M) : 0 ≤ z 1 := by
  by_contra h0
  have h1 := (s.gc.mem_iff (h.tgt z hz)).1 hM
  have h2 := h.below z hz (not_le.1 h0)
  simp only [Y, pt2_zero, pt2_one] at h1
  linarith

lemma continuousOn_Φ : ContinuousOn s.Φ (box R) :=
  s.e.symm.continuousOn.comp s.continuous_Y.continuousOn h.tgt

/-- `α` is constant on the boundary piece. -/
lemma alpha_const (hR : 0 < R) {α : S → ENNReal} (hα : ConstOnBoundaryComponents M α)
    {x : ℝ} (hx : |x| < R) : α (s.Φ ![x, 0]) = α x₀ := by
  have hsub : (fun x : ℝ => s.Φ ![x, 0]) '' Ioo (-R) R ⊆ frontier M := by
    rintro _ ⟨t, ht, rfl⟩
    exact h.mem_frontier (line_mem_half (abs_lt.2 ht)) (by simp)
  have hpre : IsPreconnected ((fun x : ℝ => s.Φ ![x, 0]) '' Ioo (-R) R) :=
    isPreconnected_Ioo.image _
      (h.continuousOn_Φ.comp contDiff_line.continuous.continuousOn fun t ht =>
        line_mem (abs_lt.2 ht))
  have h0 : s.Φ ![0, 0] = x₀ := by rw [line_zero, Φ_zero]
  have hmem : x₀ ∈ (fun x : ℝ => s.Φ ![x, 0]) '' Ioo (-R) R := ⟨0, ⟨by linarith, hR⟩, h0⟩
  exact hα x₀ (hsub hmem) _ (hpre.subset_connectedComponentIn hmem hsub
    ⟨x, abs_lt.1 hx, rfl⟩)

/-- The boundary condition for the derivative along the normal vector of the collar. -/
lemma robin {V σ : S → ℝ} {α : S → ENNReal} {ev : ℝ} {u : S → ℝ}
    (hu : IsEigenfunction M V α σ τ ev u) {x : ℝ} (hx : |x| < R) (hαx : α (s.Φ ![x, 0]) ≠ ⊤) :
    fderivWithin ℝ (u ∘ s.e.symm) (side s.e s.f) (s.Y ![x, 0])
        (pt2 (pd s.φ₀ 1 ![x, 0]) (pd s.φ₁ 1 ![x, 0])) =
      √(s.nn ![x, 0]) * (((α (s.Φ ![x, 0])).toReal * σ (s.Φ ![x, 0]) + τ (s.Φ ![x, 0])) *
        u (s.Φ ![x, 0])) := by
  have hz := line_mem_half hx
  have hside := h.mem_side hz
  have hn := h.nn_pos x hx
  set n := pt2 (pd s.φ₀ 1 ![x, 0]) (pd s.φ₁ 1 ![x, 0]) with hnd
  set y := s.Y ![x, 0] with hy
  have hN2 : ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (s.e.symm : Plane → S) y n‖ ^ 2 = s.nn ![x, 0] := by
    rw [← real_inner_self_eq_norm_sq, inner_mfderiv, hnd, pt2_zero, pt2_one, nn, metC]
    change _ = gm s.e 0 0 y * _ ^ 2 + 2 * gm s.e 0 1 y * _ * _ + gm s.e 1 1 y * _ ^ 2
    simp only [gm]
    ring
  have hN : ‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (s.e.symm : Plane → S) y n‖ = √(s.nn ![x, 0]) := by
    rw [← hN2, Real.sqrt_sq (norm_nonneg _)]
  have hsq := Real.sqrt_pos.2 hn
  have hy0 : y 0 = s.x₁ + x := by rw [hy, Y_line, pt2_zero]
  have hy1 : y 1 = s.f (s.x₁ + x) := by rw [hy, Y_line, pt2_one]
  have hnu := s.gc.isOutwardNormal (y := y) hside.1 (by rw [hy0, hy1]) (n := n)
    (by rw [hnd, pt2_zero, h.ds₀ x hx, hy0, hy, Y_line]; rfl)
    (by rw [hnd, pt2_one, h.ds₁ x hx, hy0, hy, Y_line]; rfl) (by rw [hN]; exact hsq)
  have hr := hu.robin _ (h.mem_frontier hz (by simp)) hαx _ hnu
  have hdir := s.gc.directional_symm hu.contMDiffOn hside n
  have hlin : directional M u (s.e.symm y)
      (-(‖mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (s.e.symm : Plane → S) y n‖⁻¹ •
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (s.e.symm : Plane → S) y n)) =
      -((√(s.nn ![x, 0]))⁻¹ * directional M u (s.e.symm y)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (s.e.symm : Plane → S) y n)) := by
    rw [hN]
    unfold directional
    rw [map_neg, map_smul]
    rfl
  have hr' : -((√(s.nn ![x, 0]))⁻¹ *
      fderivWithin ℝ (u ∘ s.e.symm) (side s.e s.f) y n) +
        ((α (s.Φ ![x, 0])).toReal * σ (s.Φ ![x, 0]) + τ (s.Φ ![x, 0])) * u (s.Φ ![x, 0]) = 0 := by
    rw [← hdir, ← hlin]; exact hr
  field_simp at hr'
  linarith

omit h in
lemma clm_pt2 (T : Plane →L[ℝ] ℝ) (p q : ℝ) : T (pt2 p q) =
    T (EuclideanSpace.single 0 1) * p + T (EuclideanSpace.single 1 1) * q := by
  rw [pt2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

omit h in
lemma hasDerivAt_line (x : ℝ) : HasDerivAt (fun x : ℝ => (![x, 0] : E2)) (Pi.single 0 1) x := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · simpa using hasDerivAt_id' x
  · simpa using hasDerivAt_const x (0 : ℝ)

omit h in
lemma continuous_pd {F : E2 → ℝ} (hF : ContDiff ℝ 1 F) (i : Fin 2) : Continuous (pd F i) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

variable [IsManifold 𝓘(ℝ, Plane) ∞ S] [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
  (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

/-- An eigenfunction in straightened coordinates solves the model equation. -/
theorem model (hR : 0 < R) {V σ : S → ℝ} {α : S → ENNReal} {ev : ℝ} {u : S → ℝ}
    (hα : ConstOnBoundaryComponents M α) (hu : IsEigenfunction M V α σ τ ev u) : ∃ G : E2 → E2,
      ContinuousOn (fun z => Real.exp (s.ψ z) * u (s.Φ z)) (halfBox R) ∧
      ContinuousOn G (halfBox R) ∧
      (∀ z ∈ halfBox R, 0 < z 1 →
        DifferentiableAt ℝ (fun z => Real.exp (s.ψ z) * u (s.Φ z)) z ∧
        ∀ i, fderiv ℝ (fun z => Real.exp (s.ψ z) * u (s.Φ z)) z (Pi.single i 1) = G z i) ∧
      (∀ x, |x| < R → HasDerivAt (fun x => Real.exp (s.ψ ![x, 0]) * u (s.Φ ![x, 0]))
        (G ![x, 0] 0) x) ∧
      (∀ z ∈ halfBox R, 0 < z 1 → DifferentiableAt ℝ G z) ∧
      (∀ z ∈ halfBox R, 0 < z 1 → dvg2 (fun z => (s.a z).mulVec (G z)) z +
        ev * s.d z * (Real.exp (s.ψ z) * u (s.Φ z)) =
          s.q V z * (Real.exp (s.ψ z) * u (s.Φ z))) ∧
      ((∀ x, |x| < R → u (s.Φ ![x, 0]) = 0) ∨
        ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |x| < R → ((s.a ![x, 0]).mulVec (G ![x, 0])) 1 =
          A * s.b σ x * (Real.exp (s.ψ ![x, 0]) * u (s.Φ ![x, 0]))) := by
  set U : Plane → ℝ := u ∘ s.e.symm with hU
  set D := fderivWithin ℝ U (side s.e s.f) with hD
  set U₀ : Plane → ℝ := fun y => D y (EuclideanSpace.single 0 1) with hU₀
  set U₁ : Plane → ℝ := fun y => D y (EuclideanSpace.single 1 1) with hU₁
  have hUc : ContDiffOn ℝ 1 U (side s.e s.f) := s.gc.contDiffOn_u hu.contMDiffOn
  have hDc : ContinuousOn D (side s.e s.f) :=
    hUc.continuousOn_fderivWithin (uniqueDiffOn_side s.gc.cf) le_rfl
  have hmaps : MapsTo s.Y (halfBox R) (side s.e s.f) := fun z hz => h.mem_side hz
  have hYc := s.continuous_Y.continuousOn (s := halfBox R)
  have hψc := s.col.c1ψ.continuous
  have cU : ContinuousOn (fun z => U (s.Y z)) (halfBox R) := hUc.continuousOn.comp hYc hmaps
  have cD : ContinuousOn (fun z => D (s.Y z)) (halfBox R) := hDc.comp hYc hmaps
  -- the facts at an inner point
  have key : ∀ z ∈ halfBox R, 0 < z 1 → _ := fun z hz h0 =>
    s.gc.equation (U₀ := U₀) (U₁ := U₁) hu.smooth hu.equation (fun _ => rfl) (fun _ => rfl)
      (a := gm s.e 0 0) (b := gm s.e 0 1) (c := gm s.e 1 1) rfl rfl rfl (h.tgt z hz.1)
      (by simpa [Y] using h.above z hz.1 h0)
  have hψ0 : ∀ x, Real.exp (s.ψ ![x, 0]) = 1 := fun x => by rw [s.col.valψ, Real.exp_zero]
  refine ⟨gradW s.φ₀ s.φ₁ s.ψ U U₀ U₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.continuous_exp.comp hψc).continuousOn.mul cU
  · rw [continuousOn_pi]
    intro i
    have c0 : ContinuousOn (fun z => U₀ (s.Y z)) (halfBox R) := cD.clm_apply continuousOn_const
    have c1 : ContinuousOn (fun z => U₁ (s.Y z)) (halfBox R) := cD.clm_apply continuousOn_const
    exact (Real.continuous_exp.comp hψc).continuousOn.mul
      (((c0.mul (continuous_pd s.col.c1₀ i).continuousOn).add
        (c1.mul (continuous_pd s.col.c1₁ i).continuousOn)).add
          (cU.mul (continuous_pd s.col.c1ψ i).continuousOn))
  · intro z hz h0
    obtain ⟨k1, k2, k3, -⟩ := key z hz h0
    exact ⟨((h.good z hz.1 h0).pd_W k1 k2 k3 0).1, fun i =>
      ((h.good z hz.1 h0).pd_W k1 k2 k3 i).2⟩
  · intro x hx
    have hside := h.mem_side (line_mem_half hx)
    have k1 : HasFDerivWithinAt U (D (s.Y ![x, 0])) (side s.e s.f) (s.Y ![x, 0]) :=
      (hUc.differentiableOn one_ne_zero _ hside).hasFDerivWithinAt
    have k2 := (hasFDerivAt_pt2 (s.col.c1₀.differentiable one_ne_zero ![x, 0]).hasFDerivAt
      (s.col.c1₁.differentiable one_ne_zero ![x, 0]).hasFDerivAt).comp_hasDerivAt x
        (hasDerivAt_line x)
    have k3 : ∀ᶠ t in 𝓝 x, s.Y ![t, 0] ∈ side s.e s.f := by
      have : ∀ᶠ t in 𝓝 x, |t| < R := continuous_abs.continuousAt.eventually_lt_const hx
      exact this.mono fun t ht => h.mem_side (line_mem_half ht)
    have k4 := k1.comp_hasDerivAt x k2 k3
    have k5 : (fun x => Real.exp (s.ψ ![x, 0]) * u (s.Φ ![x, 0])) = fun x => U (s.Y ![x, 0]) :=
      funext fun t => by rw [hψ0, one_mul]; rfl
    rw [k5]
    refine k4.congr_deriv ?_
    have k6 : gradW s.φ₀ s.φ₁ s.ψ U U₀ U₁ ![x, 0] 0 =
        U₀ (s.Y ![x, 0]) * pd s.φ₀ 0 ![x, 0] + U₁ (s.Y ![x, 0]) * pd s.φ₁ 0 ![x, 0] := by
      rw [gradW, hψ0, s.col.dxψ, one_mul, mul_zero, add_zero]; rfl
    rw [k6]
    exact clm_pt2 _ _ _
  · intro z hz h0
    obtain ⟨k1, -, -, k2, k3, -⟩ := key z hz h0
    exact (h.good z hz.1 h0).diff_gradW k1 k2 k3
  · intro z hz h0
    obtain ⟨k1, k2, k3, -, -, k4, k5, k6⟩ := key z hz h0
    exact (h.good z hz.1 h0).equation h0 k1 k2 k3 k4 k5 k6
  · by_cases hα0 : α x₀ = ⊤
    · left
      intro x hx
      exact hu.dirichlet _ (h.mem_frontier (line_mem_half hx) (by simp))
        ((h.alpha_const hR hα hx).trans hα0)
    · right
      refine ⟨(α x₀).toReal, ENNReal.toReal_nonneg, fun x hx => ?_⟩
      have hαx := h.alpha_const hR hα hx
      have hr := h.robin hu hx (by rwa [hαx])
      rw [hαx, clm_pt2] at hr
      have k1 : s.a ![x, 0] 1 0 = 0 := by
        change -(Real.exp (-s.ψ ![x, 0]) ^ 2 * (metB (gm s.e 0 0) (gm s.e 0 1) (gm s.e 1 1)
          s.φ₀ s.φ₁ ![x, 0] / _)) = 0
        rw [h.met x hx, zero_div, mul_zero, neg_zero]
      have k2 : gradW s.φ₀ s.φ₁ s.ψ U U₀ U₁ ![x, 0] 1 =
          √(s.nn ![x, 0]) * ((α x₀).toReal * σ (s.Φ ![x, 0]) * u (s.Φ ![x, 0])) := by
        have k3 : τ (s.e.symm (pt2 (s.x₁ + x) (s.f (s.x₁ + x)))) = τ (s.Φ ![x, 0]) := by
          rw [Φ, Y_line]
        have k4 : U (pt2 (s.φ₀ ![x, 0]) (s.φ₁ ![x, 0])) = u (s.Φ ![x, 0]) := rfl
        rw [gradW, hψ0, h.dsψ x hx, k3, k4, one_mul]
        change U₀ (s.Y ![x, 0]) * _ + U₁ (s.Y ![x, 0]) * _ + _ = _
        change U₀ (s.Y ![x, 0]) * _ + U₁ (s.Y ![x, 0]) * _ = _ at hr
        rw [hr]
        ring
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, k1, k2, hψ0, b]
      ring

end Box

end Setup

end YauNodal.Surface
