-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Functions that are Lipschitz near a point

`LipNear F x₀`: `F` is Lipschitz on a neighbourhood of `x₀`. Sums, products and compositions with
`C¹` functions stay in this class; such a function is bounded near `x₀`, continuous near `x₀`, and
its derivative is bounded near `x₀` wherever it exists.
-/

@[expose] public section


open Set Filter
open scoped ContDiff Topology NNReal

noncomputable section

namespace YauNodal.Surface

/-- `F` is Lipschitz on some neighbourhood of `x₀`. -/
def LipNear {X E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E] (F : X → E) (x₀ : X) : Prop :=
  ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x₀, LipschitzOnWith K F U

namespace LipNear

section general

variable {X E E' : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E] [PseudoMetricSpace E']
  {x₀ : X}

lemma of_lipschitzWith {F : X → E} {K : ℝ≥0} (h : LipschitzWith K F) : LipNear F x₀ :=
  ⟨K, univ, univ_mem, h.lipschitzOnWith⟩

lemma const (c : E) : LipNear (fun _ : X => c) x₀ := of_lipschitzWith (LipschitzWith.const c)

lemma eventually_continuousAt {F : X → E} (h : LipNear F x₀) : ∀ᶠ x in 𝓝 x₀, ContinuousAt F x := by
  obtain ⟨K, U, hU, hK⟩ := h
  filter_upwards [eventually_mem_nhds_iff.2 hU] with x hx using hK.continuousOn.continuousAt hx

lemma continuousAt {F : X → E} (h : LipNear F x₀) : ContinuousAt F x₀ :=
  h.eventually_continuousAt.self_of_nhds

lemma congr {F G : X → E} (h : LipNear F x₀) (hG : G =ᶠ[𝓝 x₀] F) : LipNear G x₀ := by
  obtain ⟨K, U, hU, hK⟩ := h
  refine ⟨K, U ∩ {x | G x = F x}, inter_mem hU hG, fun x hx y hy => ?_⟩
  rw [show G x = F x from hx.2, show G y = F y from hy.2]
  exact hK hx.1 hy.1

lemma comp {H : E → E'} {F : X → E} (hH : LipNear H (F x₀)) (hF : LipNear F x₀) :
    LipNear (fun x => H (F x)) x₀ := by
  have hc := hF.continuousAt
  obtain ⟨K, U, hU, hK⟩ := hF
  obtain ⟨K', U', hU', hK'⟩ := hH
  exact ⟨K' * K, U ∩ F ⁻¹' U', inter_mem hU (hc hU'),
    hK'.comp (hK.mono inter_subset_left) fun x hx => hx.2⟩

lemma prodMk {F : X → E} {G : X → E'} (hF : LipNear F x₀) (hG : LipNear G x₀) :
    LipNear (fun x => (F x, G x)) x₀ := by
  obtain ⟨K, U, hU, hK⟩ := hF
  obtain ⟨K', U', hU', hK'⟩ := hG
  exact ⟨max K K', U ∩ U', inter_mem hU hU',
    (hK.mono inter_subset_left).prodMk (hK'.mono inter_subset_right)⟩

end general

section normed

variable {X : Type*} [PseudoMetricSpace X] {x₀ : X}
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

lemma of_contDiffAt {F : E → E'} {x : E} (h : ContDiffAt ℝ 1 F x) : LipNear F x :=
  h.exists_lipschitzOnWith

lemma comp_contDiffAt {H : E → E'} {F : X → E} (hH : ContDiffAt ℝ 1 H (F x₀))
    (hF : LipNear F x₀) : LipNear (fun x => H (F x)) x₀ := (of_contDiffAt hH).comp hF

variable {F G : X → ℝ}

lemma add (hF : LipNear F x₀) (hG : LipNear G x₀) : LipNear (fun x => F x + G x) x₀ :=
  comp_contDiffAt (H := fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop) (hF.prodMk hG)

lemma sub (hF : LipNear F x₀) (hG : LipNear G x₀) : LipNear (fun x => F x - G x) x₀ :=
  comp_contDiffAt (H := fun p : ℝ × ℝ => p.1 - p.2) (by fun_prop) (hF.prodMk hG)

lemma mul (hF : LipNear F x₀) (hG : LipNear G x₀) : LipNear (fun x => F x * G x) x₀ :=
  comp_contDiffAt (H := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) (hF.prodMk hG)

lemma neg (hF : LipNear F x₀) : LipNear (fun x => -F x) x₀ :=
  comp_contDiffAt (H := fun p : ℝ => -p) (by fun_prop) hF

lemma pow (hF : LipNear F x₀) (n : ℕ) : LipNear (fun x => F x ^ n) x₀ :=
  comp_contDiffAt (H := fun p : ℝ => p ^ n) (by fun_prop) hF

lemma exp (hF : LipNear F x₀) : LipNear (fun x => Real.exp (F x)) x₀ :=
  comp_contDiffAt (H := Real.exp) Real.contDiff_exp.contDiffAt hF

lemma sqrt (hF : LipNear F x₀) (h : F x₀ ≠ 0) : LipNear (fun x => √(F x)) x₀ :=
  comp_contDiffAt (H := Real.sqrt) (Real.contDiffAt_sqrt h) hF

lemma div (hF : LipNear F x₀) (hG : LipNear G x₀) (h : G x₀ ≠ 0) :
    LipNear (fun x => F x / G x) x₀ :=
  comp_contDiffAt (H := fun p : ℝ × ℝ => p.1 / p.2)
    (contDiffAt_fst.div contDiffAt_snd h) (hF.prodMk hG)

lemma eventually_bound (hF : LipNear F x₀) : ∃ C, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, |F x| ≤ C := by
  refine ⟨|F x₀| + 1, by positivity, ?_⟩
  filter_upwards [hF.continuousAt.abs.eventually_lt_const (lt_add_one _)] with x hx using hx.le

lemma eventually_fderiv {F : E → ℝ} {x : E} (hF : LipNear F x) :
    ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖fderiv ℝ F y‖ ≤ C := by
  obtain ⟨K, U, hU, hK⟩ := hF
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy
  exact (norm_fderiv_le_of_lipschitzOn ℝ hy hK).trans (by linarith)

/-- A function that is Lipschitz near a point of the line has a global Lipschitz version. -/
lemma exists_extension {F : ℝ → ℝ} {x : ℝ} (hF : LipNear F x) :
    ∃ G : ℝ → ℝ, (∃ L, LipschitzWith L G) ∧ G =ᶠ[𝓝 x] F := by
  obtain ⟨K, U, hU, hK⟩ := hF
  obtain ⟨G, hG, hGF⟩ := hK.extend_real
  exact ⟨G, ⟨K, hG⟩, mem_of_superset hU fun y hy => (hGF hy).symm⟩

end normed

end LipNear

end YauNodal.Surface
