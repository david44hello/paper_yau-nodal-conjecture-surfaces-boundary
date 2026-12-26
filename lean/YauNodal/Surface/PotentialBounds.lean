-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Defs
public import YauNodal.Surface.ChartLip

/-!
# Bounds of the potential and its gradient
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Filter
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)
open OAI.SharpNodal.Geometry (ChartSmooth chartSmooth_chartAt)
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

private lemma potential_euclidean_local_bound {A : Set Plane} {f : Plane → ℝ}
    {y₀ : Plane} (hf : ContDiffWithinAt ℝ 1 f A y₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ O : Set Plane, IsOpen O ∧ y₀ ∈ O ∧
      ∀ y ∈ O ∩ interior A, ‖fderiv ℝ f y‖ ≤ C := by
  have hf_succ : ContDiffWithinAt ℝ (0 + 1 : ℕ∞ω) f A y₀ := by
    simpa using hf
  obtain ⟨u, hu, _, D, hD, hDc⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt
      (n := (0 : ℕ∞ω)) (by simp)).mp hf_succ
  have hb : ∀ᶠ y in 𝓝[u] y₀, ‖D y‖ < ‖D y₀‖ + 1 :=
    hDc.continuousWithinAt.norm.eventually
      (gt_mem_nhds (show ‖D y₀‖ < ‖D y₀‖ + 1 by linarith))
  obtain ⟨p, hp, hy₀p, hpu⟩ := mem_nhdsWithin.mp hu
  obtain ⟨q, hq, hy₀q, hqb⟩ := mem_nhdsWithin.mp hb
  refine ⟨‖D y₀‖ + 1, by positivity, p ∩ q, hp.inter hq,
    ⟨hy₀p, hy₀q⟩, ?_⟩
  rintro y ⟨⟨hyp, hyq⟩, hyA⟩
  have huy : u ∈ 𝓝 y := by
    have hAy : A ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hyA
    filter_upwards [hp.mem_nhds hyp, hAy] with z hzp hzA
    apply hpu
    exact ⟨hzp, Or.inr hzA⟩
  have hyu : y ∈ u := mem_of_mem_nhds huy
  have hDy : ‖D y‖ < ‖D y₀‖ + 1 := hqb ⟨hyq, hyu⟩
  have hd : HasFDerivAt f (D y) y := (hD y hyu).hasFDerivAt huy
  rw [hd.fderiv]
  exact hDy.le

set_option backward.isDefEq.respectTransparency false in
private lemma potential_mfderiv_chart_eq {e : OpenPartialHomeomorph S Plane}
    (he : ChartSmooth e) {V : S → ℝ} {x : S} (hx : x ∈ e.source)
    (hV : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ) V x)
    (w : TangentSpace 𝓘(ℝ, Plane) x) :
    (show ℝ from mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) V x w) =
      fderiv ℝ (V ∘ e.symm) (e x)
        (show Plane from
          mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x w) := by
  have hi : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane)
      (e.symm : Plane → S) (e x) :=
    he.mdiff.mdifferentiableAt_symm (e.map_source hx)
  have he' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x :=
    he.mdiff.mdifferentiableAt hx
  have hV' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ) V (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact hV
  have hf : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ) (V ∘ e.symm) (e x) := hV'.comp (e x) hi
  have hev : V =ᶠ[𝓝 x] (V ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply, e.left_inv hy]
  have h1 := (hev.mfderiv_eq (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ))).trans (mfderiv_comp x hf he')
  rw [mfderiv_eq_fderiv] at h1
  exact congrArg (fun D : Plane →L[ℝ] ℝ => D w) h1

private lemma potential_abs_clm_le (D : Plane →L[ℝ] ℝ) (v : Plane) :
    |D v| ≤ ‖D‖ * ‖v‖ := by
  simpa only [Real.norm_eq_abs] using D.le_opNorm v

set_option backward.isDefEq.respectTransparency false in
private lemma potential_mfderiv_le_chart {e : OpenPartialHomeomorph S Plane}
    (he : ChartSmooth e) {V : S → ℝ} {x : S} (hx : x ∈ e.source)
    (w : TangentSpace 𝓘(ℝ, Plane) x) :
    abs (α := ℝ) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) V x w) ≤
      ‖fderiv ℝ (V ∘ e.symm) (e x)‖ *
        norm (E := Plane)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x w) := by
  by_cases hV : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ) V x
  · exact
      (congrArg (fun r : ℝ => |r|)
        (potential_mfderiv_chart_eq he hx hV w)).trans_le
          (potential_abs_clm_le (fderiv ℝ (V ∘ e.symm) (e x))
            (show Plane from
              mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x w))
  · have hz : (show ℝ from mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) V x w) = 0 :=
      congrArg
        (fun D : TangentSpace 𝓘(ℝ, Plane) x →L[ℝ] ℝ => D w)
        (mfderiv_zero_of_not_mdifferentiableAt hV)
    calc
      abs (α := ℝ) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) V x w) =
          |(0 : ℝ)| := congrArg (fun r : ℝ => |r|) hz
      _ = 0 := abs_zero
      _ ≤ ‖fderiv ℝ (V ∘ e.symm) (e x)‖ *
          norm (E := Plane)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x w) :=
        mul_nonneg
          (norm_nonneg (fderiv ℝ (V ∘ e.symm) (e x)))
          (norm_nonneg (show Plane from
            mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x w))

private lemma potential_tangent_norm_eq {p q : S} (hpq : p = q)
    (w : TangentSpace 𝓘(ℝ, Plane) p) :
    norm (E := TangentSpace 𝓘(ℝ, Plane) q) w = ‖w‖ := by
  subst q
  rfl

private lemma potential_local_bound (M : Set S) (V : S → ℝ) (x₀ : S)
    (hx₀ : x₀ ∈ M)
    (hV : ContMDiffWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ) 1 V M x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : Set S, IsOpen N ∧ x₀ ∈ N ∧
      ∀ x ∈ N ∩ interior M, ∀ w : TangentSpace 𝓘(ℝ, Plane) x,
        abs (α := ℝ) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) V x w) ≤ C * ‖w‖ := by
  let e : OpenPartialHomeomorph S Plane := chartAt Plane x₀
  have he : ChartSmooth e := chartSmooth_chartAt x₀
  have hx₀e : x₀ ∈ e.source := mem_chart_source Plane x₀
  have hy₀ : e x₀ ∈ e.target := e.map_source hx₀e
  let A : Set Plane := e.symm ⁻¹' M ∩ e.target
  let f : Plane → ℝ := V ∘ e.symm
  have hVsymm : ContMDiffWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ) 1 V M
      (e.symm (e x₀)) := by
    simpa only [e.left_inv hx₀e] using hV
  have hinvOn : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) 1
      (e.symm : Plane → S) e.target :=
    he.2.of_le (by simp)
  have hinv : ContMDiffWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) 1
      (e.symm : Plane → S) A (e x₀) :=
    (hinvOn (e x₀) hy₀).mono (fun y hy => hy.2)
  have hmap : MapsTo (e.symm : Plane → S) A M := fun y hy => hy.1
  have hcomp : ContMDiffWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ) 1 f A (e x₀) := by
    dsimp only [f]
    first
    | exact hVsymm.comp (e x₀) hinv hmap
    | exact hVsymm.comp hinv hmap
  have hf : ContDiffWithinAt ℝ 1 f A (e x₀) :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp hcomp
  obtain ⟨D, hD, O, hO, hyO, hDO⟩ := potential_euclidean_local_bound hf
  obtain ⟨C, hC, hCbound⟩ := exists_mfderiv_bound he hy₀
  have hecont : ContinuousAt (e : S → Plane) x₀ := e.continuousAt hx₀e
  have hsource : ∀ᶠ x in 𝓝 x₀, x ∈ e.source :=
    e.open_source.mem_nhds hx₀e
  have hO' : ∀ᶠ x in 𝓝 x₀, e x ∈ O :=
    hecont.eventually (hO.mem_nhds hyO)
  have hC' := hecont.eventually hCbound
  obtain ⟨N, hNsub, hN, hx₀N⟩ :=
    mem_nhds_iff.mp (hsource.and (hO'.and hC'))
  refine ⟨D * C, mul_nonneg hD hC.le, N, hN, hx₀N, ?_⟩
  intro x hx w
  obtain ⟨hxsource, hxO, hxC⟩ := hNsub hx.1
  have hyA : e x ∈ interior A := by
    have hi : ContinuousAt (e.symm : Plane → S) (e x) :=
      e.symm.continuousAt (e.map_source hxsource)
    have hMnhds : M ∈ 𝓝 (e.symm (e x)) := by
      rw [e.left_inv hxsource]
      exact mem_interior_iff_mem_nhds.mp hx.2
    change e x ∈ interior (e.symm ⁻¹' M ∩ e.target)
    rw [mem_interior_iff_mem_nhds]
    exact inter_mem (hi.preimage_mem_nhds hMnhds)
      (e.open_target.mem_nhds (e.map_source hxsource))
  have hchart :
      norm (E := Plane)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x w) ≤
        C * ‖w‖ := by
    have h := (hxC
      (show Plane from
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x w)).2
    rw [symm_comp_apply he hxsource w] at h
    exact h.trans_eq
      (congrArg (fun r : ℝ => C * r)
        (potential_tangent_norm_eq (e.left_inv hxsource).symm w))
  calc
    abs (α := ℝ) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) V x w) ≤
        ‖fderiv ℝ f (e x)‖ *
          norm (E := Plane)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x w) :=
      potential_mfderiv_le_chart he hxsource w
    _ ≤ D *
        norm (E := Plane)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (e : S → Plane) x w) :=
      mul_le_mul_of_nonneg_right (hDO (e x) ⟨hxO, hyA⟩) (norm_nonneg _)
    _ ≤ D * (C * ‖w‖) := mul_le_mul_of_nonneg_left hchart hD
    _ = (D * C) * ‖w‖ := (mul_assoc _ _ _).symm

/-- On the compact surface the potential and its gradient are bounded. -/
theorem potential_bounds (M : Set S) (hM : IsCompact M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) :
    ∃ V₀ V₁ : ℝ, 0 ≤ V₀ ∧ 0 ≤ V₁ ∧ (∀ x ∈ M, |V x| ≤ V₀) ∧
      ∀ U : Set S, IsOpen U → U ⊆ M → ∀ x ∈ U, ∀ w : TangentSpace 𝓘(ℝ, Plane) x,
        |directional U V x w| ≤ V₁ * ‖w‖ := by
  classical
  obtain ⟨B, hB⟩ := hM.exists_bound_of_continuousOn hV.continuousOn
  have hVone : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) 1 V M :=
    hV.of_le (by simp)
  choose C hC N hN hxN hbound using
    (fun x : M =>
      potential_local_bound M V x.1 x.2 (hVone x.1 x.2))
  have hcover : M ⊆ ⋃ i : M, N i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxN ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hM.elim_finite_subcover N hN hcover
  refine ⟨max B 0, t.sum C, le_max_right _ _, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun i _ => hC i)
  · intro x hx
    simpa only [Real.norm_eq_abs] using
      (hB x hx).trans (le_max_left B 0)
  · intro U hU hUM x hx w
    have hxM : x ∈ M := hUM hx
    have hxI : x ∈ interior M := by
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (hU.mem_nhds hx) hUM
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hxM)
    obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
    have hCi : C i ≤ t.sum C :=
      Finset.single_le_sum (fun j _ => hC j) hit
    rw [directional, mfderivWithin_of_isOpen hU hx]
    exact (hbound i x ⟨hxi, hxI⟩ w).trans
      (mul_le_mul_of_nonneg_right hCi (norm_nonneg w))

end YauNodal.Surface
