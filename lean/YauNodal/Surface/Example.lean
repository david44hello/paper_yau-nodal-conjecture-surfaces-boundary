-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Defs

/-!
# An example that meets all hypotheses

The closed unit disk of the flat plane, `V = 0`, `σ = 1`, `τ = -1`, `α = 0`, `λ = 0` and
`u(x) = x₀`: the example after Theorem 1.4 in the paper.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)

private def e0 : Plane := EuclideanSpace.single 0 1
private def e1 : Plane := EuclideanSpace.single 1 1

private lemma e0_apply_0 : e0 0 = 1 := by simp [e0]
private lemma e0_apply_1 : e0 1 = 0 := by simp [e0]
private lemma e1_apply_0 : e1 0 = 0 := by simp [e1]
private lemma e1_apply_1 : e1 1 = 1 := by simp [e1]

private lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma plane_inner_eq (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner_eq]
  ring

private lemma inner_e0 (z : Plane) : inner ℝ e0 z = z 0 := by
  rw [plane_inner_eq, e0_apply_0, e0_apply_1]
  ring

private lemma inner_e1 (z : Plane) : inner ℝ e1 z = z 1 := by
  rw [plane_inner_eq, e1_apply_0, e1_apply_1]
  ring

private lemma norm_e0 : ‖e0‖ = 1 := by
  have h := plane_norm_sq e0
  rw [e0_apply_0, e0_apply_1] at h
  nlinarith [norm_nonneg e0]

private lemma plane_decomp (z : Plane) :
    (inner ℝ e0 z) • e0 + (inner ℝ e1 z) • e1 = z := by
  apply plane_ext <;>
    simp [inner_e0, inner_e1, e0_apply_0, e0_apply_1, e1_apply_0, e1_apply_1]

private def coord0CLM : Plane →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x 0
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    1 (fun x => by
      change ‖x 0‖ ≤ 1 * ‖x‖
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := plane_norm_sq x
      rw [one_mul, Real.norm_eq_abs]
      nlinarith [sq_abs (x 0), sq_nonneg (x 1), abs_nonneg (x 0), norm_nonneg x])

private lemma coord0CLM_apply (x : Plane) : coord0CLM x = x 0 := rfl

private lemma inner_tangentSpace_eq (x : Plane) (u v : TangentSpace 𝓘(ℝ, Plane) x) :
    inner ℝ u v =
      inner ℝ (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) := by
  have h1 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_add_sq_real u v
  have h2 : ‖NormedSpace.fromTangentSpace x u + NormedSpace.fromTangentSpace x v‖ ^ 2 =
      ‖NormedSpace.fromTangentSpace x u‖ ^ 2 +
        2 * inner ℝ (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) +
        ‖NormedSpace.fromTangentSpace x v‖ ^ 2 :=
    norm_add_sq_real (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v)
  simp only [norm_tangentSpace_vectorSpace, map_add] at h1
  linarith

private lemma disk_frontier_norm {x : Plane}
    (hx : x ∈ frontier (Metric.closedBall (0 : Plane) 1)) : ‖x‖ = 1 := by
  have hle : ‖x‖ ≤ 1 := by
    have hcl : x ∈ Metric.closedBall (0 : Plane) 1 := by
      simpa [Metric.isClosed_closedBall.closure_eq] using hx.1
    simpa [Metric.mem_closedBall, dist_zero_right] using hcl
  have hge : 1 ≤ ‖x‖ := by
    by_contra hlt
    push_neg at hlt
    have hball : x ∈ Metric.ball (0 : Plane) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    have hint : x ∈ interior (Metric.closedBall (0 : Plane) 1) :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hball
    exact hx.2 hint
  exact le_antisymm hle hge

private lemma disk_boundary_nonempty :
    (frontier (Metric.closedBall (0 : Plane) 1)).Nonempty := by
  refine ⟨e0, ?_, ?_⟩
  · exact subset_closure (by simp [Metric.mem_closedBall, dist_zero_right, norm_e0])
  · intro hint
    have hnhds : Metric.closedBall (0 : Plane) 1 ∈ 𝓝 e0 := mem_interior_iff_mem_nhds.mp hint
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hsub⟩
    let y : Plane := (1 + ε / 2) • e0
    have hy_ball : y ∈ Metric.ball e0 ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : y - e0 = (ε / 2) • e0 := by
        dsimp only [y]
        rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hdiff, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hy_cl : ‖y‖ ≤ 1 := by
      have := hsub hy_ball
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hy_norm : ‖y‖ = 1 + ε / 2 := by
      dsimp only [y]
      rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

theorem disk_isC11Domain : IsC11Domain (Metric.closedBall (0 : Plane) 1) := by
  refine
    { isCompact := isCompact_closedBall (0 : Plane) 1
      isConnected := (convex_closedBall (0 : Plane) 1).isConnected
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      boundary_nonempty := disk_boundary_nonempty
      graph := ?_ }
  intro x hx
  have hx_norm : ‖x‖ = 1 := disk_frontier_norm hx
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have h := plane_norm_sq x
    rw [hx_norm] at h
    linarith
  let x' : Plane := (-x 1) • e0 + (x 0) • e1
  have hx'_0 : x' 0 = -x 1 := by
    simp [x', e0_apply_0, e1_apply_0]
  have hx'_1 : x' 1 = x 0 := by
    simp [x', e0_apply_1, e1_apply_1]
  have hxx : inner ℝ x x = 1 := by
    rw [real_inner_self_eq_norm_sq, hx_norm]
    norm_num
  have hx'x' : inner ℝ x' x' = 1 := by
    rw [plane_inner_eq, hx'_0, hx'_1]
    nlinarith [hx_sq]
  have hxx' : inner ℝ x x' = 0 := by
    rw [plane_inner_eq, hx'_0, hx'_1]
    ring
  have hx'x : inner ℝ x' x = 0 := by
    rw [plane_inner_eq, hx'_0, hx'_1]
    ring
  have hy_decomp : ∀ y : Plane, (inner ℝ y x') • x' + (inner ℝ y x) • x = y := by
    intro y
    apply plane_ext <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, plane_inner_eq, hx'_0, hx'_1]
    · calc
        (y 0 * -x 1 + y 1 * x 0) * -x 1 + (y 0 * x 0 + y 1 * x 1) * x 0
          = y 0 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = y 0 := by rw [hx_sq]; ring
    · calc
        (y 0 * -x 1 + y 1 * x 0) * x 0 + (y 0 * x 0 + y 1 * x 1) * x 1
          = y 1 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = y 1 := by rw [hx_sq]; ring
  have hy_norm_sq : ∀ y : Plane, inner ℝ y y = (inner ℝ y x') ^ 2 + (inner ℝ y x) ^ 2 := by
    intro y
    simp only [plane_inner_eq, hx'_0, hx'_1]
    calc
      y 0 * y 0 + y 1 * y 1 = (y 0 ^ 2 + y 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by rw [hx_sq]; ring
      _ = (y 0 * -x 1 + y 1 * x 0) ^ 2 + (y 0 * x 0 + y 1 * x 1) ^ 2 := by ring
  let toF : Plane → Plane := fun y => (inner ℝ y x') • e0 + (1 - inner ℝ y y) • e1
  let g : Plane → ℝ := fun z => 1 - inner ℝ e1 z - (inner ℝ e0 z) ^ 2
  let invF : Plane → Plane := fun z => (inner ℝ e0 z) • x' + Real.sqrt (g z) • x
  let src : Set Plane := {y : Plane | 0 < inner ℝ y x}
  let tgt : Set Plane := {z : Plane | (inner ℝ e0 z) ^ 2 + inner ℝ e1 z < 1}
  have htoF0 : ∀ y : Plane, inner ℝ e0 (toF y) = inner ℝ y x' := by
    intro y
    rw [inner_e0]
    simp [toF, e0_apply_0, e1_apply_0]
  have htoF1 : ∀ y : Plane, inner ℝ e1 (toF y) = 1 - inner ℝ y y := by
    intro y
    rw [inner_e1]
    simp [toF, e0_apply_1, e1_apply_1]
  have htoF_cd : ContDiff ℝ ∞ toF :=
    ((contDiff_id.inner ℝ contDiff_const).smul contDiff_const).add
      ((contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).smul contDiff_const)
  have hg_cd : ContDiff ℝ ∞ g :=
    (contDiff_const.sub (contDiff_const.inner ℝ contDiff_id)).sub
      ((contDiff_const.inner ℝ contDiff_id).pow 2)
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun z => Real.sqrt (g z)) tgt := by
    have hexp_cd : ContDiffOn ℝ ∞ (fun z => Real.exp (Real.log (g z) * (1 / 2))) tgt := by
      intro z hz
      have hgz : 0 < g z := by
        change (inner ℝ e0 z) ^ 2 + inner ℝ e1 z < 1 at hz
        dsimp only [g]
        linarith
      have h1 : ContDiffAt ℝ ∞ (fun y => Real.log (g y) * (1 / 2)) z :=
        ((hg_cd.contDiffAt).log (ne_of_gt hgz)).mul contDiffAt_const
      exact (Real.contDiff_exp.contDiffAt.comp z h1).contDiffWithinAt
    refine hexp_cd.congr ?_
    intro z hz
    have hgz : 0 < g z := by
      change (inner ℝ e0 z) ^ 2 + inner ℝ e1 z < 1 at hz
      dsimp only [g]
      linarith
    have h1 : Real.exp (Real.log (g z) * (1 / 2)) ^ 2 = g z := by
      rw [← Real.exp_nat_mul]
      have h2 : (2 : ℕ) * (Real.log (g z) * (1 / 2)) = Real.log (g z) := by
        push_cast
        ring
      rw [h2, Real.exp_log hgz]
    calc
      Real.sqrt (g z) = Real.sqrt (Real.exp (Real.log (g z) * (1 / 2)) ^ 2) := by rw [h1]
      _ = Real.exp (Real.log (g z) * (1 / 2)) := Real.sqrt_sq (Real.exp_nonneg _)
  have hinvF_cd : ContDiffOn ℝ ∞ invF tgt :=
    ((contDiff_const.inner ℝ contDiff_id).contDiffOn.smul contDiffOn_const).add
      (hsqrt_cd.smul contDiffOn_const)
  let e : OpenPartialHomeomorph Plane Plane :=
    { toFun := toF
      invFun := invF
      source := src
      target := tgt
      map_source' := by
        intro y hy
        change 0 < inner ℝ y x at hy
        change (inner ℝ e0 (toF y)) ^ 2 + inner ℝ e1 (toF y) < 1
        rw [htoF0, htoF1, hy_norm_sq y]
        nlinarith [sq_pos_of_pos hy]
      map_target' := by
        intro z hz
        change (inner ℝ e0 z) ^ 2 + inner ℝ e1 z < 1 at hz
        change 0 < inner ℝ (invF z) x
        dsimp only [invF]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx'x, hxx,
          mul_zero, zero_add, mul_one]
        exact Real.sqrt_pos.mpr (by dsimp only [g]; linarith)
      left_inv' := by
        intro y hy
        change 0 < inner ℝ y x at hy
        dsimp only [invF, g]
        rw [htoF0, htoF1]
        have h1 : 1 - (1 - inner ℝ y y) - (inner ℝ y x') ^ 2 = (inner ℝ y x) ^ 2 := by
          linarith [hy_norm_sq y]
        rw [h1, Real.sqrt_sq hy.le]
        exact hy_decomp y
      right_inv' := by
        intro z hz
        change (inner ℝ e0 z) ^ 2 + inner ℝ e1 z < 1 at hz
        have hgz : 0 ≤ g z := by
          dsimp only [g]
          linarith
        have hinv_x' : inner ℝ (invF z) x' = inner ℝ e0 z := by
          dsimp only [invF]
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx'x', hxx']
          ring
        have hinv_x : inner ℝ (invF z) x = Real.sqrt (g z) := by
          dsimp only [invF]
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx'x, hxx]
          ring
        have hinv_sq : inner ℝ (invF z) (invF z) = 1 - inner ℝ e1 z := by
          rw [hy_norm_sq (invF z), hinv_x', hinv_x, Real.sq_sqrt hgz]
          dsimp only [g]
          ring
        dsimp only [toF]
        rw [hinv_x', hinv_sq]
        have hsub : 1 - (1 - inner ℝ e1 z) = inner ℝ e1 z := by ring
        rw [hsub]
        exact plane_decomp z
      open_source := isOpen_lt continuous_const (continuous_id.inner continuous_const)
      open_target := isOpen_lt
        (((continuous_const.inner continuous_id).pow 2).add (continuous_const.inner continuous_id))
        continuous_const
      continuousOn_toFun := htoF_cd.continuous.continuousOn
      continuousOn_invFun := hinvF_cd.continuousOn }
  have he_mem : e ∈ contDiffGroupoid ∞ 𝓘(ℝ, Plane) := by
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid, e] using htoF_cd.contDiffOn (s := src)
    · simpa [contDiffPregroupoid, e] using hinvF_cd
  have he_symm_mem : e.symm ∈ contDiffGroupoid ∞ 𝓘(ℝ, Plane) := by
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid, e] using hinvF_cd
    · simpa [contDiffPregroupoid, e] using htoF_cd.contDiffOn (s := src)
  have he_atlas : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ Plane := by
    intro e' he'
    simp at he'
    subst he'
    constructor <;> simp [he_mem, he_symm_mem]
  refine ⟨e, he_atlas, fun _ => 0, ?_, contDiff_const, ?_, ?_⟩
  · change 0 < inner ℝ x x
    rw [hxx]
    exact zero_lt_one
  · refine ⟨0, ?_⟩
    have hderiv : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
      ext t
      exact deriv_const t (0 : ℝ)
    rw [hderiv]
    exact LipschitzWith.const 0
  · ext y
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_setOf_eq]
    have he1 : e y 1 = 1 - inner ℝ y y := by
      rw [← inner_e1]
      exact htoF1 y
    rw [he1, real_inner_self_eq_norm_sq]
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨hy2, by nlinarith [norm_nonneg y]⟩
    · rintro ⟨hy2, hy1⟩
      exact ⟨by nlinarith [norm_nonneg y], hy2⟩

private lemma coordinateMetric_plane (x y : Plane) :
    OAI.SharpNodal.coordinateMetric x y =
      fun i j => inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  ext i j
  simp only [OAI.SharpNodal.coordinateMetric]
  let ui : TangentSpace 𝓘(ℝ, Plane) y :=
    (NormedSpace.fromTangentSpace y).symm (EuclideanSpace.single i 1)
  let uj : TangentSpace 𝓘(ℝ, Plane) y :=
    (NormedSpace.fromTangentSpace y).symm (EuclideanSpace.single j 1)
  change inner ℝ
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (id : Plane → Plane) y ui)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (id : Plane → Plane) y uj) =
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [mfderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    inner_tangentSpace_eq]
  simp [ui, uj]

private lemma laplaceBeltrami_coord0 (x : Plane) :
    laplaceBeltrami (fun y : Plane => y 0) x = 0 := by
  unfold laplaceBeltrami
  have hinner : ∀ i : Fin 2,
      OAI.SharpNodal.coordPartial
        (fun y => OAI.SharpNodal.coordinateDensity x y *
          ∑ j : Fin 2, ((OAI.SharpNodal.coordinateMetric x y)⁻¹ i j) *
            OAI.SharpNodal.coordPartial ((fun z : Plane => z 0) ∘ (chartAt Plane x).symm) j y)
        i (chartAt Plane x x) = 0 := by
    intro i
    let M0 : Matrix (Fin 2) (Fin 2) ℝ :=
      fun a b => inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
    have hfun :
        (fun y => OAI.SharpNodal.coordinateDensity x y *
          ∑ j : Fin 2, ((OAI.SharpNodal.coordinateMetric x y)⁻¹ i j) *
            OAI.SharpNodal.coordPartial ((fun z : Plane => z 0) ∘ (chartAt Plane x).symm) j y) =
        fun _ : Plane => Real.sqrt M0.det *
          ∑ j : Fin 2, (M0⁻¹ i j) * coord0CLM (EuclideanSpace.single j 1) := by
      ext y
      have hm : OAI.SharpNodal.coordinateMetric x y = M0 := coordinateMetric_plane x y
      have hd : OAI.SharpNodal.coordinateDensity x y = Real.sqrt M0.det := by
        simp [OAI.SharpNodal.coordinateDensity, hm]
      have hp : ∀ j : Fin 2,
          OAI.SharpNodal.coordPartial ((fun z : Plane => z 0) ∘ (chartAt Plane x).symm) j y =
            coord0CLM (EuclideanSpace.single j 1) := by
        intro j
        change fderiv ℝ coord0CLM y (EuclideanSpace.single j 1) =
          coord0CLM (EuclideanSpace.single j 1)
        rw [ContinuousLinearMap.fderiv]
      rw [hm, hd]
      simp_rw [hp]
    rw [OAI.SharpNodal.coordPartial, hfun]
    simp
  simp_rw [hinner]
  simp

private lemma disk_outwardNormal_eq {x : Plane} (hx : ‖x‖ = 1)
    {ν : TangentSpace 𝓘(ℝ, Plane) x}
    (hν : IsOutwardNormal (Metric.closedBall (0 : Plane) 1) x ν) :
    NormedSpace.fromTangentSpace x ν = x := by
  rcases hν with ⟨hν_norm, F, hF_cd, hF_zero, hF_mem, κ, hκ, hF_deriv⟩
  let νp : Plane := NormedSpace.fromTangentSpace x ν
  have hν_norm' : ‖νp‖ = 1 := by
    simpa [νp, norm_tangentSpace_vectorSpace] using hν_norm
  have hF_diff : DifferentiableAt ℝ F x :=
    (contMDiffAt_iff_contDiffAt.mp hF_cd).differentiableAt (by simp)
  have hF_hasFDeriv : HasFDerivAt F (fderiv ℝ F x) x := hF_diff.hasFDerivAt
  have hF_fderiv_eq : ∀ w : Plane, fderiv ℝ F x w = κ * inner ℝ νp w := by
    intro w
    let wt : TangentSpace 𝓘(ℝ, Plane) x := (NormedSpace.fromTangentSpace x).symm w
    have h1 : (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) F x wt : ℝ) = κ * inner ℝ ν wt := hF_deriv wt
    have h2 : NormedSpace.fromTangentSpace (F x) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ) F x wt) =
        fderiv ℝ F x w := by
      rw [mfderiv_eq_fderiv]
      simp [wt]
    have h3 : inner ℝ ν wt = inner ℝ νp w := by
      rw [inner_tangentSpace_eq x ν wt]
      simp [νp, wt]
    rw [h3] at h1
    exact h2.symm.trans h1
  have h_inner_le : ∀ w : Plane, inner ℝ x w < 0 → inner ℝ νp w ≤ 0 := by
    intro w hw
    let γ : ℝ → Plane := fun t => x + t • w
    have hγ : HasDerivAt γ w 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hγ0 : γ 0 = x := by simp [γ]
    have hgd : HasDerivAt (F ∘ γ) (fderiv ℝ F x w) 0 := by
      have hF' : HasFDerivAt F (fderiv ℝ F x) (γ 0) := by rwa [hγ0]
      exact hF'.comp_hasDerivAt 0 hγ
    have hF_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (γ t) ≤ 0 := by
      have hmem_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          γ t ∈ Metric.closedBall (0 : Plane) 1 ↔ F (γ t) ≤ 0 := by
        have htend : Filter.Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x) := by
          rw [← hγ0]
          exact hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact htend.eventually hF_mem
      set δ : ℝ := (-2 * inner ℝ x w) / (‖w‖ ^ 2 + 1)
      have hδ : 0 < δ := div_pos (by linarith) (by positivity)
      have ht_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have ht_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ :=
        (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
      filter_upwards [hmem_ev, ht_pos, ht_lt] with t ht ht0 htδ
      apply ht.mp
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖γ t‖ ^ 2 = 1 + t * (2 * inner ℝ x w + t * ‖w‖ ^ 2) := by
        have h1 : ‖x + t • w‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (t • w) + ‖t • w‖ ^ 2 :=
          norm_add_sq_real x (t • w)
        rw [hx, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le] at h1
        dsimp only [γ]
        rw [h1]
        ring
      have hprod : t * (‖w‖ ^ 2 + 1) < -2 * inner ℝ x w := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖w‖ ^ 2 + 1)).mp htδ
        linarith
      have hlin : 2 * inner ℝ x w + t * ‖w‖ ^ 2 < 0 := by linarith
      have hsq_le : ‖γ t‖ ^ 2 ≤ 1 := by nlinarith
      nlinarith [norm_nonneg (γ t)]
    have hslope : Filter.Tendsto
        (fun t : ℝ => t⁻¹ • ((F ∘ γ) (0 + t) - (F ∘ γ) 0))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ F x w)) :=
      hgd.tendsto_slope_zero_right
    have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • ((F ∘ γ) (0 + t) - (F ∘ γ) 0) ≤ 0 := by
      filter_upwards [hF_ev, self_mem_nhdsWithin] with t ht ht0
      simp only [Function.comp_apply, zero_add, hγ0, hF_zero, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht0)) ht
    have hf_le : fderiv ℝ F x w ≤ 0 := le_of_tendsto hslope hslope_le
    rw [hF_fderiv_eq w] at hf_le
    nlinarith
  let c : ℝ := inner ℝ x νp
  let u : Plane := νp - c • x
  have hxu : inner ℝ x u = 0 := by
    simp only [u, c, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  have hνu : inner ℝ νp u = ‖u‖ ^ 2 := by
    have hdecomp : νp = u + c • x := by simp [u]
    conv_lhs => rw [hdecomp]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hxu]
    ring
  have hu_zero : u = 0 := by
    by_contra hu
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    set ε : ℝ := ‖u‖ ^ 2 / (|inner ℝ νp x| + 1)
    have hε : 0 < ε := div_pos hu_pos (by positivity)
    have hw_neg : inner ℝ x (u - ε • x) < 0 := by
      rw [inner_sub_right, real_inner_smul_right, hxu, real_inner_self_eq_norm_sq, hx]
      linarith
    have hle := h_inner_le (u - ε • x) hw_neg
    rw [inner_sub_right, real_inner_smul_right, hνu] at hle
    have hε_bound : ε * inner ℝ νp x < ‖u‖ ^ 2 := by
      have h1 : ε * (|inner ℝ νp x| + 1) = ‖u‖ ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith [le_abs_self (inner ℝ νp x)]
    linarith
  have hν_eq : νp = c • x := sub_eq_zero.mp hu_zero
  have hc_nonneg : 0 ≤ c := by
    have hneg : inner ℝ x (-x) < 0 := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hx]
      norm_num
    have hle := h_inner_le (-x) hneg
    rw [inner_neg_right, real_inner_comm] at hle
    linarith
  have hc_eq : c = 1 := by
    have h1 : ‖νp‖ = |c| * ‖x‖ := by
      rw [hν_eq, norm_smul, Real.norm_eq_abs]
    rw [hν_norm', hx, abs_of_nonneg hc_nonneg] at h1
    linarith
  show νp = x
  rw [hν_eq, hc_eq, one_smul]

private lemma directional_coord0 {x : Plane}
    (hx : x ∈ Metric.closedBall (0 : Plane) 1)
    (ν : TangentSpace 𝓘(ℝ, Plane) x) :
    directional (Metric.closedBall (0 : Plane) 1) (fun y : Plane => y 0) x ν =
      (NormedSpace.fromTangentSpace x ν) 0 := by
  have h_ud : UniqueDiffWithinAt ℝ (Metric.closedBall (0 : Plane) 1) x :=
    uniqueDiffOn_convex (convex_closedBall (0 : Plane) 1)
      ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self zero_lt_one)⟩ x hx
  have h_eq : fderivWithin ℝ (fun y : Plane => y 0) (Metric.closedBall (0 : Plane) 1) x =
      coord0CLM :=
    coord0CLM.hasFDerivWithinAt.fderivWithin h_ud
  have h2 : NormedSpace.fromTangentSpace (x 0)
      (mfderivWithin 𝓘(ℝ, Plane) 𝓘(ℝ) (fun y : Plane => y 0) (Metric.closedBall (0 : Plane) 1) x ν) =
      (NormedSpace.fromTangentSpace x ν) 0 := by
    rw [mfderivWithin_eq_fderivWithin, h_eq]
    simp [coord0CLM_apply]
  calc
    directional (Metric.closedBall (0 : Plane) 1) (fun y : Plane => y 0) x ν
      = NormedSpace.fromTangentSpace (x 0)
          (mfderivWithin 𝓘(ℝ, Plane) 𝓘(ℝ) (fun y : Plane => y 0)
            (Metric.closedBall (0 : Plane) 1) x ν) := rfl
    _ = (NormedSpace.fromTangentSpace x ν) 0 := h2

theorem disk_isEigenfunction :
    IsEigenfunction (Metric.closedBall (0 : Plane) 1) 0 0 1 (-1) 0 (fun x => x 0) := by
  refine
    { contMDiffOn := coord0CLM.contDiff.contMDiff.contMDiffOn
      smooth := coord0CLM.contDiff.contMDiff.contMDiffOn
      equation := ?_
      dirichlet := fun _ _ h => absurd h (by simp)
      robin := ?_
      nontrivial := ⟨e0, by simp [Metric.mem_closedBall, dist_zero_right, norm_e0],
        by rw [e0_apply_0]; exact one_ne_zero⟩ }
  · intro x _
    rw [laplaceBeltrami_coord0 x]
    simp
  · intro x hx _ ν hν
    have hx_norm : ‖x‖ = 1 := disk_frontier_norm hx
    have hx_mem : x ∈ Metric.closedBall (0 : Plane) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
    have hν_eq : NormedSpace.fromTangentSpace x ν = x := disk_outwardNormal_eq hx_norm hν
    have hdir : directional (Metric.closedBall (0 : Plane) 1) (fun y : Plane => y 0) x ν =
        (NormedSpace.fromTangentSpace x ν) 0 := directional_coord0 hx_mem ν
    rw [hdir, hν_eq]
    simp only [Pi.zero_apply, Pi.one_apply, Pi.neg_apply, ENNReal.toReal_zero]
    ring

theorem disk_nodal_nonempty :
    ∃ x ∈ interior (Metric.closedBall (0 : Plane) 1), (fun x : Plane => x 0) x = 0 := by
  exact ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    (Metric.mem_ball_self zero_lt_one), by simp⟩

end YauNodal.Surface
