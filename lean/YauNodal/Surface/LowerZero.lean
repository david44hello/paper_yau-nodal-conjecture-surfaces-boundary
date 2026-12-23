-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Defs

/-!
# Every square of side `A / √λ` contains a zero
-/

@[expose] public section


open MeasureTheory Set Metric Laplacian
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane)

private lemma le_infty_one : (1 : WithTop ℕ∞) ≤ ∞ := by
  rw [← WithTop.coe_one]
  exact WithTop.coe_le_coe.mpr le_top

private lemma infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  rw [← WithTop.coe_one, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

private lemma contDiffAt_infty_differentiableAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  (hf.of_le le_infty_one).differentiableAt (by simp)

private lemma basisFun_coord (i j : Fin 2) :
    EuclideanSpace.basisFun (Fin 2) ℝ i j = if j = i then 1 else 0 := by
  have h : EuclideanSpace.basisFun (Fin 2) ℝ i j =
      inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ j) (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]
  rw [h, orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal]

private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun w : Plane => w i) := by
  have h : (fun w : Plane => w i) = fun w => inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i) w := by
    ext w
    rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]
  rw [h]
  first
  | exact contDiff_const.inner ℝ contDiff_id
  | exact contDiff_const.inner contDiff_id

private lemma abs_coord_le_norm (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun j : Fin 2 => |x j| ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc |x i| = Real.sqrt (|x i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

private lemma laplacian_eq_sum_fderiv2 (f : Plane → ℝ) (w : Plane) :
    Δ f w = ∑ i : Fin 2, fderiv ℝ (fderiv ℝ f) w
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  first
  | rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
  | rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  | rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      f w (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_fin_one]

private lemma second_deriv_line_eq_fderiv {f : Plane → ℝ} {O : Set Plane} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {w : Plane} (hw : w ∈ O) (v : Plane) :
    deriv (deriv (fun s : ℝ => f (w + s • v))) 0 = fderiv ℝ (fderiv ℝ f) w v v := by
  have hγ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => w + t • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add w
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), w + s • v ∈ O :=
    (hγ 0).continuousAt.eventually (by simpa using hO.mem_nhds hw)
  have hderiv_eq : deriv (fun t : ℝ => f (w + t • v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ => fderiv ℝ f (w + s • v) v) := by
    refine hmem.mono fun s hs => ?_
    have hf_at : HasFDerivAt f (fderiv ℝ f (w + s • v)) (w + s • v) :=
      (contDiffAt_infty_differentiableAt (hf.contDiffAt (hO.mem_nhds hs))).hasFDerivAt
    exact (hf_at.comp_hasDerivAt s (hγ s)).deriv
  rw [hderiv_eq.deriv_eq]
  have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) O := hf.fderiv_of_isOpen hO infty_add_one_le
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) (w + (0 : ℝ) • v) := by
    simpa using (contDiffAt_infty_differentiableAt (hf'.contDiffAt (hO.mem_nhds hw))).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ f (w + s • v)) (fderiv ℝ (fderiv ℝ f) w v) 0 :=
    hdf.comp_hasDerivAt 0 (hγ 0)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (w + s • v) v) (fderiv ℝ (fderiv ℝ f) w v v) 0 := by
    simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
  exact h2.deriv

private lemma laplacian_eq_sum_second_deriv {f : Plane → ℝ} {O : Set Plane} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {w : Plane} (hw : w ∈ O) :
    Δ f w = ∑ i : Fin 2, deriv (deriv (fun s : ℝ =>
      f (w + s • EuclideanSpace.basisFun (Fin 2) ℝ i))) 0 := by
  rw [laplacian_eq_sum_fderiv2]
  exact Finset.sum_congr rfl fun i _ => (second_deriv_line_eq_fderiv hO hf hw _).symm

private lemma laplacian_mul_sub {f g : Plane → ℝ} {O : Set Plane} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) {w : Plane} (hw : w ∈ O) (m : ℝ) :
    Δ (fun x => m * f x - g x) w = m * Δ f w - Δ g w := by
  have hfderiv_eq : fderiv ℝ (fun x => m * f x - g x) =ᶠ[𝓝 w]
      (fun y => m • fderiv ℝ f y - fderiv ℝ g y) := by
    refine Filter.eventually_of_mem (hO.mem_nhds hw) fun y hy => ?_
    have hf_y : HasFDerivAt f (fderiv ℝ f y) y :=
      (contDiffAt_infty_differentiableAt (hf.contDiffAt (hO.mem_nhds hy))).hasFDerivAt
    have hg_y : HasFDerivAt g (fderiv ℝ g y) y :=
      (contDiffAt_infty_differentiableAt (hg.contDiffAt (hO.mem_nhds hy))).hasFDerivAt
    have hmf_y : HasFDerivAt (fun x => m * f x) (m • fderiv ℝ f y) y := by
      have hfn : (fun x => m * f x) = m • f := by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul]
      rw [hfn]
      exact hf_y.const_smul m
    exact (hmf_y.sub hg_y).fderiv
  have h2eq : fderiv ℝ (fderiv ℝ (fun x => m * f x - g x)) w =
      m • fderiv ℝ (fderiv ℝ f) w - fderiv ℝ (fderiv ℝ g) w := by
    rw [hfderiv_eq.fderiv_eq]
    have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) O := hf.fderiv_of_isOpen hO infty_add_one_le
    have hg' : ContDiffOn ℝ ∞ (fderiv ℝ g) O := hg.fderiv_of_isOpen hO infty_add_one_le
    have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) w :=
      (contDiffAt_infty_differentiableAt (hf'.contDiffAt (hO.mem_nhds hw))).hasFDerivAt
    have hdg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) w) w :=
      (contDiffAt_infty_differentiableAt (hg'.contDiffAt (hO.mem_nhds hw))).hasFDerivAt
    exact ((hdf.const_smul m).sub hdg).fderiv
  rw [laplacian_eq_sum_fderiv2, laplacian_eq_sum_fderiv2, laplacian_eq_sum_fderiv2, h2eq]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma second_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ}
    (hmin : IsLocalMin g 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t)
    (hd2 : DifferentiableAt ℝ (deriv g) 0) :
    0 ≤ deriv (deriv g) 0 := by
  by_contra hlt
  push_neg at hlt
  have h0 : deriv g 0 = 0 := hmin.deriv_eq_zero
  have htend : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (deriv g) 0 t < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hd2.hasDerivAt).eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at htend
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (htend.and (hmin.and hdiff))
  set b := ε / 2
  have hb_pos : 0 < b := by positivity
  have hb_lt : b < ε := by dsimp only [b]; linarith
  have hcont : ContinuousOn g (Icc 0 b) := fun t ht => by
    have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, hb_lt]
    exact (hball (mem_ball.mpr hdist)).2.2.continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ g (Ioo 0 b) := fun t ht => by
    have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt ht.1)]
      linarith [ht.2, hb_lt]
    exact (hball (mem_ball.mpr hdist)).2.2.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hb_pos hcont hdiff_on
  have hdist_b : dist b 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hb_pos]
    exact hb_lt
  have hgb : g 0 ≤ g b := (hball (mem_ball.mpr hdist_b)).2.1
  have hdist_c : dist c 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    linarith [hc.2, hb_lt]
  have hsc_neg : slope (deriv g) 0 c < 0 :=
    (hball (mem_ball.mpr hdist_c)).1 (mem_compl_singleton_iff.mpr (ne_of_gt hc.1))
  rw [slope_def_field, h0, sub_zero, sub_zero] at hsc_neg
  have hdc_neg : deriv g c < 0 := by
    have hc_pos : 0 < c := hc.1
    have hmul := mul_neg_of_neg_of_pos hsc_neg hc_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hc_pos)] at hmul
  have hdc_nonneg : 0 ≤ deriv g c := by
    rw [hslope]
    exact div_nonneg (by linarith) (by linarith)
  linarith

private lemma laplacian_nonneg_of_isLocalMin {f : Plane → ℝ} {O : Set Plane} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {w : Plane} (hw : w ∈ O) (hmin : IsLocalMin f w) :
    0 ≤ Δ f w := by
  rw [laplacian_eq_sum_second_deriv hO hf hw]
  refine Finset.sum_nonneg fun i _ => ?_
  set v := EuclideanSpace.basisFun (Fin 2) ℝ i
  have hγ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => w + t • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add w
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), w + s • v ∈ O :=
    (hγ 0).continuousAt.eventually (by simpa using hO.mem_nhds hw)
  have hmin_line : IsLocalMin (fun s : ℝ => f (w + s • v)) 0 := by
    have hmin' : ∀ᶠ y in 𝓝 (w + (0 : ℝ) • v), f (w + (0 : ℝ) • v) ≤ f y := by
      rw [zero_smul, add_zero]
      exact hmin
    exact (hγ 0).continuousAt.eventually hmin'
  have hdiff_line : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ => f (w + t • v)) s := by
    refine hmem.mono fun s hs => ?_
    have hf_at : HasFDerivAt f (fderiv ℝ f (w + s • v)) (w + s • v) :=
      (contDiffAt_infty_differentiableAt (hf.contDiffAt (hO.mem_nhds hs))).hasFDerivAt
    exact (hf_at.comp_hasDerivAt s (hγ s)).differentiableAt
  have hderiv_eq : deriv (fun t : ℝ => f (w + t • v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ => fderiv ℝ f (w + s • v) v) := by
    refine hmem.mono fun s hs => ?_
    have hf_at : HasFDerivAt f (fderiv ℝ f (w + s • v)) (w + s • v) :=
      (contDiffAt_infty_differentiableAt (hf.contDiffAt (hO.mem_nhds hs))).hasFDerivAt
    exact (hf_at.comp_hasDerivAt s (hγ s)).deriv
  have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) O := hf.fderiv_of_isOpen hO infty_add_one_le
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) (w + (0 : ℝ) • v) := by
    simpa using (contDiffAt_infty_differentiableAt (hf'.contDiffAt (hO.mem_nhds hw))).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ f (w + s • v)) (fderiv ℝ (fderiv ℝ f) w v) 0 :=
    hdf.comp_hasDerivAt 0 (hγ 0)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (w + s • v) v) (fderiv ℝ (fderiv ℝ f) w v v) 0 := by
    simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hd2 : DifferentiableAt ℝ (deriv (fun t : ℝ => f (w + t • v))) 0 :=
    h2.differentiableAt.congr_of_eventuallyEq hderiv_eq
  exact second_deriv_nonneg_of_isLocalMin hmin_line hdiff_line hd2

private def phi (c : Plane) (a : ℝ) (w : Plane) : ℝ :=
  Real.cos (a * (w 0 - c 0)) * Real.cos (a * (w 1 - c 1))

private lemma contDiff_phi (c : Plane) (a : ℝ) : ContDiff ℝ ∞ (phi c a) :=
  ((contDiff_const.mul ((contDiff_coord 0).sub contDiff_const)).cos).mul
    ((contDiff_const.mul ((contDiff_coord 1).sub contDiff_const)).cos)

private lemma second_deriv_cos_linear (a d C : ℝ) :
    deriv (deriv (fun s : ℝ => Real.cos (a * (d + s)) * C)) 0 =
      -(a ^ 2) * (Real.cos (a * d) * C) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Real.cos (a * (d + t)) * C)
      (-Real.sin (a * (d + s)) * a * C) s := fun s => by
    have hlin : HasDerivAt (fun t : ℝ => a * (d + t)) a s := by
      simpa using ((hasDerivAt_id s).const_add d).const_mul a
    exact (hlin.cos).mul_const C
  have h1' : deriv (fun t : ℝ => Real.cos (a * (d + t)) * C) =
      fun s => -Real.sin (a * (d + s)) * a * C :=
    funext fun s => (h1 s).deriv
  rw [h1']
  have h2 : HasDerivAt (fun s : ℝ => -Real.sin (a * (d + s)) * a * C)
      (-(Real.cos (a * (d + 0)) * a) * a * C) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => a * (d + t)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add d).const_mul a
    exact (((hlin.sin).neg).mul_const a).mul_const C
  rw [h2.deriv]
  simp only [add_zero]
  ring

private lemma laplacian_phi (c : Plane) (a : ℝ) (w : Plane) :
    Δ (phi c a) w = -(2 * a ^ 2) * phi c a w := by
  rw [laplacian_eq_sum_second_deriv isOpen_univ (contDiff_phi c a).contDiffOn (mem_univ w),
    Fin.sum_univ_two]
  have h0_fn : (fun s : ℝ => phi c a (w + s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
      fun s : ℝ => Real.cos (a * ((w 0 - c 0) + s)) * Real.cos (a * (w 1 - c 1)) := by
    ext s
    unfold phi
    have hc0 : (w + s • EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = w 0 + s := by
      simp [basisFun_coord]
    have hc1 : (w + s • EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = w 1 := by
      simp [basisFun_coord]
    rw [hc0, hc1, add_sub_right_comm]
  have h1_fn : (fun s : ℝ => phi c a (w + s • EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
      fun s : ℝ => Real.cos (a * ((w 1 - c 1) + s)) * Real.cos (a * (w 0 - c 0)) := by
    ext s
    unfold phi
    have hc0 : (w + s • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = w 0 := by
      simp [basisFun_coord]
    have hc1 : (w + s • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = w 1 + s := by
      simp [basisFun_coord]
    rw [hc0, hc1, add_sub_right_comm, mul_comm]
  rw [h0_fn, h1_fn, second_deriv_cos_linear, second_deriv_cos_linear]
  unfold phi
  ring

private lemma exists_zero_square_pos (L lam ρ : ℝ) (hL : 1 ≤ L) (hlam : 0 < lam) (hρ : 0 < ρ)
    (hbig : 5 * L ≤ lam * ρ ^ 2)
    (O : Set Plane) (hO : IsOpen O) (U p : Plane → ℝ) (hU : ContDiffOn ℝ ∞ U O)
    (heq : ∀ w ∈ O, Δ U w = -(p w * lam * U w))
    (hp : ∀ w ∈ O, L⁻¹ ≤ p w) (c : Plane)
    (hc : {w : Plane | ∀ i, |w i - c i| ≤ ρ} ⊆ O)
    (hUpos : ∀ w, (∀ i, |w i - c i| ≤ ρ) → 0 < U w) : False := by
  set Q : Set Plane := {w : Plane | ∀ i, |w i - c i| ≤ ρ}
  have hcQ : c ∈ Q := fun i => by simp [le_of_lt hρ]
  have hQ_closed : IsClosed Q := by
    have hQ_eq : Q = ⋂ i : Fin 2, {w : Plane | |w i - c i| ≤ ρ} := by
      ext w; simp [Q]
    rw [hQ_eq]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    exact ((contDiff_coord i).continuous.sub continuous_const).abs
  have hQ_sub : Q ⊆ closedBall c (2 * ρ) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖w - c‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : |w 0 - c 0| ≤ ρ := hw 0
      have h1 : |w 1 - c 1| ≤ ρ := hw 1
      have h0' : |w 0 - c 0| ^ 2 ≤ ρ ^ 2 := by nlinarith [abs_nonneg (w 0 - c 0)]
      have h1' : |w 1 - c 1| ^ 2 ≤ ρ ^ 2 := by nlinarith [abs_nonneg (w 1 - c 1)]
      have he0 : ‖(w - c) 0‖ = |w 0 - c 0| := by simp [Real.norm_eq_abs]
      have he1 : ‖(w - c) 1‖ = |w 1 - c 1| := by simp [Real.norm_eq_abs]
      rw [he0, he1]
      nlinarith
    calc ‖w - c‖ = Real.sqrt (‖w - c‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((2 * ρ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * ρ := Real.sqrt_sq (by linarith)
  have hQ_compact : IsCompact Q :=
    (isCompact_closedBall c (2 * ρ)).of_isClosed_subset hQ_closed hQ_sub
  set a : ℝ := Real.pi / (2 * ρ)
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  set h : Plane → ℝ := fun w => phi c a w / U w
  have hh_cont : ContinuousOn h Q :=
    (contDiff_phi c a).continuous.continuousOn.div (hU.continuousOn.mono hc)
      (fun w hw => ne_of_gt (hUpos w hw))
  obtain ⟨w₀, hw₀Q, hw₀max⟩ := hQ_compact.exists_isMaxOn ⟨c, hcQ⟩ hh_cont
  set m : ℝ := h w₀
  have hphi_c : phi c a c = 1 := by simp [phi]
  have hm_pos : 0 < m := by
    have hhc : 0 < h c := by
      change 0 < phi c a c / U c
      rw [hphi_c]
      exact div_pos one_pos (hUpos c hcQ)
    exact lt_of_lt_of_le hhc (hw₀max hcQ)
  have hphi_w₀_eq : phi c a w₀ = m * U w₀ := by
    change phi c a w₀ = (phi c a w₀ / U w₀) * U w₀
    exact (div_mul_cancel₀ _ (ne_of_gt (hUpos w₀ hw₀Q))).symm
  have hphi_w₀_pos : 0 < phi c a w₀ := by
    rw [hphi_w₀_eq]
    exact mul_pos hm_pos (hUpos w₀ hw₀Q)
  have hw₀_int : ∀ i : Fin 2, |w₀ i - c i| < ρ := by
    intro i
    refine lt_of_le_of_ne (hw₀Q i) fun heq_i => ?_
    have hcos_zero : Real.cos (a * (w₀ i - c i)) = 0 := by
      rcases eq_or_eq_neg_of_abs_eq heq_i with hpos | hneg
      · have harg : a * (w₀ i - c i) = Real.pi / 2 := by
          rw [hpos]; dsimp only [a]; field_simp [hρ0]
        rw [harg, Real.cos_pi_div_two]
      · have harg : a * (w₀ i - c i) = -(Real.pi / 2) := by
          rw [hneg]; dsimp only [a]; field_simp [hρ0]
        rw [harg, Real.cos_neg, Real.cos_pi_div_two]
    have hphi_zero : phi c a w₀ = 0 := by
      fin_cases i <;> simp_all [phi]
    linarith
  set F : Plane → ℝ := fun w => m * U w - phi c a w
  have hFw₀ : F w₀ = 0 := by
    dsimp only [F]
    linarith [hphi_w₀_eq]
  have hF_nonneg : ∀ w ∈ Q, 0 ≤ F w := by
    intro w hw
    have hle : phi c a w / U w ≤ m := hw₀max hw
    have hmul : phi c a w ≤ m * U w := (div_le_iff₀ (hUpos w hw)).mp hle
    dsimp only [F]
    linarith
  have hQ_nhds : Q ∈ 𝓝 w₀ := by
    set δ := min (ρ - |w₀ 0 - c 0|) (ρ - |w₀ 1 - c 1|)
    have hδ_pos : 0 < δ := lt_min (by linarith [hw₀_int 0]) (by linarith [hw₀_int 1])
    refine Filter.mem_of_superset (ball_mem_nhds w₀ hδ_pos) fun w hw i => ?_
    have hdist : ‖w - w₀‖ < δ := by
      simpa only [mem_ball, dist_eq_norm] using hw
    have hcoord : |w i - w₀ i| < δ := by
      have h1 : |w i - w₀ i| ≤ ‖w - w₀‖ := by
        simpa using abs_coord_le_norm (w - w₀) i
      exact lt_of_le_of_lt h1 hdist
    have hδ_le : δ ≤ ρ - |w₀ i - c i| := by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
    have htri : |w i - c i| ≤ |w i - w₀ i| + |w₀ i - c i| := by
      calc |w i - c i| = |(w i - w₀ i) + (w₀ i - c i)| := by ring_nf
        _ ≤ |w i - w₀ i| + |w₀ i - c i| := abs_add_le _ _
    linarith
  have hF_min : IsLocalMin F w₀ :=
    Filter.eventually_of_mem hQ_nhds fun w hw => by
      rw [hFw₀]
      exact hF_nonneg w hw
  have hF_smooth : ContDiffOn ℝ ∞ F O :=
    (contDiffOn_const.mul hU).sub (contDiff_phi c a).contDiffOn
  have hlapF_nonneg : 0 ≤ Δ F w₀ :=
    laplacian_nonneg_of_isLocalMin hO hF_smooth (hc hw₀Q) hF_min
  have hlapF_eq : Δ F w₀ = (2 * a ^ 2 - p w₀ * lam) * phi c a w₀ := by
    rw [laplacian_mul_sub hO hU (contDiff_phi c a).contDiffOn (hc hw₀Q) m,
      heq w₀ (hc hw₀Q), laplacian_phi]
    calc m * -(p w₀ * lam * U w₀) - -(2 * a ^ 2) * phi c a w₀
        = -(p w₀ * lam) * (m * U w₀) + 2 * a ^ 2 * phi c a w₀ := by ring
      _ = -(p w₀ * lam) * phi c a w₀ + 2 * a ^ 2 * phi c a w₀ := by rw [← hphi_w₀_eq]
      _ = (2 * a ^ 2 - p w₀ * lam) * phi c a w₀ := by ring
  have h2a2_lt : 2 * a ^ 2 < p w₀ * lam := by
    have hpi2 : Real.pi ^ 2 < 10 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have h2a2_eq : 2 * a ^ 2 = Real.pi ^ 2 / (2 * ρ ^ 2) := by
      dsimp only [a]; field_simp [hρ0]
    have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
    have hstep1 : 2 * a ^ 2 < 5 / ρ ^ 2 := by
      rw [h2a2_eq, div_lt_div_iff₀ (by linarith) hρ2]
      nlinarith
    have hstep2 : 5 / ρ ^ 2 ≤ L⁻¹ * lam := by
      have hL_pos : 0 < L := by linarith
      have hL0 : L ≠ 0 := ne_of_gt hL_pos
      rw [div_le_iff₀ hρ2]
      calc 5 = 5 * L * L⁻¹ := by field_simp [hL0]
        _ ≤ (lam * ρ ^ 2) * L⁻¹ :=
          mul_le_mul_of_nonneg_right hbig (inv_nonneg.mpr (le_of_lt hL_pos))
        _ = L⁻¹ * lam * ρ ^ 2 := by ring
    have hstep3 : L⁻¹ * lam ≤ p w₀ * lam :=
      mul_le_mul_of_nonneg_right (hp w₀ (hc hw₀Q)) (le_of_lt hlam)
    linarith
  have hlapF_neg : Δ F w₀ < 0 := by
    rw [hlapF_eq]
    exact mul_neg_of_neg_of_pos (by linarith) hphi_w₀_pos
  linarith

/-- A solution of `ΔU + λ p U = 0` with `p ≥ 1/L` has a zero in each closed square of half side `ρ` with
`λ ρ² ≥ 5 L`. -/
theorem exists_zero_square (L lam ρ : ℝ) (hL : 1 ≤ L) (hlam : 0 < lam) (hρ : 0 < ρ)
    (hbig : 5 * L ≤ lam * ρ ^ 2)
    (O : Set Plane) (hO : IsOpen O) (U p : Plane → ℝ) (hU : ContDiffOn ℝ ∞ U O)
    (heq : ∀ w ∈ O, Δ U w = -(p w * lam * U w))
    (hp : ∀ w ∈ O, L⁻¹ ≤ p w) (c : Plane) (hc : {w : Plane | ∀ i, |w i - c i| ≤ ρ} ⊆ O) :
    ∃ w : Plane, (∀ i, |w i - c i| ≤ ρ) ∧ U w = 0 := by
  by_contra h
  push_neg at h
  set Q : Set Plane := {w : Plane | ∀ i, |w i - c i| ≤ ρ}
  have hcQ : c ∈ Q := fun i => by simp [le_of_lt hρ]
  have hQ_convex : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab i
    have hlin : (a • x + b • y) i - c i = a * (x i - c i) + b * (y i - c i) := by
      have h1 : (a • x + b • y) i = a * x i + b * y i := by simp
      rw [h1]
      calc a * x i + b * y i - c i = a * x i + b * y i - (a + b) * c i := by rw [hab, one_mul]
        _ = a * (x i - c i) + b * (y i - c i) := by ring
    rw [hlin]
    calc |a * (x i - c i) + b * (y i - c i)|
        ≤ |a * (x i - c i)| + |b * (y i - c i)| := abs_add_le _ _
      _ = a * |x i - c i| + b * |y i - c i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ρ + b * ρ := by nlinarith [hx i, hy i]
      _ = ρ := by rw [← add_mul, hab, one_mul]
  have hImg : IsPreconnected (U '' Q) :=
    hQ_convex.isPreconnected.image U (hU.continuousOn.mono hc)
  rcases lt_or_gt_of_ne (h c hcQ) with hUc_neg | hUc_pos
  · have hnegU_pos : ∀ w, (∀ i, |w i - c i| ≤ ρ) → 0 < (-U) w := by
      intro w hw
      change 0 < -U w
      by_contra hge
      push_neg at hge
      have h0_mem : (0 : ℝ) ∈ U '' Q :=
        hImg.Icc_subset (mem_image_of_mem U hcQ) (mem_image_of_mem U hw)
          ⟨le_of_lt hUc_neg, by linarith⟩
      rcases h0_mem with ⟨z, hzQ, hz0⟩
      exact h z hzQ hz0
    have hnegU_eq : ∀ w ∈ O, Δ (-U) w = -(p w * lam * (-U) w) := by
      intro w hw
      have hfn : (-U : Plane → ℝ) = fun x => (0 : ℝ) * U x - U x := by
        ext x; simp
      rw [hfn, laplacian_mul_sub hO hU hU hw 0, heq w hw]
      ring
    exact exists_zero_square_pos L lam ρ hL hlam hρ hbig O hO (-U) p hU.neg hnegU_eq hp c hc
      hnegU_pos
  · have hU_pos : ∀ w, (∀ i, |w i - c i| ≤ ρ) → 0 < U w := by
      intro w hw
      by_contra hle
      push_neg at hle
      have h0_mem : (0 : ℝ) ∈ U '' Q :=
        hImg.Icc_subset (mem_image_of_mem U hw) (mem_image_of_mem U hcQ)
          ⟨hle, le_of_lt hUc_pos⟩
      rcases h0_mem with ⟨z, hzQ, hz0⟩
      exact h z hzQ hz0
    exact exists_zero_square_pos L lam ρ hL hlam hρ hbig O hO U p hU heq hp c hc hU_pos

end YauNodal.Surface
