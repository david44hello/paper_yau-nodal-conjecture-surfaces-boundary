-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.ToModel
public import YauNodal.Surface.EigenLower
public import YauNodal.Surface.ChartMeasure
public import YauNodal.Boundary.ThreeArea

/-!
# Three balls at a boundary point
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

private def chartHalfBall (z : E2) (t : ℝ) : Set E2 :=
  {w | 0 ≤ w 1 ∧ ‖w - z‖ < t}

private lemma halfBox_mono_local {r R : ℝ} (h : r ≤ R) :
    halfBox r ⊆ halfBox R := by
  rintro z ⟨⟨hx, hs⟩, hz⟩
  exact ⟨⟨hx.trans_le h, hs.trans_le h⟩, hz⟩

private lemma chartHalfBall_subset_halfBox {R t : ℝ} {z : E2}
    (hR : 0 < R) (hz : z ∈ halfBox (R / 8)) (ht : t ≤ R / 8) :
    chartHalfBall z t ⊆ halfBox R := by
  intro w hw
  have h0 : |w 0 - z 0| ≤ ‖w - z‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (w - z) (0 : Fin 2))
  have h1 : |w 1 - z 1| ≤ ‖w - z‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (w - z) (1 : Fin 2))
  rcases abs_le.mp h0 with ⟨h0l, h0u⟩
  rcases abs_le.mp h1 with ⟨h1l, h1u⟩
  rcases abs_lt.mp hz.1.1 with ⟨hz0l, hz0u⟩
  rcases abs_lt.mp hz.1.2 with ⟨hz1l, hz1u⟩
  have hwt : ‖w - z‖ < t := hw.2
  refine ⟨⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩, hw.1⟩ <;>
    linarith

private lemma bdry_image_subset {M : Set S} (hclosed : IsClosed M)
    {V σ τ : S → ℝ} (B : BdryChart M V σ τ) {A : Set E2}
    (hA : A ⊆ halfBox B.R) :
    B.Φ '' A ⊆ M := by
  rintro p ⟨z, hz, rfl⟩
  have hzR := hA hz
  by_cases hpos : 0 < z 1
  · exact interior_subset (B.inside z hzR hpos)
  · have hzero : z 1 = 0 :=
      le_antisymm (le_of_not_gt hpos) hzR.2
    have hc : B.Φ z ∈ closure M :=
      frontier_subset_closure (B.onBoundary z hzR hzero)
    simpa only [hclosed.closure_eq] using hc

private lemma hausdorff_two_lt_top
    (hcharts : ∀ x : S, Nonempty (InteriorChart x))
    (M : Set S) (hM : IsCompact M) :
    letI : MeasurableSpace S := borel S
    letI : BorelSpace S := ⟨rfl⟩
    μH[2] M < ⊤ := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hlocal : ∀ x : S, ∃ ε : ℝ, 0 < ε ∧ μH[2] (Metric.ball x ε) < ⊤ := by
    intro x
    obtain ⟨I⟩ := hcharts x
    have hvclosed : volume (Metric.closedBall (I.e x) I.r) < ⊤ :=
      (isCompact_closedBall (I.e x) I.r).measure_lt_top
    have hv : volume (Metric.ball (I.e x) I.r) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt hvclosed
    have hbilip :
        ∀ z ∈ Metric.ball (I.e x) I.r, ∀ z' ∈ Metric.ball (I.e x) I.r,
          dist (I.e.symm z) (I.e.symm z') ≤ I.L * ‖z - z'‖ ∧
            ‖z - z'‖ ≤ I.L * dist (I.e.symm z) (I.e.symm z') := by
      intro z hz z' hz'
      exact I.bilip z (Metric.ball_subset_closedBall hz)
        z' (Metric.ball_subset_closedBall hz')
    obtain ⟨_, himage, _⟩ :=
      area_compare_plane (I.e.symm : Plane → S)
        (Metric.ball (I.e x) I.r) I.L I.L_one measurableSet_ball hv hbilip
        (fun _ : S => (0 : ℝ)) continuousOn_const (by
          refine ⟨0, ?_⟩
          intro p hp
          simp)
    refine ⟨I.r / I.L,
      div_pos I.r_pos (lt_of_lt_of_le zero_lt_one I.L_one), ?_⟩
    exact (measure_mono I.near).trans_lt himage
  choose ε hε hεfin using hlocal
  obtain ⟨t, ht⟩ :=
    hM.elim_finite_subcover (fun x : S => Metric.ball x (ε x))
      (fun _ => Metric.isOpen_ball) (by
        intro x hx
        exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hε x)⟩)
  have hfin :
      ∀ t : Finset S, μH[2] (⋃ x ∈ t, Metric.ball x (ε x)) < ⊤ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hxt ih =>
      have heq :
          (⋃ y ∈ insert x t, Metric.ball y (ε y)) =
            Metric.ball x (ε x) ∪ ⋃ y ∈ t, Metric.ball y (ε y) := by
        ext p
        simp
      rw [heq]
      exact (measure_union_le _ _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hεfin x, ih⟩)
  exact (measure_mono ht).trans_lt (hfin t)

private lemma areaL2_nonneg_local (u : S → ℝ) (A : Set S) :
    0 ≤ areaL2 u A := by
  unfold areaL2
  exact Real.sqrt_nonneg _

private lemma areaL2_mono {u : S → ℝ} {A B : Set S} (hAB : A ⊆ B)
    (hu :
      letI : MeasurableSpace S := borel S
      letI : BorelSpace S := ⟨rfl⟩
      IntegrableOn (fun x => u x ^ 2) B μH[2]) :
    areaL2 u A ≤ areaL2 u B := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  change Real.sqrt (∫ x in A, u x ^ 2 ∂μH[2]) ≤
    Real.sqrt (∫ x in B, u x ^ 2 ∂μH[2])
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_set hu
    (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
    (Filter.Eventually.of_forall fun x hx => hAB hx)

private lemma planar_area_nonneg {R lam Lam C₀ : ℝ}
    (m : YauNodal.Boundary.HalfModel R lam Lam C₀) (x s t : ℝ) :
    0 ≤ m.area x s t := by
  unfold YauNodal.Boundary.HalfModel.area
  exact integral_nonneg fun z => sq_nonneg (m.W z)

private lemma chart_area_comparison {M : Set S} (hM : IsCompact M)
    {V σ τ : S → ℝ} (B : BdryChart M V σ τ)
    (u : S → ℝ) (hu : ContinuousOn u M)
    (hfinite :
      letI : MeasurableSpace S := borel S
      letI : BorelSpace S := ⟨rfl⟩
      μH[2] M < ⊤)
    {C₁ : ℝ} (m : YauNodal.Boundary.HalfModel B.R B.lam B.Lam C₁)
    (hW : m.W = fun z => B.θ z * u (B.Φ z))
    {z : E2} {t : ℝ} (hz : z ∈ halfBox (B.R / 8))
    (ht : 0 < t) (htR : t ≤ B.R / 8) :
    (letI : MeasurableSpace S := borel S
     letI : BorelSpace S := ⟨rfl⟩
     IntegrableOn (fun x => u x ^ 2) M μH[2]) ∧
      areaL2 u (B.Φ '' chartHalfBall z t) ≤
        B.K ^ 2 * Real.sqrt (m.area (z 0) (z 1) t) ∧
      Real.sqrt (m.area (z 0) (z 1) t) ≤
        B.K ^ 2 * areaL2 u (B.Φ '' chartHalfBall z t) := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  let A : Set E2 := chartHalfBall z t
  let T : Set E2 := Metric.closedBall z t ∩ {w | 0 ≤ w 1}
  have hBK0 : 0 ≤ B.K := le_trans zero_le_one B.K_one
  have hBKpos : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  have hA : MeasurableSet A := by
    change MeasurableSet ({w : E2 | 0 ≤ w 1} ∩ {w : E2 | ‖w - z‖ < t})
    exact
      (isClosed_le continuous_const (continuous_apply (1 : Fin 2))).measurableSet.inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hAsub : A ⊆ halfBox B.R :=
    chartHalfBall_subset_halfBox B.R_pos hz htR
  have himageM : B.Φ '' A ⊆ M :=
    bdry_image_subset hM.isClosed B hAsub
  have hTcompact : IsCompact T :=
    (isCompact_closedBall z t).inter_right
      (isClosed_le continuous_const (continuous_apply (1 : Fin 2)))
  have hTsub : T ⊆ halfBox B.R := by
    intro w hw
    have hnorm : ‖w - z‖ ≤ t := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hw.1
    have h0 : |w 0 - z 0| ≤ ‖w - z‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm (w - z) (0 : Fin 2))
    have h1 : |w 1 - z 1| ≤ ‖w - z‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm (w - z) (1 : Fin 2))
    rcases abs_le.mp h0 with ⟨h0l, h0u⟩
    rcases abs_le.mp h1 with ⟨h1l, h1u⟩
    rcases abs_lt.mp hz.1.1 with ⟨hz0l, hz0u⟩
    rcases abs_lt.mp hz.1.2 with ⟨hz1l, hz1u⟩
    refine ⟨⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩, hw.2⟩ <;>
      linarith [B.R_pos]
  have hAball : A ⊆ Metric.closedBall z t := by
    intro w hw
    change dist w z ≤ t
    rw [dist_eq_norm]
    exact hw.2.le
  have hAT : A ⊆ T := by
    intro w hw
    exact ⟨hAball hw, hw.1⟩
  have hAv : volume A < ⊤ :=
    (measure_mono hAball).trans_lt (isCompact_closedBall z t).measure_lt_top
  have hbilip :
      ∀ w ∈ A, ∀ w' ∈ A,
        dist (B.Φ w) (B.Φ w') ≤ B.K * ‖w - w'‖ ∧
          ‖w - w'‖ ≤ B.K * dist (B.Φ w) (B.Φ w') := by
    intro w hw w' hw'
    exact B.bilip w (hAsub hw) w' (hAsub hw')
  obtain ⟨L, hL⟩ := hM.exists_bound_of_continuousOn hu
  have hbound : ∃ L, ∀ p ∈ B.Φ '' A, |u p| ≤ L := by
    refine ⟨L, ?_⟩
    intro p hp
    simpa only [Real.norm_eq_abs] using hL p (himageM hp)
  obtain ⟨himage_meas, himage_fin, himage_int, hcoord_int,
      hcoord_surf, hsurf_coord⟩ :=
    area_compare B.Φ A B.K B.K_one hA hAv hbilip u (hu.mono himageM) hbound
  have hIntM : IntegrableOn (fun x => u x ^ 2) M μH[2] := by
    letI : IsFiniteMeasure ((μH[2] : Measure S).restrict M) :=
      ⟨by simpa using hfinite⟩
    have h :
        IntegrableOn (fun x => u x ^ 2) M ((μH[2] : Measure S).restrict M) :=
      (hu.pow 2).integrableOn_compact hM
    simpa only [IntegrableOn, Measure.restrict_restrict hM.measurableSet, inter_self]
      using h
  have hW_int : IntegrableOn (fun w => m.W w ^ 2) A := by
    exact (((m.cont_W.mono hTsub).pow 2).integrableOn_compact hTcompact).mono_set hAT
  have hzero : volume {w : E2 | w 1 = 0} = 0 := by
    have heq :
        {w : E2 | w 1 = 0} =
          Set.pi Set.univ
            (fun i : Fin 2 => if i = 1 then ({0} : Set ℝ) else Set.univ) := by
      ext w
      simp [Set.mem_pi, Fin.forall_fin_two]
    rw [heq, volume_pi_pi]
    simp [Fin.prod_univ_two]
  have hvec : (![z 0, z 1] : E2) = z := by
    ext i
    fin_cases i <;> rfl
  have hAE :
      A =ᵐ[volume] {w : E2 | 0 < w 1 ∧ ‖w - ![z 0, z 1]‖ < t} := by
    have hne : ∀ᵐ w ∂(volume : Measure E2), w 1 ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using hzero
    filter_upwards [hne] with w hw
    apply propext
    change (0 ≤ w 1 ∧ ‖w - z‖ < t) ↔
      (0 < w 1 ∧ ‖w - ![z 0, z 1]‖ < t)
    rw [hvec]
    constructor
    · rintro ⟨hw0, hwt⟩
      exact ⟨(lt_or_eq_of_le hw0).resolve_right (Ne.symm hw), hwt⟩
    · rintro ⟨hw0, hwt⟩
      exact ⟨hw0.le, hwt⟩
  have harea :
      (∫ w in A, m.W w ^ 2) = m.area (z 0) (z 1) t := by
    unfold YauNodal.Boundary.HalfModel.area
    exact setIntegral_congr_set hAE
  have hpoint :
      ∀ w ∈ A,
        u (B.Φ w) ^ 2 ≤ B.K ^ 2 * m.W w ^ 2 ∧
          m.W w ^ 2 ≤ B.K ^ 2 * u (B.Φ w) ^ 2 := by
    intro w hw
    have hfac := B.factor w (hAsub hw)
    have hθ0 : 0 ≤ B.θ w := (inv_nonneg.mpr hBK0).trans hfac.1
    have hKθ : 1 ≤ B.K * B.θ w := by
      have hh := mul_le_mul_of_nonneg_left hfac.1 hBK0
      simpa only [mul_inv_cancel₀ hBKpos.ne'] using hh
    have hKθsq : 1 ≤ (B.K * B.θ w) ^ 2 := by
      nlinarith [sq_nonneg (B.K * B.θ w - 1)]
    have hθsq : B.θ w ^ 2 ≤ B.K ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hfac.2) (add_nonneg hBK0 hθ0)]
    have hwW : m.W w = B.θ w * u (B.Φ w) := congrFun hW w
    constructor
    · calc
        u (B.Φ w) ^ 2 = 1 * u (B.Φ w) ^ 2 := (one_mul _).symm
        _ ≤ (B.K * B.θ w) ^ 2 * u (B.Φ w) ^ 2 :=
          mul_le_mul_of_nonneg_right hKθsq (sq_nonneg _)
        _ = B.K ^ 2 * m.W w ^ 2 := by
          rw [hwW]
          ring
    · calc
        m.W w ^ 2 = B.θ w ^ 2 * u (B.Φ w) ^ 2 := by
          rw [hwW]
          ring
        _ ≤ B.K ^ 2 * u (B.Φ w) ^ 2 :=
          mul_le_mul_of_nonneg_right hθsq (sq_nonneg _)
  have hmodel_low :
      (∫ w in A, u (B.Φ w) ^ 2) ≤
        B.K ^ 2 * m.area (z 0) (z 1) t := by
    rw [← harea]
    calc
      (∫ w in A, u (B.Φ w) ^ 2) ≤ ∫ w in A, B.K ^ 2 * m.W w ^ 2 :=
        setIntegral_mono_on hcoord_int (hW_int.const_mul _) hA
          (fun w hw => (hpoint w hw).1)
      _ = B.K ^ 2 * ∫ w in A, m.W w ^ 2 := by
        rw [integral_const_mul]
  have hmodel_up :
      m.area (z 0) (z 1) t ≤
        B.K ^ 2 * ∫ w in A, u (B.Φ w) ^ 2 := by
    rw [← harea]
    calc
      (∫ w in A, m.W w ^ 2) ≤ ∫ w in A, B.K ^ 2 * u (B.Φ w) ^ 2 :=
        setIntegral_mono_on hW_int (hcoord_int.const_mul _) hA
          (fun w hw => (hpoint w hw).2)
      _ = B.K ^ 2 * ∫ w in A, u (B.Φ w) ^ 2 := by
        rw [integral_const_mul]
  have hsqrt (v : ℝ) :
      Real.sqrt (B.K ^ 2 * (B.K ^ 2 * v)) = B.K ^ 2 * Real.sqrt v := by
    calc
      Real.sqrt (B.K ^ 2 * (B.K ^ 2 * v)) =
          Real.sqrt ((B.K ^ 2) ^ 2 * v) := by
        congr 1
        ring
      _ = B.K ^ 2 * Real.sqrt v := by
        rw [Real.sqrt_mul (sq_nonneg (B.K ^ 2)), Real.sqrt_sq (sq_nonneg B.K)]
  refine ⟨hIntM, ?_, ?_⟩
  · change Real.sqrt (∫ p in B.Φ '' A, u p ^ 2 ∂μH[2]) ≤
      B.K ^ 2 * Real.sqrt (m.area (z 0) (z 1) t)
    calc
      _ ≤ Real.sqrt (B.K ^ 2 * (B.K ^ 2 * m.area (z 0) (z 1) t)) :=
        Real.sqrt_le_sqrt
          (hsurf_coord.trans
            (mul_le_mul_of_nonneg_left hmodel_low (sq_nonneg B.K)))
      _ = _ := hsqrt _
  · change Real.sqrt (m.area (z 0) (z 1) t) ≤
      B.K ^ 2 * Real.sqrt (∫ p in B.Φ '' A, u p ^ 2 ∂μH[2])
    calc
      _ ≤ Real.sqrt (B.K ^ 2 * (B.K ^ 2 *
          ∫ p in B.Φ '' A, u p ^ 2 ∂μH[2])) :=
        Real.sqrt_le_sqrt
          (hmodel_up.trans
            (mul_le_mul_of_nonneg_left hcoord_surf (sq_nonneg B.K)))
      _ = _ := hsqrt _

private lemma sqrt_rpow_local {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    Real.sqrt (x ^ p) = (Real.sqrt x) ^ p := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hx, ← Real.rpow_mul hx]
  congr 1
  ring

private lemma transfer_three_area
    {a b d X Y Z K C ϑ k : ℝ}
    (hK : 1 ≤ K) (hC : 0 < C) (hϑ : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hk : 0 ≤ k) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (ha : a ≤ K ^ 2 * Real.sqrt X)
    (hb : Real.sqrt Y ≤ K ^ 2 * b)
    (hd : Real.sqrt Z ≤ K ^ 2 * d)
    (hthree : X ≤ Real.exp (C * (1 + k)) * Y ^ ϑ * Z ^ (1 - ϑ)) :
    a ≤ Real.exp ((C + 2 * K ^ 2) * (1 + k)) * b ^ ϑ * d ^ (1 - ϑ) := by
  let D : ℝ := K ^ 2
  let E : ℝ := Real.exp (C * (1 + k))
  have hD0 : 0 ≤ D := sq_nonneg K
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hDpos : 0 < D := sq_pos_of_pos hKpos
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : 1 ≤ E := by
    dsimp only [E]
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg hC.le (by linarith)
  have hEsqrt : Real.sqrt E ≤ E := by
    have hsq := Real.sq_sqrt hE0
    nlinarith [sq_nonneg (Real.sqrt E - 1)]
  have hYpow : 0 ≤ Y ^ ϑ := Real.rpow_nonneg hY _
  have hsqrt :
      Real.sqrt X ≤ E * (Real.sqrt Y) ^ ϑ * (Real.sqrt Z) ^ (1 - ϑ) := by
    calc
      Real.sqrt X ≤ Real.sqrt (E * Y ^ ϑ * Z ^ (1 - ϑ)) :=
        Real.sqrt_le_sqrt hthree
      _ = Real.sqrt E * (Real.sqrt Y) ^ ϑ * (Real.sqrt Z) ^ (1 - ϑ) := by
        rw [Real.sqrt_mul (mul_nonneg hE0 hYpow), Real.sqrt_mul hE0,
          sqrt_rpow_local hY ϑ, sqrt_rpow_local hZ (1 - ϑ)]
      _ ≤ E * (Real.sqrt Y) ^ ϑ * (Real.sqrt Z) ^ (1 - ϑ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hEsqrt
            (Real.rpow_nonneg (Real.sqrt_nonneg Y) _))
          (Real.rpow_nonneg (Real.sqrt_nonneg Z) _)
  have hYbound : (Real.sqrt Y) ^ ϑ ≤ (D * b) ^ ϑ :=
    Real.rpow_le_rpow (Real.sqrt_nonneg Y) hb hϑ.le
  have hZbound : (Real.sqrt Z) ^ (1 - ϑ) ≤ (D * d) ^ (1 - ϑ) :=
    Real.rpow_le_rpow (Real.sqrt_nonneg Z) hd (by linarith)
  have hmass :
      Real.sqrt X ≤ E * (D * b) ^ ϑ * (D * d) ^ (1 - ϑ) := by
    exact hsqrt.trans
      (mul_le_mul
        (mul_le_mul_of_nonneg_left hYbound hE0) hZbound
        (Real.rpow_nonneg (Real.sqrt_nonneg Z) _)
        (mul_nonneg hE0 (Real.rpow_nonneg (mul_nonneg hD0 hb0) _)))
  have hDpow : D ^ ϑ * D ^ (1 - ϑ) = D := by
    rw [← Real.rpow_add hDpos,
      show ϑ + (1 - ϑ) = (1 : ℝ) by ring, Real.rpow_one]
  have halgebra :
      E * (D * b) ^ ϑ * (D * d) ^ (1 - ϑ) =
        D * E * b ^ ϑ * d ^ (1 - ϑ) := by
    rw [Real.mul_rpow hD0 hb0, Real.mul_rpow hD0 hd0]
    calc
      E * (D ^ ϑ * b ^ ϑ) * (D ^ (1 - ϑ) * d ^ (1 - ϑ)) =
          (D ^ ϑ * D ^ (1 - ϑ)) * E * b ^ ϑ * d ^ (1 - ϑ) := by ring
      _ = D * E * b ^ ϑ * d ^ (1 - ϑ) := by rw [hDpow]
  have ha' : a ≤ (D * D) * E * b ^ ϑ * d ^ (1 - ϑ) := by
    calc
      a ≤ D * Real.sqrt X := ha
      _ ≤ D * (E * (D * b) ^ ϑ * (D * d) ^ (1 - ϑ)) :=
        mul_le_mul_of_nonneg_left hmass hD0
      _ = (D * D) * E * b ^ ϑ * d ^ (1 - ϑ) := by
        rw [halgebra]
        ring
  have hDexp : D ≤ Real.exp D := by
    linarith [Real.add_one_le_exp D]
  have hDDexp : D * D ≤ Real.exp (2 * D) := by
    calc
      D * D ≤ Real.exp D * Real.exp D :=
        mul_le_mul hDexp hDexp hD0 (Real.exp_pos D).le
      _ = Real.exp (2 * D) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hcoef : (D * D) * E ≤ Real.exp ((C + 2 * D) * (1 + k)) := by
    calc
      (D * D) * E ≤ Real.exp (2 * D) * E :=
        mul_le_mul_of_nonneg_right hDDexp hE0
      _ = Real.exp (2 * D + C * (1 + k)) := by
        dsimp only [E]
        rw [← Real.exp_add]
      _ ≤ Real.exp ((C + 2 * D) * (1 + k)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hD0 hk]
  exact ha'.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hb0 _))
      (Real.rpow_nonneg hd0 _))

/-- Three balls near a boundary point, uniformly in the boundary condition. -/
theorem three_ball_boundary (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) (x₀ : S) (hx₀ : x₀ ∈ frontier M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ, 0 < ρ → ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ ≤ 1 ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ), ConstOnBoundaryComponents M α →
        IsEigenfunction M V α σ τ ev u → ∀ y ∈ M, dist y x₀ < r₀ →
          areaL2 u (Metric.ball y r₀ ∩ M) ≤ Real.exp (C * (1 + Real.sqrt (max ev 0))) *
            areaL2 u (Metric.ball y ρ ∩ M) ^ ϑ * areaL2 u M ^ (1 - ϑ) := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  obtain ⟨B, hB0, hcover⟩ :=
    exists_bdryChart M hM V hV σ τ hσ hσ0 hτ x₀ hx₀
  obtain ⟨Λ₀, hΛ₀, hlower⟩ :=
    eigenvalue_lower M hM V hV σ τ hσ hσ0 hτ
  let C₁ : ℝ := B.C₀ + Λ₀ * B.Lam
  have hLam0 : 0 ≤ B.Lam := B.lam_pos.le.trans B.lam_le
  have hC₁ : 0 < C₁ :=
    add_pos_of_pos_of_nonneg B.C₀_pos (mul_nonneg hΛ₀ hLam0)
  obtain ⟨K, r₁, hK, hr₁, hthree⟩ :=
    YauNodal.Boundary.HalfModel.three_area B.lam_pos B.lam_le hC₁
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hBKpos : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  let r : ℝ := min r₁ (B.R / (8 * K))
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min hr₁ (div_pos B.R_pos (mul_pos (by norm_num) hKpos))
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have hr_bound : r * (8 * K) ≤ B.R :=
    (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hKpos)).mp
      (min_le_right r₁ (B.R / (8 * K)))
  have hKr : K * r ≤ B.R / 8 := by
    nlinarith [hr_bound]
  have hrKr : r ≤ K * r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) hr.le]
  have hrR : r ≤ B.R / 8 := hrKr.trans hKr
  have hRsmall : 0 < B.R / 8 := div_pos B.R_pos (by norm_num)
  have hRsmall_le : B.R / 8 ≤ B.R := by linarith [B.R_pos]
  obtain ⟨ε, hε, hcoverε⟩ := hcover (B.R / 8) hRsmall hRsmall_le
  let r₀ : ℝ := min (ε / 2) (r / (2 * B.K))
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]
    exact lt_min (div_pos hε (by norm_num))
      (div_pos hr (mul_pos (by norm_num) hBKpos))
  have hr₀ε : r₀ ≤ ε / 2 := min_le_left _ _
  have hr₀r_le : r₀ * (2 * B.K) ≤ r :=
    (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hBKpos)).mp
      (min_le_right (ε / 2) (r / (2 * B.K)))
  have hBK_r₀ : B.K * r₀ < r := by
    nlinarith [hr₀r_le]
  have hfinite : μH[2] M < ⊤ :=
    hausdorff_two_lt_top (fun x => exists_interiorChart x) M hM.isCompact
  refine ⟨r₀, hr₀, ?_⟩
  intro ρ hρ
  let ρ' : ℝ := min (ρ / B.K) r
  have hρ' : 0 < ρ' := by
    dsimp only [ρ']
    exact lt_min (div_pos hρ hBKpos) hr
  have hρ'r : ρ' ≤ r := min_le_right _ _
  have hρ'R : ρ' ≤ B.R / 8 := hρ'r.trans hrR
  have hρ'ρ : B.K * ρ' ≤ ρ := by
    have h := (le_div_iff₀ hBKpos).mp
      (show ρ' ≤ ρ / B.K from min_le_left _ _)
    nlinarith
  obtain ⟨C, ϑ, hC, hϑ, hϑ1, hthree'⟩ :=
    hthree r hr hrr₁ ρ' hρ' hρ'r
  refine ⟨C + 2 * B.K ^ 2, ϑ,
    add_pos_of_pos_of_nonneg hC (mul_nonneg (by norm_num) (sq_nonneg B.K)),
    hϑ, hϑ1.le, ?_⟩
  intro ev α u hα hu y hy hy0
  obtain ⟨m, hmk, hmW⟩ :=
    exists_halfModel B Λ₀ hΛ₀ ev α u hα hu (hlower ev α u hα hu)
  have hyε : y ∈ Metric.ball x₀ ε ∩ M := by
    refine ⟨?_, hy⟩
    change dist y x₀ < ε
    linarith
  obtain ⟨z, hz, rfl⟩ := hcoverε hyε
  have hzR : z ∈ halfBox B.R := halfBox_mono_local hRsmall_le hz
  have hmaps (t : ℝ) (ht : t ≤ B.R / 8) :
      B.Φ '' chartHalfBall z t ⊆ M :=
    bdry_image_subset hM.isCompact.isClosed B
      (chartHalfBall_subset_halfBox B.R_pos hz ht)
  have hball :
      Metric.ball (B.Φ z) r₀ ∩ M ⊆ B.Φ '' chartHalfBall z r := by
    intro p hp
    have hpε : p ∈ Metric.ball x₀ ε ∩ M := by
      refine ⟨?_, hp.2⟩
      change dist p x₀ < ε
      have hpdist : dist p (B.Φ z) < r₀ := hp.1
      calc
        dist p x₀ ≤ dist p (B.Φ z) + dist (B.Φ z) x₀ :=
          dist_triangle _ _ _
        _ < ε := by linarith
    obtain ⟨w, hw, hwΦ⟩ := hcoverε hpε
    refine ⟨w, ⟨hw.2, ?_⟩, hwΦ⟩
    have hwR : w ∈ halfBox B.R := halfBox_mono_local hRsmall_le hw
    have hinv := (B.bilip w hwR z hzR).2
    have hpdist : dist (B.Φ w) (B.Φ z) < r₀ := by
      simpa only [Metric.mem_ball, hwΦ] using hp.1
    exact (hinv.trans_lt (mul_lt_mul_of_pos_left hpdist hBKpos)).trans hBK_r₀
  have hsmall :
      B.Φ '' chartHalfBall z ρ' ⊆ Metric.ball (B.Φ z) ρ ∩ M := by
    rintro p ⟨w, hw, rfl⟩
    have hwR : w ∈ halfBox B.R :=
      chartHalfBall_subset_halfBox B.R_pos hz hρ'R hw
    refine ⟨?_, hmaps ρ' hρ'R ⟨w, hw, rfl⟩⟩
    change dist (B.Φ w) (B.Φ z) < ρ
    exact (B.bilip w hwR z hzR).1.trans_lt
      ((mul_lt_mul_of_pos_left hw.2 hBKpos).trans_le hρ'ρ)
  obtain ⟨hIntM, hcomp_r, _⟩ :=
    chart_area_comparison hM.isCompact B u hu.contMDiffOn.continuousOn
      hfinite m hmW hz hr hrR
  obtain ⟨_, _, hcomp_small⟩ :=
    chart_area_comparison hM.isCompact B u hu.contMDiffOn.continuousOn
      hfinite m hmW hz hρ' hρ'R
  obtain ⟨_, _, hcomp_large⟩ :=
    chart_area_comparison hM.isCompact B u hu.contMDiffOn.continuousOn
      hfinite m hmW hz (mul_pos hKpos hr) hKr
  have ha :
      areaL2 u (Metric.ball (B.Φ z) r₀ ∩ M) ≤
        B.K ^ 2 * Real.sqrt (m.area (z 0) (z 1) r) :=
    (areaL2_mono hball (hIntM.mono_set (hmaps r hrR))).trans hcomp_r
  have hb :
      Real.sqrt (m.area (z 0) (z 1) ρ') ≤
        B.K ^ 2 * areaL2 u (Metric.ball (B.Φ z) ρ ∩ M) :=
    hcomp_small.trans
      (mul_le_mul_of_nonneg_left
        (areaL2_mono hsmall (hIntM.mono_set inter_subset_right))
        (sq_nonneg B.K))
  have hd :
      Real.sqrt (m.area (z 0) (z 1) (K * r)) ≤
        B.K ^ 2 * areaL2 u M :=
    hcomp_large.trans
      (mul_le_mul_of_nonneg_left
        (areaL2_mono (hmaps (K * r) hKr) hIntM)
        (sq_nonneg B.K))
  have hxR : |z 0| + K * r < B.R := by
    have hx := hz.1.1
    linarith [B.R_pos]
  have hsR : z 1 + K * r < B.R := by
    have hs : z 1 < B.R / 8 := (le_abs_self _).trans_lt hz.1.2
    linarith [B.R_pos]
  have hmodel := hthree' B.R m (z 0) (z 1) hz.2 hxR hsR
  have hresult :=
    transfer_three_area B.K_one hC hϑ hϑ1 m.k_nonneg
      (planar_area_nonneg m (z 0) (z 1) ρ')
      (planar_area_nonneg m (z 0) (z 1) (K * r))
      (areaL2_nonneg_local u (Metric.ball (B.Φ z) ρ ∩ M))
      (areaL2_nonneg_local u M)
      ha hb hd hmodel
  simpa only [hmk] using hresult

end YauNodal.Surface
