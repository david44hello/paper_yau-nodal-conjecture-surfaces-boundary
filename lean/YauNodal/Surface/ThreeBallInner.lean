-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.InteriorChart
public import YauNodal.Surface.EigenLower
public import YauNodal.Surface.ChartMeasure
public import YauNodal.Boundary.DiskThree

/-!
# Three balls at an interior point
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

local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩

private lemma inner_areaL2_nonneg (u : S → ℝ) (A : Set S) :
    0 ≤ areaL2 u A := by
  unfold areaL2
  exact Real.sqrt_nonneg _

private lemma inner_areaL2_sq (u : S → ℝ) (A : Set S) :
    areaL2 u A ^ 2 = ∫ x in A, u x ^ 2 ∂μH[2] := by
  unfold areaL2
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (u x))

private lemma inner_chart_ball_area_finite (x₀ : S) (I : InteriorChart x₀) :
    μH[2] (Metric.ball x₀ (I.r / I.L)) < ⊤ := by
  have hAv : volume (Metric.ball (I.e x₀) I.r) < ⊤ := by
    exact lt_of_le_of_lt
      (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (I.e x₀) I.r).measure_lt_top
  have hΦ :
      ∀ z ∈ Metric.ball (I.e x₀) I.r,
        ∀ z' ∈ Metric.ball (I.e x₀) I.r,
          dist (I.e.symm z) (I.e.symm z') ≤ I.L * ‖z - z'‖ ∧
            ‖z - z'‖ ≤ I.L * dist (I.e.symm z) (I.e.symm z') := by
    intro z hz z' hz'
    exact I.bilip z (Metric.ball_subset_closedBall hz)
      z' (Metric.ball_subset_closedBall hz')
  obtain ⟨_, hfinite, _⟩ :=
    area_compare_plane (I.e.symm : Plane → S)
      (Metric.ball (I.e x₀) I.r) I.L I.L_one
      Metric.isOpen_ball.measurableSet hAv hΦ
      (fun _ : S => (0 : ℝ)) continuousOn_const
      ⟨0, by intro x hx; simp⟩
  exact lt_of_le_of_lt (measure_mono I.near) hfinite

private lemma inner_exists_finite_area_ball (x : S) :
    ∃ ε : ℝ, 0 < ε ∧ μH[2] (Metric.ball x ε) < ⊤ := by
  obtain ⟨I⟩ := exists_interiorChart x
  have hL : 0 < I.L := lt_of_lt_of_le zero_lt_one I.L_one
  exact ⟨I.r / I.L, div_pos I.r_pos hL, inner_chart_ball_area_finite x I⟩

private lemma inner_compact_area_finite (M : Set S) (hM : IsCompact M) :
    μH[2] M < ⊤ := by
  classical
  choose ε hε hfinite using (fun x : S => inner_exists_finite_area_ball x)
  obtain ⟨t, ht⟩ := hM.elim_finite_subcover
    (fun x : S => Metric.ball x (ε x))
    (fun _ => Metric.isOpen_ball)
    (by
      intro x hx
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hε x)⟩)
  have hunion :
      ∀ t : Finset S, μH[2] (⋃ x ∈ t, Metric.ball x (ε x)) < ⊤ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hxt iht =>
        have heq :
            (⋃ z ∈ insert x t, Metric.ball z (ε z)) =
              Metric.ball x (ε x) ∪ ⋃ z ∈ t, Metric.ball z (ε z) := by
          ext z
          simp
        rw [heq]
        exact lt_of_le_of_lt (measure_union_le _ _)
          (ENNReal.add_lt_top.mpr ⟨hfinite x, iht⟩)
  exact lt_of_le_of_lt (measure_mono ht) (hunion t)

private lemma inner_continuous_bound (M : Set S) (hM : IsCompact M)
    (u : S → ℝ) (hu : ContinuousOn u M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ M, |u x| ≤ B := by
  obtain ⟨B, hB⟩ := (hM.image_of_continuousOn hu.norm).bddAbove
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxB : ‖u x‖ ≤ B := hB ⟨x, hx, rfl⟩
  simpa only [Real.norm_eq_abs] using hxB.trans (le_max_left B 0)

private lemma inner_square_integrableOn (M : Set S) (hM : IsCompact M)
    (u : S → ℝ) (hu : ContinuousOn u M) :
    IntegrableOn (fun x => u x ^ 2) M μH[2] := by
  have hfinite := inner_compact_area_finite M hM
  letI : IsFiniteMeasure ((μH[2] : Measure S).restrict M) :=
    ⟨by simpa using hfinite⟩
  obtain ⟨B, hB0, hB⟩ := inner_continuous_bound M hM u hu
  have hmeas :
      AEStronglyMeasurable (fun x => u x ^ 2)
        ((μH[2] : Measure S).restrict M) :=
    (hu.pow 2).aestronglyMeasurable hM.measurableSet
  have hconst :
      Integrable (fun _ : S => B ^ 2) ((μH[2] : Measure S).restrict M) :=
    integrable_const _
  change Integrable (fun x => u x ^ 2) ((μH[2] : Measure S).restrict M)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hM.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u x))]
  have hs := mul_self_le_mul_self (abs_nonneg (u x)) (hB x hx)
  nlinarith [sq_abs (u x)]

private lemma inner_square_integral_mono (u : S → ℝ) {A B : Set S}
    (hAB : A ⊆ B) (hI : IntegrableOn (fun x => u x ^ 2) B μH[2]) :
    (∫ x in A, u x ^ 2 ∂μH[2]) ≤ ∫ x in B, u x ^ 2 ∂μH[2] := by
  apply setIntegral_mono_set hI
  · filter_upwards [] with x
    first
    | exact sq_nonneg (u x)
    | exact fun _ => sq_nonneg (u x)
  · exact Filter.Eventually.of_forall (fun x hx => hAB hx)

private lemma inner_areaL2_mono (u : S → ℝ) {A B : Set S}
    (hAB : A ⊆ B) (hI : IntegrableOn (fun x => u x ^ 2) B μH[2]) :
    areaL2 u A ≤ areaL2 u B := by
  change Real.sqrt (∫ x in A, u x ^ 2 ∂μH[2]) ≤
    Real.sqrt (∫ x in B, u x ^ 2 ∂μH[2])
  exact Real.sqrt_le_sqrt (inner_square_integral_mono u hAB hI)

private lemma inner_areaL2_mono_on_compact (M : Set S) (hM : IsCompact M)
    (u : S → ℝ) (hu : ContinuousOn u M) {A B : Set S}
    (hAB : A ⊆ B) (hBM : B ⊆ M) :
    areaL2 u A ≤ areaL2 u B := by
  exact inner_areaL2_mono u hAB
    ((inner_square_integrableOn M hM u hu).mono_set hBM)

private lemma inner_chart_small_disk (M : Set S) {x₀ : S}
    (hx₀ : x₀ ∈ interior M) (I : InteriorChart x₀) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ 2 * a ≤ I.r ∧
      ∀ z ∈ Metric.ball (I.e x₀) (2 * a),
        z ∈ I.e.target ∧ I.e.symm z ∈ interior M := by
  obtain ⟨δ, hδ, hδM⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  have hL : 0 < I.L := lt_of_lt_of_le zero_lt_one I.L_one
  let a : ℝ := min 1 (min (I.r / 4) (δ / (4 * I.L)))
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min zero_lt_one
      (lt_min (div_pos I.r_pos (by norm_num))
        (div_pos hδ (mul_pos (by norm_num) hL)))
  have ha1 : a ≤ 1 := min_le_left _ _
  have har : a ≤ I.r / 4 := by
    dsimp only [a]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have haδ : a ≤ δ / (4 * I.L) := by
    dsimp only [a]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have har2 : 2 * a ≤ I.r := by
    nlinarith [I.r_pos]
  have haδmul : a * (4 * I.L) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 4 * I.L)).mp haδ
  refine ⟨a, ha, ha1, har2, ?_⟩
  intro z hz
  have hzn : ‖z - I.e x₀‖ < 2 * a := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hzc : z ∈ Metric.closedBall (I.e x₀) I.r := by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    exact hzn.le.trans har2
  have hcc : I.e x₀ ∈ Metric.closedBall (I.e x₀) I.r := by
    apply Metric.mem_closedBall.mpr
    simpa only [dist_self] using I.r_pos.le
  have hd : dist (I.e.symm z) x₀ ≤ I.L * ‖z - I.e x₀‖ := by
    simpa only [I.e.left_inv I.mem] using
      (I.bilip z hzc (I.e x₀) hcc).1
  have hlt : I.L * ‖z - I.e x₀‖ < δ := by
    calc
      _ < I.L * (2 * a) := mul_lt_mul_of_pos_left hzn hL
      _ < δ := by nlinarith
  exact ⟨I.disk hzc, hδM (Metric.mem_ball.mpr (hd.trans_lt hlt))⟩

private lemma inner_sqrt_max_sq (ev : ℝ) :
    Real.sqrt (max ev 0) ^ 2 = max ev 0 :=
  Real.sq_sqrt (le_max_right _ _)

private lemma inner_eigenvalue_shift_bound (ev Λ₀ : ℝ)
    (hΛ₀ : 0 ≤ Λ₀) (hev : -Λ₀ ≤ ev) :
    |ev - Real.sqrt (max ev 0) ^ 2| ≤ Λ₀ := by
  rw [inner_sqrt_max_sq]
  by_cases he : 0 ≤ ev
  · rw [max_eq_left he, sub_self, abs_zero]
    exact hΛ₀
  · have he' : ev ≤ 0 := le_of_not_ge he
    rw [max_eq_right he', sub_zero, abs_of_nonpos he']
    linarith

private lemma inner_shifted_potential_bound (L B Λ₀ ev p v : ℝ)
    (hL : 0 ≤ L) (hp0 : 0 ≤ p) (hp : p ≤ L)
    (hv : |v| ≤ B) (hΛ₀ : 0 ≤ Λ₀) (hev : -Λ₀ ≤ ev) :
    |p * v - (ev - Real.sqrt (max ev 0) ^ 2) * p| ≤ L * (B + Λ₀) := by
  have hshift := inner_eigenvalue_shift_bound ev Λ₀ hΛ₀ hev
  have h₁ : |p * v| ≤ L * B := by
    rw [abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul hp hv (abs_nonneg v) hL
  have h₂ : |(ev - Real.sqrt (max ev 0) ^ 2) * p| ≤ Λ₀ * L := by
    rw [abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul hshift hp hp0 hΛ₀
  calc
    _ ≤ |p * v| + |(ev - Real.sqrt (max ev 0) ^ 2) * p| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le (p * v) ((ev - Real.sqrt (max ev 0) ^ 2) * p)
    _ ≤ L * B + Λ₀ * L := add_le_add h₁ h₂
    _ = L * (B + Λ₀) := by ring

private lemma inner_shifted_equation (D p v ev w : ℝ)
    (h : D = p * (v - ev) * w) :
    D + p * Real.sqrt (max ev 0) ^ 2 * w =
      (p * v - (ev - Real.sqrt (max ev 0) ^ 2) * p) * w := by
  rw [h]
  ring

open Laplacian in
private lemma inner_chart_laplace_equation
    (M : Set S) (V u : S → ℝ) (ev : ℝ)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (interior M))
    (heq : ∀ x ∈ interior M,
      -laplaceBeltrami u x + V x * u x = ev * u x)
    {x₀ : S} (I : InteriorChart x₀) {z : Plane}
    (hz : z ∈ I.e.target) (hzM : I.e.symm z ∈ interior M) :
    Δ (u ∘ I.e.symm) z =
      I.p z * (V (I.e.symm z) - ev) * u (I.e.symm z) := by
  have he :
      laplaceBeltrami u (I.e.symm z) =
        (V (I.e.symm z) - ev) * u (I.e.symm z) := by
    have h := heq (I.e.symm z) hzM
    nlinarith
  rw [I.laplace (interior M) u isOpen_interior hu z hz hzM, he]
  ring

private lemma inner_sq_rpow (a θ : ℝ) (ha : 0 ≤ a) :
    (a ^ 2) ^ θ = (a ^ θ) ^ 2 := by
  calc
    (a ^ 2) ^ θ = (a ^ (2 : ℝ)) ^ θ := by norm_num
    _ = a ^ ((2 : ℝ) * θ) := (Real.rpow_mul ha _ _).symm
    _ = a ^ (θ * (2 : ℝ)) := by rw [mul_comm]
    _ = (a ^ θ) ^ (2 : ℝ) := Real.rpow_mul ha _ _
    _ = (a ^ θ) ^ 2 := by norm_num

private lemma inner_interpolation_of_sq {A B F C θ k : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (h : A ^ 2 ≤ Real.exp (C * (1 + k)) *
      (B ^ 2) ^ θ * (F ^ 2) ^ (1 - θ)) :
    A ≤ Real.exp (C / 2 * (1 + k)) * B ^ θ * F ^ (1 - θ) := by
  let R : ℝ := Real.exp (C / 2 * (1 + k)) * B ^ θ * F ^ (1 - θ)
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have he :
      Real.exp (C / 2 * (1 + k)) ^ 2 = Real.exp (C * (1 + k)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hs : A ^ 2 ≤ R ^ 2 := by
    dsimp only [R]
    rw [mul_pow, mul_pow, he]
    rw [← inner_sq_rpow B θ hB, ← inner_sq_rpow F (1 - θ) hF]
    exact h
  exact (sq_le_sq₀ hA hR).mp hs

private lemma inner_areaL2_three_of_integrals (u : S → ℝ)
    (A B F : Set S) (C θ k : ℝ)
    (h : (∫ x in A, u x ^ 2 ∂μH[2]) ≤ Real.exp (C * (1 + k)) *
      (∫ x in B, u x ^ 2 ∂μH[2]) ^ θ *
        (∫ x in F, u x ^ 2 ∂μH[2]) ^ (1 - θ)) :
    areaL2 u A ≤ Real.exp (C / 2 * (1 + k)) *
      areaL2 u B ^ θ * areaL2 u F ^ (1 - θ) := by
  apply inner_interpolation_of_sq (C := C) (θ := θ) (k := k)
    (inner_areaL2_nonneg u A) (inner_areaL2_nonneg u B)
    (inner_areaL2_nonneg u F)
  simpa only [inner_areaL2_sq] using h

private lemma inner_areaL2_chart_compare
    (Φ : E2 → S) (A : Set E2) (K : ℝ) (hK : 1 ≤ K)
    (hA : MeasurableSet A) (hAv : volume A < ⊤)
    (hΦ : ∀ z ∈ A, ∀ z' ∈ A,
      dist (Φ z) (Φ z') ≤ K * ‖z - z'‖ ∧
        ‖z - z'‖ ≤ K * dist (Φ z) (Φ z'))
    (u : S → ℝ) (hu : ContinuousOn u (Φ '' A))
    (hb : ∃ B, ∀ x ∈ Φ '' A, |u x| ≤ B) :
    MeasurableSet (Φ '' A) ∧ μH[2] (Φ '' A) < ⊤ ∧
      IntegrableOn (fun x => u x ^ 2) (Φ '' A) μH[2] ∧
      IntegrableOn (fun z => u (Φ z) ^ 2) A ∧
      Real.sqrt (∫ z in A, u (Φ z) ^ 2) ≤ K * areaL2 u (Φ '' A) ∧
      areaL2 u (Φ '' A) ≤ K * Real.sqrt (∫ z in A, u (Φ z) ^ 2) := by
  obtain ⟨himage, hfinite, hI, hW, hlo, hhi⟩ :=
    area_compare Φ A K hK hA hAv hΦ u hu hb
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hW0 : 0 ≤ ∫ z in A, u (Φ z) ^ 2 :=
    integral_nonneg fun z => sq_nonneg (u (Φ z))
  refine ⟨himage, hfinite, hI, hW, ?_, ?_⟩
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg hK0 (inner_areaL2_nonneg u (Φ '' A)))).mp
    rw [Real.sq_sqrt hW0, mul_pow, inner_areaL2_sq]
    exact hlo
  · apply (sq_le_sq₀ (inner_areaL2_nonneg u (Φ '' A))
      (mul_nonneg hK0 (Real.sqrt_nonneg _))).mp
    rw [inner_areaL2_sq, mul_pow, Real.sq_sqrt hW0]
    exact hhi

private lemma inner_distorted_mass
    {Q C k θ A B F X Y Z : ℝ}
    (hQ : 0 < Q) (hk : 0 ≤ k) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hB0 : 0 ≤ B) (hF0 : 0 ≤ F) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z)
    (hA : A ≤ Q * X)
    (hX : X ≤ Real.exp (C * (1 + k)) * Y ^ θ * Z ^ (1 - θ))
    (hY : Y ≤ Q * B) (hZ : Z ≤ Q * F) :
    A ≤ Real.exp ((C + |Real.log (Q ^ 2)| + 1) * (1 + k)) *
      B ^ θ * F ^ (1 - θ) := by
  have hQ0 : 0 ≤ Q := hQ.le
  have hQsq : 0 < Q ^ 2 := by positivity
  have hpowY : Y ^ θ ≤ (Q * B) ^ θ :=
    Real.rpow_le_rpow hY0 hY hθ
  have hpowZ : Z ^ (1 - θ) ≤ (Q * F) ^ (1 - θ) :=
    Real.rpow_le_rpow hZ0 hZ (sub_nonneg.mpr hθ1)
  have hpows :
      Y ^ θ * Z ^ (1 - θ) ≤ (Q * B) ^ θ * (Q * F) ^ (1 - θ) :=
    mul_le_mul hpowY hpowZ
      (Real.rpow_nonneg hZ0 _)
      (Real.rpow_nonneg (mul_nonneg hQ0 hB0) _)
  have hQpow : Q ^ θ * Q ^ (1 - θ) = Q := by
    calc
      Q ^ θ * Q ^ (1 - θ) = Q ^ (θ + (1 - θ)) :=
        (Real.rpow_add hQ _ _).symm
      _ = Q := by
        rw [show θ + (1 - θ) = (1 : ℝ) by ring, Real.rpow_one]
  have hexp :
      Q ^ 2 * Real.exp (C * (1 + k)) ≤
        Real.exp ((C + |Real.log (Q ^ 2)| + 1) * (1 + k)) := by
    calc
      _ = Real.exp (Real.log (Q ^ 2) + C * (1 + k)) := by
        rw [Real.exp_add, Real.exp_log hQsq]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hlog := le_abs_self (Real.log (Q ^ 2))
        have hnonneg := abs_nonneg (Real.log (Q ^ 2))
        nlinarith [mul_nonneg hnonneg hk]
  calc
    A ≤ Q * X := hA
    _ ≤ Q * (Real.exp (C * (1 + k)) * Y ^ θ * Z ^ (1 - θ)) :=
      mul_le_mul_of_nonneg_left hX hQ0
    _ = Q * Real.exp (C * (1 + k)) * (Y ^ θ * Z ^ (1 - θ)) := by ring
    _ ≤ Q * Real.exp (C * (1 + k)) *
        ((Q * B) ^ θ * (Q * F) ^ (1 - θ)) :=
      mul_le_mul_of_nonneg_left hpows
        (mul_nonneg hQ0 (Real.exp_pos _).le)
    _ = (Q ^ 2 * Real.exp (C * (1 + k))) *
        (B ^ θ * F ^ (1 - θ)) := by
      rw [Real.mul_rpow hQ0 hB0, Real.mul_rpow hQ0 hF0]
      calc
        _ = Q * Real.exp (C * (1 + k)) *
            (Q ^ θ * Q ^ (1 - θ)) * (B ^ θ * F ^ (1 - θ)) := by ring
        _ = _ := by rw [hQpow]; ring
    _ ≤ Real.exp ((C + |Real.log (Q ^ 2)| + 1) * (1 + k)) *
        (B ^ θ * F ^ (1 - θ)) :=
      mul_le_mul_of_nonneg_right hexp
        (mul_nonneg (Real.rpow_nonneg hB0 _) (Real.rpow_nonneg hF0 _))
    _ = _ := by ring

private lemma inner_norm_disk_eq_ball (y : E2) (t : ℝ) :
    {z | ‖z - y‖ < t} = Metric.ball y t := by
  ext z
  simp only [mem_setOf_eq, Metric.mem_ball, dist_eq_norm]

private lemma inner_shifted_ball_subset {o y : E2} {a t : ℝ}
    (ha : 0 < a) (hy : y ∈ Metric.ball o a) (ht : t ≤ a / 2) :
    Metric.ball y t ⊆ Metric.ball o (2 * a) := by
  intro z hz
  apply Metric.mem_ball.mpr
  have hy' := Metric.mem_ball.mp hy
  have hz' := Metric.mem_ball.mp hz
  calc
    dist z o ≤ dist z y + dist y o := dist_triangle _ _ _
    _ < 2 * a := by linarith

private structure InnerThreeChart
    (M : Set S) (V : S → ℝ) (Λ₀ : ℝ) (x₀ : S) where
  Φ : E2 → S
  o : E2
  a : ℝ
  P : ℝ
  Q : ℝ
  η : ℝ
  a_pos : 0 < a
  a_le_one : a ≤ 1
  P_one : 1 ≤ P
  Q_one : 1 ≤ Q
  η_pos : 0 < η
  image_mem : ∀ z ∈ Metric.ball o (2 * a), Φ z ∈ M
  bilip : ∀ z ∈ Metric.ball o (2 * a), ∀ z' ∈ Metric.ball o (2 * a),
    dist (Φ z) (Φ z') ≤ Q * ‖z - z'‖ ∧
      ‖z - z'‖ ≤ Q * dist (Φ z) (Φ z')
  near : Metric.ball x₀ η ⊆ Φ '' Metric.ball o a
  model : ∀ (ev : ℝ) (u : S → ℝ), -Λ₀ ≤ ev →
    ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (interior M) →
    (∀ x ∈ interior M, -laplaceBeltrami u x + V x * u x = ev * u x) →
    ∃ (d c : E2 → ℝ) (G : E2 → E2),
      (∀ z ∈ Metric.ball o (2 * a),
        DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
          (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P) ∧
      (∀ z ∈ Metric.ball o (2 * a),
        DifferentiableAt ℝ (u ∘ Φ) z ∧
          (∀ i, fderiv ℝ (u ∘ Φ) z (Pi.single i 1) = G z i) ∧
          DifferentiableAt ℝ G z ∧
          dvg2 G z + d z * Real.sqrt (max ev 0) ^ 2 * (u ∘ Φ) z =
            c z * (u ∘ Φ) z)

private def inner_toPlane : E2 ≃L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

open Laplacian in
private lemma inner_toPlane_laplacian (F : Plane → ℝ) (z : E2)
    (hF : ContDiffAt ℝ ∞ F (inner_toPlane z)) :
    DifferentiableAt ℝ
        (fun w i => fderiv ℝ (F ∘ inner_toPlane) w (Pi.single i 1)) z ∧
      dvg2 (fun w i => fderiv ℝ (F ∘ inner_toPlane) w (Pi.single i 1)) z =
        Δ F (inner_toPlane z) := by
  have h1 : ContDiffAt ℝ 1 F (inner_toPlane z) := hF.of_le (by exact_mod_cast le_top)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (inner_toPlane z) :=
    (hF.fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr (le_top : (1 + 1 : ℕ∞) ≤ ⊤))).differentiableAt (by norm_num)
  have hT : ∀ i : Fin 2, inner_toPlane (Pi.single i 1) = EuclideanSpace.single i (1 : ℝ) :=
    fun i => rfl
  have hev : (fun w i => fderiv ℝ (F ∘ inner_toPlane) w (Pi.single i 1)) =ᶠ[𝓝 z]
      fun w (i : Fin 2) => fderiv ℝ F (inner_toPlane w) (EuclideanSpace.single i 1) := by
    have h2 : ∀ᶠ y in 𝓝 (inner_toPlane z), ContDiffAt ℝ 1 F y := h1.eventually (by norm_num)
    filter_upwards [inner_toPlane.continuous.continuousAt.eventually h2] with w hw
    funext i
    have h3 := fderiv_comp w (hw.differentiableAt (by norm_num)) inner_toPlane.differentiableAt
    rw [h3, ContinuousLinearMap.comp_apply, inner_toPlane.fderiv]
    exact congrArg _ (hT i)
  have hD : HasFDerivAt
      (fun w => fun i : Fin 2 => fderiv ℝ F (inner_toPlane w) (EuclideanSpace.single i 1))
      (ContinuousLinearMap.pi fun i =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ) : Plane)).comp
          (fderiv ℝ (fderiv ℝ F) (inner_toPlane z))).comp (inner_toPlane : E2 →L[ℝ] Plane)) z := by
    rw [hasFDerivAt_pi]
    intro i
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ) : Plane)).hasFDerivAt.comp _ hd.hasFDerivAt).comp z
        inner_toPlane.hasFDerivAt
  have hD' := hD.congr_of_eventuallyEq hev
  refine ⟨hD'.differentiableAt, ?_⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  unfold dvg2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hD'.fderiv, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply]
  change fderiv ℝ (fderiv ℝ F) (inner_toPlane z) (inner_toPlane (Pi.single i 1))
    (EuclideanSpace.single i 1) = _
  rw [hT]

private lemma inner_chart_model
    (M : Set S) (V : S → ℝ) (B Λ₀ : ℝ) (hB : 0 ≤ B)
    (hVB : ∀ x ∈ M, |V x| ≤ B) (hΛ₀ : 0 ≤ Λ₀)
    (x₀ : S) (I : InteriorChart x₀) (b : ℝ) (hb : 0 < b)
    (hmap : ∀ z ∈ Metric.ball (inner_toPlane.symm (I.e x₀)) (2 * b),
      inner_toPlane z ∈ Metric.closedBall (I.e x₀) I.r ∧
        I.e.symm (inner_toPlane z) ∈ interior M) :
    ∃ P : ℝ, 1 ≤ P ∧
      ∀ (ev : ℝ) (u : S → ℝ), -Λ₀ ≤ ev →
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (interior M) →
        (∀ x ∈ interior M,
          -laplaceBeltrami u x + V x * u x = ev * u x) →
        ∃ (d c : E2 → ℝ) (G : E2 → E2),
          (∀ z ∈ Metric.ball (inner_toPlane.symm (I.e x₀)) (2 * b),
            DifferentiableAt ℝ d z ∧ P⁻¹ ≤ d z ∧ d z ≤ P ∧
              (∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ P) ∧ |c z| ≤ P) ∧
          (∀ z ∈ Metric.ball (inner_toPlane.symm (I.e x₀)) (2 * b),
            DifferentiableAt ℝ (u ∘ fun z => I.e.symm (inner_toPlane z)) z ∧
              (∀ i,
                fderiv ℝ (u ∘ fun z => I.e.symm (inner_toPlane z)) z
                  (Pi.single i 1) = G z i) ∧
              DifferentiableAt ℝ G z ∧
              dvg2 G z + d z * Real.sqrt (max ev 0) ^ 2 *
                  u (I.e.symm (inner_toPlane z)) =
                c z * u (I.e.symm (inner_toPlane z))) := by
  let N : ℝ :=
    max ‖inner_toPlane (Pi.single (0 : Fin 2) 1)‖
      ‖inner_toPlane (Pi.single (1 : Fin 2) 1)‖
  let P : ℝ := max I.L (max (I.L * N) (I.L * (B + Λ₀)))
  have hL : 0 < I.L := lt_of_lt_of_le zero_lt_one I.L_one
  have hLP : I.L ≤ P := le_max_left _ _
  have hP : 1 ≤ P := I.L_one.trans hLP
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hgradP : I.L * N ≤ P := by
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hpotP : I.L * (B + Λ₀) ≤ P := by
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hNl : ∀ l : Fin 2, ‖inner_toPlane (Pi.single l 1)‖ ≤ N := by
    intro l
    fin_cases l
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨P, hP, ?_⟩
  intro ev u hev hu heq
  let d : E2 → ℝ := I.p ∘ inner_toPlane
  let c : E2 → ℝ := fun z =>
    I.p (inner_toPlane z) * V (I.e.symm (inner_toPlane z)) -
      (ev - Real.sqrt (max ev 0) ^ 2) * I.p (inner_toPlane z)
  let G : E2 → E2 := fun z i =>
    fderiv ℝ (u ∘ fun z => I.e.symm (inner_toPlane z)) z (Pi.single i 1)
  refine ⟨d, c, G, ?_, ?_⟩
  · intro z hz
    have hw := hmap z hz
    have htarget : inner_toPlane z ∈ I.e.target := I.disk hw.1
    have hpdiff : DifferentiableAt ℝ I.p (inner_toPlane z) :=
      (I.p_smooth.contDiffAt (I.e.open_target.mem_nhds htarget)).differentiableAt
        (by simp)
    have hdderiv :=
      hpdiff.hasFDerivAt.comp z
        (inner_toPlane : E2 →L[ℝ] Plane).hasFDerivAt
    have hp0 : 0 ≤ I.p (inner_toPlane z) :=
      (inv_nonneg.mpr hL.le).trans (I.p_lower _ hw.1)
    refine ⟨hdderiv.differentiableAt, ?_,
      (I.p_upper _ hw.1).trans hLP, ?_, ?_⟩
    · exact ((inv_le_inv₀ hPpos hL).mpr hLP).trans (I.p_lower _ hw.1)
    · intro l
      change |fderiv ℝ (I.p ∘ inner_toPlane) z (Pi.single l 1)| ≤ P
      rw [hdderiv.fderiv]
      change
        |fderiv ℝ I.p (inner_toPlane z) (inner_toPlane (Pi.single l 1))| ≤ P
      calc
        _ ≤ ‖fderiv ℝ I.p (inner_toPlane z)‖ *
            ‖inner_toPlane (Pi.single l 1)‖ := by
          simpa only [Real.norm_eq_abs] using
            (fderiv ℝ I.p (inner_toPlane z)).le_opNorm
              (inner_toPlane (Pi.single l 1))
        _ ≤ I.L * N :=
          mul_le_mul (I.p_grad _ hw.1) (hNl l) (norm_nonneg _) hL.le
        _ ≤ P := hgradP
    · exact (inner_shifted_potential_bound I.L B Λ₀ ev
        (I.p (inner_toPlane z)) (V (I.e.symm (inner_toPlane z)))
        hL.le hp0 (I.p_upper _ hw.1)
        (hVB _ (interior_subset hw.2)) hΛ₀ hev).trans hpotP
  · intro z hz
    have hw := hmap z hz
    have htarget : inner_toPlane z ∈ I.e.target := I.disk hw.1
    have hF : ContDiffAt ℝ ∞ (u ∘ I.e.symm) (inner_toPlane z) := by
      have huAt := hu.contMDiffAt (isOpen_interior.mem_nhds hw.2)
      have heAt := I.smooth_symm.contMDiffAt
        (I.e.open_target.mem_nhds htarget)
      have hcomp := huAt.comp (inner_toPlane z) heAt
      exact contMDiffAt_iff_contDiffAt.mp hcomp
    have hW : DifferentiableAt ℝ
        (u ∘ fun z => I.e.symm (inner_toPlane z)) z := by
      exact (hF.differentiableAt (by simp)).comp z
        (inner_toPlane : E2 →L[ℝ] Plane).differentiableAt
    have hcalc := inner_toPlane_laplacian (u ∘ I.e.symm) z hF
    refine ⟨hW, (fun i => rfl), hcalc.1, ?_⟩
    have hD :
        dvg2 G z =
          I.p (inner_toPlane z) *
            (V (I.e.symm (inner_toPlane z)) - ev) *
              u (I.e.symm (inner_toPlane z)) :=
      hcalc.2.trans
        (inner_chart_laplace_equation M V u ev hu heq I htarget hw.2)
    exact inner_shifted_equation _ _ _ _ _ hD

private lemma inner_exists_three_chart
    (M : Set S) (V : S → ℝ) (B Λ₀ : ℝ) (hB : 0 ≤ B)
    (hVB : ∀ x ∈ M, |V x| ≤ B) (hΛ₀ : 0 ≤ Λ₀)
    (x₀ : S) (I : InteriorChart x₀) (a : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (har : 2 * a ≤ I.r)
    (hadisk : ∀ z ∈ Metric.ball (I.e x₀) (2 * a),
      z ∈ I.e.target ∧ I.e.symm z ∈ interior M) :
    Nonempty (InnerThreeChart M V Λ₀ x₀) := by
  let T : E2 ≃L[ℝ] Plane := inner_toPlane
  let N : ℝ :=
    max 1 (max ‖(T : E2 →L[ℝ] Plane)‖ ‖(T.symm : Plane →L[ℝ] E2)‖)
  have hN : 1 ≤ N := le_max_left _ _
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hTN : ‖(T : E2 →L[ℝ] Plane)‖ ≤ N :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hTiN : ‖(T.symm : Plane →L[ℝ] E2)‖ ≤ N :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hT : ∀ z : E2, ‖T z‖ ≤ N * ‖z‖ := by
    intro z
    exact ((T : E2 →L[ℝ] Plane).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hTN (norm_nonneg z))
  have hTi : ∀ w : Plane, ‖T.symm w‖ ≤ N * ‖w‖ := by
    intro w
    exact ((T.symm : Plane →L[ℝ] E2).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hTiN (norm_nonneg w))
  have hTdiff : ∀ z z' : E2, ‖T z - T z'‖ ≤ N * ‖z - z'‖ := by
    intro z z'
    simpa only [map_sub] using hT (z - z')
  have hTidiff :
      ∀ w w' : Plane, ‖T.symm w - T.symm w'‖ ≤ N * ‖w - w'‖ := by
    intro w w'
    simpa only [map_sub] using hTi (w - w')
  let o : E2 := T.symm (I.e x₀)
  let b : ℝ := a / (2 * N)
  have hb : 0 < b := div_pos ha (mul_pos (by norm_num) hNpos)
  have hbN : b * (2 * N) = a := by
    dsimp only [b]
    field_simp [ne_of_gt hNpos]
  have hb1 : b ≤ 1 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hN) hb.le
    nlinarith
  have ho : T o = I.e x₀ := T.apply_symm_apply _
  have hTa :
      ∀ z ∈ Metric.ball o (2 * b), T z ∈ Metric.ball (I.e x₀) (2 * a) := by
    intro z hz
    have hz' : ‖z - o‖ < 2 * b := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hbound : ‖T z - I.e x₀‖ ≤ N * ‖z - o‖ := by
      simpa only [ho] using hTdiff z o
    have hlt : ‖T z - I.e x₀‖ < a := by
      calc
        _ ≤ N * ‖z - o‖ := hbound
        _ < N * (2 * b) := mul_lt_mul_of_pos_left hz' hNpos
        _ = a := by nlinarith [hbN]
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    linarith
  have hclosed :
      ∀ z ∈ Metric.ball o (2 * b),
        T z ∈ Metric.closedBall (I.e x₀) I.r := by
    intro z hz
    exact Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp (hTa z hz)).le.trans har)
  have hint :
      ∀ z ∈ Metric.ball o (2 * b), I.e.symm (T z) ∈ interior M := by
    intro z hz
    exact (hadisk (T z) (hTa z hz)).2
  have hL : 0 < I.L := lt_of_lt_of_le zero_lt_one I.L_one
  let Q : ℝ := I.L * N
  have hQ : 0 < Q := mul_pos hL hNpos
  have hQ1 : 1 ≤ Q := by
    change 1 ≤ I.L * N
    calc
      1 ≤ I.L := I.L_one
      _ = I.L * 1 := (mul_one _).symm
      _ ≤ I.L * N := mul_le_mul_of_nonneg_left hN hL.le
  have hbilip :
      ∀ z ∈ Metric.ball o (2 * b), ∀ z' ∈ Metric.ball o (2 * b),
        dist (I.e.symm (T z)) (I.e.symm (T z')) ≤ Q * ‖z - z'‖ ∧
          ‖z - z'‖ ≤ Q * dist (I.e.symm (T z)) (I.e.symm (T z')) := by
    intro z hz z' hz'
    have hi := I.bilip (T z) (hclosed z hz) (T z') (hclosed z' hz')
    constructor
    · calc
        _ ≤ I.L * ‖T z - T z'‖ := hi.1
        _ ≤ I.L * (N * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left (hTdiff z z') hL.le
        _ = Q * ‖z - z'‖ := by dsimp only [Q]; ring
    · calc
        ‖z - z'‖ = ‖T.symm (T z) - T.symm (T z')‖ := by
          rw [T.symm_apply_apply, T.symm_apply_apply]
        _ ≤ N * ‖T z - T z'‖ := hTidiff (T z) (T z')
        _ ≤ N * (I.L * dist (I.e.symm (T z)) (I.e.symm (T z'))) :=
          mul_le_mul_of_nonneg_left hi.2 hNpos.le
        _ = Q * dist (I.e.symm (T z)) (I.e.symm (T z')) := by
          dsimp only [Q]
          ring
  let η : ℝ := min (I.r / I.L) (b / Q)
  have hη : 0 < η := lt_min (div_pos I.r_pos hL) (div_pos hb hQ)
  have hnear :
      Metric.ball x₀ η ⊆
        (fun z => I.e.symm (T z)) '' Metric.ball o b := by
    intro y hy
    have hyd : dist y x₀ < η := Metric.mem_ball.mp hy
    have hyr : dist y x₀ < I.r / I.L :=
      hyd.trans_le (min_le_left _ _)
    have hyb : dist y x₀ < b / Q :=
      hyd.trans_le (min_le_right _ _)
    have hyb' : dist y x₀ * Q < b := (lt_div_iff₀ hQ).mp hyb
    obtain ⟨w, hw, hwy⟩ := I.near (Metric.mem_ball.mpr hyr)
    have hcc : I.e x₀ ∈ Metric.closedBall (I.e x₀) I.r :=
      Metric.mem_closedBall.mpr (by simpa only [dist_self] using I.r_pos.le)
    have hwbound : ‖w - I.e x₀‖ ≤ I.L * dist y x₀ := by
      simpa only [hwy, I.e.left_inv I.mem] using
        (I.bilip w (Metric.ball_subset_closedBall hw) (I.e x₀) hcc).2
    refine ⟨T.symm w, ?_, ?_⟩
    · apply Metric.mem_ball.mpr
      change dist (T.symm w) (T.symm (I.e x₀)) < b
      rw [dist_eq_norm]
      calc
        _ ≤ N * ‖w - I.e x₀‖ := hTidiff w (I.e x₀)
        _ ≤ N * (I.L * dist y x₀) :=
          mul_le_mul_of_nonneg_left hwbound hNpos.le
        _ = dist y x₀ * Q := by dsimp only [Q]; ring
        _ < b := hyb'
    · change I.e.symm (T (T.symm w)) = y
      rw [T.apply_symm_apply]
      exact hwy
  obtain ⟨P, hP, hmodel⟩ :=
    inner_chart_model M V B Λ₀ hB hVB hΛ₀ x₀ I b hb
      (by
        intro z hz
        exact ⟨hclosed z hz, hint z hz⟩)
  refine ⟨{
    Φ := fun z => I.e.symm (T z)
    o := o
    a := b
    P := P
    Q := Q
    η := η
    a_pos := hb
    a_le_one := hb1
    P_one := hP
    Q_one := hQ1
    η_pos := hη
    image_mem := fun z hz => interior_subset (hint z hz)
    bilip := hbilip
    near := hnear
    model := ?_
  }⟩
  exact hmodel

private lemma inner_mass_three_of_chart
    (M : Set S) (hM : IsCompact M) (V : S → ℝ) (Λ₀ : ℝ)
    (x₀ : S) (D : InnerThreeChart M V Λ₀ x₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ, 0 < ρ →
      ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ < 1 ∧
        ∀ (ev : ℝ) (u : S → ℝ), -Λ₀ ≤ ev →
          ContinuousOn u M →
          ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (interior M) →
          (∀ x ∈ interior M,
            -laplaceBeltrami u x + V x * u x = ev * u x) →
          ∀ y ∈ M, dist y x₀ < r₀ →
            (∫ x in Metric.ball y r₀ ∩ M, u x ^ 2 ∂μH[2]) ≤
              Real.exp (C * (1 + Real.sqrt (max ev 0))) *
                (∫ x in Metric.ball y ρ ∩ M, u x ^ 2 ∂μH[2]) ^ ϑ *
                  (∫ x in M, u x ^ 2 ∂μH[2]) ^ (1 - ϑ) := by
  obtain ⟨K, r₁, hK, hr₁, hKr₁, hthree⟩ :=
    YauNodal.Boundary.disk_three D.P D.a D.P_one D.a_pos D.a_le_one
  have hQ : 0 < D.Q := lt_of_lt_of_le zero_lt_one D.Q_one
  have h2Q : 0 < 2 * D.Q := mul_pos (by norm_num) hQ
  let r₀ : ℝ := min (D.η / 4) (r₁ / (2 * D.Q))
  have hr₀ : 0 < r₀ := by
    exact lt_min (div_pos D.η_pos (by norm_num)) (div_pos hr₁ h2Q)
  have hr₀η : 2 * r₀ < D.η := by
    have h : r₀ ≤ D.η / 4 := min_le_left _ _
    nlinarith [D.η_pos]
  have hr₀r : D.Q * r₀ ≤ r₁ := by
    have h : r₀ ≤ r₁ / (2 * D.Q) := min_le_right _ _
    have hh := (le_div_iff₀ h2Q).mp h
    nlinarith
  have hr₁a : r₁ ≤ D.a / 2 := by
    have hrr : r₁ ≤ K * r₁ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) hr₁.le]
    exact hrr.trans hKr₁
  refine ⟨r₀, hr₀, ?_⟩
  intro ρ hρ
  let ρ' : ℝ := min (ρ / D.Q) r₁
  have hρ' : 0 < ρ' := lt_min (div_pos hρ hQ) hr₁
  have hρ'r : ρ' ≤ r₁ := min_le_right _ _
  have hρ'a : ρ' ≤ D.a / 2 := hρ'r.trans hr₁a
  have hQρ' : D.Q * ρ' ≤ ρ := by
    have h : ρ' ≤ ρ / D.Q := min_le_left _ _
    have hh := (le_div_iff₀ hQ).mp h
    nlinarith
  obtain ⟨C, θ, hC, hθ, hθ1, hplanar⟩ :=
    hthree r₁ hr₁ le_rfl ρ' hρ' hρ'r
  refine ⟨C + |Real.log ((D.Q ^ 2) ^ 2)| + 1, θ,
    by positivity, hθ, hθ1, ?_⟩
  intro ev u hev hu hsmooth heq y hy hdist
  have hIM := inner_square_integrableOn M hM u hu
  obtain ⟨U, hU0, hU⟩ := inner_continuous_bound M hM u hu
  have hyη : y ∈ Metric.ball x₀ D.η := by
    apply Metric.mem_ball.mpr
    linarith
  obtain ⟨z_y, hzy, hΦzy⟩ := D.near hyη
  have hzydist : dist z_y D.o < D.a := Metric.mem_ball.mp hzy
  have hzy2 : z_y ∈ Metric.ball D.o (2 * D.a) := by
    apply Metric.mem_ball.mpr
    linarith [D.a_pos]
  have himageM : ∀ (t : ℝ), t ≤ D.a / 2 →
      D.Φ '' Metric.ball z_y t ⊆ M := by
    intro t ht
    rintro x ⟨z, hz, rfl⟩
    exact D.image_mem z (inner_shifted_ball_subset D.a_pos hzy ht hz)
  have hcover :
      Metric.ball y r₀ ∩ M ⊆ D.Φ '' Metric.ball z_y r₁ := by
    intro q hq
    have hqdist : dist q y < r₀ := Metric.mem_ball.mp hq.1
    have hqη : dist q x₀ < D.η := by
      calc
        dist q x₀ ≤ dist q y + dist y x₀ := dist_triangle _ _ _
        _ < D.η := by linarith
    obtain ⟨z_q, hzq, hΦzq⟩ := D.near (Metric.mem_ball.mpr hqη)
    have hzq2 : z_q ∈ Metric.ball D.o (2 * D.a) := by
      apply Metric.mem_ball.mpr
      have hzqdist := Metric.mem_ball.mp hzq
      linarith [D.a_pos]
    have hzclose := (D.bilip z_q hzq2 z_y hzy2).2
    rw [hΦzq, hΦzy] at hzclose
    refine ⟨z_q, ?_, hΦzq⟩
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    calc
      ‖z_q - z_y‖ ≤ D.Q * dist q y := hzclose
      _ < D.Q * r₀ := mul_lt_mul_of_pos_left hqdist hQ
      _ ≤ r₁ := hr₀r
  have hsmall_image :
      D.Φ '' Metric.ball z_y ρ' ⊆ Metric.ball y ρ ∩ M := by
    rintro x ⟨z, hz, rfl⟩
    have hz2 := inner_shifted_ball_subset D.a_pos hzy hρ'a hz
    have hbound := (D.bilip z hz2 z_y hzy2).1
    rw [hΦzy] at hbound
    have hzn : ‖z - z_y‖ < ρ' := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    refine ⟨Metric.mem_ball.mpr ?_, D.image_mem z hz2⟩
    calc
      dist (D.Φ z) y ≤ D.Q * ‖z - z_y‖ := hbound
      _ < D.Q * ρ' := mul_lt_mul_of_pos_left hzn hQ
      _ ≤ ρ := hQρ'
  have hcomp : ∀ (t : ℝ), t ≤ D.a / 2 →
      (∫ z in Metric.ball z_y t, u (D.Φ z) ^ 2) ≤
          D.Q ^ 2 * ∫ x in D.Φ '' Metric.ball z_y t, u x ^ 2 ∂μH[2] ∧
      (∫ x in D.Φ '' Metric.ball z_y t, u x ^ 2 ∂μH[2]) ≤
          D.Q ^ 2 * ∫ z in Metric.ball z_y t, u (D.Φ z) ^ 2 := by
    intro t ht
    have hAv : volume (Metric.ball z_y t) < ⊤ :=
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall z_y t).measure_lt_top
    have hbilip :
        ∀ z ∈ Metric.ball z_y t, ∀ z' ∈ Metric.ball z_y t,
          dist (D.Φ z) (D.Φ z') ≤ D.Q * ‖z - z'‖ ∧
            ‖z - z'‖ ≤ D.Q * dist (D.Φ z) (D.Φ z') := by
      intro z hz z' hz'
      exact D.bilip z (inner_shifted_ball_subset D.a_pos hzy ht hz)
        z' (inner_shifted_ball_subset D.a_pos hzy ht hz')
    obtain ⟨_, _, _, _, hlo, hhi⟩ :=
      area_compare D.Φ (Metric.ball z_y t) D.Q D.Q_one
        Metric.isOpen_ball.measurableSet hAv hbilip u
        (hu.mono (himageM t ht))
        ⟨U, fun x hx => hU x (himageM t ht hx)⟩
    exact ⟨hlo, hhi⟩
  obtain ⟨d, c, G, hcoeff, hsol⟩ := D.model ev u hev hsmooth heq
  have hcenter : ∀ z : E2, ‖z - z_y‖ < D.a →
      z ∈ Metric.ball D.o (2 * D.a) := by
    intro z hz
    apply Metric.mem_ball.mpr
    have hzz : dist z z_y < D.a := by
      simpa only [dist_eq_norm] using hz
    calc
      dist z D.o ≤ dist z z_y + dist z_y D.o := dist_triangle _ _ _
      _ < 2 * D.a := by linarith
  have hp := hplanar z_y d c (u ∘ D.Φ) G
    (Real.sqrt (max ev 0)) (Real.sqrt_nonneg _)
    (fun z hz => hcoeff z (hcenter z hz))
    (fun z hz => hsol z (hcenter z hz))
  have hp' :
      (∫ z in Metric.ball z_y r₁, u (D.Φ z) ^ 2) ≤
        Real.exp (C * (1 + Real.sqrt (max ev 0))) *
          (∫ z in Metric.ball z_y ρ', u (D.Φ z) ^ 2) ^ θ *
            (∫ z in Metric.ball z_y (K * r₁), u (D.Φ z) ^ 2) ^ (1 - θ) := by
    simpa only [inner_norm_disk_eq_ball, Function.comp_apply] using hp
  have hA :
      (∫ x in Metric.ball y r₀ ∩ M, u x ^ 2 ∂μH[2]) ≤
        D.Q ^ 2 * ∫ z in Metric.ball z_y r₁, u (D.Φ z) ^ 2 :=
    (inner_square_integral_mono u hcover
      (hIM.mono_set (himageM r₁ hr₁a))).trans ((hcomp r₁ hr₁a).2)
  have hY :
      (∫ z in Metric.ball z_y ρ', u (D.Φ z) ^ 2) ≤
        D.Q ^ 2 * ∫ x in Metric.ball y ρ ∩ M, u x ^ 2 ∂μH[2] :=
    ((hcomp ρ' hρ'a).1).trans
      (mul_le_mul_of_nonneg_left
        (inner_square_integral_mono u hsmall_image
          (hIM.mono_set inter_subset_right))
        (sq_nonneg D.Q))
  have hZ :
      (∫ z in Metric.ball z_y (K * r₁), u (D.Φ z) ^ 2) ≤
        D.Q ^ 2 * ∫ x in M, u x ^ 2 ∂μH[2] :=
    ((hcomp (K * r₁) hKr₁).1).trans
      (mul_le_mul_of_nonneg_left
        (inner_square_integral_mono u (himageM (K * r₁) hKr₁) hIM)
        (sq_nonneg D.Q))
  exact inner_distorted_mass
    (Q := D.Q ^ 2) (C := C) (k := Real.sqrt (max ev 0)) (θ := θ)
    (by positivity) (Real.sqrt_nonneg _) hθ.le hθ1.le
    (integral_nonneg fun x => sq_nonneg (u x))
    (integral_nonneg fun x => sq_nonneg (u x))
    (integral_nonneg fun z => sq_nonneg (u (D.Φ z)))
    (integral_nonneg fun z => sq_nonneg (u (D.Φ z)))
    hA hp' hY hZ

private lemma inner_mass_three_in_chart
    (M : Set S) (hM : IsCompact M) (harea : μH[2] M < ⊤)
    (V : S → ℝ) (B Λ₀ : ℝ) (hB : 0 ≤ B)
    (hVB : ∀ x ∈ M, |V x| ≤ B) (hΛ₀ : 0 ≤ Λ₀)
    (x₀ : S) (I : InteriorChart x₀) (a : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (har : 2 * a ≤ I.r)
    (hadisk : ∀ z ∈ Metric.ball (I.e x₀) (2 * a),
      z ∈ I.e.target ∧ I.e.symm z ∈ interior M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ, 0 < ρ →
      ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ < 1 ∧
        ∀ (ev : ℝ) (u : S → ℝ), -Λ₀ ≤ ev →
          ContinuousOn u M →
          ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (interior M) →
          (∀ x ∈ interior M,
            -laplaceBeltrami u x + V x * u x = ev * u x) →
          ∀ y ∈ M, dist y x₀ < r₀ →
            (∫ x in Metric.ball y r₀ ∩ M, u x ^ 2 ∂μH[2]) ≤
              Real.exp (C * (1 + Real.sqrt (max ev 0))) *
                (∫ x in Metric.ball y ρ ∩ M, u x ^ 2 ∂μH[2]) ^ ϑ *
                  (∫ x in M, u x ^ 2 ∂μH[2]) ^ (1 - ϑ) := by
  obtain ⟨D⟩ :=
    inner_exists_three_chart M V B Λ₀ hB hVB hΛ₀
      x₀ I a ha ha1 har hadisk
  exact inner_mass_three_of_chart M hM V Λ₀ x₀ D

/-- Three balls near an interior point. -/
theorem three_ball_inner (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) (x₀ : S) (hx₀ : x₀ ∈ interior M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ, 0 < ρ → ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ ≤ 1 ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ), ConstOnBoundaryComponents M α →
        IsEigenfunction M V α σ τ ev u → ∀ y ∈ M, dist y x₀ < r₀ →
          areaL2 u (Metric.ball y r₀ ∩ M) ≤ Real.exp (C * (1 + Real.sqrt (max ev 0))) *
            areaL2 u (Metric.ball y ρ ∩ M) ^ ϑ * areaL2 u M ^ (1 - ϑ) := by
  obtain ⟨Λ₀, hΛ₀, hlower⟩ :=
    eigenvalue_lower M hM V hV σ τ hσ hσ0 hτ
  obtain ⟨B, hB, hVB⟩ :=
    inner_continuous_bound M hM.isCompact V hV.continuousOn
  obtain ⟨I⟩ := exists_interiorChart x₀
  obtain ⟨a, ha, ha1, har, hadisk⟩ :=
    inner_chart_small_disk M hx₀ I
  obtain ⟨r₀, hr₀, hthree⟩ :=
    inner_mass_three_in_chart M hM.isCompact
      (inner_compact_area_finite M hM.isCompact)
      V B Λ₀ hB hVB hΛ₀ x₀ I a ha ha1 har hadisk
  refine ⟨r₀, hr₀, ?_⟩
  intro ρ hρ
  obtain ⟨C, ϑ, hC, hϑ, hϑ1, hmass⟩ := hthree ρ hρ
  refine ⟨C / 2, ϑ, by positivity, hϑ, hϑ1.le, ?_⟩
  intro ev α u hα hu y hy hdist
  exact inner_areaL2_three_of_integrals u
    (Metric.ball y r₀ ∩ M) (Metric.ball y ρ ∩ M) M
    C ϑ (Real.sqrt (max ev 0))
    (hmass ev u (hlower ev α u hα hu)
      hu.contMDiffOn.continuousOn hu.smooth hu.equation y hy hdist)

end YauNodal.Surface
