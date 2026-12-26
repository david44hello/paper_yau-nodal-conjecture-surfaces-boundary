-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.LocalLength
public import YauNodal.Surface.UniqueCont

/-!
# Theorem 1.2(b)
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology BigOperators

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

private def LocalLengthEstimate (x₀ : S) (Λ r C : ℝ) : Prop :=
  ∀ V₀ V₁ : ℝ, 0 ≤ V₀ → 0 ≤ V₁ →
    ∀ x ∈ Metric.ball x₀ r, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ r →
      ∀ (ev : ℝ) (V u : S → ℝ),
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V (Metric.ball x (Λ * ℓ)) →
        (∀ y ∈ Metric.ball x (Λ * ℓ), |V y| ≤ V₀) →
        (∀ y ∈ Metric.ball x (Λ * ℓ), ∀ w : TangentSpace 𝓘(ℝ, Plane) y,
          |directional (Metric.ball x (Λ * ℓ)) V y w| ≤ V₁ * ‖w‖) →
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u (Metric.ball x (Λ * ℓ)) →
        (∀ y ∈ Metric.ball x (Λ * ℓ),
          -laplaceBeltrami u y + V y * u y = ev * u y) →
        (∃ B : ℝ, ∀ y ∈ Metric.ball x (Λ * ℓ), |u y| ≤ B) →
        0 < areaL2 u (Metric.ball x (ℓ / Λ)) →
        letI : MeasurableSpace S := borel S
        letI : BorelSpace S := ⟨rfl⟩
        μH[1] {y | y ∈ Metric.ball x (ℓ / Λ) ∧ u y = 0} ≤
          ENNReal.ofReal (C * (ℓ ^ 2 * Real.sqrt (|ev| + 1 + V₀ + V₁) +
            ℓ * (1 + Real.log
              (areaL2 u (Metric.ball x (Λ * ℓ)) /
                areaL2 u (Metric.ball x (ℓ / Λ))))))

private lemma finite_positive_lower_bound {ι : Type*} (t : Finset ι) (a : ι → ℝ) :
    (∀ i ∈ t, 0 < a i) →
      ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ i ∈ t, d ≤ a i := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨1, by norm_num, le_rfl, ?_⟩
      simp
  | @insert i t hi ih =>
      intro ha
      obtain ⟨d, hd, hd1, hdle⟩ :=
        ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      refine ⟨min (a i) d,
        lt_min (ha i (Finset.mem_insert_self _ _)) hd,
        (min_le_right _ _).trans hd1, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjt
      · subst j
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (hdle j hjt)

private lemma compact_buffer (K U : Set S) (hK : IsCompact K)
    (hKU : K ⊆ U) (hU : IsOpen U) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, Metric.closedBall x d ⊆ U := by
  classical
  have hex : ∀ p : K, ∃ r : ℝ, 0 < r ∧ Metric.ball (p : S) r ⊆ U := by
    intro p
    exact Metric.isOpen_iff.mp hU p.val (hKU p.property)
  choose r hr hsub using hex
  have hcover : K ⊆ ⋃ p : K, Metric.ball (p : S) (r p / 2) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun p : K => Metric.ball (p : S) (r p / 2))
    (fun _ => Metric.isOpen_ball) hcover
  obtain ⟨d, hd, _, hdle⟩ :=
    finite_positive_lower_bound t (fun p : K => r p / 2)
      (fun p _ => half_pos (hr p))
  refine ⟨d, hd, ?_⟩
  intro x hx y hy
  rcases Set.mem_iUnion.mp (ht hx) with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hp with ⟨hpt, hxp⟩
  apply hsub p
  have hxp' : dist x (p : S) < r p / 2 := Metric.mem_ball.mp hxp
  have hy' : dist y x ≤ d := Metric.mem_closedBall.mp hy
  have hdp : d ≤ r p / 2 := hdle p hpt
  have htri := dist_triangle y x (p : S)
  rw [Metric.mem_ball]
  linarith

private lemma compact_closure_ball {U : Set S} (hUcl : IsCompact (closure U))
    {x : S} {r : ℝ} (hball : Metric.closedBall x r ⊆ U) :
    IsCompact (closure (Metric.ball x r)) ∧ closure (Metric.ball x r) ⊆ U := by
  have hsub : closure (Metric.ball x r) ⊆ U :=
    (Metric.closure_ball_subset_closedBall :
      closure (Metric.ball x r) ⊆ Metric.closedBall x r).trans hball
  exact ⟨hUcl.of_isClosed_subset isClosed_closure (hsub.trans subset_closure), hsub⟩

private lemma uniform_local_data (K : Set S) (hK : IsCompact K) :
    ∃ Λ δ D : ℝ, 1 ≤ Λ ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < D ∧
      ∀ x ∈ K, ∃ (x₀ : S) (L r c : ℝ),
        1 ≤ L ∧ L ≤ Λ ∧ δ ≤ r ∧ 0 < c ∧ c ≤ D ∧
          x ∈ Metric.ball x₀ r ∧ LocalLengthEstimate x₀ L r c := by
  classical
  choose L r c hL hr hr1 hc he using (fun x : S => local_length_gen x)
  have hcover : K ⊆ ⋃ x : S, Metric.ball x (r x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : S => Metric.ball x (r x)) (fun _ => Metric.isOpen_ball) hcover
  obtain ⟨δ, hδ, hδ1, hδle⟩ :=
    finite_positive_lower_bound t r (fun x _ => hr x)
  let Λ : ℝ := 1 + ∑ i ∈ t, L i
  let D : ℝ := 1 + ∑ i ∈ t, c i
  have hsumL : 0 ≤ ∑ i ∈ t, L i :=
    Finset.sum_nonneg (fun i _ => (by norm_num : (0 : ℝ) ≤ 1).trans (hL i))
  have hsumC : 0 ≤ ∑ i ∈ t, c i :=
    Finset.sum_nonneg (fun i _ => (hc i).le)
  have hΛ : 1 ≤ Λ := by
    dsimp [Λ]
    linarith
  have hD : 0 < D := by
    dsimp [D]
    linarith
  refine ⟨Λ, δ, D, hΛ, hδ, hδ1, hD, ?_⟩
  intro x hx
  rcases Set.mem_iUnion.mp (ht hx) with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp hi with ⟨hit, hxi⟩
  refine ⟨i, L i, r i, c i, hL i, ?_, hδle i hit, hc i, ?_, hxi, ?_⟩
  · have hsingle : L i ≤ ∑ j ∈ t, L j :=
      Finset.single_le_sum
        (fun j _ => (by norm_num : (0 : ℝ) ≤ 1).trans (hL j)) hit
    dsimp [Λ]
    linarith
  · have hsingle : c i ≤ ∑ j ∈ t, c j :=
      Finset.single_le_sum (fun j _ => (hc j).le) hit
    dsimp [D]
    linarith
  · exact he i

private lemma area_compact_finite (A : Set S) (hA : IsCompact A) :
    letI : MeasurableSpace S := borel S
    letI : BorelSpace S := ⟨rfl⟩
    μH[2] A < ⊤ := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hloc : ∀ x : S, ∃ r : ℝ, 0 < r ∧ μH[2] (Metric.ball x r) < ⊤ := by
    intro x
    obtain ⟨c⟩ := exists_interiorChart x
    have hAv : volume (Metric.closedBall (c.e x) c.r) < ⊤ :=
      (isCompact_closedBall (c.e x) c.r).measure_lt_top
    have hcompare := area_compare_plane
      (c.e.symm : Plane → S) (Metric.closedBall (c.e x) c.r)
      c.L c.L_one Metric.isClosed_closedBall.measurableSet hAv c.bilip
      (fun _ => (1 : ℝ)) continuousOn_const
      ⟨1, fun _ _ => by norm_num⟩
    refine ⟨c.r / c.L, div_pos c.r_pos (by linarith [c.L_one]), ?_⟩
    apply lt_of_le_of_lt (measure_mono ?_) hcompare.2.1
    exact c.near.trans (Set.image_mono Metric.ball_subset_closedBall)
  choose r hr hfinite using hloc
  have hcover : A ⊆ ⋃ x : S, Metric.ball x (r x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover
    (fun x : S => Metric.ball x (r x)) (fun _ => Metric.isOpen_ball) hcover
  calc
    μH[2] A ≤ μH[2] (⋃ x ∈ t, Metric.ball x (r x)) := measure_mono ht
    _ ≤ ∑ x ∈ t, μH[2] (Metric.ball x (r x)) := measure_biUnion_finset_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr (fun x _ => hfinite x)

private lemma area_open_pos
    {T : Type*} [MetricSpace T] [ChartedSpace Plane T]
    [IsManifold 𝓘(ℝ, Plane) ∞ T]
    [RiemannianBundle (fun x : T => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun x : T => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsRiemannianManifold 𝓘(ℝ, Plane) T]
    (O : Set T) (hO : IsOpen O) (hne : O.Nonempty) :
    letI : MeasurableSpace T := borel T
    letI : BorelSpace T := ⟨rfl⟩
    0 < μH[2] O := by
  classical
  letI : MeasurableSpace T := borel T
  letI : BorelSpace T := ⟨rfl⟩
  change 0 < (μH[2] : Measure T) O
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c⟩ := exists_interiorChart x
  have htarget : c.e x ∈ c.e.target :=
    c.disk (Metric.mem_closedBall_self c.r_pos.le)
  have hcont : ContinuousAt (c.e.symm : Plane → T) (c.e x) :=
    c.smooth_symm.continuousOn.continuousAt (c.e.open_target.mem_nhds htarget)
  have hxO : c.e.symm (c.e x) ∈ O := by
    rw [c.e.left_inv c.mem]
    exact hx
  have hpre : (c.e.symm : Plane → T) ⁻¹' O ∈ 𝓝 (c.e x) :=
    hcont.eventually (hO.mem_nhds hxO)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
  let ρ : ℝ := min ε c.r
  have hρ : 0 < ρ := lt_min hε c.r_pos
  have hAcd : Metric.ball (c.e x) ρ ⊆ Metric.closedBall (c.e x) c.r :=
    (Metric.ball_subset_ball (min_le_right ε c.r)).trans Metric.ball_subset_closedBall
  have himageO : c.e.symm '' Metric.ball (c.e x) ρ ⊆ O := by
    rintro y ⟨z, hz, rfl⟩
    exact hεsub (Metric.ball_subset_ball (min_le_left ε c.r) hz)
  have hAv : volume (Metric.ball (c.e x) ρ) < ⊤ :=
    lt_of_le_of_lt (measure_mono hAcd)
      (isCompact_closedBall (c.e x) c.r).measure_lt_top
  obtain ⟨_, _, _, _, hcompare, _⟩ := area_compare_plane
    (c.e.symm : Plane → T) (Metric.ball (c.e x) ρ)
    c.L c.L_one Metric.isOpen_ball.measurableSet hAv
    (fun z hz z' hz' => c.bilip z (hAcd hz) z' (hAcd hz'))
    (fun _ => (1 : ℝ)) continuousOn_const
    ⟨1, fun _ _ => by norm_num⟩
  have hplanePos : 0 < ∫ z in Metric.ball (c.e x) ρ, (1 : ℝ) ^ 2 := by
    simpa only [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real] using
      (ENNReal.toReal_pos
        (ne_of_gt (Metric.measure_ball_pos volume (c.e x) hρ))
        (ne_of_lt hAv))
  by_contra hnot
  have hOzero : (μH[2] : Measure T) O = 0 :=
    le_antisymm (not_lt.mp hnot) bot_le
  have himageZero : (μH[2] : Measure T) (c.e.symm '' Metric.ball (c.e x) ρ) = 0 :=
    le_antisymm ((measure_mono himageO).trans (le_of_eq hOzero)) bot_le
  have hsurfaceZero :
      (∫ y in c.e.symm '' Metric.ball (c.e x) ρ, (1 : ℝ) ^ 2 ∂μH[2]) = 0 := by
    simp [Measure.real, himageZero]
  have hnonpos : (∫ z in Metric.ball (c.e x) ρ, (1 : ℝ) ^ 2) ≤ 0 := by
    calc
      _ ≤ 4 * c.L ^ 2 *
          (∫ y in c.e.symm '' Metric.ball (c.e x) ρ, (1 : ℝ) ^ 2 ∂μH[2]) := hcompare
      _ = 0 := by rw [hsurfaceZero, mul_zero]
  exact (not_le_of_gt hplanePos) hnonpos

private lemma areaL2_ball_facts
    {T : Type*} [MetricSpace T] [ChartedSpace Plane T]
    [IsManifold 𝓘(ℝ, Plane) ∞ T]
    [RiemannianBundle (fun x : T => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun x : T => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsRiemannianManifold 𝓘(ℝ, Plane) T]
    (u : T → ℝ) (x : T) (t : ℝ) (ht : 0 < t)
    (hcomp : IsCompact (closure (Metric.ball x t)))
    (hu : ContinuousOn u (closure (Metric.ball x t))) :
    (letI : MeasurableSpace T := borel T
     letI : BorelSpace T := ⟨rfl⟩
     IntegrableOn (fun y => u y ^ 2) (Metric.ball x t) μH[2]) ∧
      ((∃ y ∈ Metric.ball x t, u y ≠ 0) →
        0 < areaL2 u (Metric.ball x t)) := by
  letI : MeasurableSpace T := borel T
  letI : BorelSpace T := ⟨rfl⟩
  have hfinite : μH[2] (closure (Metric.ball x t)) < ⊤ :=
    area_compact_finite _ hcomp
  letI : IsFiniteMeasure
      ((μH[2] : Measure T).restrict (closure (Metric.ball x t))) :=
    ⟨by simpa using hfinite⟩
  have hintClosure :
      IntegrableOn (fun y => u y ^ 2) (closure (Metric.ball x t)) μH[2] := by
    have hsq : ContinuousOn (fun y : T => u y ^ 2)
        (closure (Metric.ball x t)) := hu.pow 2
    have hint :
        IntegrableOn (fun y : T => u y ^ 2) (closure (Metric.ball x t))
          ((μH[2] : Measure T).restrict (closure (Metric.ball x t))) :=
      hsq.integrableOn_compact
        (μ := (μH[2] : Measure T).restrict (closure (Metric.ball x t))) hcomp
    simpa only [IntegrableOn, Measure.restrict_restrict hcomp.measurableSet,
      Set.inter_self] using hint
  have hintBall : IntegrableOn (fun y => u y ^ 2) (Metric.ball x t) μH[2] :=
    hintClosure.mono_set subset_closure
  refine ⟨hintBall, ?_⟩
  rintro ⟨y, hy, huy⟩
  change 0 < Real.sqrt (∫ z in Metric.ball x t, u z ^ 2 ∂μH[2])
  apply Real.sqrt_pos.2
  have hcont : ContinuousAt u y :=
    (hu.mono (subset_closure :
      Metric.ball x t ⊆ closure (Metric.ball x t))).continuousAt
      (Metric.isOpen_ball.mem_nhds hy)
  have hnonzero : {z : T | u z ≠ 0} ∈ 𝓝 y :=
    hcont.eventually (isOpen_compl_singleton.mem_nhds huy)
  have hnear : Metric.ball x t ∩ {z : T | u z ≠ 0} ∈ 𝓝 y :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy) hnonzero
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hsupp :
      Metric.ball y ε ⊆
        Function.support (fun z => u z ^ 2) ∩ Metric.ball x t := by
    intro z hz
    obtain ⟨hzt, huz⟩ := hεsub hz
    exact ⟨pow_ne_zero _ huz, hzt⟩
  have hpos : 0 < (μH[2] : Measure T) (Metric.ball y ε) :=
    area_open_pos _ Metric.isOpen_ball ⟨y, Metric.mem_ball_self hε⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun z : T => sq_nonneg (u z))) hintBall).2
  exact lt_of_lt_of_le hpos (measure_mono hsupp)

private lemma growth_areaL2_nonneg (u : S → ℝ) (A : Set S) :
    0 ≤ areaL2 u A := by
  unfold areaL2
  exact Real.sqrt_nonneg _

private lemma areaL2_mono_of_integrable (u : S → ℝ) (A B : Set S)
    (hAB : A ⊆ B)
    (hint : letI : MeasurableSpace S := borel S
      letI : BorelSpace S := ⟨rfl⟩
      IntegrableOn (fun y => u y ^ 2) B μH[2]) :
    areaL2 u A ≤ areaL2 u B := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  change Real.sqrt (∫ y in A, u y ^ 2 ∂μH[2]) ≤
    Real.sqrt (∫ y in B, u y ^ 2 ∂μH[2])
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_set hint
    (Filter.Eventually.of_forall (fun y => sq_nonneg (u y))) hAB.eventuallySubset

private lemma local_to_uniform_ball
    (U : Set S) (hU : IsOpen U) (hUc : IsConnected U)
    (Λ ℓ D : ℝ) (x x₀ : S) (L r c : ℝ)
    (hΛ : 1 ≤ Λ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hD : 0 < D)
    (hL : 1 ≤ L) (hLΛ : L ≤ Λ) (hℓr : ℓ ≤ r)
    (hc : 0 < c) (hcD : c ≤ D)
    (hx : x ∈ Metric.ball x₀ r) (hlocal : LocalLengthEstimate x₀ L r c)
    (hcomp : IsCompact (closure (Metric.ball x (Λ * 1000 * ℓ))))
    (hsub : closure (Metric.ball x (Λ * 1000 * ℓ)) ⊆ U)
    (lam : ℝ) (V : S → ℝ) (V₀ V₁ : ℝ) (u : S → ℝ) (B : ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V U)
    (hV₀ : ∀ y ∈ U, |V y| ≤ V₀)
    (hV₁ : ∀ y ∈ U, ∀ w : TangentSpace 𝓘(ℝ, Plane) y,
      |directional U V y w| ≤ V₁ * ‖w‖)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U)
    (heq : ∀ y ∈ U, -laplaceBeltrami u y + V y * u y = lam * u y)
    (hne : ∃ y ∈ U, u y ≠ 0)
    (hB : Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ)) /
      areaL2 u (Metric.ball x (ℓ / Λ))) ≤ B) :
    0 ≤ B ∧
      letI : MeasurableSpace S := borel S
      letI : BorelSpace S := ⟨rfl⟩
      μH[1] {y | y ∈ Metric.ball x (ℓ / Λ) ∧ u y = 0} ≤
        ENNReal.ofReal (2 * D * (Real.sqrt (|lam| + 1 + V₀ + V₁) + B)) := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hΛpos : 0 < Λ := by linarith
  have hLpos : 0 < L := by linarith
  have hRpos : 0 < Λ * 1000 * ℓ := by positivity
  have hspos : 0 < ℓ / Λ := div_pos hℓ hΛpos
  have hΛ1000 : Λ ≤ Λ * 1000 := by nlinarith
  have hmR : L * ℓ ≤ Λ * 1000 * ℓ :=
    mul_le_mul_of_nonneg_right (hLΛ.trans hΛ1000) hℓ.le
  have hst : ℓ / Λ ≤ ℓ / L :=
    div_le_div_of_nonneg_left hℓ.le hLpos hLΛ
  have hℓL : ℓ ≤ L * ℓ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hℓ.le
  have htℓ : ℓ / L ≤ ℓ := by
    apply (div_le_iff₀ hLpos).2
    nlinarith [hℓL]
  have htm : ℓ / L ≤ L * ℓ := htℓ.trans hℓL
  have hmBig : Metric.ball x (L * ℓ) ⊆ Metric.ball x (Λ * 1000 * ℓ) :=
    Metric.ball_subset_ball hmR
  have htMid : Metric.ball x (ℓ / L) ⊆ Metric.ball x (L * ℓ) :=
    Metric.ball_subset_ball htm
  have hsLocal : Metric.ball x (ℓ / Λ) ⊆ Metric.ball x (ℓ / L) :=
    Metric.ball_subset_ball hst
  have hsBig : Metric.ball x (ℓ / Λ) ⊆ Metric.ball x (Λ * 1000 * ℓ) :=
    hsLocal.trans (htMid.trans hmBig)
  have hbigU : Metric.ball x (Λ * 1000 * ℓ) ⊆ U :=
    subset_closure.trans hsub
  have hmidU : Metric.ball x (L * ℓ) ⊆ U := hmBig.trans hbigU
  have hsmallU : Metric.ball x (ℓ / Λ) ⊆ U := hsBig.trans hbigU
  have hxU : x ∈ U := hbigU (Metric.mem_ball_self hRpos)
  have hV₀nonneg : 0 ≤ V₀ := (abs_nonneg (V x)).trans (hV₀ x hxU)
  let w : TangentSpace 𝓘(ℝ, Plane) x := (EuclideanSpace.single 0 1 : Plane)
  have hw : w ≠ 0 := by
    intro hw
    have hw0 := congrArg (fun v : Plane => v (0 : Fin 2)) hw
    norm_num [w] at hw0
    change (1 : ℝ) = 0 at hw0
    exact one_ne_zero hw0
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hV₁nonneg : 0 ≤ V₁ := by
    have hp : 0 ≤ V₁ * ‖w‖ :=
      (abs_nonneg (directional U V x w)).trans (hV₁ x hxU w)
    have hd := div_nonneg hp hwnorm.le
    simpa [hwnorm.ne'] using hd
  have hsClosure :
      closure (Metric.ball x (ℓ / Λ)) ⊆
        closure (Metric.ball x (Λ * 1000 * ℓ)) :=
    closure_mono hsBig
  have hsComp : IsCompact (closure (Metric.ball x (ℓ / Λ))) :=
    hcomp.of_isClosed_subset isClosed_closure hsClosure
  have hsCont : ContinuousOn u (closure (Metric.ball x (ℓ / Λ))) :=
    hu.continuousOn.mono (hsClosure.trans hsub)
  have hsmallNe : (Metric.ball x (ℓ / Λ)).Nonempty :=
    ⟨x, Metric.mem_ball_self hspos⟩
  have hnonzeroSmall : ∃ y ∈ Metric.ball x (ℓ / Λ), u y ≠ 0 :=
    interior_unique U hU hUc V u lam hV hu heq hne
      (Metric.ball x (ℓ / Λ)) Metric.isOpen_ball hsmallU hsmallNe
  obtain ⟨hintBig, _⟩ :=
    areaL2_ball_facts u x (Λ * 1000 * ℓ) hRpos hcomp
      (hu.continuousOn.mono hsub)
  obtain ⟨_, hposSmall⟩ :=
    areaL2_ball_facts u x (ℓ / Λ) hspos hsComp hsCont
  have hmassSmall : 0 < areaL2 u (Metric.ball x (ℓ / Λ)) :=
    hposSmall hnonzeroSmall
  have hintMid : IntegrableOn (fun y => u y ^ 2) (Metric.ball x (L * ℓ)) μH[2] :=
    hintBig.mono_set hmBig
  have hintLocal : IntegrableOn (fun y => u y ^ 2) (Metric.ball x (ℓ / L)) μH[2] :=
    hintMid.mono_set htMid
  have hmassSL :
      areaL2 u (Metric.ball x (ℓ / Λ)) ≤ areaL2 u (Metric.ball x (ℓ / L)) :=
    areaL2_mono_of_integrable u _ _ hsLocal hintLocal
  have hmassLM :
      areaL2 u (Metric.ball x (ℓ / L)) ≤ areaL2 u (Metric.ball x (L * ℓ)) :=
    areaL2_mono_of_integrable u _ _ htMid hintMid
  have hmassMB :
      areaL2 u (Metric.ball x (L * ℓ)) ≤
        areaL2 u (Metric.ball x (Λ * 1000 * ℓ)) :=
    areaL2_mono_of_integrable u _ _ hmBig hintBig
  have hmassLocal : 0 < areaL2 u (Metric.ball x (ℓ / L)) :=
    lt_of_lt_of_le hmassSmall hmassSL
  have hmassMid : 0 < areaL2 u (Metric.ball x (L * ℓ)) :=
    lt_of_lt_of_le hmassLocal hmassLM
  have hmassSB :
      areaL2 u (Metric.ball x (ℓ / Λ)) ≤
        areaL2 u (Metric.ball x (Λ * 1000 * ℓ)) :=
    hmassSL.trans (hmassLM.trans hmassMB)
  have hratioOne :
      1 ≤ areaL2 u (Metric.ball x (Λ * 1000 * ℓ)) /
        areaL2 u (Metric.ball x (ℓ / Λ)) := by
    apply (le_div_iff₀ hmassSmall).2
    simpa only [one_mul] using hmassSB
  have hBnonneg : 0 ≤ B := (Real.log_nonneg hratioOne).trans hB
  have hratioCompare :
      areaL2 u (Metric.ball x (L * ℓ)) / areaL2 u (Metric.ball x (ℓ / L)) ≤
        areaL2 u (Metric.ball x (Λ * 1000 * ℓ)) /
          areaL2 u (Metric.ball x (ℓ / Λ)) := by
    calc
      _ ≤ areaL2 u (Metric.ball x (Λ * 1000 * ℓ)) /
          areaL2 u (Metric.ball x (ℓ / L)) :=
        div_le_div_of_nonneg_right hmassMB hmassLocal.le
      _ ≤ _ :=
        div_le_div_of_nonneg_left
          (growth_areaL2_nonneg u _) hmassSmall hmassSL
  have hlogBound :
      Real.log (areaL2 u (Metric.ball x (L * ℓ)) /
        areaL2 u (Metric.ball x (ℓ / L))) ≤ B :=
    (Real.log_le_log (div_pos hmassMid hmassLocal) hratioCompare).trans hB
  have hderiv :
      ∀ y ∈ Metric.ball x (L * ℓ), ∀ v : TangentSpace 𝓘(ℝ, Plane) y,
        |directional (Metric.ball x (L * ℓ)) V y v| ≤ V₁ * ‖v‖ := by
    intro y hy v
    have hyU : y ∈ U := hmidU hy
    simpa only [directional,
      mfderivWithin_of_isOpen Metric.isOpen_ball hy,
      mfderivWithin_of_isOpen hU hyU] using hV₁ y hyU v
  have hbounded : ∃ A : ℝ, ∀ y ∈ Metric.ball x (L * ℓ), |u y| ≤ A := by
    obtain ⟨A, hA⟩ :=
      (hcomp.image_of_continuousOn (hu.continuousOn.mono hsub).abs).bddAbove
    refine ⟨A, ?_⟩
    intro y hy
    exact hA ⟨y, subset_closure (hmBig hy), rfl⟩
  have hestimate :=
    hlocal V₀ V₁ hV₀nonneg hV₁nonneg x hx ℓ hℓ hℓr lam V u
      (hV.mono hmidU) (fun y hy => hV₀ y (hmidU hy)) hderiv
      (hu.mono hmidU) (fun y hy => heq y (hmidU hy)) hbounded hmassLocal
  have hsqrtOne : 1 ≤ Real.sqrt (|lam| + 1 + V₀ + V₁) := by
    have harg : 1 ≤ |lam| + 1 + V₀ + V₁ := by
      linarith [abs_nonneg lam]
    calc
      1 = Real.sqrt (1 : ℝ) := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt harg
  have hℓsq : ℓ ^ 2 ≤ 1 := by nlinarith
  have htermOne :
      ℓ ^ 2 * Real.sqrt (|lam| + 1 + V₀ + V₁) ≤
        Real.sqrt (|lam| + 1 + V₀ + V₁) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hℓsq (Real.sqrt_nonneg (|lam| + 1 + V₀ + V₁))
  have htermTwo :
      ℓ * (1 + Real.log (areaL2 u (Metric.ball x (L * ℓ)) /
        areaL2 u (Metric.ball x (ℓ / L)))) ≤ 1 + B := by
    calc
      _ ≤ ℓ * (1 + B) :=
        mul_le_mul_of_nonneg_left (by linarith [hlogBound]) hℓ.le
      _ ≤ 1 * (1 + B) :=
        mul_le_mul_of_nonneg_right hℓ1 (by linarith [hBnonneg])
      _ = 1 + B := one_mul _
  have hcore :
      ℓ ^ 2 * Real.sqrt (|lam| + 1 + V₀ + V₁) +
        ℓ * (1 + Real.log (areaL2 u (Metric.ball x (L * ℓ)) /
          areaL2 u (Metric.ball x (ℓ / L)))) ≤
        Real.sqrt (|lam| + 1 + V₀ + V₁) + 1 + B := by
    linarith
  have hsuperNonneg : 0 ≤ Real.sqrt (|lam| + 1 + V₀ + V₁) + 1 + B := by
    linarith
  have hfinal :
      c * (ℓ ^ 2 * Real.sqrt (|lam| + 1 + V₀ + V₁) +
        ℓ * (1 + Real.log (areaL2 u (Metric.ball x (L * ℓ)) /
          areaL2 u (Metric.ball x (ℓ / L))))) ≤
        2 * D * (Real.sqrt (|lam| + 1 + V₀ + V₁) + B) := by
    calc
      _ ≤ c * (Real.sqrt (|lam| + 1 + V₀ + V₁) + 1 + B) :=
        mul_le_mul_of_nonneg_left hcore hc.le
      _ ≤ D * (Real.sqrt (|lam| + 1 + V₀ + V₁) + 1 + B) :=
        mul_le_mul_of_nonneg_right hcD hsuperNonneg
      _ ≤ _ := by
        have hp := mul_nonneg hD.le
          (show 0 ≤ Real.sqrt (|lam| + 1 + V₀ + V₁) + B - 1 by linarith)
        nlinarith
  have hzeroSub :
      {y | y ∈ Metric.ball x (ℓ / Λ) ∧ u y = 0} ⊆
        {y | y ∈ Metric.ball x (ℓ / L) ∧ u y = 0} := by
    intro y hy
    exact ⟨hsLocal hy.1, hy.2⟩
  exact ⟨hBnonneg,
    (measure_mono hzeroSub).trans
      (hestimate.trans (ENNReal.ofReal_le_ofReal hfinal))⟩

private lemma finite_measure_cover {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (t : Finset ι) (A : ι → Set X) (Z : Set X) (T : ℝ)
    (hT : 0 ≤ T) (hcover : Z ⊆ ⋃ i ∈ t, A i)
    (hA : ∀ i ∈ t, μ (A i) ≤ ENNReal.ofReal T) :
    μ Z ≤ ENNReal.ofReal ((t.card : ℝ) * T) := by
  classical
  calc
    μ Z ≤ μ (⋃ i ∈ t, A i) := measure_mono hcover
    _ ≤ ∑ i ∈ t, μ (A i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ t, ENNReal.ofReal T := Finset.sum_le_sum hA
    _ = ENNReal.ofReal (∑ _i ∈ t, T) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ => hT)).symm
    _ = ENNReal.ofReal ((t.card : ℝ) * T) := by simp

private lemma uniform_log_growth_bound
    (K U : Set S) (hK : IsCompact K) (hU : IsOpen U) (hUc : IsConnected U)
    (hUcl : IsCompact (closure U))
    (Λ ℓ₀ d : ℝ) (hΛ : 1 ≤ Λ) (hℓ₀ : 0 < ℓ₀)
    (hbuffer : ∀ x ∈ K, Metric.closedBall x d ⊆ U)
    (h2R : 2 * Λ * 1000 * ℓ₀ ≤ d)
    (lam : ℝ) (V u : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V U)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U)
    (heq : ∀ y ∈ U, -laplaceBeltrami u y + V y * u y = lam * u y)
    (hne : ∃ y ∈ U, u y ≠ 0) :
    (∀ x ∈ K, 0 < areaL2 u (Metric.ball x (ℓ₀ / Λ))) ∧
      BddAbove ((fun x => Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ₀)) /
        areaL2 u (Metric.ball x (ℓ₀ / Λ)))) '' K) := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hΛpos : 0 < Λ := by linarith
  let r : ℝ := ℓ₀ / Λ
  let r2 : ℝ := ℓ₀ / (2 * Λ)
  let R : ℝ := Λ * 1000 * ℓ₀
  let R' : ℝ := R + r2
  have hrpos : 0 < r := div_pos hℓ₀ hΛpos
  have hr2pos : 0 < r2 := div_pos hℓ₀ (by positivity)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hR'pos : 0 < R' := add_pos hRpos hr2pos
  have hr2_le_ℓ₀ : r2 ≤ ℓ₀ := div_le_self hℓ₀.le (by linarith)
  have hr_le_ℓ₀ : r ≤ ℓ₀ := div_le_self hℓ₀.le hΛ
  have hℓ₀_le_R : ℓ₀ ≤ R := by dsimp [R]; nlinarith
  have hr2_le_R : r2 ≤ R := hr2_le_ℓ₀.trans hℓ₀_le_R
  have hr_le_R : r ≤ R := hr_le_ℓ₀.trans hℓ₀_le_R
  have hR'd : R' ≤ d := by dsimp [R', R]; linarith [hr2_le_R]
  have hcover : K ⊆ ⋃ p : K, Metric.ball (p : S) r2 := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hr2pos⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun p : K => Metric.ball (p : S) r2) (fun _ => Metric.isOpen_ball) hcover
  have hbig : ∀ p : K,
      IsCompact (closure (Metric.ball (p : S) R')) ∧
        closure (Metric.ball (p : S) R') ⊆ U := fun p =>
    compact_closure_ball hUcl
      ((Metric.closedBall_subset_closedBall hR'd).trans (hbuffer (p : S) p.property))
  have hintBig : ∀ p : K,
      IntegrableOn (fun y => u y ^ 2) (Metric.ball (p : S) R') μH[2] := fun p =>
    (areaL2_ball_facts u (p : S) R' hR'pos (hbig p).1
      (hu.continuousOn.mono (hbig p).2)).1
  have hposSmall : ∀ p : K, 0 < areaL2 u (Metric.ball (p : S) r2) := by
    intro p
    have hr2R' : Metric.ball (p : S) r2 ⊆ Metric.ball (p : S) R' :=
      Metric.ball_subset_ball (by dsimp [R']; linarith)
    have hcl : closure (Metric.ball (p : S) r2) ⊆ closure (Metric.ball (p : S) R') :=
      closure_mono hr2R'
    have hcomp : IsCompact (closure (Metric.ball (p : S) r2)) :=
      (hbig p).1.of_isClosed_subset isClosed_closure hcl
    have hsubU : Metric.ball (p : S) r2 ⊆ U :=
      subset_closure.trans (hcl.trans (hbig p).2)
    have hnz : ∃ y ∈ Metric.ball (p : S) r2, u y ≠ 0 :=
      interior_unique U hU hUc V u lam hV hu heq hne
        (Metric.ball (p : S) r2) Metric.isOpen_ball hsubU ⟨(p : S), Metric.mem_ball_self hr2pos⟩
    exact (areaL2_ball_facts u (p : S) r2 hr2pos hcomp
      (hu.continuousOn.mono (hcl.trans (hbig p).2))).2 hnz
  obtain ⟨m, hm, _, hmle⟩ :=
    finite_positive_lower_bound s (fun p : K => areaL2 u (Metric.ball (p : S) r2))
      (fun p _ => hposSmall p)
  let M : ℝ := 1 + ∑ p ∈ s, areaL2 u (Metric.ball (p : S) R')
  have hMsum : 0 ≤ ∑ p ∈ s, areaL2 u (Metric.ball (p : S) R') :=
    Finset.sum_nonneg (fun p _ => growth_areaL2_nonneg u _)
  have hMpos : 0 < M := by dsimp [M]; linarith
  have hMle : ∀ p ∈ s, areaL2 u (Metric.ball (p : S) R') ≤ M := by
    intro p hp
    have hsingle : areaL2 u (Metric.ball (p : S) R') ≤
        ∑ q ∈ s, areaL2 u (Metric.ball (q : S) R') :=
      Finset.single_le_sum (f := fun q : K => areaL2 u (Metric.ball (q : S) R'))
        (fun q _ => growth_areaL2_nonneg u _) hp
    dsimp [M]
    linarith
  have hpoint : ∀ x ∈ K,
      0 < areaL2 u (Metric.ball x r) ∧
        Real.log (areaL2 u (Metric.ball x R) / areaL2 u (Metric.ball x r)) ≤
          Real.log (M / m) := by
    intro x hx
    rcases Set.mem_iUnion.mp (hs hx) with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨hps, hxp⟩
    have hdxp : dist x (p : S) < r2 := Metric.mem_ball.mp hxp
    have hsubSmall : Metric.ball (p : S) r2 ⊆ Metric.ball x r := by
      intro y hy
      have hdy : dist y (p : S) < r2 := Metric.mem_ball.mp hy
      have htri : dist y x ≤ dist y (p : S) + dist (p : S) x := dist_triangle y (p : S) x
      rw [Metric.mem_ball]
      have hdpx : dist (p : S) x < r2 := by rwa [dist_comm]
      have hrr : r2 + r2 = r := by dsimp [r, r2]; field_simp; ring
      linarith
    have hsubBig : Metric.ball x R ⊆ Metric.ball (p : S) R' := by
      intro y hy
      have hdy : dist y x < R := Metric.mem_ball.mp hy
      have htri : dist y (p : S) ≤ dist y x + dist x (p : S) := dist_triangle y x (p : S)
      rw [Metric.mem_ball]
      dsimp [R']
      linarith
    have hsubMid : Metric.ball x r ⊆ Metric.ball x R :=
      Metric.ball_subset_ball hr_le_R
    have hintR : IntegrableOn (fun y => u y ^ 2) (Metric.ball x R) μH[2] :=
      (hintBig p).mono_set hsubBig
    have hintr : IntegrableOn (fun y => u y ^ 2) (Metric.ball x r) μH[2] :=
      hintR.mono_set hsubMid
    have hden_ge_p : areaL2 u (Metric.ball (p : S) r2) ≤ areaL2 u (Metric.ball x r) :=
      areaL2_mono_of_integrable u _ _ hsubSmall hintr
    have hden_ge_m : m ≤ areaL2 u (Metric.ball x r) := (hmle p hps).trans hden_ge_p
    have hden_pos : 0 < areaL2 u (Metric.ball x r) := lt_of_lt_of_le hm hden_ge_m
    have hnum_ge_den : areaL2 u (Metric.ball x r) ≤ areaL2 u (Metric.ball x R) :=
      areaL2_mono_of_integrable u _ _ hsubMid hintR
    have hnum_pos : 0 < areaL2 u (Metric.ball x R) := lt_of_lt_of_le hden_pos hnum_ge_den
    have hnum_le_M : areaL2 u (Metric.ball x R) ≤ M :=
      (areaL2_mono_of_integrable u _ _ hsubBig (hintBig p)).trans (hMle p hps)
    have hratio : areaL2 u (Metric.ball x R) / areaL2 u (Metric.ball x r) ≤ M / m := by
      calc
        areaL2 u (Metric.ball x R) / areaL2 u (Metric.ball x r)
            ≤ M / areaL2 u (Metric.ball x r) :=
          div_le_div_of_nonneg_right hnum_le_M hden_pos.le
        _ ≤ M / m :=
          div_le_div_of_nonneg_left hMpos.le hm hden_ge_m
    exact ⟨hden_pos, Real.log_le_log (div_pos hnum_pos hden_pos) hratio⟩
  refine ⟨fun x hx => (hpoint x hx).1, ⟨Real.log (M / m), ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hpoint x hx).2

/-- Theorem 1.2(b). `S` is the interior of the surface, and `V₀`, `V₁` are any bounds for `|V|`
and `|∇V|` on `U`. For every nonzero smooth solution `u` on `U`, the denominator `L²` norms on `K`
are positive, the set of logarithmic growths on `K` is bounded above, and the nodal length on `K`
is bounded using its supremum. -/
theorem growth_bound (K U : Set S) (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U)
    (hU : IsOpen U) (hUc : IsConnected U) (hUcl : IsCompact (closure U)) :
    ∃ Λ ℓs : ℝ, 1 ≤ Λ ∧ 0 < ℓs ∧ ℓs ≤ 1 ∧ ∀ ℓ₀ : ℝ, 0 < ℓ₀ → ℓ₀ ≤ ℓs →
      (∀ x ∈ K, IsCompact (closure (Metric.ball x (Λ * 1000 * ℓ₀))) ∧
        closure (Metric.ball x (Λ * 1000 * ℓ₀)) ⊆ U) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (V : S → ℝ) (V₀ V₁ : ℝ) (u : S → ℝ),
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V U → (∀ x ∈ U, |V x| ≤ V₀) →
        (∀ x ∈ U, ∀ w : TangentSpace 𝓘(ℝ, Plane) x,
          |directional U V x w| ≤ V₁ * ‖w‖) →
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U →
        (∀ x ∈ U, -laplaceBeltrami u x + V x * u x = lam * u x) → (∃ x ∈ U, u x ≠ 0) →
        (∀ x ∈ K, 0 < areaL2 u (Metric.ball x (ℓ₀ / Λ))) ∧
        BddAbove ((fun x => Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ₀)) /
          areaL2 u (Metric.ball x (ℓ₀ / Λ)))) '' K) ∧
        letI : MeasurableSpace S := borel S
        letI : BorelSpace S := ⟨rfl⟩
        μH[1] {x | x ∈ K ∧ u x = 0} ≤
          ENNReal.ofReal (C * (Real.sqrt (|lam| + 1 + V₀ + V₁) +
            sSup ((fun x => Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ₀)) /
              areaL2 u (Metric.ball x (ℓ₀ / Λ)))) '' K))) := by
  classical
  obtain ⟨Λ, δ, D, hΛ, hδ, hδ1, hD, hdata⟩ := uniform_local_data K hK
  obtain ⟨d, hd, hbuffer⟩ := compact_buffer K U hK hKU hU
  have hΛpos : 0 < Λ := by linarith
  have hdenpos : 0 < 2 * Λ * 1000 := by positivity
  refine ⟨Λ, min δ (d / (2 * Λ * 1000)), hΛ,
    lt_min hδ (div_pos hd hdenpos), (min_le_left _ _).trans hδ1, ?_⟩
  intro ℓ₀ hℓ₀ hℓ₀s
  have hℓ₀δ : ℓ₀ ≤ δ := hℓ₀s.trans (min_le_left _ _)
  have hℓ₀1 : ℓ₀ ≤ 1 := hℓ₀δ.trans hδ1
  have h2R : 2 * Λ * 1000 * ℓ₀ ≤ d := by
    have h := (le_div_iff₀ hdenpos).mp (hℓ₀s.trans (min_le_right _ _))
    nlinarith
  have hR : Λ * 1000 * ℓ₀ ≤ d := by nlinarith
  have hballs : ∀ x ∈ K,
      IsCompact (closure (Metric.ball x (Λ * 1000 * ℓ₀))) ∧
        closure (Metric.ball x (Λ * 1000 * ℓ₀)) ⊆ U := by
    intro x hx
    apply compact_closure_ball hUcl
    exact (Metric.closedBall_subset_closedBall hR).trans (hbuffer x hx)
  refine ⟨hballs, ?_⟩
  have hsmallpos : 0 < ℓ₀ / Λ := div_pos hℓ₀ hΛpos
  have hcover : K ⊆ ⋃ p : K, Metric.ball (p : S) (ℓ₀ / Λ) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hsmallpos⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun p : K => Metric.ball (p : S) (ℓ₀ / Λ))
    (fun _ => Metric.isOpen_ball) hcover
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    rcases Set.mem_iUnion.mp (ht hx) with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨hpt, _⟩
    exact ⟨p, hpt⟩
  have htcardpos : 0 < (t.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr htne)
  refine ⟨(t.card : ℝ) * (2 * D), by positivity, ?_⟩
  intro lam V V₀ V₁ u hV hV₀ hV₁ hu heq hne
  obtain ⟨hpos_all, hBdd⟩ :=
    uniform_log_growth_bound K U hK hU hUc hUcl Λ ℓ₀ d hΛ hℓ₀ hbuffer h2R
      lam V u hV hu heq hne
  refine ⟨hpos_all, hBdd, ?_⟩
  let B : ℝ := sSup ((fun x => Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ₀)) /
    areaL2 u (Metric.ball x (ℓ₀ / Λ)))) '' K)
  have hgrowth : ∀ x ∈ K, Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ₀)) /
      areaL2 u (Metric.ball x (ℓ₀ / Λ))) ≤ B := fun x hx => le_csSup hBdd ⟨x, hx, rfl⟩
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hpoint : ∀ x ∈ K, 0 ≤ B ∧
      μH[1] {y | y ∈ Metric.ball x (ℓ₀ / Λ) ∧ u y = 0} ≤
        ENNReal.ofReal (2 * D * (Real.sqrt (|lam| + 1 + V₀ + V₁) + B)) := by
    intro x hx
    obtain ⟨x₀, L, r, c, hL, hLΛ, hδr, hc, hcD, hxx₀, hlocal⟩ := hdata x hx
    exact local_to_uniform_ball U hU hUc Λ ℓ₀ D x x₀ L r c
      hΛ hℓ₀ hℓ₀1 hD hL hLΛ (hℓ₀δ.trans hδr) hc hcD hxx₀ hlocal
      (hballs x hx).1 (hballs x hx).2
      lam V V₀ V₁ u B hV hV₀ hV₁ hu heq hne (hgrowth x hx)
  obtain ⟨p, hp⟩ := hKne
  have hB : 0 ≤ B := (hpoint p hp).1
  have hT : 0 ≤ 2 * D * (Real.sqrt (|lam| + 1 + V₀ + V₁) + B) :=
    mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) hB)
  have hZcover : {x | x ∈ K ∧ u x = 0} ⊆
      ⋃ p ∈ t, {y | y ∈ Metric.ball (p : S) (ℓ₀ / Λ) ∧ u y = 0} := by
    intro x hx
    rcases Set.mem_iUnion.mp (ht hx.1) with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨hpt, hxp⟩
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hpt, ⟨hxp, hx.2⟩⟩⟩
  have hfin := finite_measure_cover (μH[1] : Measure S) t
    (fun p : K => {y | y ∈ Metric.ball (p : S) (ℓ₀ / Λ) ∧ u y = 0})
    {x | x ∈ K ∧ u x = 0}
    (2 * D * (Real.sqrt (|lam| + 1 + V₀ + V₁) + B))
    hT hZcover (fun p _ => (hpoint (p : S) p.property).2)
  have hmul : (t.card : ℝ) * (2 * D) * (Real.sqrt (|lam| + 1 + V₀ + V₁) + B) =
      (t.card : ℝ) * (2 * D * (Real.sqrt (|lam| + 1 + V₀ + V₁) + B)) := by ring
  rw [← hmul] at hfin
  exact hfin

end YauNodal.Surface
