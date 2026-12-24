-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.BoundaryLength
public import YauNodal.Surface.SpectralGapThm

/-!
# The upper bound for all boundary conditions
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

private lemma nodalLength_mono_aux {A B : Set S} {u : S → ℝ} (hAB : A ⊆ B) :
    nodalLength A u ≤ nodalLength B u := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  change μH[1] {x | x ∈ interior A ∧ u x = 0} ≤
    μH[1] {x | x ∈ interior B ∧ u x = 0}
  apply measure_mono
  rintro x ⟨hx, hux⟩
  exact ⟨interior_mono hAB hx, hux⟩

private lemma areaL2_mono_aux {A B : Set S} {u : S → ℝ}
    (hAB : A ⊆ B) (hB : 0 < areaL2 u B) :
    areaL2 u A ≤ areaL2 u B := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hint : IntegrableOn (fun x => u x ^ 2) B μH[2] := by
    by_contra hn
    have hz : (∫ x in B, u x ^ 2 ∂μH[2]) = 0 := integral_undef hn
    have hz' : areaL2 u B = 0 := by
      change Real.sqrt (∫ x in B, u x ^ 2 ∂μH[2]) = 0
      rw [hz, Real.sqrt_zero]
    exact (ne_of_gt hB) hz'
  change Real.sqrt (∫ x in A, u x ^ 2 ∂μH[2]) ≤
    Real.sqrt (∫ x in B, u x ^ 2 ∂μH[2])
  apply Real.sqrt_le_sqrt
  first
  | exact setIntegral_mono_set hint
      (Filter.Eventually.of_forall (fun x => sq_nonneg (u x)))
      (Filter.Eventually.of_forall (fun x hx => hAB hx))
  | exact setIntegral_mono_set hint
      (Filter.Eventually.of_forall (fun x => sq_nonneg (u x))) hAB
  | exact setIntegral_mono_set hint (fun x hx => sq_nonneg (u x)) hAB

private lemma eigen_sqrt_bound_aux (ev L : ℝ) (hL : 0 ≤ L) (hev : -L ≤ ev) :
    1 + Real.sqrt |ev| ≤
      (2 + Real.sqrt L) * (1 + Real.sqrt (max ev 0)) := by
  have habs : |ev| ≤ max ev 0 + L := by
    apply abs_le.mpr
    constructor
    · linarith [le_max_right ev 0]
    · linarith [le_max_left ev 0]
  have hprod :
      0 ≤ Real.sqrt (max ev 0) * Real.sqrt L :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs :
      Real.sqrt |ev| ≤ Real.sqrt (max ev 0) + Real.sqrt L := by
    nlinarith [Real.sqrt_nonneg |ev|, Real.sqrt_nonneg (max ev 0),
      Real.sqrt_nonneg L, Real.sq_sqrt (abs_nonneg ev),
      Real.sq_sqrt (le_max_right ev 0), Real.sq_sqrt hL]
  nlinarith [Real.sqrt_nonneg (max ev 0), Real.sqrt_nonneg L]

private lemma log_div_le_of_growth_aux {a b T : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hT : 0 ≤ T)
    (h : a ≤ Real.exp T * b) :
    Real.log (a / b) ≤ T := by
  by_cases ha0 : a = 0
  · simpa only [ha0, zero_div, Real.log_zero] using hT
  · have ha' : 0 < a := by
      by_contra hn
      exact ha0 (le_antisymm (le_of_not_gt hn) ha)
    have hr : a / b ≤ Real.exp T := (div_le_iff₀ hb).mpr h
    have hh := Real.log_le_log (div_pos ha' hb) hr
    simpa only [Real.log_exp] using hh

private lemma interior_neighborhood_bound (M : Set S) (hM : IsC11Domain M)
    (V : S → ℝ) (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M)
    (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M))
    (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M))
    (x : S) (hx : x ∈ interior M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (lam : ℝ) (α : S → ENNReal) (u : S → ℝ),
        ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ lam u →
          nodalLength (M ∩ Metric.ball x ε) u ≤
            ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  obtain ⟨Λ, ℓs, hΛ, hℓs, hℓs1, hlocal⟩ := local_length x
  obtain ⟨V₀, V₁, hV₀, hV₁, hpot, hgrad⟩ :=
    potential_bounds M hM.isCompact V hV
  obtain ⟨A, hA, hlength⟩ := hlocal V₀ V₁ hV₀ hV₁
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨r, hr, hrM⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let ℓ : ℝ := min ℓs (r / Λ)
  have hℓ : 0 < ℓ := by
    dsimp [ℓ]
    exact lt_min hℓs (div_pos hr hΛ0)
  have hℓle : ℓ ≤ ℓs := min_le_left _ _
  have hℓr : ℓ ≤ r / Λ := min_le_right _ _
  have hΛℓ : Λ * ℓ ≤ r := by
    have hh := (le_div_iff₀ hΛ0).mp hℓr
    nlinarith
  have hbigInt : Metric.ball x (Λ * ℓ) ⊆ interior M :=
    (Metric.ball_subset_ball hΛℓ).trans hrM
  have hbigM : Metric.ball x (Λ * ℓ) ⊆ M :=
    hbigInt.trans interior_subset
  have hsmallrad : ℓ / Λ ≤ Λ * ℓ := by
    calc
      ℓ / Λ ≤ ℓ := div_le_self hℓ.le hΛ
      _ ≤ Λ * ℓ := by nlinarith
  have hsmallM : Metric.ball x (ℓ / Λ) ⊆ M :=
    (Metric.ball_subset_ball hsmallrad).trans hbigM
  have hρ : 0 < ℓ / Λ := div_pos hℓ hΛ0
  obtain ⟨G, hG, hgrowth⟩ :=
    global_growth M hM V hV σ τ hσ hσ0 hτ (ℓ / Λ) hρ
  obtain ⟨L, hL, hlower⟩ :=
    eigenvalue_lower M hM V hV σ τ hσ hσ0 hτ
  refine ⟨A * (ℓ ^ 2 * (2 + Real.sqrt L) + ℓ * (1 + G)),
    ℓ / Λ, by positivity, hρ, ?_⟩
  intro lam α u hα hu
  let κ : ℝ := 1 + Real.sqrt (max lam 0)
  have hκ : 1 ≤ κ := by
    dsimp [κ]
    linarith [Real.sqrt_nonneg (max lam 0)]
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨hmass, hgrowthu⟩ := hgrowth lam α u hα hu
  have hgrowthx := hgrowthu x (interior_subset hx)
  rw [Set.inter_eq_left.mpr hsmallM] at hgrowthx
  change areaL2 u M ≤
    Real.exp (G * κ) * areaL2 u (Metric.ball x (ℓ / Λ)) at hgrowthx
  have hsmallpos : 0 < areaL2 u (Metric.ball x (ℓ / Λ)) := by
    by_contra hn
    have hnonpos :
        Real.exp (G * κ) * areaL2 u (Metric.ball x (ℓ / Λ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_of_not_gt hn)
    exact (not_le_of_gt hmass) (hgrowthx.trans hnonpos)
  have hbigmass : areaL2 u (Metric.ball x (Λ * ℓ)) ≤ areaL2 u M :=
    areaL2_mono_aux hbigM hmass
  have hbig_nonneg : 0 ≤ areaL2 u (Metric.ball x (Λ * ℓ)) := by
    unfold areaL2
    exact Real.sqrt_nonneg _
  have hlog :
      Real.log
        (areaL2 u (Metric.ball x (Λ * ℓ)) /
          areaL2 u (Metric.ball x (ℓ / Λ))) ≤ G * κ :=
    log_div_le_of_growth_aux hbig_nonneg hsmallpos
      (mul_nonneg hG.le hκ0) (hbigmass.trans hgrowthx)
  have hcont : ContinuousOn (fun y => |u y|) M :=
    hu.contMDiffOn.continuousOn.abs
  obtain ⟨B, hB⟩ := (hM.isCompact.image_of_continuousOn hcont).bddAbove
  have hb : ∃ B : ℝ, ∀ y ∈ Metric.ball x (Λ * ℓ), |u y| ≤ B := by
    refine ⟨B, ?_⟩
    intro y hy
    exact hB ⟨y, hbigM hy, rfl⟩
  have hlen :=
    hlength x (Metric.mem_ball_self hℓs) ℓ hℓ hℓle lam V u
      (hV.mono hbigM)
      (fun y hy => hpot y (hbigM hy))
      (hgrad (Metric.ball x (Λ * ℓ)) Metric.isOpen_ball hbigM)
      (hu.smooth.mono hbigInt)
      (fun y hy => hu.equation y (hbigInt hy))
      hb hsmallpos
  have hsqrt :
      1 + Real.sqrt |lam| ≤ (2 + Real.sqrt L) * κ :=
    eigen_sqrt_bound_aux lam L hL (hlower lam α u hα hu)
  have hlog' :
      1 + Real.log
        (areaL2 u (Metric.ball x (Λ * ℓ)) /
          areaL2 u (Metric.ball x (ℓ / Λ))) ≤ (1 + G) * κ := by
    nlinarith
  have hscalar :
      A * (ℓ ^ 2 * (1 + Real.sqrt |lam|) +
        ℓ * (1 + Real.log
          (areaL2 u (Metric.ball x (Λ * ℓ)) /
            areaL2 u (Metric.ball x (ℓ / Λ))))) ≤
        (A * (ℓ ^ 2 * (2 + Real.sqrt L) + ℓ * (1 + G))) * κ := by
    have hs := mul_le_mul_of_nonneg_left hsqrt (sq_nonneg ℓ)
    have hl := mul_le_mul_of_nonneg_left hlog' hℓ.le
    calc
      _ ≤ A * (ℓ ^ 2 * ((2 + Real.sqrt L) * κ) +
          ℓ * ((1 + G) * κ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hs hl) hA.le
      _ = _ := by ring
  calc
    nodalLength (M ∩ Metric.ball x (ℓ / Λ)) u ≤
        μH[1] {y | y ∈ Metric.ball x (ℓ / Λ) ∧ u y = 0} := by
      change μH[1] {y | y ∈ interior (M ∩ Metric.ball x (ℓ / Λ)) ∧ u y = 0} ≤
        μH[1] {y | y ∈ Metric.ball x (ℓ / Λ) ∧ u y = 0}
      apply measure_mono
      rintro y ⟨hy, huy⟩
      exact ⟨(interior_subset hy).2, huy⟩
    _ ≤ ENNReal.ofReal
        (A * (ℓ ^ 2 * (1 + Real.sqrt |lam|) +
          ℓ * (1 + Real.log
            (areaL2 u (Metric.ball x (Λ * ℓ)) /
              areaL2 u (Metric.ball x (ℓ / Λ)))))) := hlen
    _ ≤ ENNReal.ofReal
        ((A * (ℓ ^ 2 * (2 + Real.sqrt L) + ℓ * (1 + G))) * κ) :=
      ENNReal.ofReal_le_ofReal hscalar

/-- The common theorem behind 1.3 and 1.4: a smooth potential `V`, a positive Lipschitz weight `σ`
and a Lipschitz function `τ` of any sign on the boundary, one constant for all `λ` and all
`α ∈ [0, ∞]` that are constant on each boundary component. -/
theorem main_bound (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) := by
  classical
  have hloc : ∀ x : M, ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (lam : ℝ) (α : S → ENNReal) (u : S → ℝ),
        ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ lam u →
          nodalLength (M ∩ Metric.ball (x : S) ε) u ≤
            ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) := by
    rintro ⟨x, hx⟩
    by_cases hi : x ∈ interior M
    · exact interior_neighborhood_bound M hM V hV σ τ hσ hσ0 hτ x hi
    · have hf : x ∈ frontier M := ⟨subset_closure hx, hi⟩
      obtain ⟨C, ε, hC, hε, hb⟩ :=
        boundary_length M hM V hV σ τ hσ hσ0 hτ x hf
      refine ⟨C, ε, hC, hε, ?_⟩
      intro lam α u hα hu
      have hsub : M ∩ Metric.ball x ε ⊆ M ∩ Metric.closedBall x ε := by
        intro y hy
        exact ⟨hy.1, Metric.ball_subset_closedBall hy.2⟩
      exact (nodalLength_mono_aux (u := u) hsub).trans (hb lam α u hα hu)
  choose C ε hC hε hlocal using hloc
  have hcover : M ⊆ ⋃ x : M, Metric.ball (x : S) (ε x) := by
    intro x hx
    exact Set.mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (hε ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hM.isCompact.elim_finite_subcover
    (fun x : M => Metric.ball (x : S) (ε x))
    (fun _ => Metric.isOpen_ball) hcover
  have hsum : 0 ≤ ∑ x ∈ t, C x :=
    Finset.sum_nonneg fun x _ => (hC x).le
  refine ⟨(∑ x ∈ t, C x) + 1, by linarith, ?_⟩
  intro lam α u hα hu
  let κ : ℝ := 1 + Real.sqrt (max lam 0)
  have hκ : 0 ≤ κ := by
    dsimp [κ]
    positivity
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  let Z : M → Set S := fun x =>
    {y | y ∈ interior (M ∩ Metric.ball (x : S) (ε x)) ∧ u y = 0}
  have hZ : {y | y ∈ interior M ∧ u y = 0} ⊆ ⋃ x ∈ t, Z x := by
    rintro y ⟨hy, huy⟩
    rcases Set.mem_iUnion.mp (ht (interior_subset hy)) with ⟨x, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hxt, hyball⟩
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxt, ?_⟩⟩
    change y ∈ interior (M ∩ Metric.ball (x : S) (ε x)) ∧ u y = 0
    refine ⟨?_, huy⟩
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact ⟨hy, hyball⟩
  calc
    nodalLength M u = μH[1] {y | y ∈ interior M ∧ u y = 0} := rfl
    _ ≤ μH[1] (⋃ x ∈ t, Z x) := measure_mono hZ
    _ ≤ ∑ x ∈ t, μH[1] (Z x) := measure_biUnion_finset_le t Z
    _ ≤ ∑ x ∈ t, ENNReal.ofReal (C x * κ) := by
      apply Finset.sum_le_sum
      intro x hx
      change nodalLength (M ∩ Metric.ball (x : S) (ε x)) u ≤
        ENNReal.ofReal (C x * κ)
      exact hlocal x lam α u hα hu
    _ = ENNReal.ofReal ((∑ x ∈ t, C x) * κ) := by
      rw [Finset.sum_mul]
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro x hx
      exact mul_nonneg (hC x).le hκ
    _ ≤ ENNReal.ofReal (((∑ x ∈ t, C x) + 1) * κ) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith

/-- Theorem 1.3. -/
theorem main_bound_pos (M : Set S) (hM : IsC11Domain M) (σ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam → ∀ (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M 0 α σ 0 lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * Real.sqrt lam) := by
  classical
  have hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ (0 : S → ℝ) M :=
    contMDiffOn_const
  have hτ : ∃ L, LipschitzOnWith L (0 : S → ℝ) (frontier M) := by
    refine ⟨0, ?_⟩
    intro x hx y hy
    simp
  obtain ⟨C, hC, hbound⟩ :=
    main_bound M hM (0 : S → ℝ) hV σ 0 hσ hσ0 hτ
  obtain ⟨c, hc, hgap⟩ := spectral_gap M hM σ hσ hσ0
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine ⟨C * (1 / Real.sqrt c + 1), mul_pos hC (by positivity), ?_⟩
  intro lam hlam α u hα hu
  by_cases hz : ∃ x ∈ interior M, u x = 0
  · have hclam : c ≤ lam := hgap lam hlam α u hα hu hz
    have hone : (1 : ℝ) ≤ Real.sqrt lam / Real.sqrt c := by
      apply (le_div_iff₀ hsc).mpr
      simpa using Real.sqrt_le_sqrt hclam
    have hlinear :
        1 + Real.sqrt lam ≤ (1 / Real.sqrt c + 1) * Real.sqrt lam := by
      calc
        1 + Real.sqrt lam ≤ Real.sqrt lam / Real.sqrt c + Real.sqrt lam := by
          linarith
        _ = (1 / Real.sqrt c + 1) * Real.sqrt lam := by ring
    calc
      nodalLength M u ≤ ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) :=
        hbound lam α u hα hu
      _ ≤ ENNReal.ofReal ((C * (1 / Real.sqrt c + 1)) * Real.sqrt lam) := by
        apply ENNReal.ofReal_le_ofReal
        rw [max_eq_left hlam.le]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hlinear hC.le
  · have hzero : {x | x ∈ interior M ∧ u x = 0} = (∅ : Set S) := by
      ext x
      constructor
      · rintro ⟨hx, hux⟩
        exact (hz ⟨x, hx, hux⟩).elim
      · intro hx
        cases hx
    simp [nodalLength, hzero]

end YauNodal.Surface
