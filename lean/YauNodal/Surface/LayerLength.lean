-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.BallInside
public import YauNodal.Surface.LocalLength
public import YauNodal.Surface.EigenLower
public import YauNodal.Surface.PotentialBounds
public import YauNodal.Boundary.PlanarArea
public import YauNodal.Surface.ChartMeasure

/-!
# The length in one layer above an interval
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

open YauNodal.Boundary (HalfModel)

private def layerSet (x₁ ℓ : ℝ) (J : ℕ) : Set E2 :=
  {z | |z 0 - x₁| ≤ ℓ / 2 ∧ ℓ / (J : ℝ) ≤ z 1 ∧ z 1 ≤ ℓ}

private lemma layer_covering (J : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∀ x₁ ℓ : ℝ, 0 < ℓ →
      ∃ t : Finset E2, t.card ≤ n ∧
        (∀ p ∈ t, p ∈ layerSet x₁ ℓ J) ∧
        ∀ z ∈ layerSet x₁ ℓ J, ∃ p ∈ t, ‖z - p‖ < δ * ℓ := by
  classical
  let T : Set E2 :=
    Set.Icc (![-(1 / 2 : ℝ), 1 / (J : ℝ)] : E2) ![(1 / 2 : ℝ), 1]
  have hT : IsCompact T := isCompact_Icc
  obtain ⟨t, ht⟩ := hT.elim_finite_subcover
    (fun a : T => Metric.ball (a : E2) δ)
    (fun _ => Metric.isOpen_ball)
    (by
      intro a ha
      exact mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self hδ⟩)
  refine ⟨t.card + 1, Nat.succ_pos _, ?_⟩
  intro x₁ ℓ hℓ
  let f : T → E2 := fun a => ![x₁ + ℓ * (a : E2) 0, ℓ * (a : E2) 1]
  refine ⟨t.image f, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (Nat.le_succ _)
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    have ha0l : -(1 / 2 : ℝ) ≤ (a : E2) 0 := a.property.1 0
    have ha0u : (a : E2) 0 ≤ (1 / 2 : ℝ) := a.property.2 0
    have ha1l : 1 / (J : ℝ) ≤ (a : E2) 1 := a.property.1 1
    have ha1u : (a : E2) 1 ≤ 1 := a.property.2 1
    change |x₁ + ℓ * (a : E2) 0 - x₁| ≤ ℓ / 2 ∧
      ℓ / (J : ℝ) ≤ ℓ * (a : E2) 1 ∧ ℓ * (a : E2) 1 ≤ ℓ
    refine ⟨?_, ?_, ?_⟩
    · apply abs_le.mpr
      constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left ha0l hℓ.le,
          mul_le_mul_of_nonneg_left ha0u hℓ.le]
    · calc
        ℓ / (J : ℝ) = ℓ * (1 / (J : ℝ)) := by ring
        _ ≤ ℓ * (a : E2) 1 := mul_le_mul_of_nonneg_left ha1l hℓ.le
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left ha1u hℓ.le
  · intro z hz
    have hzx := hz.1
    have hzs := hz.2.1
    have hzt := hz.2.2
    let a : E2 := ![(z 0 - x₁) / ℓ, z 1 / ℓ]
    have ha : a ∈ T := by
      constructor
      · intro i
        fin_cases i
        · change -(1 / 2 : ℝ) ≤ (z 0 - x₁) / ℓ
          apply (le_div_iff₀ hℓ).2
          have h := (abs_le.mp hzx).1
          linarith
        · change 1 / (J : ℝ) ≤ z 1 / ℓ
          apply (le_div_iff₀ hℓ).2
          calc
            1 / (J : ℝ) * ℓ = ℓ / (J : ℝ) := by ring
            _ ≤ z 1 := hzs
      · intro i
        fin_cases i
        · change (z 0 - x₁) / ℓ ≤ (1 / 2 : ℝ)
          apply (div_le_iff₀ hℓ).2
          have h := (abs_le.mp hzx).2
          linarith
        · change z 1 / ℓ ≤ 1
          apply (div_le_iff₀ hℓ).2
          simpa only [one_mul] using hzt
    have hacover : a ∈ ⋃ b ∈ t, Metric.ball (b : E2) δ := ht ha
    obtain ⟨b, hb⟩ := mem_iUnion.mp hacover
    obtain ⟨hbt, hab⟩ := mem_iUnion.mp hb
    have hab' : ‖a - (b : E2)‖ < δ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hab
    refine ⟨f b, Finset.mem_image.mpr ⟨b, hbt, rfl⟩, ?_⟩
    have hsub : z - f b = ℓ • (a - (b : E2)) := by
      ext i
      fin_cases i <;> dsimp [f, a] <;> field_simp [ne_of_gt hℓ] <;> ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
    calc
      ℓ * ‖a - (b : E2)‖ < ℓ * δ := mul_lt_mul_of_pos_left hab' hℓ
      _ = δ * ℓ := mul_comm _ _

private lemma layer_frequency {Λ₀ ev : ℝ} (hΛ₀ : 0 ≤ Λ₀) (hev : -Λ₀ ≤ ev) :
    1 + Real.sqrt |ev| ≤
      (1 + Real.sqrt Λ₀) * (1 + Real.sqrt (max ev 0)) := by
  have habs : |ev| ≤ max ev 0 + Λ₀ := by
    rcases le_total 0 ev with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      linarith
    · rw [abs_of_nonpos h, max_eq_right h]
      linarith
  have hroot :
      Real.sqrt |ev| ≤ Real.sqrt (max ev 0) + Real.sqrt Λ₀ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (abs_nonneg ev)]
    nlinarith [Real.sq_sqrt (le_max_right ev 0), Real.sq_sqrt hΛ₀,
      mul_nonneg (Real.sqrt_nonneg (max ev 0)) (Real.sqrt_nonneg Λ₀)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg Λ₀) (Real.sqrt_nonneg (max ev 0))]

private lemma layer_one_ball_bound
    {C E D η ℓ κ N f g : ℝ}
    (hC : 0 < C) (hE : 0 < E) (hD : 0 < D)
    (hη : 0 < η) (hη1 : η ≤ 1) (hℓ : 0 < ℓ)
    (hκ : 0 ≤ κ) (hN : 0 ≤ N)
    (hf : f ≤ E * κ) (hg : g ≤ D * (1 + ℓ * κ + N)) :
    C * ((η * ℓ) ^ 2 * f + (η * ℓ) * (1 + g)) ≤
      (C * (E + D + 1)) * (ℓ ^ 2 * κ + ℓ * (1 + N)) := by
  have ha0 : 0 ≤ η * ℓ := (mul_pos hη hℓ).le
  have haℓ : η * ℓ ≤ ℓ := by
    calc
      η * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hη1 hℓ.le
      _ = ℓ := one_mul _
  have hsq : (η * ℓ) ^ 2 ≤ ℓ ^ 2 :=
    (sq_le_sq₀ ha0 hℓ.le).2 haℓ
  have hfirst : (η * ℓ) ^ 2 * f ≤ E * (ℓ ^ 2 * κ) := by
    calc
      (η * ℓ) ^ 2 * f ≤ (η * ℓ) ^ 2 * (E * κ) :=
        mul_le_mul_of_nonneg_left hf (sq_nonneg _)
      _ ≤ ℓ ^ 2 * (E * κ) :=
        mul_le_mul_of_nonneg_right hsq (mul_nonneg hE.le hκ)
      _ = E * (ℓ ^ 2 * κ) := by ring
  have hsecond :
      (η * ℓ) * (1 + g) ≤
        D * (ℓ ^ 2 * κ) + (D + 1) * (ℓ * (1 + N)) := by
    calc
      (η * ℓ) * (1 + g) ≤ (η * ℓ) * (1 + D * (1 + ℓ * κ + N)) :=
        mul_le_mul_of_nonneg_left (by linarith) ha0
      _ ≤ ℓ * (1 + D * (1 + ℓ * κ + N)) :=
        mul_le_mul_of_nonneg_right haℓ (by positivity)
      _ ≤ D * (ℓ ^ 2 * κ) + (D + 1) * (ℓ * (1 + N)) := by
        nlinarith [mul_nonneg hℓ.le hN]
  have hX : 0 ≤ ℓ ^ 2 * κ := mul_nonneg (sq_nonneg _) hκ
  have hY : 0 ≤ ℓ * (1 + N) := by positivity
  have hlast :
      E * (ℓ ^ 2 * κ) + (D * (ℓ ^ 2 * κ) + (D + 1) * (ℓ * (1 + N))) ≤
        (E + D + 1) * (ℓ ^ 2 * κ + ℓ * (1 + N)) := by
    nlinarith [mul_nonneg hE.le hY]
  calc
    C * ((η * ℓ) ^ 2 * f + (η * ℓ) * (1 + g)) ≤
        C * (E * (ℓ ^ 2 * κ) +
          (D * (ℓ ^ 2 * κ) + (D + 1) * (ℓ * (1 + N)))) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC.le
    _ ≤ C * ((E + D + 1) * (ℓ ^ 2 * κ + ℓ * (1 + N))) :=
      mul_le_mul_of_nonneg_left hlast hC.le
    _ = (C * (E + D + 1)) * (ℓ ^ 2 * κ + ℓ * (1 + N)) := by ring

private lemma layer_bounded {M : Set S} (hM : IsCompact M) {u : S → ℝ}
    (hu : ContinuousOn u M) :
    ∃ b : ℝ, ∀ y ∈ M, |u y| ≤ b := by
  have hc : IsCompact ((fun y => |u y|) '' M) :=
    hM.image_of_continuousOn hu.abs
  obtain ⟨b, hb⟩ := hc.bddAbove
  exact ⟨b, fun y hy => hb (mem_image_of_mem _ hy)⟩

private lemma layer_sum (Φ : E2 → S) (u : S → ℝ) (Q : Set E2)
    (t : Finset E2) (r L : ℝ)
    (hcover : ∀ z ∈ Q, ∃ p ∈ t, Φ z ∈ Metric.ball (Φ p) r)
    (hball : ∀ p ∈ t,
      letI : MeasurableSpace S := borel S
      letI : BorelSpace S := ⟨rfl⟩
      μH[1] {y | y ∈ Metric.ball (Φ p) r ∧ u y = 0} ≤ ENNReal.ofReal L) :
    letI : MeasurableSpace S := borel S
    letI : BorelSpace S := ⟨rfl⟩
    μH[1] (Φ '' {z | u (Φ z) = 0 ∧ z ∈ Q}) ≤
      ENNReal.ofReal ((t.card : ℝ) * L) := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hsub :
      Φ '' {z | u (Φ z) = 0 ∧ z ∈ Q} ⊆
        ⋃ p ∈ t, {y | y ∈ Metric.ball (Φ p) r ∧ u y = 0} := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨p, hp, hzp⟩ := hcover z hz.2
    exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hzp, hz.1⟩⟩
  calc
    μH[1] (Φ '' {z | u (Φ z) = 0 ∧ z ∈ Q}) ≤
        μH[1] (⋃ p ∈ t, {y | y ∈ Metric.ball (Φ p) r ∧ u y = 0}) :=
      measure_mono hsub
    _ ≤ ∑ p ∈ t, μH[1] {y | y ∈ Metric.ball (Φ p) r ∧ u y = 0} :=
      measure_biUnion_finset_le t _
    _ ≤ ∑ _p ∈ t, ENNReal.ofReal L :=
      Finset.sum_le_sum fun p hp => hball p hp
    _ = (t.card : ENNReal) * ENNReal.ofReal L := by
      simp [nsmul_eq_mul]
    _ = ENNReal.ofReal ((t.card : ℝ) * L) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp

/-- (a) The choice of the small numbers. -/
private lemma layer_choice {c ρ₀ r₀ K Kb R Λ ℓs : ℝ} {J : ℕ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hK : 1 ≤ K) (hKb : 1 ≤ Kb)
    (hR : 0 < R) (hΛ : 1 ≤ Λ) (hℓs : 0 < ℓs) (hJ : 2 ≤ J) :
    ∃ ℓm η : ℝ, 0 < ℓm ∧ 0 < η ∧ η ≤ 1 ∧ Λ * η * (J : ℝ) ≤ c ∧ 2 * K * Kb * Λ * η ≤ 1 ∧
      ℓm ≤ ρ₀ / 4 ∧ ℓm ≤ r₀ ∧ K * ℓm ≤ R / 8 ∧ Kb * ℓm ≤ ℓs / 4 := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKb0 : 0 < Kb := lt_of_lt_of_le zero_lt_one hKb
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (le_trans one_le_two hJ)
  have hJ0 : (0 : ℝ) < (J : ℝ) := lt_of_lt_of_le zero_lt_one hJ1
  have hKKb : 1 ≤ K * Kb := one_le_mul_of_one_le_of_one_le hK hKb
  have hKKbΛ : 1 ≤ K * Kb * Λ := one_le_mul_of_one_le_of_one_le hKKb hΛ
  have h1 : 2 * K * Kb * Λ * (c / (2 * K * Kb * Λ * (J : ℝ))) = c / (J : ℝ) := by
    field_simp
  have h2 : Λ * (c / (2 * K * Kb * Λ * (J : ℝ))) * (J : ℝ) = c / (2 * (K * Kb)) := by
    field_simp
  have hη : 0 < c / (2 * K * Kb * Λ * (J : ℝ)) := by positivity
  have h1' : 2 * K * Kb * Λ * (c / (2 * K * Kb * Λ * (J : ℝ))) ≤ 1 := by
    rw [h1]
    exact (div_le_one hJ0).mpr (hc1.trans hJ1)
  refine ⟨min (min (ρ₀ / 4) r₀) (min (R / (8 * K)) (ℓs / (4 * Kb))),
    c / (2 * K * Kb * Λ * (J : ℝ)), ?_, hη, ?_, ?_, h1', ?_, ?_, ?_, ?_⟩
  · exact lt_min (lt_min (by positivity) hr₀) (lt_min (by positivity) (by positivity))
  · nlinarith [mul_le_mul_of_nonneg_right hKKbΛ hη.le]
  · rw [h2]
    exact div_le_self hc.le (by linarith)
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · have h := mul_le_mul_of_nonneg_left
      ((min_le_right (min (ρ₀ / 4) r₀) (min (R / (8 * K)) (ℓs / (4 * Kb)))).trans
        (min_le_left _ _)) hK0.le
    refine h.trans (le_of_eq ?_)
    field_simp
  · have h := mul_le_mul_of_nonneg_left
      ((min_le_right (min (ρ₀ / 4) r₀) (min (R / (8 * K)) (ℓs / (4 * Kb)))).trans
        (min_le_right _ _)) hKb0.le
    refine h.trans (le_of_eq ?_)
    field_simp

private def upperBall (z : E2) (t : ℝ) : Set E2 := {w | 0 < w 1 ∧ ‖w - z‖ < t}

private lemma upperBall_closed_subset {R t : ℝ} {z : E2}
    (h0 : |z 0| + t < R) (h1 : z 1 + t < R) :
    Metric.closedBall z t ∩ {w | 0 ≤ w 1} ⊆ halfBox R := by
  intro w hw
  have hnorm : ‖w - z‖ ≤ t := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hw.1
  have hw1 : 0 ≤ w 1 := hw.2
  have hc0 : |w 0 - z 0| ≤ t := by
    have h := norm_le_pi_norm (w - z) (0 : Fin 2)
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h
    exact h.trans hnorm
  have hc1 : |w 1 - z 1| ≤ t := by
    have h := norm_le_pi_norm (w - z) (1 : Fin 2)
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h
    exact h.trans hnorm
  have ha := abs_le.mp hc0
  have hb := abs_le.mp hc1
  refine ⟨⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩, hw1⟩
  · linarith [ha.1, neg_abs_le (z 0)]
  · linarith [ha.2, le_abs_self (z 0)]
  · linarith [hb.2, (norm_nonneg (w - z)).trans hnorm]
  · linarith [hb.2]

/-- (b), (c) The integral of `u²` over the image of a half ball, against the planar integral. -/
private lemma layer_area_chart {M : Set S} (hM : IsCompact M)
    {V σ τ : S → ℝ} (B : BdryChart M V σ τ)
    (u : S → ℝ) (hu : ContinuousOn u M)
    {C₁ : ℝ} (m : HalfModel B.R B.lam B.Lam C₁)
    (hW : m.W = fun z => B.θ z * u (B.Φ z))
    {z : E2} {t : ℝ} (h0 : |z 0| + t < B.R) (h1 : z 1 + t < B.R) :
    letI : MeasurableSpace S := borel S
    letI : BorelSpace S := ⟨rfl⟩
    IntegrableOn (fun x => u x ^ 2) (B.Φ '' upperBall z t) μH[2] ∧
      ∫ x in B.Φ '' upperBall z t, u x ^ 2 ∂μH[2] ≤ B.K ^ 4 * m.area (z 0) (z 1) t ∧
      m.area (z 0) (z 1) t ≤ B.K ^ 4 * ∫ x in B.Φ '' upperBall z t, u x ^ 2 ∂μH[2] := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hBK : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  let T : Set E2 := Metric.closedBall z t ∩ {w | 0 ≤ w 1}
  have hTsub : T ⊆ halfBox B.R := upperBall_closed_subset h0 h1
  have hTcompact : IsCompact T :=
    (isCompact_closedBall z t).inter_right
      (isClosed_le continuous_const (continuous_apply (1 : Fin 2)))
  have hAT : upperBall z t ⊆ T := by
    intro w hw
    refine ⟨?_, hw.1.le⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hw.2.le
  have hAsub : upperBall z t ⊆ halfBox B.R := hAT.trans hTsub
  have hA : MeasurableSet (upperBall z t) := by
    change MeasurableSet ({w : E2 | 0 < w 1} ∩ {w : E2 | ‖w - z‖ < t})
    exact
      (isOpen_lt continuous_const (continuous_apply (1 : Fin 2))).measurableSet.inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hAv : volume (upperBall z t) < ⊤ := (measure_mono hAT).trans_lt hTcompact.measure_lt_top
  have himageM : B.Φ '' upperBall z t ⊆ M := by
    rintro p ⟨w, hw, rfl⟩
    exact interior_subset (B.inside w (hAsub hw) hw.1)
  obtain ⟨L, hL⟩ := hM.exists_bound_of_continuousOn hu
  obtain ⟨_, _, himage_int, hcoord_int, hcoord_surf, hsurf_coord⟩ :=
    area_compare B.Φ (upperBall z t) B.K B.K_one hA hAv
      (fun w hw w' hw' => B.bilip w (hAsub hw) w' (hAsub hw')) u (hu.mono himageM)
      ⟨L, fun p hp => by simpa only [Real.norm_eq_abs] using hL p (himageM hp)⟩
  have hW_int : IntegrableOn (fun w => m.W w ^ 2) (upperBall z t) :=
    (((m.cont_W.mono hTsub).pow 2).integrableOn_compact hTcompact).mono_set hAT
  have hvec : (![z 0, z 1] : E2) = z := by
    ext i
    fin_cases i <;> rfl
  have harea : (∫ w in upperBall z t, m.W w ^ 2) = m.area (z 0) (z 1) t := by
    unfold YauNodal.Boundary.HalfModel.area
    rw [hvec]
    rfl
  have hpoint : ∀ w ∈ upperBall z t,
      u (B.Φ w) ^ 2 ≤ B.K ^ 2 * m.W w ^ 2 ∧ m.W w ^ 2 ≤ B.K ^ 2 * u (B.Φ w) ^ 2 := by
    intro w hw
    have hfac := B.factor w (hAsub hw)
    have hθ0 : 0 ≤ B.θ w := (inv_nonneg.mpr hBK.le).trans hfac.1
    have hKθ : 1 ≤ B.K * B.θ w := by
      have hh := mul_le_mul_of_nonneg_left hfac.1 hBK.le
      simpa only [mul_inv_cancel₀ hBK.ne'] using hh
    have hKθsq : 1 ≤ (B.K * B.θ w) ^ 2 := one_le_pow₀ hKθ
    have hθsq : B.θ w ^ 2 ≤ B.K ^ 2 := pow_le_pow_left₀ hθ0 hfac.2 2
    have hwW : m.W w = B.θ w * u (B.Φ w) := congrFun hW w
    rw [hwW]
    constructor
    · calc
        u (B.Φ w) ^ 2 = 1 * u (B.Φ w) ^ 2 := (one_mul _).symm
        _ ≤ (B.K * B.θ w) ^ 2 * u (B.Φ w) ^ 2 :=
          mul_le_mul_of_nonneg_right hKθsq (sq_nonneg _)
        _ = B.K ^ 2 * (B.θ w * u (B.Φ w)) ^ 2 := by ring
    · calc
        (B.θ w * u (B.Φ w)) ^ 2 = B.θ w ^ 2 * u (B.Φ w) ^ 2 := by ring
        _ ≤ B.K ^ 2 * u (B.Φ w) ^ 2 := mul_le_mul_of_nonneg_right hθsq (sq_nonneg _)
  have hlow : (∫ w in upperBall z t, u (B.Φ w) ^ 2) ≤ B.K ^ 2 * m.area (z 0) (z 1) t := by
    rw [← harea, ← integral_const_mul]
    exact setIntegral_mono_on hcoord_int (hW_int.const_mul _) hA (fun w hw => (hpoint w hw).1)
  have hup : m.area (z 0) (z 1) t ≤ B.K ^ 2 * ∫ w in upperBall z t, u (B.Φ w) ^ 2 := by
    rw [← harea, ← integral_const_mul]
    exact setIntegral_mono_on hW_int (hcoord_int.const_mul _) hA (fun w hw => (hpoint w hw).2)
  refine ⟨himage_int, ?_, ?_⟩
  · refine (hsurf_coord.trans (mul_le_mul_of_nonneg_left hlow (sq_nonneg B.K))).trans
      (le_of_eq (by ring))
  · refine (hup.trans (mul_le_mul_of_nonneg_left hcoord_surf (sq_nonneg B.K))).trans
      (le_of_eq (by ring))

/-- (d) Some doublings of the radius. -/
private lemma layer_doublings {R lam Lam C₀ x₁ ℓ N x s : ℝ} (m : HalfModel R lam Lam C₀)
    (hidx : m.IndexLE x₁ ℓ N) (hx : |x - x₁| ≤ ℓ / 2) (hs : 0 ≤ s) (hsℓ : s ≤ ℓ)
    {r : ℝ} (hr : 0 < r) (q : ℕ) (hq : 2 ^ q * r ≤ ℓ) :
    Real.log (m.ht x s (2 ^ q * r)) - Real.log (m.ht x s r) ≤ (q : ℝ) * N := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hpos : 0 < 2 ^ q * r := by positivity
    have heq : (2 : ℝ) ^ (q + 1) * r = 2 * (2 ^ q * r) := by ring
    rw [heq] at hq ⊢
    have hq' : 2 ^ q * r ≤ ℓ := by linarith
    have h1 := ih hq'
    have h2 := hidx x s (2 ^ q * r) hx hs hsℓ hpos hq'
    push_cast
    linarith

/-- (e) The logarithm of the quotient. -/
private lemma layer_log {Kb K k ℓ N P Q a b Ho Hi ro ri : ℝ} {q : ℕ}
    (hKb : 1 ≤ Kb) (hK : 1 ≤ K) (hk : 0 ≤ k) (hN0 : 0 ≤ N)
    (hri : 0 < ri) (hro : ri ≤ ro) (hroℓ : ro ≤ ℓ)
    (hQ : 0 < Q) (hQP : Q ≤ P) (hHo : 0 < Ho) (hHi : 0 < Hi)
    (hP : P ^ 2 ≤ Kb ^ 4 * a) (hb0 : 0 < b) (hQb : b ≤ Kb ^ 4 * Q ^ 2)
    (ha : K⁻¹ * ro ^ 5 * Real.exp (-(K * k * ro)) * a ≤ Ho)
    (hb : Hi ≤ K * ri ^ 5 * Real.exp (K * k * ri) * b)
    (hN : Real.log Ho - Real.log Hi ≤ (q : ℝ) * N) :
    Real.log (P / Q) ≤
      (4 * Real.log Kb + Real.log K + K + (q : ℝ) + 1) * (1 + ℓ * (1 + k) + N) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKb0 : 0 < Kb := lt_of_lt_of_le zero_lt_one hKb
  have hP0 : 0 < P := hQ.trans_le hQP
  have hro0 : 0 < ro := hri.trans_le hro
  have hℓ0 : 0 < ℓ := hro0.trans_le hroℓ
  have ha0 : 0 < a := by
    have h : 0 < Kb ^ 4 * a := (pow_pos hP0 2).trans_le hP
    exact (mul_pos_iff_of_pos_left (pow_pos hKb0 4)).mp h
  have e1 : 2 * Real.log P ≤ 4 * Real.log Kb + Real.log a := by
    have h := Real.log_le_log (pow_pos hP0 2) hP
    rw [Real.log_mul (pow_pos hKb0 4).ne' ha0.ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have e2 : Real.log b ≤ 4 * Real.log Kb + 2 * Real.log Q := by
    have h := Real.log_le_log hb0 hQb
    rw [Real.log_mul (pow_pos hKb0 4).ne' (pow_pos hQ 2).ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have e3 : -Real.log K + 5 * Real.log ro - K * k * ro + Real.log a ≤ Real.log Ho := by
    have h := Real.log_le_log (by positivity) ha
    rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
      Real.log_exp] at h
    push_cast at h
    linarith
  have e4 : Real.log Hi ≤ Real.log K + 5 * Real.log ri + K * k * ri + Real.log b := by
    have h := Real.log_le_log hHi hb
    rw [Real.log_mul (by positivity) hb0.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h
    push_cast at h
    exact h
  have e5 : Real.log ri ≤ Real.log ro := Real.log_le_log hri hro
  have hKk : 0 ≤ K * k := mul_nonneg hK0.le hk
  have e6 : K * k * ro ≤ K * k * ℓ := mul_le_mul_of_nonneg_left hroℓ hKk
  have e7 : K * k * ri ≤ K * k * ℓ := mul_le_mul_of_nonneg_left (hro.trans hroℓ) hKk
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hqN : 0 ≤ (q : ℝ) * N := mul_nonneg hq0 hN0
  have hlogKb : 0 ≤ Real.log Kb := Real.log_nonneg hKb
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hX : 0 ≤ ℓ * (1 + k) + N := by positivity
  have hmain : Real.log P - Real.log Q ≤
      4 * Real.log Kb + Real.log K + K * k * ℓ + (q : ℝ) * N := by linarith
  have g1 : 0 ≤ (4 * Real.log Kb + Real.log K) * (ℓ * (1 + k) + N) :=
    mul_nonneg (by linarith) hX
  have g2 : 0 ≤ K * (1 + ℓ + N) := by positivity
  have g3 : 0 ≤ (q : ℝ) * (1 + ℓ * (1 + k)) := by positivity
  rw [Real.log_div hP0.ne' hQ.ne']
  refine hmain.trans ?_
  nlinarith [g1, g2, g3, hX]

private lemma layer_quotient
    (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (B : BdryChart M V σ τ)
    (hB : ∀ ρ, 0 < ρ → ρ ≤ B.R →
      ∃ ε > 0, Metric.ball (B.Φ 0) ε ∩ M ⊆ B.Φ '' (halfBox ρ))
    (C₁ : ℝ) (hC₁ : 0 < C₁) (J : ℕ) (hJ : 2 ≤ J)
    (Λ ℓs : ℝ) (hΛ : 1 ≤ Λ) (hℓs : 0 < ℓs) :
    ∃ ℓm η D : ℝ, 0 < ℓm ∧ 0 < η ∧ η ≤ 1 ∧ 0 < D ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ),
        ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ ev u →
        ∀ m : HalfModel B.R B.lam B.Lam C₁,
          m.k = Real.sqrt (max ev 0) →
          m.W = (fun z => B.θ z * u (B.Φ z)) →
          ∀ x₁ ℓ N, |x₁| ≤ ℓm → 0 < ℓ → ℓ ≤ ℓm → 0 ≤ N →
            (∀ x s r, |x - x₁| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
              0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
            m.IndexLE x₁ ℓ N →
            ∀ z ∈ layerSet x₁ ℓ J,
              z ∈ halfBox B.R ∧
              B.Φ z ∈ Metric.ball (B.Φ 0) ℓs ∧
              η * ℓ ≤ ℓs ∧
              Metric.ball (B.Φ z) (Λ * (η * ℓ)) ⊆ interior M ∧
              0 < areaL2 u (Metric.ball (B.Φ z) ((η * ℓ) / Λ)) ∧
              Real.log
                (areaL2 u (Metric.ball (B.Φ z) (Λ * (η * ℓ))) /
                  areaL2 u (Metric.ball (B.Φ z) ((η * ℓ) / Λ))) ≤
                D * (1 + ℓ * (1 + Real.sqrt (max ev 0)) + N) := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  obtain ⟨c, ρ₀, hc, hc1, hρ₀, hρ₀R, hin⟩ := ball_inside hM B hB
  obtain ⟨K, r₀, hK, hr₀, _, hht⟩ :=
    YauNodal.Boundary.HalfModel.ht_area B.lam_pos B.lam_le hC₁
  obtain ⟨ℓm, η, hℓm, hη, hη1, hηJ, hηK, hmρ, hmr, hmR, hms⟩ :=
    layer_choice (J := J) hc hc1 hρ₀ hr₀ hK B.K_one B.R_pos hΛ hℓs hJ
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * K ^ 2 * B.K ^ 2 * Λ ^ 2 < 2 ^ q :=
    pow_unbounded_of_one_lt _ one_lt_two
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hBK : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hJ)
  have hlogKb : 0 ≤ Real.log B.K := Real.log_nonneg B.K_one
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨ℓm, η, 4 * Real.log B.K + Real.log K + K + (q : ℝ) + 1, hℓm, hη, hη1,
    by positivity, ?_⟩
  intro ev α u _ hu m hmk hmW x₁ ℓ N hx₁ hℓ hℓm' hN hpos hidx z hz
  have hcont : ContinuousOn u M := hu.contMDiffOn.continuousOn
  have hz1 : 0 < z 1 := lt_of_lt_of_le (div_pos hℓ hJ0) hz.2.1
  have hz0 : |z 0| ≤ 3 / 2 * ℓm := by
    have h : |z 0| ≤ |z 0 - x₁| + |x₁| := by
      simpa only [sub_add_cancel] using abs_add_le (z 0 - x₁) x₁
    linarith [hz.1]
  have hz1m : z 1 ≤ ℓm := hz.2.2.trans hℓm'
  have hzρ : z ∈ halfBox ρ₀ := by
    refine ⟨⟨by linarith, ?_⟩, hz1.le⟩
    rw [abs_of_pos hz1]
    linarith
  have hzR : z ∈ halfBox B.R := by
    refine ⟨⟨by linarith [hzρ.1.1, B.R_pos], ?_⟩, hz1.le⟩
    linarith [hzρ.1.2, B.R_pos]
  have h0R : (0 : E2) ∈ halfBox B.R := by
    refine ⟨⟨?_, ?_⟩, le_rfl⟩ <;> simpa using B.R_pos
  have hnormz : ‖z - 0‖ ≤ 3 / 2 * ℓm := by
    rw [sub_zero, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · exact hz0
    · change |z 1| ≤ _
      rw [abs_of_pos hz1]
      linarith
  have hnear : B.Φ z ∈ Metric.ball (B.Φ 0) ℓs := by
    refine lt_of_le_of_lt ((B.bilip z hzR 0 h0R).1.trans
      (mul_le_mul_of_nonneg_left hnormz hBK.le)) ?_
    nlinarith
  have hℓmK : ℓm ≤ K * ℓm := le_mul_of_one_le_left hℓm.le hK
  have hℓmKb : ℓm ≤ B.K * ℓm := le_mul_of_one_le_left hℓm.le B.K_one
  have hηℓ : 0 < η * ℓ := mul_pos hη hℓ
  have hscale : η * ℓ ≤ ℓs := by
    have h : η * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hη1
    linarith
  -- the large ball lies in the patch
  have hc_t : Λ * (η * ℓ) / z 1 ≤ c := by
    rw [div_le_iff₀ hz1]
    have h1 : ℓ ≤ (J : ℝ) * z 1 := by
      have h := (div_le_iff₀ hJ0).mp hz.2.1
      linarith
    calc
      Λ * (η * ℓ) = Λ * η * ℓ := by ring
      _ ≤ Λ * η * ((J : ℝ) * z 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Λ * η * (J : ℝ) * z 1 := by ring
      _ ≤ c * z 1 := mul_le_mul_of_nonneg_right hηJ hz1.le
  have hinside := hin z hzρ hz1 (Λ * (η * ℓ) / z 1) (by positivity) hc_t
  rw [div_mul_cancel₀ _ hz1.ne'] at hinside
  obtain ⟨hinM, hinΦ⟩ := hinside
  -- the radii
  let ro : ℝ := 2 * K * B.K * Λ * (η * ℓ)
  let ri : ℝ := ro / 2 ^ q
  have hro0 : 0 < ro := by
    dsimp only [ro]
    positivity
  have hri0 : 0 < ri := by
    dsimp only [ri]
    positivity
  have hroi : 2 ^ q * ri = ro := by
    dsimp only [ri]
    field_simp
  have hroℓ : ro ≤ ℓ := by
    calc
      ro = 2 * K * B.K * Λ * η * ℓ := by dsimp only [ro]; ring
      _ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hηK hℓ.le
      _ = ℓ := one_mul ℓ
  have hriro : ri ≤ ro := div_le_self hro0.le (one_le_pow₀ one_le_two)
  have hroK : ro / K = 2 * (B.K * (Λ * (η * ℓ))) := by
    dsimp only [ro]
    field_simp
  have hKri : K * ri ≤ (η * ℓ) / (B.K * Λ) := by
    rw [le_div_iff₀ (mul_pos hBK hΛ0)]
    have h : K * ri * (B.K * Λ) = (2 * K ^ 2 * B.K ^ 2 * Λ ^ 2) * (η * ℓ) / 2 ^ q := by
      dsimp only [ri, ro]
      ring
    rw [h, div_le_iff₀ (by positivity)]
    calc
      (2 * K ^ 2 * B.K ^ 2 * Λ ^ 2) * (η * ℓ) ≤ 2 ^ q * (η * ℓ) :=
        mul_le_mul_of_nonneg_right hq.le hηℓ.le
      _ = η * ℓ * 2 ^ q := mul_comm _ _
  -- room for all radii up to `ro`
  have hroom : ∀ t : ℝ, t ≤ K * ro → |z 0| + t < B.R ∧ z 1 + t < B.R := by
    intro t ht
    have h : K * ro ≤ K * ℓm := mul_le_mul_of_nonneg_left (hroℓ.trans hℓm') hK0.le
    constructor <;> linarith [B.R_pos]
  have hroK_le : ro / K ≤ K * ro :=
    (div_le_self hro0.le hK).trans (le_mul_of_one_le_left hro0.le hK)
  have hKriro : K * ri ≤ K * ro := mul_le_mul_of_nonneg_left hriro hK0.le
  obtain ⟨hr1, hr2⟩ := hroom _ hroK_le
  obtain ⟨hr3, hr4⟩ := hroom _ hKriro
  obtain ⟨hr5, hr6⟩ := hroom _ le_rfl
  obtain ⟨hint_o, hup_o, _⟩ := layer_area_chart hM.isCompact B u hcont m hmW hr1 hr2
  obtain ⟨_, _, hlow_i⟩ := layer_area_chart hM.isCompact B u hcont m hmW hr3 hr4
  -- the inclusions
  have hsub_o : Metric.ball (B.Φ z) (Λ * (η * ℓ)) ⊆ B.Φ '' upperBall z (ro / K) := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := hinΦ hp
    refine ⟨w, ⟨hw.2.1, hw.2.2.trans_lt ?_⟩, rfl⟩
    rw [hroK]
    have h : 0 < B.K * (Λ * (η * ℓ)) := by positivity
    linarith
  have hsmall_large : Metric.ball (B.Φ z) ((η * ℓ) / Λ) ⊆ Metric.ball (B.Φ z) (Λ * (η * ℓ)) :=
    Metric.ball_subset_ball
      ((div_le_self hηℓ.le hΛ).trans (le_mul_of_one_le_left hηℓ.le hΛ))
  have hsub_i : B.Φ '' upperBall z (K * ri) ⊆ Metric.ball (B.Φ z) ((η * ℓ) / Λ) := by
    rintro p ⟨w, hw, rfl⟩
    have hwR : w ∈ halfBox B.R := by
      refine upperBall_closed_subset hr3 hr4 ⟨?_, hw.1.le⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hw.2.le
    rw [Metric.mem_ball]
    calc
      dist (B.Φ w) (B.Φ z) ≤ B.K * ‖w - z‖ := (B.bilip w hwR z hzR).1
      _ < B.K * (K * ri) := mul_lt_mul_of_pos_left hw.2 hBK
      _ ≤ B.K * ((η * ℓ) / (B.K * Λ)) := mul_le_mul_of_nonneg_left hKri hBK.le
      _ = (η * ℓ) / Λ := by field_simp
  have hmono : ∀ A A' : Set S, A ⊆ A' → A' ⊆ B.Φ '' upperBall z (ro / K) →
      ∫ x in A, u x ^ 2 ∂μH[2] ≤ ∫ x in A', u x ^ 2 ∂μH[2] := by
    intro A A' h h'
    exact setIntegral_mono_set (hint_o.mono_set h')
      (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
      (Filter.Eventually.of_forall fun x hx => h hx)
  have hsq : ∀ A : Set S, areaL2 u A ^ 2 = ∫ x in A, u x ^ 2 ∂μH[2] := fun A =>
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (u x))
  have hBK4 : 0 < B.K ^ 4 := pow_pos hBK 4
  have hP : areaL2 u (Metric.ball (B.Φ z) (Λ * (η * ℓ))) ^ 2 ≤
      B.K ^ 4 * m.area (z 0) (z 1) (ro / K) := by
    rw [hsq]
    exact (hmono _ _ hsub_o subset_rfl).trans hup_o
  have hQb : m.area (z 0) (z 1) (K * ri) ≤
      B.K ^ 4 * areaL2 u (Metric.ball (B.Φ z) ((η * ℓ) / Λ)) ^ 2 := by
    rw [hsq]
    exact hlow_i.trans (mul_le_mul_of_nonneg_left
      (hmono _ _ hsub_i (hsmall_large.trans hsub_o)) hBK4.le)
  have hQP : areaL2 u (Metric.ball (B.Φ z) ((η * ℓ) / Λ)) ≤
      areaL2 u (Metric.ball (B.Φ z) (Λ * (η * ℓ))) :=
    Real.sqrt_le_sqrt (hmono _ _ hsmall_large hsub_o)
  -- the heights
  have hHo : 0 < m.ht (z 0) (z 1) ro :=
    hpos (z 0) (z 1) ro hz.1 hz1.le hz.2.2 hro0 (by linarith)
  have hHi : 0 < m.ht (z 0) (z 1) ri :=
    hpos (z 0) (z 1) ri hz.1 hz1.le hz.2.2 hri0 (by linarith)
  have hro_r₀ : ro ≤ r₀ := (hroℓ.trans hℓm').trans hmr
  have ha := (hht B.R m (z 0) (z 1) ro hz1.le hro0 hro_r₀ hr5 hr6).1
  have hb := (hht B.R m (z 0) (z 1) ri hz1.le hri0 (hriro.trans hro_r₀) hr3 hr4).2
  have hb0 : 0 < m.area (z 0) (z 1) (K * ri) :=
    (mul_pos_iff_of_pos_left (by positivity)).mp (hHi.trans_le hb)
  have hQ0 : 0 < areaL2 u (Metric.ball (B.Φ z) ((η * ℓ) / Λ)) := by
    have h2 : 0 < areaL2 u (Metric.ball (B.Φ z) ((η * ℓ) / Λ)) ^ 2 :=
      (mul_pos_iff_of_pos_left hBK4).mp (hb0.trans_le hQb)
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h => by
      rw [← h] at h2
      norm_num at h2)
  have hdoub := layer_doublings m hidx hz.1 hz1.le hz.2.2 hri0 q (by rw [hroi]; exact hroℓ)
  rw [hroi] at hdoub
  refine ⟨hzR, hnear, hscale, hinM, hQ0, ?_⟩
  rw [← hmk]
  exact layer_log B.K_one hK m.k_nonneg hN hri0 hriro hroℓ hQ0 hQP hHo hHi hP hb0 hQb ha hb hdoub

/-- The nodal length in the layer `ℓ/J ≤ s ≤ ℓ` above an interval with index at most `N`. -/
theorem layer_length (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M))
    (B : BdryChart M V σ τ)
    (hB : ∀ ρ, 0 < ρ → ρ ≤ B.R → ∃ ε > 0, Metric.ball (B.Φ 0) ε ∩ M ⊆ B.Φ '' (halfBox ρ))
    (C₁ : ℝ) (hC₁ : 0 < C₁) (J : ℕ) (hJ : 2 ≤ J) :
    ∃ ℓm A : ℝ, 0 < ℓm ∧ 0 < A ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ),
        ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ ev u →
        ∀ m : HalfModel B.R B.lam B.Lam C₁, m.k = Real.sqrt (max ev 0) →
          m.W = (fun z => B.θ z * u (B.Φ z)) →
          ∀ x₁ ℓ N, |x₁| ≤ ℓm → 0 < ℓ → ℓ ≤ ℓm → 0 ≤ N →
            (∀ x s r, |x - x₁| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ → 0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
            m.IndexLE x₁ ℓ N →
            letI : MeasurableSpace S := borel S
            letI : BorelSpace S := ⟨rfl⟩
            μH[1] (B.Φ '' {z | u (B.Φ z) = 0 ∧ |z 0 - x₁| ≤ ℓ / 2 ∧ ℓ / J ≤ z 1 ∧ z 1 ≤ ℓ}) ≤
              ENNReal.ofReal (A * (ℓ ^ 2 * (1 + Real.sqrt (max ev 0)) + ℓ * (1 + N))) := by
  classical
  obtain ⟨Λ, ℓs, hΛ, hℓs, hℓs1, hlocal₀⟩ := local_length (B.Φ 0)
  obtain ⟨V₀, V₁, hV₀0, hV₁0, hV₀, hV₁⟩ :=
    potential_bounds M hM.isCompact V hV
  obtain ⟨C, hC, hlocal⟩ := hlocal₀ V₀ V₁ hV₀0 hV₁0
  obtain ⟨Λ₀, hΛ₀, hlower⟩ :=
    eigenvalue_lower M hM V hV σ τ hσ hσ0 hτ
  let E : ℝ := 1 + Real.sqrt Λ₀
  have hE : 0 < E := by
    dsimp [E]
    positivity
  obtain ⟨ℓm, η, D, hℓm, hη, hη1, hD, hdata⟩ :=
    layer_quotient M hM V hV σ τ B hB C₁ hC₁ J hJ Λ ℓs hΛ hℓs
  have hBK : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  let δ : ℝ := η / (B.K * Λ)
  have hδ : 0 < δ := div_pos hη (mul_pos hBK hΛpos)
  obtain ⟨n, hn, hcover⟩ := layer_covering J δ hδ
  let Cb : ℝ := C * (E + D + 1)
  have hCb : 0 < Cb := by
    dsimp [Cb]
    positivity
  refine ⟨ℓm, (n : ℝ) * Cb, hℓm,
    mul_pos (Nat.cast_pos.mpr hn) hCb, ?_⟩
  intro ev α u hα hu m hmk hmW x₁ ℓ N hx₁ hℓ hℓm' hN hht hindex
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hd := hdata ev α u hα hu m hmk hmW x₁ ℓ N hx₁ hℓ hℓm' hN hht hindex
  obtain ⟨t, htcard, htQ, htcover⟩ := hcover x₁ ℓ hℓ
  obtain ⟨b, hb⟩ := layer_bounded hM.isCompact hu.contMDiffOn.continuousOn
  have hfreq :
      1 + Real.sqrt |ev| ≤ E * (1 + Real.sqrt (max ev 0)) :=
    layer_frequency hΛ₀ (hlower ev α u hα hu)
  let Tlen : ℝ := ℓ ^ 2 * (1 + Real.sqrt (max ev 0)) + ℓ * (1 + N)
  have hballs : ∀ p ∈ t,
      μH[1] {y | y ∈ Metric.ball (B.Φ p) ((η * ℓ) / Λ) ∧ u y = 0} ≤
        ENNReal.ofReal (Cb * Tlen) := by
    intro p hp
    obtain ⟨hpB, hpnear, hscale, hpinside, hppos, hplog⟩ := hd p (htQ p hp)
    have hsub : Metric.ball (B.Φ p) (Λ * (η * ℓ)) ⊆ M :=
      hpinside.trans interior_subset
    have hraw := hlocal (B.Φ p) hpnear (η * ℓ) (mul_pos hη hℓ) hscale ev V u
      (hV.mono hsub)
      (fun y hy => hV₀ y (hsub hy))
      (hV₁ _ Metric.isOpen_ball hsub)
      (hu.smooth.mono hpinside)
      (fun y hy => hu.equation y (hpinside hy))
      ⟨b, fun y hy => hb y (hsub hy)⟩
      hppos
    have harith :
        C * ((η * ℓ) ^ 2 * (1 + Real.sqrt |ev|) +
          (η * ℓ) * (1 + Real.log
            (areaL2 u (Metric.ball (B.Φ p) (Λ * (η * ℓ))) /
              areaL2 u (Metric.ball (B.Φ p) ((η * ℓ) / Λ))))) ≤ Cb * Tlen := by
      dsimp only [Cb, Tlen]
      exact layer_one_ball_bound hC hE hD hη hη1 hℓ
        (by positivity) hN hfreq hplog
    exact hraw.trans (ENNReal.ofReal_le_ofReal harith)
  have hcoverS : ∀ z ∈ layerSet x₁ ℓ J,
      ∃ p ∈ t, B.Φ z ∈ Metric.ball (B.Φ p) ((η * ℓ) / Λ) := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := htcover z hz
    refine ⟨p, hp, Metric.mem_ball.mpr ?_⟩
    calc
      dist (B.Φ z) (B.Φ p) ≤ B.K * ‖z - p‖ :=
        (B.bilip z (hd z hz).1 p (hd p (htQ p hp)).1).1
      _ < B.K * (δ * ℓ) := mul_lt_mul_of_pos_left hzp hBK
      _ = (η * ℓ) / Λ := by
        dsimp only [δ]
        field_simp [ne_of_gt hBK, ne_of_gt hΛpos] <;> ring
  have hL : 0 ≤ Cb * Tlen := by
    dsimp only [Tlen]
    positivity
  have htcast : (t.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast htcard
  change μH[1] (B.Φ '' {z | u (B.Φ z) = 0 ∧ z ∈ layerSet x₁ ℓ J}) ≤
    ENNReal.ofReal (((n : ℝ) * Cb) * Tlen)
  calc
    μH[1] (B.Φ '' {z | u (B.Φ z) = 0 ∧ z ∈ layerSet x₁ ℓ J}) ≤
        ENNReal.ofReal ((t.card : ℝ) * (Cb * Tlen)) :=
      layer_sum B.Φ u (layerSet x₁ ℓ J) t ((η * ℓ) / Λ)
        (Cb * Tlen) hcoverS hballs
    _ ≤ ENNReal.ofReal ((n : ℝ) * (Cb * Tlen)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right htcast hL)
    _ = ENNReal.ofReal (((n : ℝ) * Cb) * Tlen) :=
      congrArg ENNReal.ofReal (by ring)

end YauNodal.Surface
