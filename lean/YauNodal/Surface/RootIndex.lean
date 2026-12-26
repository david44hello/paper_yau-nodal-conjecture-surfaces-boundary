-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.GlobalGrowth
public import YauNodal.Surface.ToModel
public import YauNodal.Surface.ChartMeasure
public import YauNodal.Boundary.PlanarArea

/-!
# The index at the root of the boundary tree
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

private lemma root_scale_exists (R K r₀ : ℝ)
    (hR : 0 < R) (hK : 1 ≤ K) (hr₀ : 0 < r₀) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r₀ ∧
      ∀ x s : ℝ, |x| ≤ t / 8 → 0 ≤ s → s ≤ t / 8 →
        |x| + K * t < R ∧ s + K * t < R := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let t := min r₀ (R / (16 * K))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have htr₀ : t ≤ r₀ := min_le_left _ _
  have htdiv : t ≤ R / (16 * K) := min_le_right _ _
  have hbound : t * (16 * K) ≤ R :=
    (le_div_iff₀ (by positivity : 0 < 16 * K)).mp htdiv
  have hKt : K * t ≤ R / 16 := by
    nlinarith
  have htR : t ≤ R / 16 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hK) ht.le
    nlinarith
  refine ⟨t, ht, htr₀, ?_⟩
  intro x s hx hs hs₁
  constructor <;> nlinarith

private lemma root_box_shrink {R K L T t x s : ℝ}
    (hLK : L ≤ K) (hK : 0 ≤ K) (ht : 0 ≤ t) (htT : t ≤ T)
    (hx : |x| + K * T < R) (hs : s + K * T < R) :
    |x| + L * t < R ∧ s + L * t < R := by
  have hmul : L * t ≤ K * T := mul_le_mul hLK htT ht hK
  constructor <;> linarith

private lemma root_log_gap {a b A D κ : ℝ}
    (hA : 0 < A) (hb : 0 < b)
    (ha : Real.exp (-(D * κ)) * A ^ 2 ≤ a)
    (hb_upper : b ≤ Real.exp (D * κ) * A ^ 2) :
    Real.log b - Real.log a ≤ 2 * D * κ := by
  have hA₂ : 0 < A ^ 2 := by positivity
  have hlower :=
    Real.log_le_log (mul_pos (Real.exp_pos (-(D * κ))) hA₂) ha
  have hupper := Real.log_le_log hb hb_upper
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hA₂),
    Real.log_exp] at hlower
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hA₂),
    Real.log_exp] at hupper
  nlinarith

private lemma root_slope_consequences {H : ℝ → ℝ} {K t : ℝ}
    (hK : 1 ≤ K) (ht : 0 < t)
    (h : YauNodal.Boundary.SlopeBound K 0 t H) :
    (∀ r : ℝ, 0 < r → r < t → 0 < H r) ∧
      ∀ r : ℝ, 0 < r → 2 * r ≤ t / 8 →
        Real.log (H (2 * r)) - Real.log (H r) ≤
          K * (K * Real.log 2 +
            (Real.log (H (t / 2)) - Real.log (H (t / 4)))) := by
  constructor
  · intro r hr hrt
    exact h.1 r hr hrt.le
  · intro r hr hrt
    have hh := h.2 r (2 * r) (t / 4) (t / 2)
      hr (by linarith) (by linarith) (by linarith) (by linarith)
    have hratio : (2 * r) / r = (2 : ℝ) := by
      field_simp [ne_of_gt hr]
    have hfixedratio : (t / 2) / (t / 4) = (2 : ℝ) := by
      field_simp [ne_of_gt ht] <;> ring
    rw [hratio, hfixedratio] at hh
    have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    calc
      Real.log (H (2 * r)) - Real.log (H r) ≤
          (K * (K +
            (Real.log (H (t / 2)) - Real.log (H (t / 4))) / Real.log 2)) *
              Real.log 2 :=
        (div_le_iff₀ hlogtwo).mp hh
      _ = K * (K * Real.log 2 +
          (Real.log (H (t / 2)) - Real.log (H (t / 4)))) := by
        field_simp [ne_of_gt hlogtwo] <;> ring

private lemma root_exp_product_absorb {c a D k : ℝ}
    (hc : 0 < c) (ha : 0 ≤ a) (hk : 0 ≤ k) :
    Real.exp (-((|Real.log c| + a + D) * (1 + k))) ≤
        c * Real.exp (-(a * k)) * Real.exp (-(D * (1 + k))) ∧
      c * Real.exp (a * k) * Real.exp (D * (1 + k)) ≤
        Real.exp ((|Real.log c| + a + D) * (1 + k)) := by
  have habsk : 0 ≤ |Real.log c| * k := mul_nonneg (abs_nonneg _) hk
  constructor
  · calc
      Real.exp (-((|Real.log c| + a + D) * (1 + k))) ≤
          Real.exp (Real.log c + -(a * k) + -(D * (1 + k))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [neg_abs_le (Real.log c)]
      _ = c * Real.exp (-(a * k)) * Real.exp (-(D * (1 + k))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hc]
  · calc
      c * Real.exp (a * k) * Real.exp (D * (1 + k)) =
          Real.exp (Real.log c + a * k + D * (1 + k)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hc]
      _ ≤ Real.exp ((|Real.log c| + a + D) * (1 + k)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [le_abs_self (Real.log c)]

private lemma root_vec2_norm_le {a b c : ℝ}
    (hc : 0 ≤ c) (ha : |a| ≤ c) (hb : |b| ≤ c) :
    ‖(![a, b] : E2)‖ ≤ c := by
  apply (pi_norm_le_iff_of_nonneg hc).2
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

private lemma root_halfBox_mono {R R' : ℝ} (h : R ≤ R') :
    halfBox R ⊆ halfBox R' := by
  rintro z ⟨⟨hz₀, hz₁⟩, hzs⟩
  exact ⟨⟨hz₀.trans_le h, hz₁.trans_le h⟩, hzs⟩

private lemma root_halfball_mem {x s r R : ℝ} (hs : 0 ≤ s)
    (hxR : |x| + r < R) (hsR : s + r < R) {z : E2}
    (hz : 0 < z 1 ∧ ‖z - ![x, s]‖ < r) :
    z ∈ halfBox R := by
  have h₀ : |z 0 - x| ≤ ‖z - ![x, s]‖ := by
    simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm (z - ![x, s]) (0 : Fin 2))
  have h₁ : |z 1 - s| ≤ ‖z - ![x, s]‖ := by
    simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm (z - ![x, s]) (1 : Fin 2))
  refine ⟨⟨?_, ?_⟩, hz.1.le⟩
  · calc
      |z 0| ≤ |z 0 - x| + |x| := by
        simpa only [sub_add_cancel] using abs_add_le (z 0 - x) x
      _ < R := by linarith [hz.2]
  · calc
      |z 1| ≤ |z 1 - s| + |s| := by
        simpa only [sub_add_cancel] using abs_add_le (z 1 - s) s
      _ < R := by rw [abs_of_nonneg hs]; linarith [hz.2]

private lemma root_chart_geometry
    {M : Set S} {V σ τ : S → ℝ} (B : BdryChart M V σ τ)
    (hB : ∀ ρ, 0 < ρ → ρ ≤ B.R →
      ∃ ε > 0, Metric.ball (B.Φ 0) ε ∩ M ⊆ B.Φ '' (halfBox ρ))
    (K T : ℝ) (hK : 1 ≤ K) (hT : 0 < T) :
    ∃ t ρ : ℝ, 0 < t ∧ t ≤ T ∧ 0 < ρ ∧
      ∀ x s : ℝ, |x| ≤ t / 8 → 0 ≤ s → s ≤ t / 8 →
        {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < (t / 4) / K} ⊆ halfBox B.R ∧
        {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < K * (t / 2)} ⊆ halfBox B.R ∧
        ∃ y ∈ M, Metric.ball y ρ ∩ M ⊆
          B.Φ '' {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < (t / 4) / K} := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hBKpos : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  have hR : 0 < B.R := B.R_pos
  obtain ⟨ε, hε, hcover⟩ :=
    hB (B.R / 2) (by linarith [B.R_pos]) (by linarith [B.R_pos])
  let t := min T (min (B.R / (16 * K)) (ε / (8 * B.K)))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have htT : t ≤ T := min_le_left _ _
  have ht_R : t ≤ B.R / (16 * K) := by
    dsimp only [t]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have ht_ε : t ≤ ε / (8 * B.K) := by
    dsimp only [t]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hKt : K * t ≤ B.R / 16 := by
    have h := (le_div_iff₀ (by positivity : 0 < 16 * K)).mp ht_R
    nlinarith
  have hBKt : B.K * t ≤ ε / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * B.K)).mp ht_ε
    nlinarith
  have htKt : t ≤ K * t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) ht.le]
  have htR : t ≤ B.R / 16 := htKt.trans hKt
  let a := (t / 4) / K
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hat : a ≤ t := by
    dsimp only [a]
    apply (div_le_iff₀ hKpos).2
    nlinarith
  let ρ := min (ε / 4) (a / (8 * B.K))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρε : ρ ≤ ε / 4 := min_le_left _ _
  have hρa : ρ ≤ a / (8 * B.K) := min_le_right _ _
  have hBKρ : B.K * ρ ≤ a / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * B.K)).mp hρa
    nlinarith
  refine ⟨t, ρ, ht, htT, hρ, ?_⟩
  intro x s hx hs hs₁
  have hxb : |x| + K * t < B.R := by
    nlinarith [B.R_pos]
  have hsb : s + K * t < B.R := by
    nlinarith [B.R_pos]
  have haKt : a ≤ K * t := hat.trans htKt
  have hhalfKt : K * (t / 2) ≤ K * t := by
    nlinarith [mul_nonneg hKpos.le ht.le]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact root_halfball_mem hs (by change |x| + a < B.R; linarith)
      (by change s + a < B.R; linarith) hz
  · intro z hz
    exact root_halfball_mem hs (by linarith) (by linarith) hz
  · let zstar : E2 := ![x, s + a / 2]
    have hstarpos : 0 < s + a / 2 := by positivity
    have hzstar : zstar ∈ halfBox B.R := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change |x| < B.R
        nlinarith [B.R_pos]
      · change |s + a / 2| < B.R
        rw [abs_of_pos hstarpos]
        nlinarith [B.R_pos]
      · change 0 ≤ s + a / 2
        positivity
    have hnstar : ‖zstar‖ ≤ t := by
      change ‖(![x, s + a / 2] : E2)‖ ≤ t
      apply root_vec2_norm_le ht.le
      · linarith
      · rw [abs_of_pos hstarpos]
        linarith
    have hzero : (0 : E2) ∈ halfBox B.R := by
      simp [halfBox, box, B.R_pos]
    have hdstar : dist (B.Φ zstar) (B.Φ 0) ≤ ε / 8 := by
      have hnstar' : ‖zstar - 0‖ ≤ t := by simpa using hnstar
      exact ((B.bilip zstar hzstar 0 hzero).1.trans
        (mul_le_mul_of_nonneg_left hnstar' hBKpos.le)).trans hBKt
    refine ⟨B.Φ zstar, interior_subset (B.inside zstar hzstar hstarpos), ?_⟩
    intro p hp
    rcases hp with ⟨hpball, hpM⟩
    have hpdist : dist p (B.Φ zstar) < ρ := hpball
    have hpzero : p ∈ Metric.ball (B.Φ 0) ε := by
      change dist p (B.Φ 0) < ε
      have htri := dist_triangle p (B.Φ zstar) (B.Φ 0)
      linarith
    obtain ⟨z, hz, heq⟩ := hcover ⟨hpzero, hpM⟩
    have hzR : z ∈ halfBox B.R :=
      root_halfBox_mono (by linarith [B.R_pos]) hz
    have hnear₀ := (B.bilip z hzR zstar hzstar).2
    rw [heq] at hnear₀
    have hdistmul := mul_lt_mul_of_pos_left hpdist hBKpos
    have hnear : ‖z - zstar‖ < a / 8 := by
      linarith
    have hzcoord : |z 1 - (s + a / 2)| ≤ ‖z - zstar‖ := by
      simpa [zstar, Real.norm_eq_abs] using
        (norm_le_pi_norm (z - zstar) (1 : Fin 2))
    have hzpositive : 0 < z 1 := by
      have hlow := neg_abs_le (z 1 - (s + a / 2))
      linarith
    have hshift_eq : zstar - ![x, s] = (![0, a / 2] : E2) := by
      ext i
      fin_cases i <;> simp [zstar] <;> ring
    have hshift : ‖zstar - ![x, s]‖ ≤ a / 2 := by
      rw [hshift_eq]
      apply root_vec2_norm_le (by positivity)
      · simpa using (show (0 : ℝ) ≤ a / 2 by positivity)
      · exact le_of_eq (abs_of_pos (by positivity : 0 < a / 2))
    refine ⟨z, ⟨hzpositive, ?_⟩, heq⟩
    change ‖z - ![x, s]‖ < a
    have htri : ‖z - ![x, s]‖ ≤ ‖z - zstar‖ + ‖zstar - ![x, s]‖ := by
      calc
        ‖z - ![x, s]‖ = ‖(z - zstar) + (zstar - ![x, s])‖ := by
          congr 1
          abel
        _ ≤ ‖z - zstar‖ + ‖zstar - ![x, s]‖ := norm_add_le _ _
    linarith

private lemma root_setIntegral_mono
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} {A B : Set X}
    (hfi : IntegrableOn f B μ) (hpos : ∀ x, 0 ≤ f x) (hsub : A ⊆ B) :
    (∫ x in A, f x ∂μ) ≤ ∫ x in B, f x ∂μ := by
  first
  | exact setIntegral_mono_set hfi (Filter.Eventually.of_forall hpos)
      (Filter.Eventually.of_forall fun x hx => hsub hx)
  | exact setIntegral_mono_set hfi (Filter.Eventually.of_forall hpos) hsub
  | exact integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (Filter.Eventually.of_forall hpos) hfi

private lemma root_chart_integral_comparison
    {M : Set S} {V σ τ : S → ℝ} (B : BdryChart M V σ τ)
    (hM : IsCompact M) (u : S → ℝ) (hu : ContinuousOn u M)
    (hW : ContinuousOn (fun z => B.θ z * u (B.Φ z)) (halfBox B.R))
    (hA : 0 < areaL2 u M)
    (x s a b : ℝ) (y : S) (ρ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ)
    (hP : {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < a} ⊆ halfBox B.R)
    (hQ : {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < b} ⊆ halfBox B.R)
    (hcover : Metric.ball y ρ ∩ M ⊆
      B.Φ '' {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < a}) :
    areaL2 u (Metric.ball y ρ ∩ M) ^ 2 ≤
        B.K ^ 4 * (∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < a},
          (B.θ z * u (B.Φ z)) ^ 2) ∧
      (∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < b},
        (B.θ z * u (B.Φ z)) ^ 2) ≤ B.K ^ 4 * areaL2 u M ^ 2 := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hBKpos : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  have hsq (A : Set S) :
      areaL2 u A ^ 2 = ∫ p in A, u p ^ 2 ∂μH[2] := by
    change (Real.sqrt (∫ p in A, u p ^ 2 ∂μH[2])) ^ 2 = _
    exact Real.sq_sqrt (integral_nonneg fun p => sq_nonneg (u p))
  have hintM : IntegrableOn (fun p => u p ^ 2) M μH[2] := by
    by_contra hnot
    have hzero : areaL2 u M = 0 := by
      change Real.sqrt (∫ p in M, u p ^ 2 ∂μH[2]) = 0
      rw [integral_undef hnot, Real.sqrt_zero]
    linarith
  obtain ⟨C, hC⟩ := hM.bddAbove_image hu.abs
  have hbounded : ∀ p ∈ M, |u p| ≤ C := by
    intro p hp
    exact hC ⟨p, hp, rfl⟩
  have hmeas (r : ℝ) :
      MeasurableSet {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r} := by
    have h₁ : IsOpen {z : E2 | (0 : ℝ) < z 1} :=
      isOpen_lt continuous_const (continuous_apply (1 : Fin 2))
    have h₂ : IsOpen {z : E2 | ‖z - ![x, s]‖ < r} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    exact (h₁.inter h₂).measurableSet
  have hfinite (r : ℝ) :
      volume {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r} < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_)
      (show volume (Metric.closedBall (![x, s] : E2) r) < ⊤ from
        measure_closedBall_lt_top)
    intro z hz
    change dist z (![x, s] : E2) ≤ r
    simpa only [dist_eq_norm] using hz.2.le
  have himage (r : ℝ)
      (hPr : {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r} ⊆ halfBox B.R) :
      B.Φ '' {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r} ⊆ M := by
    rintro p ⟨z, hz, rfl⟩
    exact interior_subset (B.inside z (hPr hz) hz.1)
  have hfactor (z : E2) (hz : z ∈ halfBox B.R) :
      u (B.Φ z) ^ 2 ≤ B.K ^ 2 * (B.θ z * u (B.Φ z)) ^ 2 ∧
        (B.θ z * u (B.Φ z)) ^ 2 ≤ B.K ^ 2 * u (B.Φ z) ^ 2 := by
    have hf := B.factor z hz
    have hθ0 : 0 ≤ B.θ z :=
      (inv_pos.mpr hBKpos).le.trans hf.1
    have hscale : 1 ≤ B.K * B.θ z := by
      have hh := mul_le_mul_of_nonneg_left hf.1 hBKpos.le
      simpa only [mul_inv_cancel₀ hBKpos.ne'] using hh
    have hscale_sq : (1 : ℝ) ≤ (B.K * B.θ z) ^ 2 := by
      nlinarith
    have hθsq : B.θ z ^ 2 ≤ B.K ^ 2 := by
      nlinarith only [mul_le_mul hf.2 hf.2 hθ0 hBKpos.le]
    constructor
    · nlinarith only [
        mul_le_mul_of_nonneg_right hscale_sq (sq_nonneg (u (B.Φ z)))]
    · nlinarith only [
        mul_le_mul_of_nonneg_right hθsq (sq_nonneg (u (B.Φ z)))]
  have hchart (r : ℝ)
      (hPr : {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r} ⊆ halfBox B.R) :
      IntegrableOn (fun p => u p ^ 2)
          (B.Φ '' {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r}) μH[2] ∧
        (∫ p in B.Φ '' {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r},
          u p ^ 2 ∂μH[2]) ≤
          B.K ^ 4 * (∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r},
            (B.θ z * u (B.Φ z)) ^ 2) ∧
        (∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r},
          (B.θ z * u (B.Φ z)) ^ 2) ≤
          B.K ^ 4 * (∫ p in B.Φ '' {z : E2 |
            0 < z 1 ∧ ‖z - ![x, s]‖ < r}, u p ^ 2 ∂μH[2]) := by
    let P : Set E2 := {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < r}
    have hPm : MeasurableSet P := hmeas r
    have hPM : B.Φ '' P ⊆ M := himage r hPr
    obtain ⟨himage_meas, himage_finite, hintImage, hintPull, hpull_le, himage_le⟩ :=
      area_compare B.Φ P B.K B.K_one hPm (hfinite r)
        (fun z hz z' hz' => B.bilip z (hPr hz) z' (hPr hz'))
        u (hu.mono hPM) ⟨C, fun p hp => hbounded p (hPM hp)⟩
    have hWmeas :
        AEStronglyMeasurable (fun z => (B.θ z * u (B.Φ z)) ^ 2)
          (volume.restrict P) :=
      ((hW.mono hPr).pow 2).aestronglyMeasurable hPm
    have hintW :
        IntegrableOn (fun z => (B.θ z * u (B.Φ z)) ^ 2) P := by
      apply (hintPull.const_mul (B.K ^ 2)).mono' hWmeas
      filter_upwards [self_mem_ae_restrict hPm] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (hfactor z (hPr hz)).2
    have hlow :
        (∫ z in P, u (B.Φ z) ^ 2) ≤
          B.K ^ 2 * (∫ z in P, (B.θ z * u (B.Φ z)) ^ 2) := by
      calc
        (∫ z in P, u (B.Φ z) ^ 2) ≤
            ∫ z in P, B.K ^ 2 * (B.θ z * u (B.Φ z)) ^ 2 := by
          apply integral_mono_ae hintPull (hintW.const_mul (B.K ^ 2))
          filter_upwards [self_mem_ae_restrict hPm] with z hz
          exact (hfactor z (hPr hz)).1
        _ = _ := by rw [integral_const_mul]
    have hhigh :
        (∫ z in P, (B.θ z * u (B.Φ z)) ^ 2) ≤
          B.K ^ 2 * (∫ z in P, u (B.Φ z) ^ 2) := by
      calc
        (∫ z in P, (B.θ z * u (B.Φ z)) ^ 2) ≤
            ∫ z in P, B.K ^ 2 * u (B.Φ z) ^ 2 := by
          apply integral_mono_ae hintW (hintPull.const_mul (B.K ^ 2))
          filter_upwards [self_mem_ae_restrict hPm] with z hz
          exact (hfactor z (hPr hz)).2
        _ = _ := by rw [integral_const_mul]
    refine ⟨hintImage, ?_, ?_⟩
    · calc
        (∫ p in B.Φ '' P, u p ^ 2 ∂μH[2]) ≤
            B.K ^ 2 * (∫ z in P, u (B.Φ z) ^ 2) := himage_le
        _ ≤ B.K ^ 2 *
            (B.K ^ 2 * (∫ z in P, (B.θ z * u (B.Φ z)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hlow (sq_nonneg B.K)
        _ = B.K ^ 4 * (∫ z in P, (B.θ z * u (B.Φ z)) ^ 2) := by ring
    · calc
        (∫ z in P, (B.θ z * u (B.Φ z)) ^ 2) ≤
            B.K ^ 2 * (∫ z in P, u (B.Φ z) ^ 2) := hhigh
        _ ≤ B.K ^ 2 * (B.K ^ 2 * (∫ p in B.Φ '' P, u p ^ 2 ∂μH[2])) :=
          mul_le_mul_of_nonneg_left hpull_le (sq_nonneg B.K)
        _ = B.K ^ 4 * (∫ p in B.Φ '' P, u p ^ 2 ∂μH[2]) := by ring
  obtain ⟨hintP, hloP, hhiP⟩ := hchart a hP
  obtain ⟨hintQ, hloQ, hhiQ⟩ := hchart b hQ
  constructor
  · rw [hsq (Metric.ball y ρ ∩ M)]
    exact (root_setIntegral_mono μH[2] hintP
      (fun p => sq_nonneg (u p)) hcover).trans hloP
  · calc
      (∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < b},
          (B.θ z * u (B.Φ z)) ^ 2) ≤
          B.K ^ 4 * (∫ p in B.Φ '' {z : E2 |
            0 < z 1 ∧ ‖z - ![x, s]‖ < b}, u p ^ 2 ∂μH[2]) := hhiQ
      _ ≤ B.K ^ 4 * (∫ p in M, u p ^ 2 ∂μH[2]) :=
        mul_le_mul_of_nonneg_left
          (root_setIntegral_mono μH[2] hintM
            (fun p => sq_nonneg (u p)) (himage b hQ)) (by positivity)
      _ = B.K ^ 4 * areaL2 u M ^ 2 := by rw [hsq M]

private lemma root_chart_area_bounds
    (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M))
    (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M))
    (B : BdryChart M V σ τ)
    (hB : ∀ ρ, 0 < ρ → ρ ≤ B.R →
      ∃ ε > 0, Metric.ball (B.Φ 0) ε ∩ M ⊆ B.Φ '' (halfBox ρ))
    (K T : ℝ) (hK : 1 ≤ K) (hT : 0 < T) :
    ∃ t D : ℝ, 0 < t ∧ t ≤ T ∧ 0 < D ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ),
        ConstOnBoundaryComponents M α →
        IsEigenfunction M V α σ τ ev u →
        ∀ x s : ℝ, |x| ≤ t / 8 → 0 ≤ s → s ≤ t / 8 →
          Real.exp (-(D * (1 + Real.sqrt (max ev 0)))) * areaL2 u M ^ 2 ≤
              (∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < (t / 4) / K},
                (B.θ z * u (B.Φ z)) ^ 2) ∧
            (∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < K * (t / 2)},
                (B.θ z * u (B.Φ z)) ^ 2) ≤
              Real.exp (D * (1 + Real.sqrt (max ev 0))) * areaL2 u M ^ 2 := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hBKpos : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  obtain ⟨t, ρ, ht, htT, hρ, hgeometry⟩ :=
    root_chart_geometry B hB K T hK hT
  obtain ⟨Cg, hCg, hgrowth⟩ :=
    global_growth M hM V hV σ τ hσ hσ0 hτ ρ hρ
  let c : ℝ := B.K ^ 4
  let D : ℝ := |Real.log c| + 2 * Cg
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hD : 0 < D := by
    dsimp [D]
    positivity
  refine ⟨t, D, ht, htT, hD, ?_⟩
  intro ev α u hα hu x s hx hs hs₁
  obtain ⟨hP, hQ, y, hy, hcover⟩ := hgeometry x s hx hs hs₁
  have hg := hgrowth ev α u hα hu
  have hcontW :
      ContinuousOn (fun z => B.θ z * u (B.Φ z)) (halfBox B.R) :=
    (B.model ev α u hα hu).choose_spec.1
  have hcomparison :=
    root_chart_integral_comparison B hM.isCompact u hu.contMDiffOn.continuousOn
      hcontW hg.1 x s ((t / 4) / K) (K * (t / 2)) y ρ
      (by positivity) (by positivity) hρ hP hQ hcover
  let k : ℝ := Real.sqrt (max ev 0)
  let κ : ℝ := 1 + k
  let A : ℝ := areaL2 u M
  let b : ℝ := areaL2 u (Metric.ball y ρ ∩ M)
  let I : ℝ :=
    ∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < (t / 4) / K},
      (B.θ z * u (B.Φ z)) ^ 2
  let J : ℝ :=
    ∫ z in {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < K * (t / 2)},
      (B.θ z * u (B.Φ z)) ^ 2
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hκ : 0 ≤ κ := by
    dsimp [κ]
    positivity
  have hA : 0 < A := hg.1
  have hpoint : A ≤ Real.exp (Cg * κ) * b := hg.2 y hy
  have hcmp : b ^ 2 ≤ c * I ∧ J ≤ c * A ^ 2 := hcomparison
  have hI : 0 ≤ I := by
    dsimp only [I]
    exact integral_nonneg (fun z => sq_nonneg _)
  have hcoef : c * Real.exp (2 * Cg * κ) ≤ Real.exp (D * κ) := by
    have h := (root_exp_product_absorb
      (c := c) (a := 0) (D := 2 * Cg) hc (by norm_num) hk).2
    simpa [κ, D] using h
  have hone : (1 : ℝ) ≤ Real.exp (2 * Cg * κ) := by
    have h := Real.exp_le_exp.mpr
      (show (0 : ℝ) ≤ 2 * Cg * κ by positivity)
    simpa only [Real.exp_zero] using h
  have hcoef₀ : c ≤ Real.exp (D * κ) := by
    calc
      c = c * 1 := by ring
      _ ≤ c * Real.exp (2 * Cg * κ) :=
        mul_le_mul_of_nonneg_left hone hc.le
      _ ≤ Real.exp (D * κ) := hcoef
  have hsquare₀ := mul_le_mul hpoint hpoint hA.le (hA.le.trans hpoint)
  have hsquare : A ^ 2 ≤ Real.exp (Cg * κ) ^ 2 * b ^ 2 := by
    nlinarith only [hsquare₀]
  have hexp : Real.exp (Cg * κ) ^ 2 = Real.exp (2 * Cg * κ) := by
    calc
      Real.exp (Cg * κ) ^ 2 =
          Real.exp (Cg * κ) * Real.exp (Cg * κ) := pow_two _
      _ = Real.exp (Cg * κ + Cg * κ) := (Real.exp_add _ _).symm
      _ = Real.exp (2 * Cg * κ) := congrArg Real.exp (by ring)
  have htotal : A ^ 2 ≤ Real.exp (D * κ) * I := by
    calc
      A ^ 2 ≤ Real.exp (Cg * κ) ^ 2 * b ^ 2 := hsquare
      _ ≤ Real.exp (Cg * κ) ^ 2 * (c * I) :=
        mul_le_mul_of_nonneg_left hcmp.1 (sq_nonneg _)
      _ = (c * Real.exp (2 * Cg * κ)) * I := by
        rw [hexp]
        ring
      _ ≤ Real.exp (D * κ) * I :=
        mul_le_mul_of_nonneg_right hcoef hI
  change Real.exp (-(D * κ)) * A ^ 2 ≤ I ∧ J ≤ Real.exp (D * κ) * A ^ 2
  constructor
  · calc
      Real.exp (-(D * κ)) * A ^ 2 ≤
          Real.exp (-(D * κ)) * (Real.exp (D * κ) * I) :=
        mul_le_mul_of_nonneg_left htotal (Real.exp_pos _).le
      _ = I := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
  · exact hcmp.2.trans (mul_le_mul_of_nonneg_right hcoef₀ (sq_nonneg A))

private lemma root_fixed_scale_bounds
    (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M))
    (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M))
    (B : BdryChart M V σ τ)
    (hB : ∀ ρ, 0 < ρ → ρ ≤ B.R →
      ∃ ε > 0, Metric.ball (B.Φ 0) ε ∩ M ⊆ B.Φ '' (halfBox ρ))
    (C₁ : ℝ) (hC₁ : 0 < C₁) (T : ℝ) (hT : 0 < T) :
    ∃ t D : ℝ, 0 < t ∧ t ≤ T ∧ 0 < D ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ),
        ConstOnBoundaryComponents M α →
        IsEigenfunction M V α σ τ ev u →
        ∀ m : HalfModel B.R B.lam B.Lam C₁,
          m.k = Real.sqrt (max ev 0) →
          m.W = (fun z => B.θ z * u (B.Φ z)) →
          ∀ x s : ℝ, |x| ≤ t / 8 → 0 ≤ s → s ≤ t / 8 →
            Real.exp (-(D * (1 + Real.sqrt (max ev 0)))) *
                areaL2 u M ^ 2 ≤ m.ht x s (t / 4) ∧
              m.ht x s (t / 2) ≤
                Real.exp (D * (1 + Real.sqrt (max ev 0))) *
                  areaL2 u M ^ 2 := by
  obtain ⟨K, r₀, hK, hr₀, hr₀_one, harea⟩ :=
    HalfModel.ht_area B.lam_pos B.lam_le hC₁
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hsmall : 0 < min T r₀ := by positivity
  obtain ⟨U, hU, hUsmall, hUbox⟩ :=
    root_scale_exists B.R K (min T r₀) B.R_pos hK hsmall
  obtain ⟨t, D, ht, htU, hD, hmass⟩ :=
    root_chart_area_bounds M hM V hV σ τ hσ hσ0 hτ B hB K U hK hU
  have htT : t ≤ T := htU.trans (hUsmall.trans (min_le_left _ _))
  have htr₀ : t ≤ r₀ := htU.trans (hUsmall.trans (min_le_right _ _))
  let cL : ℝ := K⁻¹ * (t / 4) ^ 5
  let cU : ℝ := K * (t / 2) ^ 5
  let aL : ℝ := K * (t / 4)
  let aU : ℝ := K * (t / 2)
  let C : ℝ := D + |Real.log cL| + |Real.log cU| + K * t + 1
  have hcL : 0 < cL := by
    dsimp [cL]
    positivity
  have hcU : 0 < cU := by
    dsimp [cU]
    positivity
  have haL : 0 ≤ aL := by
    dsimp [aL]
    positivity
  have haU : 0 ≤ aU := by
    dsimp [aU]
    positivity
  have hCpos : 0 < C := by
    change 0 < D + |Real.log cL| + |Real.log cU| + K * t + 1
    positivity
  have hCL : |Real.log cL| + aL + D ≤ C := by
    change |Real.log cL| + K * (t / 4) + D ≤
      D + |Real.log cL| + |Real.log cU| + K * t + 1
    nlinarith [abs_nonneg (Real.log cU), mul_pos hKpos ht]
  have hCU : |Real.log cU| + aU + D ≤ C := by
    change |Real.log cU| + K * (t / 2) + D ≤
      D + |Real.log cL| + |Real.log cU| + K * t + 1
    nlinarith [abs_nonneg (Real.log cL), mul_pos hKpos ht]
  refine ⟨t, C, ht, htT, hCpos, ?_⟩
  intro ev α u hα hu m hk hW x s hx hs hs₁
  have hxU : |x| ≤ U / 8 := by linarith
  have hsU : s ≤ U / 8 := by linarith
  have hb := hUbox x s hxU hs hsU
  have hbquarter :=
    root_box_shrink (le_refl K) hKpos.le
      (show 0 ≤ t / 4 by positivity) (show t / 4 ≤ U by linarith) hb.1 hb.2
  have hbhalf :=
    root_box_shrink (le_refl K) hKpos.le
      (show 0 ≤ t / 2 by positivity) (show t / 2 ≤ U by linarith) hb.1 hb.2
  have hquarter :=
    harea B.R m x s (t / 4) hs (by positivity) (by linarith)
      hbquarter.1 hbquarter.2
  have hhalf :=
    harea B.R m x s (t / 2) hs (by positivity) (by linarith)
      hbhalf.1 hbhalf.2
  have hplanar :
      Real.exp (-(D * (1 + Real.sqrt (max ev 0)))) * areaL2 u M ^ 2 ≤
          m.area x s ((t / 4) / K) ∧
        m.area x s (K * (t / 2)) ≤
          Real.exp (D * (1 + Real.sqrt (max ev 0))) * areaL2 u M ^ 2 := by
    simpa only [HalfModel.area, hW] using
      hmass ev α u hα hu x s hx hs hs₁
  rw [← hk] at hplanar ⊢
  have hκ : 0 ≤ 1 + m.k := by linarith [m.k_nonneg]
  have hDL :
      Real.exp (-(C * (1 + m.k))) ≤
        cL * Real.exp (-(aL * m.k)) * Real.exp (-(D * (1 + m.k))) := by
    calc
      Real.exp (-(C * (1 + m.k))) ≤
          Real.exp (-((|Real.log cL| + aL + D) * (1 + m.k))) :=
        Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_right hCL hκ))
      _ ≤ cL * Real.exp (-(aL * m.k)) * Real.exp (-(D * (1 + m.k))) :=
        (root_exp_product_absorb (D := D) hcL haL m.k_nonneg).1
  have hDU :
      cU * Real.exp (aU * m.k) * Real.exp (D * (1 + m.k)) ≤
        Real.exp (C * (1 + m.k)) := by
    calc
      cU * Real.exp (aU * m.k) * Real.exp (D * (1 + m.k)) ≤
          Real.exp ((|Real.log cU| + aU + D) * (1 + m.k)) :=
        (root_exp_product_absorb (D := D) hcU haU m.k_nonneg).2
      _ ≤ Real.exp (C * (1 + m.k)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCU hκ)
  constructor
  · calc
      Real.exp (-(C * (1 + m.k))) * areaL2 u M ^ 2 ≤
          (cL * Real.exp (-(aL * m.k)) * Real.exp (-(D * (1 + m.k)))) *
            areaL2 u M ^ 2 :=
        mul_le_mul_of_nonneg_right hDL (sq_nonneg _)
      _ = (cL * Real.exp (-(aL * m.k))) *
          (Real.exp (-(D * (1 + m.k))) * areaL2 u M ^ 2) := by ring
      _ ≤ (cL * Real.exp (-(aL * m.k))) * m.area x s ((t / 4) / K) :=
        mul_le_mul_of_nonneg_left hplanar.1 (by positivity)
      _ ≤ m.ht x s (t / 4) := by
        simpa only [cL, aL, mul_assoc, mul_left_comm, mul_comm] using hquarter.1
  · calc
      m.ht x s (t / 2) ≤
          (cU * Real.exp (aU * m.k)) * m.area x s (K * (t / 2)) := by
        simpa only [cU, aU, mul_assoc, mul_left_comm, mul_comm] using hhalf.2
      _ ≤ (cU * Real.exp (aU * m.k)) *
          (Real.exp (D * (1 + m.k)) * areaL2 u M ^ 2) :=
        mul_le_mul_of_nonneg_left hplanar.2 (by positivity)
      _ = (cU * Real.exp (aU * m.k) * Real.exp (D * (1 + m.k))) *
          areaL2 u M ^ 2 := by ring
      _ ≤ Real.exp (C * (1 + m.k)) * areaL2 u M ^ 2 :=
        mul_le_mul_of_nonneg_right hDU (sq_nonneg _)

/-- Heights are positive, and the doubling index at fixed scale is at most `C (1 + √λ)`. -/
theorem root_index (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M))
    (B : BdryChart M V σ τ)
    (hB : ∀ ρ, 0 < ρ → ρ ≤ B.R → ∃ ε > 0, Metric.ball (B.Φ 0) ε ∩ M ⊆ B.Φ '' (halfBox ρ))
    (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ r₁ C : ℝ, 0 < r₁ ∧ 0 < C ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ),
        ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ ev u →
        ∀ m : HalfModel B.R B.lam B.Lam C₁, m.k = Real.sqrt (max ev 0) →
          m.W = (fun z => B.θ z * u (B.Φ z)) →
          (∀ x s r, |x| ≤ r₁ → 0 ≤ s → s ≤ r₁ → 0 < r → r ≤ r₁ → 0 < m.ht x s r) ∧
          ∀ x s r, |x| ≤ r₁ → 0 ≤ s → s ≤ r₁ → 0 < r → 2 * r ≤ r₁ →
            Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r) ≤
              C * (1 + Real.sqrt (max ev 0)) := by
  obtain ⟨Ks, rs, hKs, hrs, hrs_one, hSlope⟩ :=
    HalfModel.slope B.lam_pos B.lam_le hC₁
  obtain ⟨Km, rm, hKm, hrm, hrm_one, hMass⟩ :=
    HalfModel.ht_mass B.lam_pos B.lam_le hC₁
  have hK : 1 ≤ max Ks Km := hKs.trans (le_max_left _ _)
  have hsmall : 0 < min rs rm := by positivity
  obtain ⟨T, hT, hTsmall, hbox⟩ :=
    root_scale_exists B.R (max Ks Km) (min rs rm) B.R_pos hK hsmall
  obtain ⟨t, D, ht, htT, hD, hfixed⟩ :=
    root_fixed_scale_bounds M hM V hV σ τ hσ hσ0 hτ B hB C₁ hC₁ T hT
  have htrs : t ≤ rs :=
    htT.trans (hTsmall.trans (min_le_left _ _))
  have htrm : t ≤ rm :=
    htT.trans (hTsmall.trans (min_le_right _ _))
  have hgeometry (x s : ℝ)
      (hx : |x| ≤ t / 8) (hs : 0 ≤ s) (hs₁ : s ≤ t / 8) :
      (|x| + Ks * t < B.R ∧ s + Ks * t < B.R) ∧
        (|x| + Km * t < B.R ∧ s + Km * t < B.R) := by
    have hxT : |x| ≤ T / 8 := by linarith
    have hsT : s ≤ T / 8 := by linarith
    have hb := hbox x s hxT hs hsT
    have hKzero : 0 ≤ max Ks Km := by linarith
    exact ⟨root_box_shrink (le_max_left Ks Km) hKzero ht.le htT hb.1 hb.2,
      root_box_shrink (le_max_right Ks Km) hKzero ht.le htT hb.1 hb.2⟩
  obtain ⟨Cg, hCg, hgrowth⟩ :=
    global_growth M hM V hV σ τ hσ hσ0 hτ 1 zero_lt_one
  have hKspos : 0 < Ks := lt_of_lt_of_le zero_lt_one hKs
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < Ks * (Ks * Real.log 2 + 2 * D) := by positivity
  refine ⟨t / 8, Ks * (Ks * Real.log 2 + 2 * D), by positivity, hC, ?_⟩
  intro ev α u hα hu m hk hW
  have hA : 0 < areaL2 u M := (hgrowth ev α u hα hu).1
  have hslopes : ∀ x s : ℝ, |x| ≤ t / 8 → 0 ≤ s → s ≤ t / 8 →
      YauNodal.Boundary.SlopeBound Ks 0 t (m.ht x s) := by
    intro x s hx hs hs₁
    have hb := hgeometry x s hx hs hs₁
    have hbounds := hfixed ev α u hα hu m hk hW x s hx hs hs₁
    have hquarter : 0 < m.ht x s (t / 4) := by
      apply lt_of_lt_of_le _ hbounds.1
      exact mul_pos (Real.exp_pos _) (by positivity)
    have hmono :=
      (hMass B.R m x s t hs ht htrm hb.2.1 hb.2.2).2.2
    have hHt : 0 < m.ht x s t :=
      lt_of_lt_of_le hquarter (hmono (t / 4) (by linarith) (by linarith))
    exact hSlope B.R m x s t hs ht htrs hb.1.1 hb.1.2 hHt
  constructor
  · intro x s r hx hs hs₁ hr hr₁
    have hcon := root_slope_consequences hKs ht (hslopes x s hx hs hs₁)
    exact hcon.1 r hr (by linarith)
  · intro x s r hx hs hs₁ hr hr₁
    have hcon := root_slope_consequences hKs ht (hslopes x s hx hs hs₁)
    have hbounds := hfixed ev α u hα hu m hk hW x s hx hs hs₁
    have hhalf : 0 < m.ht x s (t / 2) :=
      hcon.1 (t / 2) (by linarith) (by linarith)
    have hgap :
        Real.log (m.ht x s (t / 2)) - Real.log (m.ht x s (t / 4)) ≤
          2 * D * (1 + Real.sqrt (max ev 0)) :=
      root_log_gap hA hhalf hbounds.1 hbounds.2
    have hκ : 1 ≤ 1 + Real.sqrt (max ev 0) := by
      linarith [Real.sqrt_nonneg (max ev 0)]
    have hbase : 0 ≤ Ks * Real.log 2 := mul_nonneg hKspos.le hlogtwo.le
    have habsorb :
        Ks * Real.log 2 ≤ Ks * Real.log 2 * (1 + Real.sqrt (max ev 0)) :=
      le_mul_of_one_le_right hbase hκ
    calc
      Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r) ≤
          Ks * (Ks * Real.log 2 +
            (Real.log (m.ht x s (t / 2)) - Real.log (m.ht x s (t / 4)))) :=
        hcon.2 r hr hr₁
      _ ≤ Ks * (Ks * Real.log 2 + 2 * D * (1 + Real.sqrt (max ev 0))) :=
        mul_le_mul_of_nonneg_left (by linarith [hgap]) hKspos.le
      _ ≤ Ks * (Ks * Real.log 2 * (1 + Real.sqrt (max ev 0)) +
          2 * D * (1 + Real.sqrt (max ev 0))) :=
        mul_le_mul_of_nonneg_left (by linarith [habsorb]) hKspos.le
      _ = (Ks * (Ks * Real.log 2 + 2 * D)) *
          (1 + Real.sqrt (max ev 0)) := by ring

end YauNodal.Surface
