-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.PlanarArea

/-!
# Three balls for planar integrals
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

private lemma planar_area_nonneg {R lam Lam C₀ : ℝ}
    (m : HalfModel R lam Lam C₀) (x s r : ℝ) :
    0 ≤ m.area x s r := by
  unfold area
  exact integral_nonneg fun z => sq_nonneg (m.W z)

private lemma planar_area_integrable {R lam Lam C₀ : ℝ}
    (m : HalfModel R lam Lam C₀) {x s T : ℝ}
    (hs : 0 ≤ s) (hT : 0 < T)
    (hxR : |x| + T < R) (hsR : s + T < R) :
    IntegrableOn (fun z : E2 => m.W z ^ 2)
      {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < T} := by
  let D : Set E2 :=
    Metric.closedBall (![x, s] : E2) T ∩ {z : E2 | 0 ≤ z 1}
  have hD : IsCompact D := by
    exact (isCompact_closedBall (![x, s] : E2) T).inter_right
      (isClosed_le continuous_const (continuous_apply (1 : Fin 2)))
  have hsub : D ⊆ box R ∩ {z : E2 | 0 ≤ z 1} := by
    intro z hz
    have hnorm : ‖z - ![x, s]‖ ≤ T := by
      have hzball : z ∈ Metric.closedBall (![x, s] : E2) T := hz.1
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hzball
    have hcoord (i : Fin 2) : |(z - ![x, s]) i| ≤ T := by
      calc
        |(z - ![x, s]) i| = ‖(z - ![x, s]) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z - ![x, s]‖ := norm_le_pi_norm _ _
        _ ≤ T := hnorm
    have hx : |z 0 - x| ≤ T := by
      simpa using hcoord 0
    have hsz : |z 1 - s| ≤ T := by
      simpa using hcoord 1
    have hxz : |z 0| < R := by
      calc
        |z 0| = |z 0 - x + x| := by rw [sub_add_cancel]
        _ ≤ |z 0 - x| + |x| := by
          simpa only [Real.norm_eq_abs] using (norm_add_le (z 0 - x) x)
        _ ≤ T + |x| := by linarith only [hx]
        _ < R := by linarith only [hxR]
    have hszR : |z 1| < R := by
      rw [abs_of_nonneg hz.2]
      have hle := le_abs_self (z 1 - s)
      linarith only [hsz, hle, hsR]
    exact ⟨⟨hxz, hszR⟩, hz.2⟩
  have hcont : ContinuousOn (fun z : E2 => m.W z ^ 2) D :=
    (m.cont_W.mono hsub).pow 2
  have hint : IntegrableOn (fun z : E2 => m.W z ^ 2) D := by
    apply ContinuousOn.integrableOn_compact <;> assumption
  exact hint.mono_set (by
    intro z hz
    refine ⟨?_, hz.1.le⟩
    exact Metric.mem_closedBall.mpr (by
      simpa only [dist_eq_norm] using hz.2.le))

private lemma planar_area_mono {R lam Lam C₀ : ℝ}
    (m : HalfModel R lam Lam C₀) {x s u v T : ℝ}
    (hs : 0 ≤ s) (hT : 0 < T)
    (hxR : |x| + T < R) (hsR : s + T < R)
    (huv : u ≤ v) (hvT : v ≤ T) :
    m.area x s u ≤ m.area x s v := by
  have hv : IntegrableOn (fun z : E2 => m.W z ^ 2)
      {z : E2 | 0 < z 1 ∧ ‖z - ![x, s]‖ < v} :=
    (planar_area_integrable m hs hT hxR hsR).mono_set (by
      intro z hz
      exact ⟨hz.1, lt_of_lt_of_le hz.2 hvT⟩)
  unfold area
  apply setIntegral_mono_set hv
  · exact Filter.Eventually.of_forall fun z => sq_nonneg (m.W z)
  · exact Filter.Eventually.of_forall fun z hz =>
      ⟨hz.1, lt_of_lt_of_le hz.2 huv⟩

private lemma slope_log_gap {B u v w : ℝ} {h : ℝ → ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hslope : SlopeBound B 0 w h) :
    Real.log (h v) - Real.log (h u) ≤
      B * Real.log (v / u) *
        (B + (Real.log (h w) - Real.log (h v)) / Real.log (w / v)) := by
  have hratio : 1 < v / u :=
    (lt_div_iff₀ hu).2 (by simpa using huv)
  have hlog : 0 < Real.log (v / u) := Real.log_pos hratio
  have hh := (div_le_iff₀ hlog).mp
    (hslope.2 u v v w hu huv le_rfl hvw le_rfl)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

private lemma exp_weighted_interpolation
    (B u v w q₁ q₂ q₄ d₁ d₂ d₄ : ℝ)
    (hB : 0 < B) (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₄ : 0 < q₄)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₄ : 0 ≤ d₄) :
    ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ < 1 ∧
      ∀ (k a b c H₁ H₂ H₄ : ℝ),
        0 ≤ k → 0 ≤ a → 0 ≤ b → 0 ≤ c →
        0 < H₁ → 0 < H₂ → 0 < H₄ →
        q₂ * Real.exp (-(d₂ * k)) * a ≤ H₂ →
        H₁ ≤ q₁ * Real.exp (d₁ * k) * b →
        H₄ ≤ q₄ * Real.exp (d₄ * k) * c →
        Real.log H₂ - Real.log H₁ ≤
          B * Real.log (v / u) *
            (B + (Real.log H₄ - Real.log H₂) / Real.log (w / v)) →
        a ≤ Real.exp (C * (1 + k)) * b ^ ϑ * c ^ (1 - ϑ) := by
  let γ : ℝ := B * Real.log (v / u)
  let D : ℝ := Real.log (w / v)
  have hv : 0 < v := hu.trans huv
  have hlogu : 0 < Real.log (v / u) :=
    Real.log_pos ((lt_div_iff₀ hu).2 (by simpa using huv))
  have hγ : 0 < γ := mul_pos hB hlogu
  have hD : 0 < D :=
    Real.log_pos ((lt_div_iff₀ hv).2 (by simpa using hvw))
  have hsum : 0 < D + γ := add_pos hD hγ
  let ϑ : ℝ := D / (D + γ)
  have hϑ : 0 < ϑ := div_pos hD hsum
  have hϑ1 : ϑ < 1 := by
    dsimp only [ϑ]
    apply (div_lt_iff₀ hsum).2
    linarith only [hγ]
  let E : ℝ :=
    ϑ * Real.log q₁ + (1 - ϑ) * Real.log q₄ + ϑ * γ * B - Real.log q₂
  let F : ℝ := d₂ + ϑ * d₁ + (1 - ϑ) * d₄
  let C : ℝ := 1 + |E| + |F|
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, ϑ, hC, hϑ, hϑ1, ?_⟩
  intro k a b c H₁ H₂ H₄ hk ha hb hc hH₁ hH₂ hH₄ hlo hup₁ hup₄ hgap
  by_cases ha0 : a = 0
  · rw [ha0]
    exact mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hb _))
      (Real.rpow_nonneg hc _)
  have hapos : 0 < a := by
    by_contra h
    exact ha0 (le_antisymm (le_of_not_gt h) ha)
  have hbpos : 0 < b := by
    by_contra h
    have hnonpos : q₁ * Real.exp (d₁ * k) * b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h)
    linarith only [hH₁, hup₁, hnonpos]
  have hcpos : 0 < c := by
    by_contra h
    have hnonpos : q₄ * Real.exp (d₄ * k) * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h)
    linarith only [hH₄, hup₄, hnonpos]
  have log_product (q d z : ℝ) (hq : 0 < q) (hz : 0 < z) :
      Real.log (q * Real.exp d * z) = Real.log q + d + Real.log z := by
    rw [Real.log_mul (ne_of_gt (mul_pos hq (Real.exp_pos d))) (ne_of_gt hz),
      Real.log_mul (ne_of_gt hq) (ne_of_gt (Real.exp_pos d)),
      Real.log_exp]
  have hloga := Real.log_le_log
    (show 0 < q₂ * Real.exp (-(d₂ * k)) * a by positivity) hlo
  rw [log_product q₂ (-(d₂ * k)) a hq₂ hapos] at hloga
  have hlogb := Real.log_le_log hH₁ hup₁
  rw [log_product q₁ (d₁ * k) b hq₁ hbpos] at hlogb
  have hlogc := Real.log_le_log hH₄ hup₄
  rw [log_product q₄ (d₄ * k) c hq₄ hcpos] at hlogc
  change Real.log H₂ - Real.log H₁ ≤
    γ * (B + (Real.log H₄ - Real.log H₂) / D) at hgap
  have hgapD := mul_le_mul_of_nonneg_right hgap hD.le
  have hcancel :
      (γ * (B + (Real.log H₄ - Real.log H₂) / D)) * D =
        γ * B * D + γ * (Real.log H₄ - Real.log H₂) := by
    field_simp [ne_of_gt hD] <;> ring
  rw [hcancel] at hgapD
  have hlogH :
      Real.log H₂ ≤
        ϑ * Real.log H₁ + (1 - ϑ) * Real.log H₄ + ϑ * γ * B := by
    have hbase :
        Real.log H₂ ≤
          (D * Real.log H₁ + γ * Real.log H₄ + γ * B * D) / (D + γ) :=
      (le_div_iff₀ hsum).2 (by nlinarith only [hgapD])
    have hid :
        (D * Real.log H₁ + γ * Real.log H₄ + γ * B * D) / (D + γ) =
          ϑ * Real.log H₁ + (1 - ϑ) * Real.log H₄ + ϑ * γ * B := by
      dsimp only [ϑ]
      field_simp [ne_of_gt hsum] <;> ring
    rw [hid] at hbase
    exact hbase
  have hbweighted := mul_le_mul_of_nonneg_left hlogb hϑ.le
  have hcweighted :=
    mul_le_mul_of_nonneg_left hlogc (show 0 ≤ 1 - ϑ by linarith only [hϑ1])
  have hcollect :
      Real.log a ≤
        ϑ * Real.log b + (1 - ϑ) * Real.log c + E + F * k := by
    dsimp only [E, F]
    nlinarith only [hloga, hlogH, hbweighted, hcweighted]
  have hEC : E ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self E, abs_nonneg F]
  have hFC : F ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self F, abs_nonneg E]
  have hcost : E + F * k ≤ C * (1 + k) := by
    have hh := mul_le_mul_of_nonneg_right hFC hk
    nlinarith only [hEC, hh]
  have hlogfinal :
      Real.log a ≤
        C * (1 + k) + ϑ * Real.log b + (1 - ϑ) * Real.log c := by
    linarith only [hcollect, hcost]
  calc
    a = Real.exp (Real.log a) := (Real.exp_log hapos).symm
    _ ≤ Real.exp (C * (1 + k) + ϑ * Real.log b + (1 - ϑ) * Real.log c) :=
      Real.exp_le_exp.mpr hlogfinal
    _ = Real.exp (C * (1 + k)) * b ^ ϑ * c ^ (1 - ϑ) := by
      rw [Real.rpow_def_of_pos hbpos, Real.rpow_def_of_pos hcpos]
      simp only [Real.exp_add, mul_comm ϑ (Real.log b),
        mul_comm (1 - ϑ) (Real.log c)]

private lemma scalar_three_area
    (A B r ρ : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ < 1 ∧
      ∀ (k a b c : ℝ) (h : ℝ → ℝ),
        0 ≤ k → 0 ≤ a → 0 ≤ b → 0 ≤ c →
        A⁻¹ * (A * r) ^ 5 * Real.exp (-(A * k * (A * r))) * a ≤ h (A * r) →
        h (ρ / (2 * A)) ≤
          A * (ρ / (2 * A)) ^ 5 * Real.exp (A * k * (ρ / (2 * A))) * b →
        h (4 * A * r) ≤
          A * (4 * A * r) ^ 5 * Real.exp (A * k * (4 * A * r)) * c →
        (h (4 * A * r) ≤ 0 → a = 0) →
        (0 < h (4 * A * r) → SlopeBound B 0 (4 * A * r) h) →
        a ≤ Real.exp (C * (1 + k)) * b ^ ϑ * c ^ (1 - ϑ) := by
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  let u : ℝ := ρ / (2 * A)
  let v : ℝ := A * r
  let w : ℝ := 4 * A * r
  have hu : 0 < u := by
    dsimp [u]
    positivity
  have har : r ≤ A * r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hr.le
  have hu_half : u ≤ r / 2 := by
    dsimp [u]
    apply (div_le_iff₀ (show 0 < 2 * A by positivity)).2
    nlinarith
  have huv : u < v := by
    dsimp [v]
    exact lt_of_lt_of_le (lt_of_le_of_lt hu_half (by linarith)) har
  have hvw : v < w := by
    dsimp [v, w]
    nlinarith [mul_pos hApos hr]
  have hv : 0 < v := lt_trans hu huv
  have hw : 0 < w := lt_trans hv hvw
  obtain ⟨C, ϑ, hC, hϑ, hϑ1, hinterp⟩ :=
    exp_weighted_interpolation B u v w
      (A * u ^ 5) (A⁻¹ * v ^ 5) (A * w ^ 5)
      (A * u) (A * v) (A * w)
      hBpos hu huv hvw
      (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity)
  refine ⟨C, ϑ, hC, hϑ, hϑ1, ?_⟩
  intro k a b c h hk ha hb hc hlo hup₁ hup₄ hzero hslope
  by_cases hwpos : 0 < h w
  · have hs := hslope hwpos
    have huH : 0 < h u := hs.1 u hu (le_of_lt (lt_trans huv hvw))
    have hvH : 0 < h v := hs.1 v hv hvw.le
    refine hinterp k a b c (h u) (h v) (h w)
      hk ha hb hc huH hvH hwpos ?_ ?_ ?_ ?_
    · simpa only [v, mul_assoc, mul_comm, mul_left_comm] using hlo
    · simpa only [u, mul_assoc, mul_comm, mul_left_comm] using hup₁
    · simpa only [w, mul_assoc, mul_comm, mul_left_comm] using hup₄
    · exact slope_log_gap hu huv hvw hs
  · have ha0 : a = 0 := hzero (le_of_not_gt hwpos)
    rw [ha0]
    exact mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hb _))
      (Real.rpow_nonneg hc _)

/-- Three balls for the planar model, with constants that depend on `k` only through `e^{C(1+k)}`. -/
theorem three_area (hlam : 0 < lam) (hLam : lam ≤ Lam) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ K r₁ : ℝ, 1 ≤ K ∧ 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ → ∀ ρ, 0 < ρ → ρ ≤ r →
      ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ < 1 ∧
        ∀ (R : ℝ) (m : HalfModel R lam Lam C₀) (x s : ℝ), 0 ≤ s → |x| + K * r < R → s + K * r < R →
          m.area x s r ≤
            Real.exp (C * (1 + m.k)) * m.area x s ρ ^ ϑ * m.area x s (K * r) ^ (1 - ϑ) := by
  obtain ⟨B, rb, hB, hrb, hrb1, hslope⟩ := slope hlam hLam hC₀
  obtain ⟨A, ra, hA, hra, hra1, harea⟩ := ht_area hlam hLam hC₀
  let L : ℝ := max A B
  let K : ℝ := 16 * L ^ 2
  let r₁ : ℝ := min ra rb / (16 * L)
  have hAL : A ≤ L := le_max_left A B
  have hBL : B ≤ L := le_max_right A B
  have hL : 1 ≤ L := hA.trans hAL
  have hApos : 0 < A := by linarith
  have hLpos : 0 < L := by linarith
  have hLsq : 1 ≤ L ^ 2 := by
    nlinarith [sq_nonneg (L - 1)]
  have hK16 : 16 ≤ K := by
    dsimp [K]
    nlinarith
  have hK : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hr₁pos : 0 < r₁ := by
    dsimp [r₁]
    exact div_pos (lt_min hra hrb) (by positivity)
  have hA2 : A ^ 2 ≤ L ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAL)
      (show 0 ≤ L + A by positivity)]
  have hBA : B * A ≤ L ^ 2 := by
    calc
      B * A ≤ L * A := mul_le_mul_of_nonneg_right hBL hApos.le
      _ ≤ L * L := mul_le_mul_of_nonneg_left hAL hLpos.le
      _ = L ^ 2 := by ring
  refine ⟨K, r₁, hK, hr₁pos, ?_⟩
  intro r hr hrr₁ ρ hρ hρr
  have htop : 0 < K * r := mul_pos hKpos hr
  have hrTop : r ≤ K * r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hr.le
  have hρTop : ρ ≤ K * r := hρr.trans hrTop
  have h4rTop : 4 * r ≤ K * r := by
    have hh := mul_le_mul_of_nonneg_right hK16 hr.le
    nlinarith
  have hscale : 16 * L * r ≤ min ra rb := by
    have hh : r * (16 * L) ≤ min ra rb :=
      (le_div_iff₀ (show 0 < 16 * L by positivity)).mp hrr₁
    nlinarith
  have h4time : 4 * A * r ≤ min ra rb := by
    have hh := mul_le_mul_of_nonneg_right hAL hr.le
    have hlr : 0 ≤ L * r := mul_nonneg hLpos.le hr.le
    nlinarith
  have hAAbox : A * (4 * A * r) ≤ K * r := by
    have hh := mul_le_mul_of_nonneg_right hA2 hr.le
    have hn : 0 ≤ L ^ 2 * r := mul_nonneg (sq_nonneg L) hr.le
    dsimp [K]
    nlinarith
  have hBAbox : B * (4 * A * r) ≤ K * r := by
    have hh := mul_le_mul_of_nonneg_right hBA hr.le
    have hn : 0 ≤ L ^ 2 * r := mul_nonneg (sq_nonneg L) hr.le
    dsimp [K]
    nlinarith
  have h4pos : 0 < 4 * A * r := by positivity
  have hv4 : A * r ≤ 4 * A * r := by
    nlinarith [mul_pos hApos hr]
  have hr4 : r ≤ 4 * A * r := by
    have hh := mul_le_mul_of_nonneg_right hA hr.le
    nlinarith
  have hsmall : ρ / (2 * A) ≤ r := by
    apply (div_le_iff₀ (show 0 < 2 * A by positivity)).2
    have hh := mul_le_mul_of_nonneg_right hA hr.le
    nlinarith
  have hu4 : ρ / (2 * A) ≤ 4 * A * r := hsmall.trans hr4
  have hsmallProd : A * (ρ / (2 * A)) = ρ / 2 := by
    field_simp [ne_of_gt hApos] <;> ring
  have hvdiv : A * r / A = r := by
    field_simp [ne_of_gt hApos] <;> ring
  have h4div : 4 * A * r / A = 4 * r := by
    field_simp [ne_of_gt hApos] <;> ring
  obtain ⟨C, ϑ, hC, hϑ, hϑ1, hscalar⟩ :=
    scalar_three_area A B r ρ hA hB hr hρ hρr
  refine ⟨C, ϑ, hC, hϑ, hϑ1, ?_⟩
  intro R m x s hs hxR hsR
  have hmono (u v : ℝ) (huv : u ≤ v) (hv : v ≤ K * r) :
      m.area x s u ≤ m.area x s v :=
    planar_area_mono m hs htop hxR hsR huv hv
  have hareaLocal (t : ℝ) (ht : 0 < t) (ht4 : t ≤ 4 * A * r) :
      A⁻¹ * t ^ 5 * Real.exp (-(A * m.k * t)) * m.area x s (t / A) ≤
          m.ht x s t ∧
        m.ht x s t ≤
          A * t ^ 5 * Real.exp (A * m.k * t) * m.area x s (A * t) := by
    have hAt : A * t ≤ K * r :=
      (mul_le_mul_of_nonneg_left ht4 hApos.le).trans hAAbox
    exact harea R m x s t hs ht
      (ht4.trans (h4time.trans (min_le_left ra rb)))
      (by linarith only [hxR, hAt])
      (by linarith only [hsR, hAt])
  have hcomp₂ := (hareaLocal (A * r) (by positivity) hv4).1
  rw [hvdiv] at hcomp₂
  have hcomp₁ := (hareaLocal (ρ / (2 * A)) (by positivity) hu4).2
  have hmon₁ :
      m.area x s (A * (ρ / (2 * A))) ≤ m.area x s ρ := by
    apply hmono _ _ ?_ hρTop
    rw [hsmallProd]
    linarith
  have hfac₁ :
      0 ≤ A * (ρ / (2 * A)) ^ 5 *
        Real.exp (A * m.k * (ρ / (2 * A))) := by positivity
  have hupper₁ := hcomp₁.trans (mul_le_mul_of_nonneg_left hmon₁ hfac₁)
  have hcomp₄ := (hareaLocal (4 * A * r) h4pos le_rfl).2
  have hmon₄ :
      m.area x s (A * (4 * A * r)) ≤ m.area x s (K * r) :=
    hmono _ _ hAAbox le_rfl
  have hfac₄ :
      0 ≤ A * (4 * A * r) ^ 5 *
        Real.exp (A * m.k * (4 * A * r)) := by positivity
  have hupper₄ := hcomp₄.trans (mul_le_mul_of_nonneg_left hmon₄ hfac₄)
  have hzero (hz : m.ht x s (4 * A * r) ≤ 0) :
      m.area x s r = 0 := by
    have hh := (hareaLocal (4 * A * r) h4pos le_rfl).1
    rw [h4div] at hh
    have hcoef :
        0 < A⁻¹ * (4 * A * r) ^ 5 *
          Real.exp (-(A * m.k * (4 * A * r))) := by positivity
    have ha4le : m.area x s (4 * r) ≤ 0 := by
      by_contra h
      have hpos := mul_pos hcoef (lt_of_not_ge h)
      exact (not_lt_of_ge (hh.trans hz)) hpos
    have har4 : m.area x s r ≤ m.area x s (4 * r) :=
      hmono r (4 * r) (by linarith) h4rTop
    exact le_antisymm (har4.trans ha4le) (planar_area_nonneg m x s r)
  have hsl (hh : 0 < m.ht x s (4 * A * r)) :
      SlopeBound B 0 (4 * A * r) (m.ht x s) := by
    exact hslope R m x s (4 * A * r) hs h4pos
      (h4time.trans (min_le_right ra rb))
      (by linarith only [hxR, hBAbox])
      (by linarith only [hsR, hBAbox]) hh
  exact hscalar m.k (m.area x s r) (m.area x s ρ)
    (m.area x s (K * r)) (m.ht x s)
    m.k_nonneg (planar_area_nonneg m x s r)
    (planar_area_nonneg m x s ρ) (planar_area_nonneg m x s (K * r))
    hcomp₂ hupper₁ hupper₄ hzero hsl

end YauNodal.Boundary.HalfModel
