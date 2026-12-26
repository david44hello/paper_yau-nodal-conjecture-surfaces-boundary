-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Proofs.Reduction
public import YauNodal.Proofs.RootGrowth

/-!
# Theorem 3.3, Theorem 1.2(a) and Corollary 3.4 without a hypothesis

`plane_bound` is Theorem 3.3 of the paper. A solution `u` of `Δu + k² q u = 0` near a root square
of center `c` and side `ℓ₀` is rescaled to `U(X) = u(c + ℓ₀ X)`, a unit wave of frequency
`K = k ℓ₀` in the sense of OAI/Analysis/NodalLength. For `K` below a constant the local bound
`unit_wave_length` applies, above it `square_length_linear`.

Unique continuation (`mass_ne_zero`) follows from `unit_wave_length`: a solution that vanishes
near a point but not on a small disk about a nearby point would have a zero set of finite length
that contains an open set.
-/

@[expose] public section


noncomputable section

namespace YauNodal

open Set Filter Metric MeasureTheory Laplacian
open OAI OAI.SharpNodal.Profiles
open scoped ContDiff ENNReal Topology

namespace Bridge

/-! ## Coordinates -/

theorem coordPartial_abs_le (f : Plane → ℝ) (i : Fin 2) (x : Plane) :
    |SharpNodal.coordPartial f i x| ≤ ‖fderiv ℝ f x‖ := by
  have h := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  simpa [SharpNodal.coordPartial] using h

/-- The coordinate Laplacian of the source is Mathlib's Laplacian on smooth functions. -/
theorem euclideanLaplacian_eq {Ω : Set Plane} (hΩ : IsOpen Ω) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {x : Plane} (hx : x ∈ Ω) :
    SharpNodal.Carleman.euclideanLaplacian f x = Δ f x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr (le_top : (1 + 1 : ℕ∞) ≤ ⊤))).differentiableAt (by norm_num)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply]
  change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-! ## Masses of a continuous function on a disk -/

variable {Ω : Set Plane} {u : Plane → ℝ}

theorem mass_eq_integral (hu : ContinuousOn u Ω) {c : Plane} {r : ℝ}
    (hball : closedBall c r ⊆ Ω) :
    centeredMass 0 u c r = ENNReal.ofReal (∫ x in ball c r, u x ^ 2) := by
  have hi : IntegrableOn (fun x => u x ^ 2) (ball c r) :=
    (((hu.mono hball).pow 2).integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  rw [← plainMass_center, plainMass]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _)).symm

theorem eq_zero_of_mass (hu : ContinuousOn u Ω) {c : Plane} {r : ℝ} (hball : ball c r ⊆ Ω)
    (hm : centeredMass 0 u c r = 0) : ∀ x ∈ ball c r, u x = 0 := by
  have hc := hu.mono hball
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (u x ^ 2)) (volume.restrict (ball c r)) :=
    ((hc.pow 2).aemeasurable measurableSet_ball).ennreal_ofReal
  rw [← plainMass_center, plainMass, lintegral_eq_zero_iff' hmeas] at hm
  have hae : u =ᵐ[volume.restrict (ball c r)] fun _ => 0 := by
    filter_upwards [hm] with x hx
    have h0 : u x ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h0 (sq_nonneg _))
  exact Measure.eqOn_open_of_ae_eq hae isOpen_ball hc continuousOn_const

/-! ## The rescaled wave -/

theorem rescale_mapsTo {c : Plane} {s : ℝ} (hs : 0 < s) (hball : closedBall c (1000 * s) ⊆ Ω) :
    MapsTo (rescaleMap c s) (ball 0 1000) Ω := by
  intro x hx
  apply hball
  rw [mem_ball_zero_iff] at hx
  rw [mem_closedBall, dist_eq_norm, rescaleMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs, mul_comm]
  exact mul_le_mul_of_nonneg_right hx.le hs.le

/-- `U(X) = u(c + s X)` and `p(X) = q(c + s X)` with frequency `k s` and physical side `s`. -/
def wave {Λ₀ Λ₁ : ℝ} {q : Plane → ℝ} {k : ℝ} (hΩ : IsOpen Ω) (hq : InCoeffClass Ω Λ₀ Λ₁ q)
    (hu : ContDiffOn ℝ ∞ u Ω) (heq : ∀ x ∈ Ω, Δ u x + k ^ 2 * q x * u x = 0)
    {Cp : ℝ} (h0 : Λ₀ ≤ Cp) (h1 : Λ₁ ≤ Cp) {c : Plane} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hball : closedBall c (1000 * s) ⊆ Ω) {a₀ : ℝ} (ha : a₀ ≤ k * s)
    (hm : centeredMass 0 u c s ≠ 0) : ScaledWave Cp a₀ where
  p := q ∘ rescaleMap c s
  U := u ∘ rescaleMap c s
  K := k * s
  frequency_lower := ha
  smooth_p := hq.1.comp (smooth_rescaleMap _ _).contDiffOn (rescale_mapsTo hs hball)
  smooth_U := hu.comp (smooth_rescaleMap _ _).contDiffOn (rescale_mapsTo hs hball)
  coefficient_bound := fun x hx => (hq.2.1 _ (rescale_mapsTo hs hball hx)).trans h0
  derivative_bound := by
    intro i x hx
    have hmap := rescale_mapsTo hs hball hx
    rw [partial_rescale_local hΩ hq.1 _ _ x hmap i, abs_mul, abs_of_pos hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans
      ((coordPartial_abs_le q i _).trans ((hq.2.2 _ hmap).trans h1))
  equation := by
    intro x hx
    have hmap := rescale_mapsTo hs hball hx
    rw [laplacian_rescale_local hΩ hu _ _ x hmap, euclideanLaplacian_eq hΩ hu hmap]
    dsimp only [Function.comp_apply]
    calc
      _ = s ^ 2 * (Δ u (rescaleMap c s x) +
          k ^ 2 * q (rescaleMap c s x) * u (rescaleMap c s x)) := by ring
      _ = 0 := by rw [heq _ hmap, mul_zero]
  inner_nonzero := by
    have he := centeredMass_rescale (0 : Plane) u c 0 hs 1
    rw [smul_zero, show rescaleMap c s 0 = c by simp [rescaleMap], mul_one] at he
    rw [he]
    exact mul_ne_zero (by simp [hs.ne']) hm
  outer_finite := by
    have he := centeredMass_rescale (0 : Plane) u c 0 hs 1000
    rw [smul_zero, show rescaleMap c s 0 = c by simp [rescaleMap]] at he
    rw [he, mul_comm s 1000, mass_eq_integral hu.continuousOn hball]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  side := s
  side_pos := hs
  side_le_one := hs1
  physical_derivative := by
    intro i x hx
    have hmap := rescale_mapsTo hs hball hx
    rw [partial_rescale_local hΩ hq.1 _ _ x hmap i, abs_mul, abs_of_pos hs, mul_comm Cp]
    exact mul_le_mul_of_nonneg_left
      ((coordPartial_abs_le q i _).trans ((hq.2.2 _ hmap).trans h1)) hs.le

/-! ## Unique continuation -/

/-- A nonempty open set of the plane has infinite length. -/
theorem hausdorff_one_open {V : Set Plane} (hV : IsOpen V) (hne : V.Nonempty) :
    μH[1] V = ⊤ := by
  have hhaar : (μH[Module.finrank ℝ Plane] : Measure Plane).IsAddHaarMeasure := inferInstance
  have hdim : ((Module.finrank ℝ Plane : ℕ) : ℝ) = 2 := by simp
  rcases Measure.hausdorffMeasure_zero_or_top
    (show (1 : ℝ) < (Module.finrank ℝ Plane : ℕ) by rw [hdim]; norm_num) V with h | h
  · exact absurd h (hV.measure_pos _ hne).ne'
  · exact h

/-- Unique continuation: a solution that is not identically zero on the connected open set `Ω`
has positive mass on every disk in `Ω`. -/
theorem mass_ne_zero {Λ₀ Λ₁ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ₁ : 0 < Λ₁) {q : Plane → ℝ} {k : ℝ}
    (hset : Setting31 Λ₀ Λ₁ Ω q k u) {y : Plane} {r : ℝ} (hr : 0 < r) (hsub : ball y r ⊆ Ω) :
    centeredMass 0 u y r ≠ 0 := by
  obtain ⟨hΩ, hconn, hq, hk, hu, heq, x₀, hx₀, hux₀⟩ := hset
  obtain ⟨δ, L, hδ, -, hlen⟩ := unit_wave_length
  set Z : Set Plane := {x | ∀ᶠ z in 𝓝 x, u z = 0} with hZ
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hZu : ∀ z ∈ Z, u z = 0 := fun z hz => hz.self_of_nhds
  have hmem : ∀ z s, 0 < s → ball z s ⊆ Ω → centeredMass 0 u z s = 0 → z ∈ Z := by
    intro z s hs hzs hm
    filter_upwards [ball_mem_nhds z hs] with w hw
    exact eq_zero_of_mass hu.continuousOn hzs hm w hw
  intro hm
  refine hux₀ (hZu x₀ (hconn.isPreconnected.subset_of_closure_inter_subset hZo
    ⟨y, hsub (mem_ball_self hr), hmem y r hr hsub hm⟩ ?_ hx₀))
  rintro x ⟨hxcl, hxΩ⟩
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
  set Cp := Λ₀ + Λ₁ with hCp
  have hCp0 : 0 < Cp := by positivity
  set s := min 1 (min (R / 2000) (δ / (k ^ 2 * Cp))) with hsdef
  have hs : 0 < s := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsR : s ≤ R / 2000 := (min_le_right _ _).trans (min_le_left _ _)
  have hsδ : s ≤ δ / (k ^ 2 * Cp) := (min_le_right _ _).trans (min_le_right _ _)
  have hball : closedBall x (1000 * s) ⊆ Ω :=
    (closedBall_subset_ball (by linarith)).trans hRsub
  have hball1 : ball x s ⊆ Ω := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans hball
  by_contra hxZ
  have hmx : centeredMass 0 u x s ≠ 0 := fun h => hxZ (hmem x s hs hball1 h)
  have hsmall : (k * s) ^ 2 * Cp ≤ δ := by
    have h1 := (le_div_iff₀ (by positivity : 0 < k ^ 2 * Cp)).mp hsδ
    have h2 : s ^ 2 ≤ s := by nlinarith
    calc (k * s) ^ 2 * Cp = s ^ 2 * (k ^ 2 * Cp) := by ring
      _ ≤ s * (k ^ 2 * Cp) := by gcongr
      _ ≤ δ := h1
  have hfin := hlen (wave (a₀ := k * s) hΩ hq hu heq (by linarith : Λ₀ ≤ Cp)
    (by linarith : Λ₁ ≤ Cp) hs hs1 hball le_rfl hmx).toUnitWave hsmall
  obtain ⟨z, hzZ, hxz⟩ := Metric.mem_closure_iff.mp hxcl s hs
  have hVo : IsOpen (ball (0 : Plane) 1 ∩ rescaleMap x s ⁻¹' Z) :=
    isOpen_ball.inter (hZo.preimage (smooth_rescaleMap x s).continuous)
  have hVne : (ball (0 : Plane) 1 ∩ rescaleMap x s ⁻¹' Z).Nonempty := by
    refine ⟨s⁻¹ • (z - x), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
        inv_mul_lt_iff₀ hs, mul_one, ← dist_eq_norm, dist_comm]
      exact hxz
    · simpa [rescaleMap, smul_smul, hs.ne'] using hzZ
  have htop := hausdorff_one_open hVo hVne
  have hle : μH[1] (ball (0 : Plane) 1 ∩ rescaleMap x s ⁻¹' Z) ≤
      μH[1] {X | X ∈ ball (0 : Plane) 1 ∧ (u ∘ rescaleMap x s) X = 0} :=
    measure_mono fun X hX => ⟨hX.1, hZu _ hX.2⟩
  rw [htop] at hle
  exact absurd (hle.trans hfin) (not_le.mpr ENNReal.ofReal_lt_top)

/-! ## Growth and length in the original coordinates -/

/-- The logarithmic growth `E(Q, 0)` of the paper is the excess of the rescaled wave. -/
theorem growth_eq_excess {c : Plane} {s : ℝ} (hs : 0 < s) (hu : ContinuousOn u Ω)
    (hball : closedBall c (1000 * s) ⊆ Ω) :
    growth u c s = massExcess (centeredMass 0 (u ∘ rescaleMap c s) 0 1000)
      (centeredMass 0 (u ∘ rescaleMap c s) 0 1) := by
  have he := centered_excess_rescale (0 : Plane) u c 0 hs 1000 1
  have hc : rescaleMap c s 0 = c := by simp [rescaleMap]
  rw [smul_zero, hc, mul_one, mul_comm s 1000] at he
  have hball1 : closedBall c s ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hball
  have hI : ∀ r : ℝ, 0 ≤ ∫ x in ball c r, u x ^ 2 := fun r => integral_nonneg fun x => sq_nonneg _
  rw [he, mass_eq_integral hu hball, mass_eq_integral hu hball1, massExcess,
    ENNReal.toReal_ofReal (hI _), ENNReal.toReal_ofReal (hI _), growth, diskL2, diskL2, diskRatio,
    ← Real.sqrt_div (hI _), Real.log_sqrt (div_nonneg (hI _) (hI _))]

/-- Lengths scale by `s`. -/
theorem square_length_le {c : Plane} {s b : ℝ} (hs : 0 < s)
    (h : μH[1] {X : Plane | (∀ j, |X j| ≤ 1 / 2) ∧ (u ∘ rescaleMap c s) X = 0} ≤
      ENNReal.ofReal b) :
    μH[1] (square c s ∩ nodalSet Ω u) ≤ ENNReal.ofReal (s * b) := by
  have hsub : square c s ∩ nodalSet Ω u ⊆ rescaleMap c s ''
      {X : Plane | (∀ j, |X j| ≤ 1 / 2) ∧ (u ∘ rescaleMap c s) X = 0} := by
    rintro x ⟨hxs, -, hux⟩
    have hback : rescaleMap c s (s⁻¹ • (x - c)) = x := by simp [rescaleMap, smul_smul, hs.ne']
    refine ⟨s⁻¹ • (x - c), ⟨fun j => ?_, ?_⟩, hback⟩
    · have hj := hxs j
      rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs),
        inv_mul_le_iff₀ hs]
      linarith
    · rw [Function.comp_apply, hback]
      exact hux
  have hLip := (rescaleMap_lipschitz c hs.le).hausdorffMeasure_image_le (d := 1) (by norm_num)
    {X : Plane | (∀ j, |X j| ≤ 1 / 2) ∧ (u ∘ rescaleMap c s) X = 0}
  rw [ENNReal.rpow_one] at hLip
  change _ ≤ ENNReal.ofReal s * _ at hLip
  refine (measure_mono hsub).trans (hLip.trans ((mul_le_mul' le_rfl h).trans ?_))
  rw [← ENNReal.ofReal_mul hs.le]

theorem square_subset_ball {X : Plane} (hX : ∀ j, |X j| ≤ 1 / 2) : X ∈ ball (0 : Plane) 1 := by
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hX 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hX 1) 2
  rw [sq_abs] at h0 h1
  have hn := EuclideanSpace.real_norm_sq_eq X
  rw [Fin.sum_univ_two] at hn
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg X]

end Bridge

open Bridge

/-- Theorem 3.3 (universal planar multiscale nodal-growth inequality), eq. (3.10). -/
theorem plane_bound (Λ₀ Λ₁ : ℝ) (h₀ : 0 < Λ₀) (h₁ : 0 < Λ₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        Setting31 Λ₀ Λ₁ Ω q k u → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * k + C * ℓ₀ * (1 + growth u c ℓ₀)) := by
  obtain ⟨δ, L, hδ, hL, hlen⟩ := unit_wave_length
  set Cp := Λ₀ + Λ₁ with hCp
  have hCp0 : 0 < Cp := by positivity
  obtain ⟨a₀, B, ha₀, haT, hB, hbig⟩ :=
    square_length_linear hCp0.le (T := min 1 (δ / Cp)) (lt_min one_pos (by positivity))
  have ha1 : a₀ ≤ 1 := haT.trans (min_le_left _ _)
  have haδ : a₀ * Cp ≤ δ := (le_div_iff₀ hCp0).mp (haT.trans (min_le_right _ _))
  refine ⟨L + B, by positivity, ?_⟩
  intro Ω q k u c ℓ₀ hset hroot
  have hset' := hset
  obtain ⟨hΩ, -, hq, hk, hu, heq, -⟩ := hset
  obtain ⟨hℓ, hℓ1, hdisk⟩ := hroot
  have hball : closedBall c (1000 * ℓ₀) ⊆ Ω := by
    refine (closedBall_subset_ball ?_).trans hdisk
    rw [diskRatio]
    linarith
  have hball1 : ball c ℓ₀ ⊆ Ω := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans hball
  have hm : centeredMass 0 u c ℓ₀ ≠ 0 := mass_ne_zero h₀ h₁ hset' hℓ hball1
  have hK : 0 < k * ℓ₀ := mul_pos hk hℓ
  have hgrow := growth_eq_excess hℓ hu.continuousOn hball
  by_cases hcase : a₀ ≤ k * ℓ₀
  · let W := wave (a₀ := a₀) hΩ hq hu heq (by linarith : Λ₀ ≤ Cp) (by linarith : Λ₁ ≤ Cp) hℓ hℓ1
      hball hcase hm
    have hWE : W.excess 0 = growth u c ℓ₀ := by
      rw [hgrow, UnitWave.excess, smul_zero]
      rfl
    have hmass : ∀ y r, 0 < r → ball y r ⊆ ball (0 : Plane) 1000 →
        centeredMass 0 W.U y r ≠ 0 := by
      intro y r hr hyr
      have he := centeredMass_rescale (0 : Plane) u c y hℓ r
      rw [smul_zero] at he
      change centeredMass 0 (u ∘ rescaleMap c ℓ₀) y r ≠ 0
      rw [he]
      refine mul_ne_zero (by simp [hℓ.ne']) (mass_ne_zero h₀ h₁ hset' (mul_pos hℓ hr) ?_)
      intro x hx
      have hxback : rescaleMap c ℓ₀ (ℓ₀⁻¹ • (x - c)) = x := by
        simp [rescaleMap, smul_smul, hℓ.ne']
      rw [← hxback]
      apply rescale_mapsTo hℓ hball
      apply hyr
      rw [← rescaleMap_ball_preimage c hℓ y r, mem_preimage, hxback]
      exact hx
    have hE : 0 ≤ growth u c ℓ₀ := hWE ▸ W.toUnitWave.excess_nonneg 0
    have hmain := hbig W hmass
    rw [hWE] at hmain
    refine (square_length_le hℓ hmain).trans (ENNReal.ofReal_le_ofReal ?_)
    change ℓ₀ * (B * (k * ℓ₀ + growth u c ℓ₀)) ≤ _
    have e1 : 0 ≤ L * (ℓ₀ ^ 2 * k + ℓ₀ * (1 + growth u c ℓ₀)) := by positivity
    have e2 : 0 ≤ B * ℓ₀ := by positivity
    linarith
  · let W := wave (a₀ := k * ℓ₀) hΩ hq hu heq (by linarith : Λ₀ ≤ Cp) (by linarith : Λ₁ ≤ Cp)
      hℓ hℓ1 hball le_rfl hm
    have hWE : W.excess 0 = growth u c ℓ₀ := by
      rw [hgrow, UnitWave.excess, smul_zero]
      rfl
    have hE : 0 ≤ growth u c ℓ₀ := hWE ▸ W.toUnitWave.excess_nonneg 0
    have hlt : k * ℓ₀ < a₀ := not_le.mp hcase
    have hsmall : (k * ℓ₀) ^ 2 * Cp ≤ δ := by
      have h2 : (k * ℓ₀) ^ 2 ≤ a₀ := by nlinarith
      exact (mul_le_mul_of_nonneg_right h2 hCp0.le).trans haδ
    have hmain := hlen W.toUnitWave hsmall
    rw [hWE] at hmain
    have hsq : μH[1] {X : Plane | (∀ j, |X j| ≤ 1 / 2) ∧ (u ∘ rescaleMap c ℓ₀) X = 0} ≤
        ENNReal.ofReal (L * (1 + growth u c ℓ₀)) := by
      refine le_trans (measure_mono ?_) hmain
      exact fun X hX => ⟨square_subset_ball hX.1, hX.2⟩
    refine (square_length_le hℓ hsq).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : 0 ≤ (L + B) * ℓ₀ ^ 2 * k := by positivity
    have e2 : 0 ≤ B * ℓ₀ * (1 + growth u c ℓ₀) := by positivity
    linarith

/-- Theorem 1.2(a), eq. (1.6), and Corollary 3.4, eq. (1.6), without a hypothesis. `V₀` and `V₁`
are any bounds for `|V|` and `|∇V|` on `Ω`. The second conjunct is the case `V ≡ 0`, `λ > 0`,
with `k_{λ,V}` replaced by `√λ`, with the same constant. -/
theorem thm_1_2_a_proved (pPlus Λp : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus : ℝ) (V : Plane → ℝ) (V₀ V₁ lam : ℝ)
          (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        ContDiffOn ℝ ∞ V Ω → (∀ x ∈ Ω, |V x| ≤ V₀) → (∀ x ∈ Ω, ‖fderiv ℝ V x‖ ≤ V₁) →
        ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * (lam - V x) * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt (|lam| + 1 + V₀ + V₁) +
            C * ℓ₀ * (1 + growth u c ℓ₀))) ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus lam : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        0 < lam → ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * lam * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt lam + C * ℓ₀ * (1 + growth u c ℓ₀))) :=
  thm_1_2_a_of plane_bound pPlus Λp

/-- Corollary 3.4 is Theorem 1.2(a). -/
theorem cor_3_4_proved (pPlus Λp : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus : ℝ) (V : Plane → ℝ) (V₀ V₁ lam : ℝ)
          (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        ContDiffOn ℝ ∞ V Ω → (∀ x ∈ Ω, |V x| ≤ V₀) → (∀ x ∈ Ω, ‖fderiv ℝ V x‖ ≤ V₁) →
        ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * (lam - V x) * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt (|lam| + 1 + V₀ + V₁) +
            C * ℓ₀ * (1 + growth u c ℓ₀))) ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus lam : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        0 < lam → ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * lam * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt lam + C * ℓ₀ * (1 + growth u c ℓ₀))) :=
  thm_1_2_a_proved pPlus Λp

end YauNodal
