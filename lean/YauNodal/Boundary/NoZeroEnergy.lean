-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroWeak
public import YauNodal.Boundary.NoZeroShift

/-!
# The energy inequality and difference quotients, for Lemma 4.5
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

/-- The part `s > 0` of a box. -/
def bx (r : ℝ) : Set E2 := {z ∈ box r | 0 < z 1}

theorem bx_eq (r : ℝ) : bx r = half ∩ box r := by
  ext z; exact and_comm

theorem measurableSet_bx (r : ℝ) : MeasurableSet (bx r) := by
  rw [bx_eq]; exact measurableSet_half.inter (isOpen_box r).measurableSet

theorem bx_mono {r r' : ℝ} (h : r ≤ r') : bx r ⊆ bx r' := fun _ hz =>
  ⟨⟨hz.1.1.trans_le h, hz.1.2.trans_le h⟩, hz.2⟩

theorem integral_half_indicator (r : ℝ) (f : E2 → ℝ) :
    ∫ z in half, (box r).indicator f z = ∫ z in bx r, f z := by
  rw [setIntegral_indicator (isOpen_box r).measurableSet, bx_eq]

theorem integrableOn_half_indicator {r : ℝ} {f : E2 → ℝ} (h : IntegrableOn f (bx r)) :
    IntegrableOn ((box r).indicator f) half := by
  rw [bx_eq] at h
  rw [IntegrableOn, integrable_indicator_iff (isOpen_box r).measurableSet, IntegrableOn,
    Measure.restrict_restrict (isOpen_box r).measurableSet, inter_comm]
  exact h

/-- Local functions are integrable on smaller boxes. -/
theorem integrableOn_bx {R r : ℝ} (hrR : r < R) {F : E2 → ℝ}
    (cF : ContinuousOn F (box R ∩ {z | 0 ≤ z 1})) : IntegrableOn F (bx r) := by
  have hK : IsCompact (Icc (![-r, 0] : E2) ![r, r]) := isCompact_Icc
  have hKs : Icc (![-r, 0] : E2) ![r, r] ⊆ box R ∩ {z : E2 | 0 ≤ z 1} := fun z hz => by
    have h0 := hz.1 0
    have h1 := hz.1 1
    have h2 := hz.2 0
    have h3 := hz.2 1
    simp at h0 h1 h2 h3
    refine ⟨⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩, h1⟩
    rw [abs_of_nonneg h1]; linarith
  refine ((cF.mono hKs).integrableOn_compact hK).mono_set ?_
  rintro z ⟨⟨h1, h2⟩, h3⟩
  have h1' := abs_lt.1 h1
  have h2' := abs_lt.1 h2
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith

/-- The integral over the half plane does not change under shifts in the direction `x`. -/
theorem half_shift (u : E2 → ℝ) (h : ℝ) :
    ∫ z in half, u (z + Pi.single 0 h) = ∫ z in half, u z := by
  rw [← integral_indicator measurableSet_half, ← integral_indicator measurableSet_half,
    ← integral_add_right_eq_self (half.indicator u) (Pi.single 0 h)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hiff : z + Pi.single 0 h ∈ half ↔ z ∈ half := by simp [half]
  by_cases hz : z ∈ half
  · simp only [indicator_of_mem hz, indicator_of_mem (hiff.2 hz)]
  · simp only [indicator_of_notMem hz, indicator_of_notMem fun h => hz (hiff.1 h)]

theorem half_shift_integrable {u : E2 → ℝ} (hu : IntegrableOn u half) (h : ℝ) :
    IntegrableOn (fun z => u (z + Pi.single 0 h)) half := by
  rw [← integrable_indicator_iff measurableSet_half] at hu ⊢
  refine (hu.comp_add_right (Pi.single 0 h)).congr (Eventually.of_forall fun z => ?_)
  have hiff : z + Pi.single 0 h ∈ half ↔ z ∈ half := by simp [half]
  by_cases hz : z ∈ half
  · simp only [indicator_of_mem hz, indicator_of_mem (hiff.2 hz)]
  · simp only [indicator_of_notMem hz, indicator_of_notMem fun h => hz (hiff.1 h)]

theorem dcut_dot {ζ : E2 → ℝ} {C : ℝ} (hC : ∀ z i, |dcut ζ z i| ≤ C) (z : E2) :
    dcut ζ z ⬝ᵥ dcut ζ z ≤ 2 * C ^ 2 := by
  have h : ∀ i, dcut ζ z i ^ 2 ≤ C ^ 2 := fun i => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hC z i) 2
    rwa [sq_abs] at this
  rw [dot2]
  nlinarith [h 0, h 1]

namespace HalfModel

variable {lam Lam : ℝ}

theorem integrable_W_sq {R C₀ : ℝ} (m : HalfModel R lam Lam C₀) {r : ℝ} (hr : r < R) :
    IntegrableOn (fun z => m.W z ^ 2) (bx r) := integrableOn_bx hr (m.cont_W.pow 2)

theorem cont_GG {R C₀ : ℝ} (m : HalfModel R lam Lam C₀) :
    ContinuousOn (fun z => m.G z ⬝ᵥ m.G z) (box R ∩ {z | 0 ≤ z 1}) := by
  simp only [dot2]
  have h := continuousOn_pi.1 m.cont_G
  exact ((h 0).mul (h 0)).add ((h 1).mul (h 1))

/-- The energy inequality, with the Robin energy on the boundary. -/
theorem energy (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1 / 2) {ξ : E2 → ℝ} (hξ : ContDiff ℝ 1 ξ) (hξ01 : ∀ z, 0 ≤ ξ z ∧ ξ z ≤ 1)
    (hξz : ∀ z, (r ≤ |z 0| ∨ r ≤ |z 1|) → ξ z = 0)
    {C : ℝ} (hC : ∀ z i, |dcut ξ z i| ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ →
      ∫ z in half, ξ z ^ 2 * (m.G z ⬝ᵥ m.G z) ≤ K * ∫ z in bx (1 / 2), m.W z ^ 2 ∧
      (¬m.dir → m.α * ∫ x, ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2 ≤
        K * ∫ z in bx (1 / 2), m.W z ^ 2) := by
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  set N : ℝ := 1 + Lam * κ ^ 2 with hN
  have hN1 : 1 ≤ N := by
    have := mul_nonneg hLam0.le (sq_nonneg κ)
    linarith
  set C₁ : ℝ := Lam * ((2 * Lam / lam) * (8 * C ^ 2)) + N with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨2 * C₁ / lam + C₁ / lam, by positivity, fun m hk => ?_⟩
  set M : ℝ := ∫ z in bx (1 / 2), m.W z ^ 2 with hM
  have hM0 : 0 ≤ M := integral_nonneg fun z => sq_nonneg _
  have hr2 : r < 1 := by linarith
  have T := m.halfC1.cutoff hr2 hξ hξz
  have hweak := m.weak hlam.le hr hr2 T
  have hz' : ∀ z : E2, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → ξ z = 0 := fun z _ h =>
    hξz z (h.imp id fun h => h.trans (le_abs_self _))
  have zsq : ∀ z : E2, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → ξ z ^ 2 = 0 := fun z h0 h => by
    rw [hz' z h0 h]; ring
  have cξ : ContinuousOn (fun z => ξ z ^ 2) {z : E2 | 0 ≤ z 1} := (hξ.continuous.pow 2).continuousOn
  have iX : IntegrableOn (fun z => ξ z ^ 2 * (m.G z ⬝ᵥ m.G z)) half :=
    integrableOn_half (r := r) (cont_mul_local hr2 cξ zsq m.cont_GG)
      (fun z h0 h => by rw [zsq z h0 h, zero_mul])
  have iL : IntegrableOn (fun z =>
      ((2 * ξ z * m.W z) • dcut ξ z + ξ z ^ 2 • m.G z) ⬝ᵥ m.flux z +
        ξ z ^ 2 * m.W z * dvg2 m.flux z) half :=
    (m.flux_test_integrable hr2 T).add (m.dvg_test_integrable hlam.le hr2 T)
  have iM : IntegrableOn (fun z => m.W z ^ 2) (bx (1 / 2)) := m.integrable_W_sq (by norm_num)
  -- the pointwise inequality
  have hpt : ∀ z ∈ half, lam / 2 * (ξ z ^ 2 * (m.G z ⬝ᵥ m.G z)) ≤
      (((2 * ξ z * m.W z) • dcut ξ z + ξ z ^ 2 • m.G z) ⬝ᵥ m.flux z +
        ξ z ^ 2 * m.W z * dvg2 m.flux z) +
      C₁ * (box (1 / 2)).indicator (fun z => m.W z ^ 2) z := by
    intro z hz
    have hz0 : 0 < z 1 := hz
    by_cases hb : z ∈ box (1 / 2)
    · rw [indicator_of_mem hb]
      have hb1 : z ∈ box 1 := ⟨hb.1.trans (by norm_num), hb.2.trans (by norm_num)⟩
      have h1 := m.lower z hb1 hz0.le (m.G z)
      have h2 := young_mulVec (m.a z) (m.a_bound hb1 hz0.le hlam.le)
        ((2 * m.W z) • dcut ξ z) (ξ z • m.G z) (t := 2 * Lam / lam) (by positivity)
      have h3 := m.abs_dvg_flux hb1 hz0 hlam.le hk
      have h4 := dcut_dot hC z
      have e1 : ((2 * ξ z * m.W z) • dcut ξ z + ξ z ^ 2 • m.G z) ⬝ᵥ m.flux z =
          ((2 * m.W z) • dcut ξ z) ⬝ᵥ (m.a z *ᵥ (ξ z • m.G z)) +
            ξ z ^ 2 * (m.G z ⬝ᵥ (m.a z *ᵥ m.G z)) := by
        simp only [flux, dot2, mulVec2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have e2 : ((2 * m.W z) • dcut ξ z) ⬝ᵥ ((2 * m.W z) • dcut ξ z) =
          4 * m.W z ^ 2 * (dcut ξ z ⬝ᵥ dcut ξ z) := by
        simp only [dot2, Pi.smul_apply, smul_eq_mul]; ring
      have e3 : (ξ z • m.G z) ⬝ᵥ (ξ z • m.G z) = ξ z ^ 2 * (m.G z ⬝ᵥ m.G z) := by
        simp only [dot2, Pi.smul_apply, smul_eq_mul]; ring
      rw [e2, e3] at h2
      rw [e1]
      have h5 : 4 * m.W z ^ 2 * (dcut ξ z ⬝ᵥ dcut ξ z) ≤ 8 * C ^ 2 * m.W z ^ 2 := by
        have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * m.W z ^ 2 by positivity)
        linarith
      have h6 : Lam * (2 * Lam / lam * (4 * m.W z ^ 2 * (dcut ξ z ⬝ᵥ dcut ξ z)) +
          (2 * Lam / lam)⁻¹ * (ξ z ^ 2 * (m.G z ⬝ᵥ m.G z))) ≤
          Lam * ((2 * Lam / lam) * (8 * C ^ 2)) * m.W z ^ 2 +
            lam / 2 * (ξ z ^ 2 * (m.G z ⬝ᵥ m.G z)) := by
        have e4 : Lam * ((2 * Lam / lam)⁻¹ * (ξ z ^ 2 * (m.G z ⬝ᵥ m.G z))) =
            lam / 2 * (ξ z ^ 2 * (m.G z ⬝ᵥ m.G z)) := by field_simp
        have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ Lam * (2 * Lam / lam) by positivity)
        linarith
      have h7 := (abs_le.1 h2).1
      have h8 : ξ z ^ 2 * (lam * (m.G z ⬝ᵥ m.G z)) ≤ ξ z ^ 2 * (m.G z ⬝ᵥ (m.a z *ᵥ m.G z)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have h9 : |ξ z ^ 2 * m.W z * dvg2 m.flux z| ≤ N * m.W z ^ 2 := by
        have hx1 : ξ z ^ 2 ≤ 1 := pow_le_one₀ (hξ01 z).1 (hξ01 z).2
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ξ z))]
        calc ξ z ^ 2 * |m.W z| * |dvg2 m.flux z| ≤ 1 * |m.W z| * (N * |m.W z|) := by
              gcongr
          _ = N * m.W z ^ 2 := by rw [← sq_abs (m.W z)]; ring
      have h10 := (abs_le.1 h9).1
      rw [hC₁]
      linarith
    · rw [indicator_of_notMem hb]
      have hout : r ≤ |z 0| ∨ r ≤ |z 1| := by
        by_contra hcon
        push Not at hcon
        exact hb ⟨hcon.1.trans_le hr1, hcon.2.trans_le hr1⟩
      rw [hξz z hout]
      simp
  have hint := setIntegral_mono_on (iX.const_mul (lam / 2))
    (iL.add ((integrableOn_half_indicator iM).const_mul C₁)) measurableSet_half hpt
  have e5 : ∫ z in half, ((((2 * ξ z * m.W z) • dcut ξ z + ξ z ^ 2 • m.G z) ⬝ᵥ m.flux z +
        ξ z ^ 2 * m.W z * dvg2 m.flux z) +
      C₁ * (box (1 / 2)).indicator (fun z => m.W z ^ 2) z) =
      - (∫ x, ξ ![x, 0] ^ 2 * m.W ![x, 0] * m.flux ![x, 0] 1) + C₁ * M := by
    rw [integral_add iL ((integrableOn_half_indicator iM).const_mul C₁), integral_const_mul,
      integral_half_indicator, hweak]
  have hint' : lam / 2 * ∫ z in half, ξ z ^ 2 * (m.G z ⬝ᵥ m.G z) ≤
      - (∫ x, ξ ![x, 0] ^ 2 * m.W ![x, 0] * m.flux ![x, 0] 1) + C₁ * M := by
    rw [← integral_const_mul, ← e5]
    exact hint
  have hX0 : 0 ≤ ∫ z in half, ξ z ^ 2 * (m.G z ⬝ᵥ m.G z) :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (dot_self_nonneg _)
  -- the boundary term
  have houtx : ∀ x : ℝ, ¬ |x| < 1 → ξ ![x, 0] = 0 := fun x hx =>
    hξz _ (Or.inl (by simp only [cons_val_zero]; linarith [not_lt.1 hx]))
  have hCM : 0 ≤ C₁ * M := mul_nonneg hC₁0.le hM0
  have hfinal : ∀ X, lam / 2 * X ≤ C₁ * M → X ≤ (2 * C₁ / lam + C₁ / lam) * M := by
    intro X hX
    have : (2 * C₁ / lam + C₁ / lam) * M = 3 * (C₁ * M) / lam := by ring
    rw [this, le_div_iff₀ hlam]
    linarith
  by_cases hd : m.dir
  · have h0 : ∫ x, ξ ![x, 0] ^ 2 * m.W ![x, 0] * m.flux ![x, 0] 1 = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : |x| < 1
      · simp [m.dirichlet hd x hx]
      · simp [houtx x hx]
    rw [h0] at hint'
    exact ⟨hfinal _ (by linarith), fun h => absurd hd h⟩
  · have iB : Integrable (fun x : ℝ => ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2) :=
      integrable_line (u := fun z => ξ z ^ 2 * m.W z ^ 2) (r := r)
        (cont_mul_local hr2 cξ zsq (m.cont_W.pow 2))
        (fun z h0 h => by rw [zsq z h0 h, zero_mul])
    have iB' : Integrable (fun x : ℝ => ξ ![x, 0] ^ 2 * m.W ![x, 0] * m.flux ![x, 0] 1) :=
      integrable_line (u := fun z => ξ z ^ 2 * m.W z * m.flux z 1) (r := r)
        (cont_mul_local hr2 T.cont (fun z h0 h => (T.zero z h0 h).1)
          (continuousOn_pi.1 m.cont_flux 1))
        (fun z h0 h => by rw [zsq z h0 h]; ring)
    have h1 : m.α * lam * ∫ x, ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2 ≤
        ∫ x, ξ ![x, 0] ^ 2 * m.W ![x, 0] * m.flux ![x, 0] 1 := by
      rw [← integral_const_mul]
      refine integral_mono (iB.const_mul _) iB' fun x => ?_
      by_cases hx : |x| < 1
      · have h2 : m.flux ![x, 0] 1 = m.α * m.b x * m.W ![x, 0] := m.robin hd x hx
        have h3 := m.b_lower x hx
        simp only [h2]
        have h4 := mul_le_mul_of_nonneg_left h3
          (show 0 ≤ m.α * (ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2) from
            mul_nonneg m.α_nonneg (by positivity))
        linarith
      · simp [houtx x hx]
    have hB0 : 0 ≤ ∫ x, ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2 :=
      integral_nonneg fun x => by positivity
    have hαB : 0 ≤ m.α * lam * ∫ x, ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2 :=
      mul_nonneg (mul_nonneg m.α_nonneg hlam.le) hB0
    have h5 : 0 ≤ lam / 2 * ∫ z in half, ξ z ^ 2 * (m.G z ⬝ᵥ m.G z) := by positivity
    refine ⟨hfinal _ (by linarith), fun _ => hfinal _ ?_⟩
    have h6 : 0 ≤ lam * (m.α * ∫ x, ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2) := by linarith
    linarith

end HalfModel

end YauNodal.Boundary
