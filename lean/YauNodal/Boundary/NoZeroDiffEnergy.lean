-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroDiff

/-!
# Difference quotients of the gradient, uniformly in the step and in the Robin parameter
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

namespace HalfModel

variable {lam Lam : ℝ}

theorem two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  linarith [sq_nonneg (a - b), sub_sq a b, add_sq a b]

set_option maxHeartbeats 1600000 in
/-- Difference quotients of the gradient are bounded in `L²`, uniformly in the step and in `α`. -/
theorem diff_energy (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ →
      ∫ z in bx (1 / 4), m.G z ⬝ᵥ m.G z ≤ K * ∫ z in bx (1 / 2), m.W z ^ 2 ∧
      ∀ h, 0 < h → h ≤ 1 / 16 → ∀ i : Fin 2,
        ∫⁻ z in bx (1 / 4),
          ENNReal.ofReal ((h⁻¹ * (m.G (z + Pi.single 0 h) i - m.G z i)) ^ 2) ≤
          ENNReal.ofReal (K * ∫ z in bx (1 / 2), m.W z ^ 2) := by
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  obtain ⟨ζ, hζ, hζ01, hζ1, hζz, -, C, hC0, hC⟩ :=
    exists_cutoff (r₁ := 1 / 4) (r₂ := 5 / 16) (by norm_num) (by norm_num)
  obtain ⟨ξ, hξ, hξ01, hξ1, hξz, -, C', -, hC'⟩ :=
    exists_cutoff (r₁ := 3 / 8) (r₂ := 7 / 16) (by norm_num) (by norm_num)
  obtain ⟨K₁, hK₁, hen⟩ := energy hlam hLam κ (r := 7 / 16) (by norm_num) (by norm_num)
    hξ hξ01 hξz hC'
  set N : ℝ := 1 + Lam * κ ^ 2 with hN
  set C₂ : ℝ := (Lam * (8 * Lam / lam) + 1) * (8 * C ^ 2) + (8 / lam + 1) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set K' : ℝ := 2 * C₂ * K₁ + lam * C ^ 2 * K₁ + 2 * N ^ 2 / lam + K₁ / (4 * lam) with hK'
  have hK'0 : 0 < K' := by positivity
  refine ⟨2 * K' / lam + K₁, by positivity, fun m hk => ?_⟩
  obtain ⟨hE1, hE2⟩ := hen m hk
  set M : ℝ := ∫ z in bx (1 / 2), m.W z ^ 2 with hM
  have hM0 : 0 ≤ M := integral_nonneg fun z => sq_nonneg _
  have iM : IntegrableOn (fun z => m.W z ^ 2) (bx (1 / 2)) := m.integrable_W_sq (by norm_num)
  have iGG : ∀ r : ℝ, r < 1 → IntegrableOn (fun z => m.G z ⬝ᵥ m.G z) (bx r) := fun r hr =>
    integrableOn_bx hr m.cont_GG
  have iG0 : ∀ r : ℝ, r < 1 → IntegrableOn (fun z => m.G z 0 ^ 2) (bx r) := fun r hr =>
    integrableOn_bx hr ((continuousOn_pi.1 m.cont_G 0).pow 2)
  -- the energy on small boxes
  have iξ : IntegrableOn (fun z => ξ z ^ 2 * (m.G z ⬝ᵥ m.G z)) half := by
    have hz' : ∀ z : E2, 0 ≤ z 1 → (7 / 16 ≤ |z 0| ∨ 7 / 16 ≤ z 1) → ξ z ^ 2 = 0 := fun z _ h => by
      rw [hξz z (h.imp id fun h => h.trans (le_abs_self _))]; ring
    exact integrableOn_half (r := 7 / 16)
      (cont_mul_local (by norm_num) (hξ.continuous.pow 2).continuousOn hz' m.cont_GG)
      (fun z h0 h => by rw [hz' z h0 h, zero_mul])
  have small : ∫ z in bx (3 / 8), m.G z ⬝ᵥ m.G z ≤ K₁ * M := by
    refine le_trans ?_ hE1
    have h1 : ∫ z in bx (3 / 8), m.G z ⬝ᵥ m.G z =
        ∫ z in bx (3 / 8), ξ z ^ 2 * (m.G z ⬝ᵥ m.G z) := by
      refine setIntegral_congr_fun (measurableSet_bx _) fun z hz => ?_
      simp only [hξ1 z hz.1.1.le hz.1.2.le]
      ring
    rw [h1]
    exact setIntegral_mono_set iξ
      (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (dot_self_nonneg _))
      (show bx (3 / 8) ⊆ half from fun z hz => hz.2).eventuallyLE
  have small' : ∀ r : ℝ, r ≤ 3 / 8 → ∫ z in bx r, m.G z ⬝ᵥ m.G z ≤ K₁ * M := fun r hr =>
    (setIntegral_mono_set (iGG _ (by norm_num))
      (Eventually.of_forall fun z => dot_self_nonneg _) (bx_mono hr).eventuallyLE).trans small
  have small0 : ∫ z in bx (3 / 8), m.G z 0 ^ 2 ≤ K₁ * M := by
    refine le_trans (setIntegral_mono_on (iG0 _ (by norm_num)) (iGG _ (by norm_num))
      (measurableSet_bx _) fun z _ => ?_) small
    rw [dot2]; nlinarith [sq_nonneg (m.G z 1)]
  have hK2 : 0 ≤ 2 * K' / lam * M := by positivity
  have hK3 : 0 ≤ K₁ * M := by positivity
  refine ⟨(small' _ (by norm_num)).trans (by linarith), fun h hh hh1 i => ?_⟩
  set D : E2 → E2 := fun z => h⁻¹ • (m.G (z + Pi.single 0 h) - m.G z) with hD
  set w : E2 → ℝ := fun z => h⁻¹ * (m.W (z + Pi.single 0 h) - m.W z) with hw
  have hdq : HalfC1 (1 - h) w D := m.halfC1.diffQuot hh
  have hr1 : (5 : ℝ) / 16 < 1 - h := by linarith
  have T := hdq.cutoff hr1 hζ hζz
  obtain ⟨iL, iB, hweak⟩ := m.weak_diff hlam.le (r := 5 / 16) (by norm_num) hh (by linarith) T
  have TB := T.back hh
  -- integrability
  have hz' : ∀ z : E2, 0 ≤ z 1 → (5 / 16 ≤ |z 0| ∨ 5 / 16 ≤ z 1) → ζ z ^ 2 = 0 := fun z _ h => by
    rw [hζz z (h.imp id fun h => h.trans (le_abs_self _))]; ring
  have cDD : ContinuousOn (fun z => D z ⬝ᵥ D z) (box (1 - h) ∩ {z | 0 ≤ z 1}) := by
    simp only [dot2]
    have h1 := continuousOn_pi.1 hdq.contg
    exact ((h1 0).mul (h1 0)).add ((h1 1).mul (h1 1))
  have iX : IntegrableOn (fun z => ζ z ^ 2 * (D z ⬝ᵥ D z)) half :=
    integrableOn_half (r := 5 / 16)
      (cont_mul_local hr1 (hζ.continuous.pow 2).continuousOn hz' cDD)
      (fun z h0 h => by rw [hz' z h0 h, zero_mul])
  set X : ℝ := ∫ z in half, ζ z ^ 2 * (D z ⬝ᵥ D z) with hX
  have iw : IntegrableOn (fun z => w z ^ 2) (bx (5 / 16)) := integrableOn_bx hr1 (hdq.cont.pow 2)
  have hwK : ∫ z in bx (5 / 16), w z ^ 2 ≤ K₁ * M := by
    refine le_trans ?_ small0
    refine dq_sq (measurableSet_bx _) hh (fun z hz t ht => ?_) (measurableSet_bx _)
      (fun z hz => m.hasFDerivAt_W ⟨hz.1.1.trans (by norm_num), hz.1.2.trans (by norm_num)⟩ hz.2)
      ((continuousOn_pi.1 m.cont_G 0).mono fun z hz =>
        ⟨⟨hz.1.1.trans (by norm_num), hz.1.2.trans (by norm_num)⟩, hz.2.le⟩)
      (iG0 _ (by norm_num))
    have e1 : (z + (Pi.single 0 t : E2)) 1 = z 1 := by simp
    have e0 : (z + (Pi.single 0 t : E2)) 0 = z 0 + t := by simp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [e0]
      have h2 := abs_add_le (z 0) t
      rw [abs_of_nonneg ht.1] at h2
      linarith [hz.1.1, ht.2]
    · rw [e1]; linarith [hz.1.2]
    · rw [e1]; exact hz.2
  -- the interior inequality
  have hint1 : 3 * lam / 4 * X ≤
      (∫ z in half, ((2 * ζ z * w z) • dcut ζ z + ζ z ^ 2 • D z) ⬝ᵥ
        (h⁻¹ • (m.flux (z + Pi.single 0 h) - m.flux z))) + C₂ * (2 * (K₁ * M)) := by
    have hpt := interior_diff hlam hLam m hh hh1 hζ01 hζz hC (D := D) (w := w) fun z => rfl
    have iS : IntegrableOn (fun z => w z ^ 2 + m.G z ⬝ᵥ m.G z) (bx (5 / 16)) :=
      iw.add (iGG _ (by norm_num))
    have h1 := setIntegral_mono_on (iX.const_mul (3 * lam / 4))
      (iL.add ((integrableOn_half_indicator iS).const_mul C₂)) measurableSet_half hpt
    have h2 : ∫ z in half, (((2 * ζ z * w z) • dcut ζ z + ζ z ^ 2 • D z) ⬝ᵥ
        (h⁻¹ • (m.flux (z + Pi.single 0 h) - m.flux z)) +
        C₂ * (box (5 / 16)).indicator (fun z => w z ^ 2 + m.G z ⬝ᵥ m.G z) z) =
        (∫ z in half, ((2 * ζ z * w z) • dcut ζ z + ζ z ^ 2 • D z) ⬝ᵥ
          (h⁻¹ • (m.flux (z + Pi.single 0 h) - m.flux z))) +
        C₂ * ((∫ z in bx (5 / 16), w z ^ 2) + ∫ z in bx (5 / 16), m.G z ⬝ᵥ m.G z) := by
      rw [integral_add iL ((integrableOn_half_indicator iS).const_mul C₂), integral_const_mul,
        integral_half_indicator, integral_add iw (iGG _ (by norm_num))]
    have h3 : 3 * lam / 4 * X ≤ _ := (integral_const_mul (3 * lam / 4) _).symm.le.trans
      (h1.trans (le_of_eq h2))
    refine h3.trans ?_
    have h4 := small' (5 / 16) (by norm_num)
    gcongr
    linarith
  -- the right side of the equation
  have hsq : ∫ z in half, (h⁻¹ * (ζ (z + Pi.single 0 (-h)) ^ 2 * w (z + Pi.single 0 (-h)) -
      ζ z ^ 2 * w z)) ^ 2 ≤ 8 * C ^ 2 * (K₁ * M) + 2 * X := by
    refine (T.back_sq hh).trans ?_
    have hpt : ∀ z ∈ half, ((2 * ζ z * w z) • dcut ζ z + ζ z ^ 2 • D z) 0 ^ 2 ≤
        8 * C ^ 2 * (box (5 / 16)).indicator (fun z => w z ^ 2) z +
          2 * (ζ z ^ 2 * (D z ⬝ᵥ D z)) := by
      intro z hz
      by_cases hb : z ∈ box (5 / 16)
      · rw [indicator_of_mem hb]
        have hζ2 : ζ z ^ 2 ≤ 1 := pow_le_one₀ (hζ01 z).1 (hζ01 z).2
        have hc : dcut ζ z 0 ^ 2 ≤ C ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hC z 0) 2
          rwa [sq_abs] at this
        have e1 : ((2 * ζ z * w z) • dcut ζ z + ζ z ^ 2 • D z) 0 =
            2 * ζ z * w z * dcut ζ z 0 + ζ z ^ 2 * D z 0 := by simp
        rw [e1]
        have h1 : (2 * ζ z * w z * dcut ζ z 0 + ζ z ^ 2 * D z 0) ^ 2 ≤
            2 * (2 * ζ z * w z * dcut ζ z 0) ^ 2 + 2 * (ζ z ^ 2 * D z 0) ^ 2 := two_sq _ _
        have h2 : (2 * ζ z * w z * dcut ζ z 0) ^ 2 ≤ 4 * (1 * (w z ^ 2 * C ^ 2)) := by
          have : (2 * ζ z * w z * dcut ζ z 0) ^ 2 =
              4 * (ζ z ^ 2 * (w z ^ 2 * dcut ζ z 0 ^ 2)) := by ring
          rw [this]
          gcongr
        have h3 : (ζ z ^ 2 * D z 0) ^ 2 ≤ 1 * (ζ z ^ 2 * (D z ⬝ᵥ D z)) := by
          have e2 : (ζ z ^ 2 * D z 0) ^ 2 = ζ z ^ 2 * (ζ z ^ 2 * D z 0 ^ 2) := by ring
          have h4 : D z 0 ^ 2 ≤ D z ⬝ᵥ D z := by
            rw [dot2]; nlinarith [sq_nonneg (D z 1)]
          rw [e2]
          gcongr
        linarith
      · rw [indicator_of_notMem hb]
        have hout : 5 / 16 ≤ |z 0| ∨ 5 / 16 ≤ |z 1| := by
          by_contra hcon
          push Not at hcon
          exact hb hcon
        rw [hζz z hout]
        simp
    have ig : IntegrableOn (fun z => ((2 * ζ z * w z) • dcut ζ z + ζ z ^ 2 • D z) 0 ^ 2) half :=
      integrableOn_half (r := 5 / 16) ((T.contg_apply 0).pow 2)
        (fun z h0 h => by rw [(T.zero z h0 h).2]; simp)
    have h1 := setIntegral_mono_on ig
      (((integrableOn_half_indicator iw).const_mul (8 * C ^ 2)).add (iX.const_mul 2))
      measurableSet_half hpt
    have h2 : ∫ z in half, (8 * C ^ 2 * (box (5 / 16)).indicator (fun z => w z ^ 2) z +
          2 * (ζ z ^ 2 * (D z ⬝ᵥ D z))) = 8 * C ^ 2 * (∫ z in bx (5 / 16), w z ^ 2) + 2 * X := by
      rw [integral_add ((integrableOn_half_indicator iw).const_mul (8 * C ^ 2)) (iX.const_mul 2),
        integral_const_mul, integral_const_mul, integral_half_indicator]
    refine (h1.trans (le_of_eq h2)).trans ?_
    gcongr
  have hint2 : - (lam / 8 * (8 * C ^ 2 * (K₁ * M) + 2 * X) + 2 * N ^ 2 / lam * M) ≤
      ∫ z in half, h⁻¹ * (ζ (z + Pi.single 0 (-h)) ^ 2 * w (z + Pi.single 0 (-h)) -
        ζ z ^ 2 * w z) * dvg2 m.flux z := by
    have iψ : IntegrableOn (fun z => (h⁻¹ * (ζ (z + Pi.single 0 (-h)) ^ 2 *
        w (z + Pi.single 0 (-h)) - ζ z ^ 2 * w z)) ^ 2) half :=
      integrableOn_half (r := 5 / 16 + h) (TB.cont.pow 2)
        (fun z h0 h => by
          have := (TB.zero z h0 h).1
          exact (pow_eq_zero_iff two_ne_zero).2 this)
    have iD := m.dvg_test_integrable hlam.le (by linarith : 5 / 16 + h < 1) TB
    have hpt : ∀ z ∈ half, - (lam / 8 * (h⁻¹ * (ζ (z + Pi.single 0 (-h)) ^ 2 *
        w (z + Pi.single 0 (-h)) - ζ z ^ 2 * w z)) ^ 2 +
        2 * N ^ 2 / lam * (box (1 / 2)).indicator (fun z => m.W z ^ 2) z) ≤
        h⁻¹ * (ζ (z + Pi.single 0 (-h)) ^ 2 * w (z + Pi.single 0 (-h)) -
          ζ z ^ 2 * w z) * dvg2 m.flux z := by
      intro z hz
      have hz0 : 0 < z 1 := hz
      set ψ := h⁻¹ * (ζ (z + Pi.single 0 (-h)) ^ 2 * w (z + Pi.single 0 (-h)) - ζ z ^ 2 * w z)
        with hψ
      by_cases hb : z ∈ box (1 / 2)
      · rw [indicator_of_mem hb]
        have h1 := m.abs_dvg_flux ⟨hb.1.trans (by norm_num), hb.2.trans (by norm_num)⟩ hz0
          hlam.le hk
        have h2 : dvg2 m.flux z ^ 2 ≤ N ^ 2 * m.W z ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs, mul_pow, sq_abs] at this
        have h3 : 0 ≤ 2 / lam * (lam / 4 * ψ + dvg2 m.flux z) ^ 2 := by positivity
        have h4 : 2 / lam * (lam / 4 * ψ + dvg2 m.flux z) ^ 2 =
            lam / 8 * ψ ^ 2 + ψ * dvg2 m.flux z + 2 / lam * dvg2 m.flux z ^ 2 := by
          field_simp
          ring
        have h5 : 2 / lam * dvg2 m.flux z ^ 2 ≤ 2 / lam * (N ^ 2 * m.W z ^ 2) := by gcongr
        have h6 : 2 / lam * (N ^ 2 * m.W z ^ 2) = 2 * N ^ 2 / lam * m.W z ^ 2 := by ring
        linarith
      · rw [indicator_of_notMem hb]
        have hψ0 : ψ = 0 := (TB.zero z hz0.le ((not_mem_box hz0.le hb).imp
          (le_trans (by linarith)) (le_trans (by linarith)))).1
        rw [hψ0]; simp
    have i3 : IntegrableOn (fun z => lam / 8 * (h⁻¹ * (ζ (z + Pi.single 0 (-h)) ^ 2 *
        w (z + Pi.single 0 (-h)) - ζ z ^ 2 * w z)) ^ 2 +
        2 * N ^ 2 / lam * (box (1 / 2)).indicator (fun z => m.W z ^ 2) z) half :=
      (iψ.const_mul (lam / 8)).add ((integrableOn_half_indicator iM).const_mul (2 * N ^ 2 / lam))
    have h1 := setIntegral_mono_on i3.neg iD measurableSet_half hpt
    refine le_trans ?_ h1
    simp only [Pi.neg_apply]
    rw [integral_neg, integral_add (iψ.const_mul (lam / 8))
      ((integrableOn_half_indicator iM).const_mul (2 * N ^ 2 / lam)), integral_const_mul,
      integral_const_mul, integral_half_indicator]
    have h7 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ lam / 8 by positivity)
    linarith
  -- the boundary term
  have hv : ∀ x : ℝ, (![x, 0] : E2) + Pi.single 0 h = ![x + h, 0] := fun x => by
    ext i; fin_cases i <;> simp
  have hbd : - (1 / (4 * lam) * (K₁ * M)) ≤ ∫ x, ζ ![x, 0] ^ 2 * w ![x, 0] *
      (h⁻¹ * (m.flux ![x + h, 0] 1 - m.flux ![x, 0] 1)) := by
    have hbx := fun x => m.boundary_diff hlam hh hh1 hζ01 hζz hξ1 x
    simp only [← hv] at hbx
    simp only [← hv]
    by_cases hd : m.dir
    · have h0 : ∫ x, ζ ![x, 0] ^ 2 * w ![x, 0] *
          (h⁻¹ * (m.flux (![x, 0] + Pi.single 0 h) 1 - m.flux ![x, 0] 1)) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun x => (hbx x).1 hd)
      rw [h0]
      have : 0 ≤ 1 / (4 * lam) * (K₁ * M) := by positivity
      linarith
    · have iB2 : Integrable (fun x : ℝ => ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2) := by
        have hz2 : ∀ z : E2, 0 ≤ z 1 → (7 / 16 ≤ |z 0| ∨ 7 / 16 ≤ z 1) → ξ z ^ 2 = 0 :=
          fun z _ h => by
            rw [hξz z (h.imp id fun h => h.trans (le_abs_self _))]; ring
        exact integrable_line (u := fun z => ξ z ^ 2 * m.W z ^ 2) (r := 7 / 16)
          (cont_mul_local (by norm_num) (hξ.continuous.pow 2).continuousOn hz2 (m.cont_W.pow 2))
          (fun z h0 h => by rw [hz2 z h0 h, zero_mul])
      simp only [← hv] at iB
      have h1 := integral_mono ((iB2.const_mul m.α).const_mul (-(1 / (4 * lam)))) iB
        fun x => (hbx x).2 hd
      rw [integral_const_mul, integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hE2 hd) (show 0 ≤ 1 / (4 * lam) by positivity)
      linarith
  -- collect
  have hXK : X ≤ (2 * K' / lam + K₁) * M := by
    have h1 : lam / 2 * X ≤ K' * M := by
      have h2 : K' * M = C₂ * (2 * (K₁ * M)) + lam / 8 * (8 * C ^ 2 * (K₁ * M)) +
          2 * N ^ 2 / lam * M + 1 / (4 * lam) * (K₁ * M) := by
        rw [hK']; ring
      rw [h2]
      linarith
    have h3 : X ≤ 2 * K' / lam * M := by
      have : 2 * K' / lam * M = 2 * (K' * M) / lam := by ring
      rw [this, le_div_iff₀ hlam]
      linarith
    linarith
  calc ∫⁻ z in bx (1 / 4), ENNReal.ofReal ((h⁻¹ * (m.G (z + Pi.single 0 h) i - m.G z i)) ^ 2)
      ≤ ∫⁻ z in bx (1 / 4), ENNReal.ofReal (ζ z ^ 2 * (D z ⬝ᵥ D z)) := by
        refine setLIntegral_mono' (measurableSet_bx _) fun z hz => ENNReal.ofReal_le_ofReal ?_
        rw [hζ1 z hz.1.1.le hz.1.2.le, dot2]
        have e1 : ∀ i, h⁻¹ * (m.G (z + Pi.single 0 h) i - m.G z i) = D z i := fun i => by
          simp [hD]
        rw [e1]
        fin_cases i
        · show D z 0 ^ 2 ≤ _
          nlinarith [sq_nonneg (D z 1)]
        · show D z 1 ^ 2 ≤ _
          nlinarith [sq_nonneg (D z 0)]
    _ ≤ ∫⁻ z in half, ENNReal.ofReal (ζ z ^ 2 * (D z ⬝ᵥ D z)) :=
        lintegral_mono_set fun z hz => hz.2
    _ = ENNReal.ofReal X := (ofReal_integral_eq_lintegral_ofReal iX
        (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (dot_self_nonneg _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hXK

end HalfModel

end YauNodal.Boundary
