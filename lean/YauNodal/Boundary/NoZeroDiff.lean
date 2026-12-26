-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroEnergy

/-!
# The energy of the difference quotients in the direction of the boundary, for Lemma 4.5
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

/-- The difference quotient of a `C¹` function in the direction `x`. -/
theorem HalfC1.diffQuot {R : ℝ} {u : E2 → ℝ} {g : E2 → E2} (hu : HalfC1 R u g) {h : ℝ}
    (hh : 0 < h) :
    HalfC1 (R - h) (fun z => h⁻¹ * (u (z + Pi.single 0 h) - u z))
      (fun z => h⁻¹ • (g (z + Pi.single 0 h) - g z)) := by
  have hc : Continuous fun z : E2 => z + (Pi.single 0 h : E2) := continuous_id.add continuous_const
  have h1 : ∀ z : E2, (z + (Pi.single 0 h : E2)) 1 = z 1 := fun z => by simp
  have h0 : ∀ z : E2, (z + (Pi.single 0 h : E2)) 0 = z 0 + h := fun z => by simp
  have hb : ∀ z ∈ box (R - h), z + (Pi.single 0 h : E2) ∈ box R := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [h0]
      have := abs_add_le (z 0) h
      rw [abs_of_pos hh] at this
      linarith [hz.1]
    · rw [h1]; linarith [hz.2]
  have hb' : ∀ z ∈ box (R - h), z ∈ box R := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hm : MapsTo (fun z : E2 => z + (Pi.single 0 h : E2)) (box (R - h) ∩ {z | 0 ≤ z 1})
      (box R ∩ {z | 0 ≤ z 1}) := fun z hz => ⟨hb z hz.1, by
        show 0 ≤ (z + (Pi.single 0 h : E2)) 1
        rw [h1]; exact hz.2⟩
  have hm' : box (R - h) ∩ {z : E2 | 0 ≤ z 1} ⊆ box R ∩ {z | 0 ≤ z 1} := fun z hz =>
    ⟨hb' z hz.1, hz.2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_const.mul ((hu.cont.comp hc.continuousOn hm).sub (hu.cont.mono hm'))
  · exact ((hu.contg.comp hc.continuousOn hm).sub (hu.contg.mono hm')).const_smul h⁻¹
  · intro z hz hz0
    rw [lin_smul, lin_sub]
    have h2 : 0 < (z + (Pi.single 0 h : E2)) 1 := by rw [h1]; exact hz0
    exact (((hu.grad _ (hb z hz) h2).comp z
      ((hasFDerivAt_id z).add_const (Pi.single 0 h : E2))).sub
        (hu.grad z (hb' z hz) hz0)).const_mul _

namespace Test

variable {r : ℝ} {φ : E2 → ℝ} {g : E2 → E2}

/-- Difference quotients of a test function. -/
theorem diff_sq (T : Test r φ g) {h : ℝ} (hh : 0 < h) :
    ∫ z in half, (h⁻¹ * (φ (z + Pi.single 0 h) - φ z)) ^ 2 ≤ ∫ z in half, g z 0 ^ 2 := by
  refine dq_sq measurableSet_half hh (fun z hz t _ => ?_) measurableSet_half T.grad
    ((T.contg_apply 0).mono half_subset) ?_
  · simpa [half] using hz
  · exact integrableOn_half (r := r) ((T.contg_apply 0).pow 2)
      (fun z h0 h => by rw [(T.zero z h0 h).2]; simp)

/-- The backward difference quotient of a test function. -/
theorem back (T : Test r φ g) {h : ℝ} (hh : 0 < h) :
    Test (r + h) (fun z => h⁻¹ * (φ (z + Pi.single 0 (-h)) - φ z))
      (fun z => h⁻¹ • (g (z + Pi.single 0 (-h)) - g z)) := by
  have h1 := T.shift (-h)
  rw [abs_neg, abs_of_pos hh] at h1
  exact (h1.sub (T.mono (by linarith))).const_mul h⁻¹

theorem back_sq (T : Test r φ g) {h : ℝ} (hh : 0 < h) :
    ∫ z in half, (h⁻¹ * (φ (z + Pi.single 0 (-h)) - φ z)) ^ 2 ≤ ∫ z in half, g z 0 ^ 2 := by
  refine le_trans (le_of_eq ?_) (T.diff_sq hh)
  rw [← half_shift _ h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h1 : z + Pi.single 0 h + Pi.single 0 (-h) = z := by
    rw [add_assoc, ← Pi.single_add]; simp
  simp only [h1]
  ring

end Test

theorem shift_neg_cancel (z : E2) (h : ℝ) : z + Pi.single 0 h + Pi.single 0 (-h) = z := by
  rw [add_assoc, ← Pi.single_add]; simp

namespace HalfModel

variable {lam Lam : ℝ}

/-- The weak form tested with a difference quotient. -/
theorem weak_diff (hlam : 0 ≤ lam) (m : HalfModel 1 lam Lam 1) {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) (hrh : r + h < 1) {φ : E2 → ℝ} {g : E2 → E2} (T : Test r φ g) :
    IntegrableOn (fun z => g z ⬝ᵥ (h⁻¹ • (m.flux (z + Pi.single 0 h) - m.flux z))) half ∧
    (Integrable fun x : ℝ =>
      φ ![x, 0] * (h⁻¹ * (m.flux ![x + h, 0] 1 - m.flux ![x, 0] 1))) ∧
    (∫ z in half, g z ⬝ᵥ (h⁻¹ • (m.flux (z + Pi.single 0 h) - m.flux z))) +
      ∫ z in half, h⁻¹ * (φ (z + Pi.single 0 (-h)) - φ z) * dvg2 m.flux z =
      - ∫ x, φ ![x, 0] * (h⁻¹ * (m.flux ![x + h, 0] 1 - m.flux ![x, 0] 1)) := by
  have hr1 : r < 1 := by linarith
  have TB := T.back hh
  have TS := T.shift (-h)
  rw [abs_neg, abs_of_pos hh] at TS
  have hweak := m.weak hlam (by linarith) hrh TB
  have iF := m.flux_test_integrable hrh TB
  have iD := m.dvg_test_integrable hlam hrh TB
  rw [integral_add iF iD] at hweak
  -- the interior term
  have i1 := m.flux_test_integrable hrh TS
  have i2 := m.flux_test_integrable hr1 T
  have i1' := half_shift_integrable i1 h
  have e1 := half_shift (fun z => g (z + Pi.single 0 (-h)) ⬝ᵥ m.flux z) h
  simp only [shift_neg_cancel] at i1' e1
  have p1 : ∀ z, g z ⬝ᵥ (h⁻¹ • (m.flux (z + Pi.single 0 h) - m.flux z)) =
      h⁻¹ * (g z ⬝ᵥ m.flux (z + Pi.single 0 h) - g z ⬝ᵥ m.flux z) := fun z => by
    simp only [dot2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have p2 : ∀ z, (h⁻¹ • (g (z + Pi.single 0 (-h)) - g z)) ⬝ᵥ m.flux z =
      h⁻¹ * (g (z + Pi.single 0 (-h)) ⬝ᵥ m.flux z - g z ⬝ᵥ m.flux z) := fun z => by
    simp only [dot2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hint : ∫ z in half, g z ⬝ᵥ (h⁻¹ • (m.flux (z + Pi.single 0 h) - m.flux z)) =
      ∫ z in half, (h⁻¹ • (g (z + Pi.single 0 (-h)) - g z)) ⬝ᵥ m.flux z := by
    simp only [p1, p2]
    rw [integral_const_mul, integral_const_mul, integral_sub i1' i2, integral_sub i1 i2, e1]
  refine ⟨by simp only [p1]; exact (i1'.sub i2).const_mul _, ?_⟩
  -- the boundary term
  have c1 : ∀ {ψ : E2 → ℝ} {gψ : E2 → E2} {r' : ℝ}, r' < 1 → Test r' ψ gψ →
      Integrable fun x : ℝ => ψ ![x, 0] * m.flux ![x, 0] 1 := by
    intro ψ gψ r' hr' T'
    exact integrable_line (u := fun z => ψ z * m.flux z 1) (r := r')
      (cont_mul_local hr' T'.cont (fun z h0 h => (T'.zero z h0 h).1)
        (continuousOn_pi.1 m.cont_flux 1))
      (fun z h0 h => by rw [(T'.zero z h0 h).1, zero_mul])
  have j1 := c1 hrh TS
  have j2 := c1 hr1 T
  have v1 : ∀ x : ℝ, (![x, 0] : E2) + Pi.single 0 (-h) = ![x - h, 0] := fun x => by
    ext i; fin_cases i <;> simp [sub_eq_add_neg]
  simp only [v1] at j1
  have e2 := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => φ ![x - h, 0] * m.flux ![x, 0] 1) h
  have j1' := j1.comp_add_right h
  simp only [add_sub_cancel_right] at e2 j1'
  have q1 : ∀ x : ℝ, φ ![x, 0] * (h⁻¹ * (m.flux ![x + h, 0] 1 - m.flux ![x, 0] 1)) =
      h⁻¹ * (φ ![x, 0] * m.flux ![x + h, 0] 1 - φ ![x, 0] * m.flux ![x, 0] 1) := fun x => by
    ring
  have q2 : ∀ x : ℝ, h⁻¹ * (φ ![x - h, 0] - φ ![x, 0]) * m.flux ![x, 0] 1 =
      h⁻¹ * (φ ![x - h, 0] * m.flux ![x, 0] 1 - φ ![x, 0] * m.flux ![x, 0] 1) := fun x => by
    ring
  refine ⟨by simp only [q1]; exact (j1'.sub j2).const_mul _, ?_⟩
  rw [hint, hweak]
  simp only [v1, q1, q2]
  rw [integral_const_mul, integral_const_mul, integral_sub j1' j2, integral_sub j1 j2, e2]

/-- The difference quotient of the flux. -/
theorem flux_diff (m : HalfModel 1 lam Lam 1) (z : E2) (h : ℝ) :
    h⁻¹ • (m.flux (z + Pi.single 0 h) - m.flux z) =
      m.a (z + Pi.single 0 h) *ᵥ (h⁻¹ • (m.G (z + Pi.single 0 h) - m.G z)) +
        (h⁻¹ • (m.a (z + Pi.single 0 h) - m.a z)) *ᵥ m.G z := by
  ext i
  simp only [flux, mulVec2, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.sub_apply]
  ring

/-- The boundary term of the difference quotients. -/
theorem boundary_diff (hlam : 0 < lam) (m : HalfModel 1 lam Lam 1) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1 / 16) {ζ ξ : E2 → ℝ} (hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζz : ∀ z, (5 / 16 ≤ |z 0| ∨ 5 / 16 ≤ |z 1|) → ζ z = 0)
    (hξ1 : ∀ z, |z 0| ≤ 3 / 8 → |z 1| ≤ 3 / 8 → ξ z = 1) (x : ℝ) :
    (m.dir → ζ ![x, 0] ^ 2 * (h⁻¹ * (m.W ![x + h, 0] - m.W ![x, 0])) *
      (h⁻¹ * (m.flux ![x + h, 0] 1 - m.flux ![x, 0] 1)) = 0) ∧
    (¬m.dir → - (1 / (4 * lam)) * (m.α * (ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2)) ≤
      ζ ![x, 0] ^ 2 * (h⁻¹ * (m.W ![x + h, 0] - m.W ![x, 0])) *
        (h⁻¹ * (m.flux ![x + h, 0] 1 - m.flux ![x, 0] 1))) := by
  by_cases hx : 5 / 16 ≤ |x|
  · have h0 : ζ ![x, 0] = 0 := hζz _ (Or.inl (by simpa using hx))
    refine ⟨fun _ => by rw [h0]; ring, fun _ => ?_⟩
    have h1 : 0 ≤ m.α * (ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2) :=
      mul_nonneg m.α_nonneg (by positivity)
    have h2 : 0 ≤ (1 / (4 * lam)) * (m.α * (ξ ![x, 0] ^ 2 * m.W ![x, 0] ^ 2)) := by positivity
    rw [h0]
    linarith
  push Not at hx
  have hx1 : |x| < 1 := by linarith
  have hxh : |x + h| < 1 := by
    have := abs_add_le x h
    rw [abs_of_pos hh] at this
    linarith
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · rw [m.dirichlet hd x hx1, m.dirichlet hd _ hxh]; ring
  · have r1 : m.flux ![x, 0] 1 = m.α * m.b x * m.W ![x, 0] := m.robin hd x hx1
    have r2 : m.flux ![x + h, 0] 1 = m.α * m.b (x + h) * m.W ![x + h, 0] := m.robin hd _ hxh
    have hb := m.b_lower _ hxh
    have hbl := m.b_lip (x + h) x hxh hx1
    rw [add_sub_cancel_left, abs_of_pos hh, one_mul] at hbl
    have hξ : ξ ![x, 0] = 1 := hξ1 _ (by simp only [cons_val_zero]; linarith) (by simp; norm_num)
    set w := m.W ![x, 0]
    set Z := h⁻¹ * (m.W ![x + h, 0] - m.W ![x, 0]) with hZ
    set β := h⁻¹ * (m.b (x + h) - m.b x) with hβ
    have hβ1 : |β| ≤ 1 := by
      rw [hβ, abs_mul, abs_of_pos (inv_pos.2 hh)]
      calc h⁻¹ * |m.b (x + h) - m.b x| ≤ h⁻¹ * h :=
            mul_le_mul_of_nonneg_left hbl (inv_nonneg.2 hh.le)
        _ = 1 := inv_mul_cancel₀ hh.ne'
    have e1 : h⁻¹ * (m.flux ![x + h, 0] 1 - m.flux ![x, 0] 1) =
        m.α * (m.b (x + h) * Z + β * w) := by
      rw [r1, r2, hZ, hβ]; ring
    rw [e1, hξ]
    have hζ := hζ01 ![x, 0]
    have hζ2 : ζ ![x, 0] ^ 2 ≤ 1 := pow_le_one₀ hζ.1 hζ.2
    have h1 : - (1 / (4 * lam)) * w ^ 2 ≤ Z * (m.b (x + h) * Z + β * w) := by
      have h2 : lam * Z ^ 2 ≤ m.b (x + h) * Z ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      have h3 : β ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hβ1 2
        rwa [sq_abs, one_pow] at this
      have h4 : 0 ≤ (1 / (4 * lam)) * (2 * lam * Z + β * w) ^ 2 := by positivity
      have h5 : (1 / (4 * lam)) * (2 * lam * Z + β * w) ^ 2 =
          lam * Z ^ 2 + β * w * Z + (1 / (4 * lam)) * (β ^ 2 * w ^ 2) := by
        field_simp
        ring
      have h6 : (1 / (4 * lam)) * (β ^ 2 * w ^ 2) ≤ (1 / (4 * lam)) * (1 * w ^ 2) := by
        gcongr
      rw [h5] at h4
      linarith
    have h7 : 0 ≤ (1 / (4 * lam)) * w ^ 2 := by positivity
    have h8 : - (1 / (4 * lam)) * w ^ 2 ≤ ζ ![x, 0] ^ 2 * (Z * (m.b (x + h) * Z + β * w)) := by
      have h9 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ζ ![x, 0]))
      have h10 := mul_le_mul_of_nonneg_right hζ2 h7
      linarith
    have h11 := mul_le_mul_of_nonneg_left h8 m.α_nonneg
    linarith

/-- The pointwise inequality of the difference quotients. -/
theorem interior_diff (hlam : 0 < lam) (hLam : lam ≤ Lam) (m : HalfModel 1 lam Lam 1) {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1 / 16) {ζ : E2 → ℝ} (hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζz : ∀ z, (5 / 16 ≤ |z 0| ∨ 5 / 16 ≤ |z 1|) → ζ z = 0)
    {C : ℝ} (hC : ∀ z i, |dcut ζ z i| ≤ C) {D : E2 → E2} {w : E2 → ℝ}
    (hD : ∀ z, D z = h⁻¹ • (m.G (z + Pi.single 0 h) - m.G z)) :
    ∀ z ∈ half, 3 * lam / 4 * (ζ z ^ 2 * (D z ⬝ᵥ D z)) ≤
      ((2 * ζ z * w z) • dcut ζ z + ζ z ^ 2 • D z) ⬝ᵥ
          (h⁻¹ • (m.flux (z + Pi.single 0 h) - m.flux z)) +
        ((Lam * (8 * Lam / lam) + 1) * (8 * C ^ 2) + (8 / lam + 1)) *
          (box (5 / 16)).indicator (fun z => w z ^ 2 + m.G z ⬝ᵥ m.G z) z := by
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  intro z hz
  have hz0 : 0 < z 1 := hz
  by_cases hb : z ∈ box (5 / 16)
  swap
  · rw [indicator_of_notMem hb]
    have hout : 5 / 16 ≤ |z 0| ∨ 5 / 16 ≤ |z 1| := by
      by_contra hcon
      push Not at hcon
      exact hb hcon
    rw [hζz z hout]
    simp
  rw [indicator_of_mem hb, m.flux_diff, ← hD z]
  have hz1 : (z + (Pi.single 0 h : E2)) 1 = z 1 := by simp
  have hz2 : (z + (Pi.single 0 h : E2)) 0 = z 0 + h := by simp
  have hb1 : z ∈ box 1 := ⟨hb.1.trans (by norm_num), hb.2.trans (by norm_num)⟩
  have hx1 : |z 0 + h| < 1 := by
    have := abs_add_le (z 0) h
    rw [abs_of_pos hh] at this
    linarith [hb.1]
  have hb2 : z + (Pi.single 0 h : E2) ∈ box 1 := ⟨by rw [hz2]; exact hx1, by rw [hz1]; exact hb1.2⟩
  set a' := m.a (z + Pi.single 0 h) with ha'
  set A' := h⁻¹ • (m.a (z + Pi.single 0 h) - m.a z) with hA'
  have hA : ∀ i j, |A' i j| ≤ 1 := by
    intro i j
    have h1 := m.a_shift (x := z 0) (h := h) (s := z 1) hb1.1 hx1 hz0.le
      (by have := hb1.2; rwa [abs_of_pos hz0] at this) i j
    have v1 : (![z 0 + h, z 1] : E2) = z + Pi.single 0 h := by
      ext i; fin_cases i <;> simp
    rw [v1, vec_eta, one_mul, abs_of_pos hh] at h1
    rw [hA', Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hh)]
    calc h⁻¹ * |m.a (z + Pi.single 0 h) i j - m.a z i j| ≤ h⁻¹ * h :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hh.le)
      _ = 1 := inv_mul_cancel₀ hh.ne'
  have h1 := m.lower _ hb2 (by rw [hz1]; exact hz0.le) (D z)
  have y1 := young_mulVec a' (m.a_bound hb2 (by rw [hz1]; exact hz0.le) hlam.le)
    ((2 * w z) • dcut ζ z) (ζ z • D z) (t := 8 * Lam / lam) (by positivity)
  have y2 := young_mulVec A' hA (ζ z • D z) (ζ z • m.G z) (t := lam / 8) (by positivity)
  have y3 := young_mulVec A' hA ((2 * w z) • dcut ζ z) (ζ z • m.G z) (t := 1) one_pos
  have h4 := dcut_dot hC z
  have hζ2 : ζ z ^ 2 ≤ 1 := pow_le_one₀ (hζ01 z).1 (hζ01 z).2
  have e1 : ((2 * ζ z * w z) • dcut ζ z + ζ z ^ 2 • D z) ⬝ᵥ (a' *ᵥ D z + A' *ᵥ m.G z) =
      ((2 * w z) • dcut ζ z) ⬝ᵥ (a' *ᵥ (ζ z • D z)) + (ζ z • D z) ⬝ᵥ (A' *ᵥ (ζ z • m.G z)) +
        ((2 * w z) • dcut ζ z) ⬝ᵥ (A' *ᵥ (ζ z • m.G z)) + ζ z ^ 2 * (D z ⬝ᵥ (a' *ᵥ D z)) := by
    simp only [dot2, mulVec2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : ((2 * w z) • dcut ζ z) ⬝ᵥ ((2 * w z) • dcut ζ z) =
      4 * w z ^ 2 * (dcut ζ z ⬝ᵥ dcut ζ z) := by
    simp only [dot2, Pi.smul_apply, smul_eq_mul]; ring
  have e3 : (ζ z • m.G z) ⬝ᵥ (ζ z • m.G z) = ζ z ^ 2 * (m.G z ⬝ᵥ m.G z) := by
    simp only [dot2, Pi.smul_apply, smul_eq_mul]; ring
  have e4 : (ζ z • D z) ⬝ᵥ (ζ z • D z) = ζ z ^ 2 * (D z ⬝ᵥ D z) := by
    simp only [dot2, Pi.smul_apply, smul_eq_mul]; ring
  rw [e2, e4] at y1
  rw [e4, e3] at y2
  rw [e2, e3] at y3
  rw [e1]
  have h5 : 4 * w z ^ 2 * (dcut ζ z ⬝ᵥ dcut ζ z) ≤ 8 * C ^ 2 * w z ^ 2 := by
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * w z ^ 2 by positivity)
    linarith
  have hGG := dot_self_nonneg (m.G z)
  have hDD := dot_self_nonneg (D z)
  have h6 : ζ z ^ 2 * (m.G z ⬝ᵥ m.G z) ≤ m.G z ⬝ᵥ m.G z := by
    have := mul_le_mul_of_nonneg_right hζ2 hGG
    linarith
  have h7 : ζ z ^ 2 * (lam * (D z ⬝ᵥ D z)) ≤ ζ z ^ 2 * (D z ⬝ᵥ (a' *ᵥ D z)) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h8 := (abs_le.1 y1).1
  have h9 := (abs_le.1 y2).1
  have h10 := (abs_le.1 y3).1
  have k1 : Lam * (8 * Lam / lam * (4 * w z ^ 2 * (dcut ζ z ⬝ᵥ dcut ζ z)) +
      (8 * Lam / lam)⁻¹ * (ζ z ^ 2 * (D z ⬝ᵥ D z))) ≤
      Lam * (8 * Lam / lam) * (8 * C ^ 2 * w z ^ 2) + lam / 8 * (ζ z ^ 2 * (D z ⬝ᵥ D z)) := by
    have e5 : Lam * ((8 * Lam / lam)⁻¹ * (ζ z ^ 2 * (D z ⬝ᵥ D z))) =
        lam / 8 * (ζ z ^ 2 * (D z ⬝ᵥ D z)) := by field_simp
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ Lam * (8 * Lam / lam) by positivity)
    linarith
  have k2 : (lam / 8)⁻¹ * (ζ z ^ 2 * (m.G z ⬝ᵥ m.G z)) ≤ 8 / lam * (m.G z ⬝ᵥ m.G z) := by
    rw [inv_div]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have k3 : 0 ≤ (8 / lam + 1) * w z ^ 2 := by positivity
  have k4 : 0 ≤ (Lam * (8 * Lam / lam) + 1) * (8 * C ^ 2) * (m.G z ⬝ᵥ m.G z) := by positivity
  rw [inv_one, one_mul, one_mul, one_mul] at h10
  rw [one_mul] at h9
  linarith

end HalfModel

end YauNodal.Boundary
