-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroBasic

/-!
# A barrier at the boundary, for Lemma 4.5
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

/-- The second derivative test, necessary condition. -/
theorem second_deriv_nonneg {f f' : ℝ → ℝ} {c : ℝ} (h1 : ∀ᶠ r in 𝓝 0, HasDerivAt f (f' r) r)
    (h2 : HasDerivAt f' c 0) (hmin : IsLocalMin f 0) : f' 0 = 0 ∧ 0 ≤ c := by
  have e0 : f' 0 = 0 := hmin.hasDerivAt_eq_zero h1.self_of_nhds
  refine ⟨e0, ?_⟩
  by_contra hc
  push Not at hc
  have hs := (hasDerivAt_iff_tendsto_slope.1 h2).eventually_lt_const hc
  rw [eventually_nhdsWithin_iff] at hs
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 ((h1.and hs).and hmin)
  have hin : ∀ r ∈ Icc (0 : ℝ) (ε / 2), dist r 0 < ε := by
    intro r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2]
  have hanti : StrictAntiOn f (Icc 0 (ε / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · intro r hr
      exact (hall (hin r hr)).1.1.continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hr' := hall (hin r ⟨hr.1.le, hr.2.le⟩)
      rw [hr'.1.1.deriv]
      have hsl := hr'.1.2 hr.1.ne'
      rw [slope_def_field, e0, sub_zero, sub_zero] at hsl
      have := (div_neg_iff.1 hsl).resolve_left (fun h => by linarith [h.2, hr.1])
      exact this.1
  have h3 : f (ε / 2) < f 0 :=
    hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  have h4 := (hall (hin (ε / 2) ⟨by linarith, le_rfl⟩)).2
  linarith

namespace HalfModel

variable {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)

/-- Derivatives at an interior minimum of `W - P` with a quadratic `P`. -/
theorem interior_min (hlam : 0 < lam) {x s : ℝ} (hx : |x| < R) (h0 : 0 < s) (hs : s < R)
    {c A B x₁ : ℝ}
    (hmin : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, s),
      m.W ![x, s] - (c * s + A * s ^ 2 - B * (x - x₁) ^ 2) ≤
        m.W ![p.1, p.2] - (c * p.2 + A * p.2 ^ 2 - B * (p.1 - x₁) ^ 2)) :
    m.G ![x, s] 0 = - (2 * B * (x - x₁)) ∧ m.G ![x, s] 1 = c + 2 * A * s ∧
      2 * A * m.a ![x, s] 1 1 - 2 * B * m.a ![x, s] 0 0 ≤
        ∑ i, ∑ j, m.a ![x, s] i j * fderiv ℝ m.G ![x, s] (Pi.single i 1) j := by
  have hz : (![x, s] : E2) ∈ box R := mem_box hx h0.le hs
  have hz0 : 0 < (![x, s] : E2) 1 := by simpa using h0
  have key : ∀ v0 v1 : ℝ,
      (m.G ![x, s] 0 * v0 + m.G ![x, s] 1 * v1 -
        (c * v1 + 2 * A * s * v1 - 2 * B * (x - x₁) * v0) = 0) ∧
      0 ≤ (v0 * fderiv ℝ m.G ![x, s] (Pi.single 0 1) 0 +
            v1 * fderiv ℝ m.G ![x, s] (Pi.single 1 1) 0) * v0 +
          (v0 * fderiv ℝ m.G ![x, s] (Pi.single 0 1) 1 +
            v1 * fderiv ℝ m.G ![x, s] (Pi.single 1 1) 1) * v1 -
          (2 * A * v1 ^ 2 - 2 * B * v0 ^ 2) := by
    intro v0 v1
    let q : ℝ → E2 := fun r => ![x + r * v0, s + r * v1]
    have hq0 : q 0 = ![x, s] := by simp [q]
    have dq : ∀ r, HasDerivAt q (![v0, v1] : E2) r := by
      intro r
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [q] using ((hasDerivAt_id' r).mul_const v0).const_add x
      · simpa [q] using ((hasDerivAt_id' r).mul_const v1).const_add s
    have cq : ContinuousAt q 0 := (dq 0).continuousAt
    have hopen : IsOpen (box R ∩ {z : E2 | 0 < z 1}) :=
      (isOpen_box R).inter (isOpen_lt continuous_const (continuous_apply 1))
    have hev : ∀ᶠ r in 𝓝 0, q r ∈ box R ∩ {z : E2 | 0 < z 1} :=
      cq.eventually_mem (hopen.mem_nhds (by rw [hq0]; exact ⟨hz, hz0⟩))
    have dP : ∀ r, HasDerivAt
        (fun r => c * (s + r * v1) + A * (s + r * v1) ^ 2 - B * (x + r * v0 - x₁) ^ 2)
        (c * v1 + 2 * A * (s + r * v1) * v1 - 2 * B * (x + r * v0 - x₁) * v0) r := by
      intro r
      have d1 : HasDerivAt (fun r => s + r * v1) v1 r := by
        simpa using ((hasDerivAt_id' r).mul_const v1).const_add s
      have d2 : HasDerivAt (fun r => x + r * v0 - x₁) v0 r := by
        simpa using (((hasDerivAt_id' r).mul_const v0).const_add x).sub_const x₁
      refine (((d1.const_mul c).add ((d1.pow 2).const_mul A)).sub
        ((d2.pow 2).const_mul B)).congr_deriv ?_
      simp; ring
    have dP' : HasDerivAt
        (fun r => c * v1 + 2 * A * (s + r * v1) * v1 - 2 * B * (x + r * v0 - x₁) * v0)
        (2 * A * v1 ^ 2 - 2 * B * v0 ^ 2) 0 := by
      have d1 : HasDerivAt (fun r => s + r * v1) v1 (0 : ℝ) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v1).const_add s
      have d2 : HasDerivAt (fun r => x + r * v0 - x₁) v0 (0 : ℝ) := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const v0).const_add x).sub_const x₁
      refine ((((d1.const_mul (2 * A)).mul_const v1).const_add (c * v1)).sub
        ((d2.const_mul (2 * B)).mul_const v0)).congr_deriv ?_
      ring
    have dG : HasFDerivAt m.G (fderiv ℝ m.G ![x, s]) (q 0) := by
      rw [hq0]; exact (m.diff_G _ hz hz0).hasFDerivAt
    have dGq := hasDerivAt_pi.1 (dG.comp_hasDerivAt 0 (dq 0))
    have hv : (![v0, v1] : E2) = v0 • (Pi.single 0 1 : E2) + v1 • (Pi.single 1 1 : E2) := by
      ext i; fin_cases i <;> simp
    have h1 : ∀ᶠ r in 𝓝 0, HasDerivAt
        (fun r => m.W (q r) -
          (c * (s + r * v1) + A * (s + r * v1) ^ 2 - B * (x + r * v0 - x₁) ^ 2))
        ((m.G (q r) 0 * v0 + m.G (q r) 1 * v1) -
          (c * v1 + 2 * A * (s + r * v1) * v1 - 2 * B * (x + r * v0 - x₁) * v0)) r := by
      filter_upwards [hev] with r hr
      have := (m.hasFDerivAt_W hr.1 hr.2).comp_hasDerivAt r (dq r)
      rw [lin_apply] at this
      exact this.sub (dP r)
    have h2 := (((dGq 0).mul_const v0).add ((dGq 1).mul_const v1)).sub dP'
    have h3 : IsLocalMin (fun r => m.W (q r) -
          (c * (s + r * v1) + A * (s + r * v1) ^ 2 - B * (x + r * v0 - x₁) ^ 2)) 0 := by
      have ct : Tendsto (fun r : ℝ => (x + r * v0, s + r * v1)) (𝓝 0) (𝓝 (x, s)) := by
        have : Continuous fun r : ℝ => (x + r * v0, s + r * v1) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [ct.eventually hmin] with r hr
      simpa [q] using hr
    obtain ⟨r1, r2⟩ := second_deriv_nonneg h1 h2 h3
    refine ⟨?_, ?_⟩
    · simpa [hq0] using r1
    · rw [hv, map_add, map_smul, map_smul] at r2
      simpa using r2
  have k10 := (key 1 0).1
  have k01 := (key 0 1).1
  refine ⟨by linarith, by linarith, ?_⟩
  -- the matrix is positive and the Hessian of `W - P` is nonnegative
  have hsym := m.fderiv_G_symm hz hz0
  have hasym := m.a_symm hz hz0.le
  have ha00 := m.a_diag hz hz0.le 0
  have hdet : 0 ≤ m.a ![x, s] 0 0 * m.a ![x, s] 1 1 - m.a ![x, s] 0 1 ^ 2 := by
    have h := m.lower _ hz hz0.le ![-m.a ![x, s] 0 1, m.a ![x, s] 0 0]
    simp only [dot2, mulVec2] at h
    simp only [cons_val_zero, cons_val_one, hasym] at h
    have h5 : 0 ≤ m.a ![x, s] 0 0 *
        (m.a ![x, s] 0 0 * m.a ![x, s] 1 1 - m.a ![x, s] 0 1 ^ 2) := by
      have : 0 ≤ lam * (-m.a ![x, s] 0 1 * -m.a ![x, s] 0 1 +
        m.a ![x, s] 0 0 * m.a ![x, s] 0 0) :=
        mul_nonneg hlam.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      nlinarith
    exact nonneg_of_mul_nonneg_right h5 (hlam.trans_le ha00.1)
  have hpos : 0 < m.a ![x, s] 0 0 := hlam.trans_le ha00.1
  have k1 := (key 1 (m.a ![x, s] 0 1 / m.a ![x, s] 0 0)).2
  have k2 := (key 0 1).2
  simp only [Fin.sum_univ_two, hasym]
  rw [hsym] at k1 k2 ⊢
  set a00 := m.a ![x, s] 0 0
  set a01 := m.a ![x, s] 0 1
  set a11 := m.a ![x, s] 1 1
  set h00 := fderiv ℝ m.G ![x, s] (Pi.single 0 1) 0
  set h01 := fderiv ℝ m.G ![x, s] (Pi.single 0 1) 1
  set h11 := fderiv ℝ m.G ![x, s] (Pi.single 1 1) 1
  have k1' : 0 ≤ a00 * ((h00 + 2 * B) + 2 * (a01 / a00) * h01 +
      (a01 / a00) ^ 2 * (h11 - 2 * A)) := by
    refine mul_nonneg hpos.le ?_
    nlinarith
  have k1'' : a00 * ((h00 + 2 * B) + 2 * (a01 / a00) * h01 +
      (a01 / a00) ^ 2 * (h11 - 2 * A)) =
      a00 * (h00 + 2 * B) + 2 * a01 * h01 + a01 ^ 2 / a00 * (h11 - 2 * A) := by
    field_simp
  have k2' : 0 ≤ h11 - 2 * A := by linarith
  have k3 : 0 ≤ (a11 - a01 ^ 2 / a00) * (h11 - 2 * A) := by
    refine mul_nonneg ?_ k2'
    have : a11 - a01 ^ 2 / a00 = (a00 * a11 - a01 ^ 2) / a00 := by field_simp
    rw [this]
    exact div_nonneg hdet hpos.le
  nlinarith

/-- At a boundary point where `W < 0` (Robin) the normal derivative is not positive. -/
theorem G1_boundary_nonpos (hlam : 0 < lam) (hd : ¬m.dir) {x : ℝ} (hx : |x| < R)
    (hW : m.W ![x, 0] ≤ 0) : m.G ![x, 0] 1 ≤ 0 := by
  have hR : 0 < R := (abs_nonneg x).trans_lt hx
  have h1 := m.robin hd x hx
  have h2 := m.flux_boundary hx
  have h3 := m.a_diag (mem_box hx le_rfl hR) (by simp) 1
  have h4 := m.b_lower x hx
  have h5 : m.a ![x, 0] 1 1 * m.G ![x, 0] 1 = m.α * m.b x * m.W ![x, 0] := by
    rw [← h2, ← h1]; rfl
  have h6 : m.α * m.b x * m.W ![x, 0] ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg m.α_nonneg (hlam.le.trans h4)) hW
  by_contra hcon
  push Not at hcon
  have := mul_pos (hlam.trans_le h3.1) hcon
  linarith

theorem G1_boundary_nonneg (hlam : 0 < lam) (hd : ¬m.dir) {x : ℝ} (hx : |x| < R)
    (hW : 0 ≤ m.W ![x, 0]) : 0 ≤ m.G ![x, 0] 1 := by
  have h := (m.scale (-1)).G1_boundary_nonpos hlam hd hx (by simpa using hW)
  simpa using h

set_option maxHeartbeats 1600000 in
/-- A function close to `t s` is positive near the boundary. -/
theorem barrier (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) :
    ∃ ε θ δ₀ : ℝ, 0 < ε ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 16 ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ → ∀ x₀ : ℝ, |x₀| ≤ 1 / 8 →
      ∀ t : ℝ, 0 < t → (∀ x s, |x - x₀| ≤ δ → 0 ≤ s → s ≤ δ →
        t * (s - ε * δ) ≤ m.W ![x, s] ∧ |m.W ![x, s]| ≤ 2 * t * δ) →
      ∀ x s, |x - x₀| ≤ δ / 4 → 0 < s → s ≤ θ * δ → 0 < m.W ![x, s] := by
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  set K : ℝ := (Lam + 1) / lam with hK
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ hlam]; linarith
  have hK0 : 0 < K := by linarith
  have hKlam : K * lam = Lam + 1 := by rw [hK]; field_simp
  set N : ℝ := 1 + Lam * κ ^ 2 with hN
  have hN1 : 1 ≤ N := by rw [hN]; nlinarith [mul_nonneg hLam0.le (sq_nonneg κ)]
  have hθ1 : 1 / (4 * K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨1 / (8 * K), 1 / (4 * K), 1 / (16 * N), by positivity, by positivity, hθ1,
    by positivity, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  intro δ hδ hδ₀ m hk x₀ hx₀ t ht hW x₁ s₁ hx₁ hs₁ hs₁'
  set θ : ℝ := 1 / (4 * K) with hθ
  have hθ0 : 0 < θ := by positivity
  have hKθ : K * θ = 1 / 4 := by rw [hθ]; field_simp
  have hεθ : 1 / (8 * K) = θ / 2 := by rw [hθ]; field_simp; norm_num
  rw [hεθ] at hW
  have hNδ : N * δ ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_left hδ₀ (by linarith : (0:ℝ) ≤ N)
    have h2 : N * (1 / (16 * N)) = 1 / 16 := by field_simp
    linarith
  have hδ16 : δ ≤ 1 / 16 := by linarith [mul_le_mul_of_nonneg_right hN1 hδ.le]
  have hθδ : θ * δ ≤ δ := by linarith [mul_le_mul_of_nonneg_right hθ1 hδ.le]
  -- the barrier
  let P : ℝ → ℝ → ℝ := fun x s => t / 4 * s + t * K / δ * s ^ 2 - t / δ * (x - x₁) ^ 2
  have hKs : ∀ s, 0 ≤ s → s ≤ θ * δ → t * K / δ * s ^ 2 ≤ t / 4 * s := by
    intro s h0 hs
    have h1 : s ^ 2 ≤ θ * δ * s := by rw [sq]; exact mul_le_mul_of_nonneg_right hs h0
    calc t * K / δ * s ^ 2 ≤ t * K / δ * (θ * δ * s) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = t * (K * θ) * s := by field_simp
      _ = t / 4 * s := by rw [hKθ]; ring
  let D : Set (ℝ × ℝ) := Icc (x₁ - δ / 2) (x₁ + δ / 2) ×ˢ Icc 0 (θ * δ)
  have hD : ∀ p ∈ D, |p.1 - x₀| ≤ δ ∧ 0 ≤ p.2 ∧ p.2 ≤ δ ∧ |p.1| < 1 ∧ p.2 < 1 := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    simp only at hx hs ⊢
    have a1 := abs_le.1 hx₁
    have a2 := abs_le.1 hx₀
    refine ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, hs.1, hs.2.trans hθδ, ?_, ?_⟩
    · exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · linarith [hs.2]
  have cont : ContinuousOn (fun p : ℝ × ℝ => m.W ![p.1, p.2] - P p.1 p.2) D := by
    refine ContinuousOn.sub ?_ ?_
    · refine m.cont_W.comp continuous_vec.continuousOn ?_
      intro p hp
      obtain ⟨_, h2, _, h4, h5⟩ := hD p hp
      exact ⟨mem_box h4 h2 h5, by simpa using h2⟩
    · have : Continuous fun p : ℝ × ℝ => P p.1 p.2 := by
        simp only [P]; fun_prop
      exact this.continuousOn
  have hDne : D.Nonempty := ⟨(x₁, 0), ⟨by constructor <;> linarith, ⟨le_rfl, by positivity⟩⟩⟩
  obtain ⟨⟨x, s⟩, hmem, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hDne cont
  have hmin' : ∀ x' s', (x', s') ∈ D →
      m.W ![x, s] - P x s ≤ m.W ![x', s'] - P x' s' := fun x' s' h => hmin h
  obtain ⟨hx, hs, hs', hx1, hs1⟩ := hD _ hmem
  obtain ⟨⟨hxl, hxr⟩, ⟨hs0, hsθ⟩⟩ := hmem
  simp only at hx hs hs' hx1 hs1 hxl hxr hs0 hsθ
  obtain ⟨hWl, hWa⟩ := hW x s hx hs hs'
  have hKs' := hKs s hs0 hsθ
  -- the minimum is not negative
  have hnonneg : 0 ≤ m.W ![x, s] - P x s := by
    by_contra hneg
    push Not at hneg
    have hlat : ∀ B, δ / 4 ≤ B → m.W ![x, s] - (t / 4 * s + t * K / δ * s ^ 2 - t * B) < 0 →
        False := by
      intro B hB h
      have hθ4 : θ ≤ 1 / 4 := by linarith [mul_le_mul_of_nonneg_right hK1 hθ0.le]
      have e1 : t * (s - θ / 2 * δ) = t * s - θ * (t * δ) / 2 := by ring
      have e2 := mul_le_mul_of_nonneg_right hθ4 (mul_pos ht hδ).le
      have e3 := mul_le_mul_of_nonneg_left hB ht.le
      linarith [mul_nonneg ht.le hs0, mul_pos ht hδ]
    have htd : t / δ * (δ / 2) ^ 2 = t * (δ / 4) := by field_simp; norm_num
    rcases hxl.eq_or_lt with hxl | hxl
    · refine hlat (δ / 4) le_rfl ?_
      have : t / δ * (x - x₁) ^ 2 = t * (δ / 4) := by rw [← hxl, ← htd]; ring
      simp only [P] at hneg
      linarith
    rcases hxr.eq_or_lt with hxr | hxr
    · refine hlat (δ / 4) le_rfl ?_
      have : t / δ * (x - x₁) ^ 2 = t * (δ / 4) := by rw [hxr, ← htd]; ring
      simp only [P] at hneg
      linarith
    have hB0 : 0 ≤ t / δ * (x - x₁) ^ 2 := by positivity
    rcases hsθ.eq_or_lt with hsθ | hsθ
    · simp only [P] at hneg
      have e1 : t * (s - θ / 2 * δ) = t * s - t * (θ * δ) / 2 := by ring
      rw [← hsθ] at e1
      linarith
    rcases hs0.eq_or_lt with rfl | hs0
    · -- the bottom
      by_cases hd : m.dir
      · have := m.dirichlet hd x hx1
        simp only [P] at hneg
        rw [this] at hneg
        have e1 : t / 4 * 0 + t * K / δ * (0 : ℝ) ^ 2 = 0 := by ring
        linarith
      · have hWneg : m.W ![x, 0] ≤ 0 := by
          simp only [P] at hneg
          have e1 : t / 4 * 0 + t * K / δ * (0 : ℝ) ^ 2 = 0 := by ring
          linarith
        have hG := m.G1_boundary_nonpos hlam hd hx1 hWneg
        have hlim := tendsto_boundary (continuousOn_pi.1 m.cont_G 1) hx1
        have hev := hlim.eventually_lt_const (show m.G ![x, 0] 1 < t / 4 by linarith)
        obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
          (inter_mem hev (Ioo_mem_nhdsGT (show (0:ℝ) < θ * δ by positivity)))
        have hu0 : (0:ℝ) < u := hu
        have hin : ∀ r ∈ Ioo (0 : ℝ) (u / 2), m.G ![x, r] 1 < t / 4 ∧ 0 < r ∧ r < 1 := by
          intro r hr
          have := hu' ⟨hr.1, by linarith [hr.2]⟩
          exact ⟨this.1, hr.1, by linarith [this.2.2]⟩
        have hu2 : u / 2 < θ * δ := (hu' ⟨by linarith, by linarith⟩).2.2
        have hanti : StrictAntiOn (fun r => m.W ![x, r] - P x r) (Icc 0 (u / 2)) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
          · refine cont.comp (f := fun r : ℝ => (x, r)) (by fun_prop) ?_
            intro r hr
            exact ⟨⟨hxl.le, hxr.le⟩, ⟨hr.1, hr.2.trans hu2.le⟩⟩
          · intro r hr
            rw [interior_Icc] at hr
            obtain ⟨g1, g2, g3⟩ := hin r hr
            have d1 := m.hasDerivAt_W1 hx1 g2 g3
            have d2 : HasDerivAt (fun r => P x r) (t / 4 + t * K / δ * (2 * r)) r := by
              simp only [P]
              refine ((((hasDerivAt_id' r).const_mul (t / 4)).add
                (((hasDerivAt_id' r).pow 2).const_mul (t * K / δ))).sub_const _).congr_deriv ?_
              simp
            have d3 : HasDerivAt (fun r => m.W ![x, r] - P x r)
                (m.G ![x, r] 1 - (t / 4 + t * K / δ * (2 * r))) r := d1.sub d2
            rw [d3.deriv]
            have : 0 ≤ t * K / δ * (2 * r) := by positivity
            linarith
        have h3 := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
          (show (0:ℝ) < u / 2 by linarith)
        have h4 := hmin' x (u / 2) ⟨⟨hxl.le, hxr.le⟩, ⟨by linarith, hu2.le⟩⟩
        simp only at h3
        linarith
    · -- the interior
      have hnhds : D ∈ 𝓝 (x, s) := prod_mem_nhds (Icc_mem_nhds hxl hxr) (Icc_mem_nhds hs0 hsθ)
      have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, s),
          m.W ![x, s] - (t / 4 * s + t * K / δ * s ^ 2 - t / δ * (x - x₁) ^ 2) ≤
          m.W ![p.1, p.2] - (t / 4 * p.2 + t * K / δ * p.2 ^ 2 - t / δ * (p.1 - x₁) ^ 2) := by
        filter_upwards [hnhds] with p hp
        exact hmin' p.1 p.2 hp
      obtain ⟨g0, g1, g2⟩ := m.interior_min hlam hx1 hs0 hs1 hev
      have hz := mem_box hx1 hs0.le hs1
      have hz0 : 0 < (![x, s] : E2) 1 := by simpa using hs0
      have eq := m.eqn_expanded hz hz0
      have hf := m.abs_dvg_flux hz hz0 hlam.le hk
      have ha0 := m.a_diag hz hz0.le 0
      have ha1 := m.a_diag hz hz0.le 1
      -- size of the gradient
      have b0 : |m.G ![x, s] 0| ≤ t := by
        rw [g0, abs_neg, abs_mul, abs_of_pos (by positivity)]
        have : |x - x₁| ≤ δ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        calc 2 * (t / δ) * |x - x₁| ≤ 2 * (t / δ) * (δ / 2) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = t := by field_simp
      have b1 : |m.G ![x, s] 1| ≤ t := by
        rw [g1, abs_of_nonneg (by positivity)]
        have : 2 * (t * K / δ) * s ≤ 2 * (t * K / δ) * (θ * δ) :=
          mul_le_mul_of_nonneg_left hsθ.le (by positivity)
        have h2 : 2 * (t * K / δ) * (θ * δ) = 2 * t * (K * θ) := by field_simp
        rw [h2, hKθ] at this
        linarith
      have hsum : |∑ i, ∑ j, fderiv ℝ (fun z => m.a z i j) ![x, s] (Pi.single i 1) *
          m.G ![x, s] j| ≤ 4 * t := by
        have hterm : ∀ i j, |fderiv ℝ (fun z => m.a z i j) ![x, s] (Pi.single i 1) *
            m.G ![x, s] j| ≤ t := by
          intro i j
          have h1 := m.bound_da _ hz hz0 i j i
          have h2 : |m.G ![x, s] j| ≤ t := by fin_cases j <;> assumption
          rw [abs_mul]
          calc _ ≤ 1 * t := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = t := one_mul t
        simp only [Fin.sum_univ_two]
        have h00 := abs_le.1 (hterm 0 0)
        have h01 := abs_le.1 (hterm 0 1)
        have h10 := abs_le.1 (hterm 1 0)
        have h11 := abs_le.1 (hterm 1 1)
        rw [abs_le]; constructor <;> linarith
      have hmain : 2 * (t / δ) ≤
          2 * (t * K / δ) * m.a ![x, s] 1 1 - 2 * (t / δ) * m.a ![x, s] 0 0 := by
        have h1 : t * K / δ = t / δ * K := by ring
        have h2 : 1 ≤ K * m.a ![x, s] 1 1 - m.a ![x, s] 0 0 := by
          have := mul_le_mul_of_nonneg_left ha1.1 hK0.le
          linarith [ha0.2]
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (t / δ) by positivity)
        rw [h1]; linarith
      have hf' : |dvg2 m.flux ![x, s]| ≤ N * (2 * t * δ) :=
        hf.trans (mul_le_mul_of_nonneg_left hWa (by linarith))
      have h5 := (abs_le.1 hsum).1
      have h6 := (abs_le.1 hf').2
      have h7 : 2 * (t / δ) ≤ N * (2 * t * δ) + 4 * t := by linarith
      have h8 : 2 * t ≤ (N * (2 * t * δ) + 4 * t) * δ := by
        have := mul_le_mul_of_nonneg_right h7 hδ.le
        have h9 : 2 * (t / δ) * δ = 2 * t := by field_simp
        linarith
      have h9 : (N * (2 * t * δ) + 4 * t) * δ = 2 * t * ((N * δ) * δ + 2 * δ) := by ring
      rw [h9] at h8
      have h10 : (N * δ) * δ + 2 * δ < 1 := by
        linarith [mul_le_mul_of_nonneg_right hNδ hδ.le]
      have h11 := mul_lt_mul_of_pos_left h10 (show 0 < 2 * t by positivity)
      linarith
  have hfin := hmin' x₁ s₁ ⟨⟨by linarith, by linarith⟩, ⟨hs₁.le, hs₁'⟩⟩
  have hPpos : 0 < P x₁ s₁ := by
    simp only [P, sub_self]
    have : 0 ≤ t * K / δ * s₁ ^ 2 := by positivity
    have h2 : 0 < t / 4 * s₁ := by positivity
    norm_num
    linarith
  linarith

end HalfModel

end YauNodal.Boundary
