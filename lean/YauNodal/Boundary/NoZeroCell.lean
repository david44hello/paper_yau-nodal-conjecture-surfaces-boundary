-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroBarrier
public import YauNodal.Boundary.NoZeroAffine
public import YauNodal.Boundary.NoZeroWeak

/-!
# The bound on a cell, for Lemma 4.5
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

namespace HalfModel

variable {lam Lam : ℝ}

/-- Zeros near every point of the base bound the coefficients of the affine approximation, for a
nonnegative slope `g₁`. -/
theorem coef_bound (hlam : 0 < lam) {ε θ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) (m : HalfModel 1 lam Lam 1) {x₀ : ℝ} (hx₀ : |x₀| ≤ 1 / 8)
    (hbar : ∀ t : ℝ, 0 < t → (∀ x s, |x - x₀| ≤ δ → 0 ≤ s → s ≤ δ →
        t * (s - ε * δ) ≤ m.W ![x, s] ∧ |m.W ![x, s]| ≤ 2 * t * δ) →
      ∀ x s, |x - x₀| ≤ δ / 4 → 0 < s → s ≤ θ * δ → 0 < m.W ![x, s])
    {η : ℝ} (hη1 : η ≤ δ / 16) (hη2 : η ≤ θ * δ)
    (hz : ∀ x, |x - x₀| ≤ δ → ∃ x' s, |x' - x| ≤ η ∧ 0 < s ∧ s ≤ η ∧ m.W ![x', s] = 0)
    {e c g₀ g₁ : ℝ} (he : 0 ≤ e) (hg₁ : 0 ≤ g₁)
    (ha : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ s ∈ Icc 0 δ,
        |m.W ![x, s] - (c + g₀ * (x - x₀) + g₁ * s)| ≤ 6 * δ * e)
    (hc : ∀ p q, x₀ - δ ≤ p → p + δ / 4 ≤ q → q ≤ x₀ + δ →
        ∃ x ∈ Icc p q, |m.G ![x, 0] 1 - g₁| ≤ 4 * e) :
    |c| ≤ 50 * δ * e ∧ |g₀| ≤ 40 * e ∧ g₁ ≤ (96 / ε + 96) * e := by
  have hδe : 0 ≤ δ * e := mul_nonneg hδ.le he
  have hx₀' := abs_le.1 hx₀
  -- the affine function on the base is small at zeros
  have hzero : ∀ x s, |x - x₀| ≤ 3 * δ / 4 → 0 < s → s ≤ η → m.W ![x, s] = 0 →
      |c + g₀ * (x - x₀)| ≤ 10 * (δ * e) := by
    intro x s hx hs hs' hW
    have hsδ : s ≤ δ := by linarith
    have hx' := abs_le.1 hx
    have h1 := abs_le.1 (ha x ⟨by linarith, by linarith⟩ s ⟨hs.le, hsδ⟩)
    rw [hW] at h1
    have h2 : 0 ≤ g₁ * s := mul_nonneg hg₁ hs.le
    by_cases hcase : ∃ p, x₀ - δ ≤ p ∧ p + δ / 4 ≤ x₀ + δ ∧
        ∀ y ∈ Icc p (p + δ / 4), c + g₀ * (y - x₀) < - (6 * δ * e)
    · obtain ⟨p, hp1, hp2, hp⟩ := hcase
      obtain ⟨y, hy, hyG⟩ := hc p (p + δ / 4) hp1 le_rfl hp2
      have hy1 : |y| < 1 := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h3 := (abs_le.1 (ha y ⟨by linarith [hy.1], by linarith [hy.2]⟩ 0 ⟨le_rfl, hδ.le⟩)).2
      have h4 := hp y hy
      have hWneg : m.W ![y, 0] < 0 := by linarith
      have hd : ¬m.dir := fun hd => by
        rw [m.dirichlet hd y hy1] at hWneg
        exact lt_irrefl _ hWneg
      have h5 := m.G1_boundary_nonpos hlam hd hy1 hWneg.le
      have h6 : g₁ ≤ 4 * e := by linarith [(abs_le.1 hyG).1]
      have h7 : g₁ * s ≤ 4 * e * δ := mul_le_mul h6 hsδ hs.le (by linarith)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    · push Not at hcase
      have h3 : - (6 * δ * e) ≤ c + g₀ * (x - x₀) := by
        by_contra hcon
        push Not at hcon
        rcases le_total 0 g₀ with hg | hg
        · obtain ⟨y, hy, hy'⟩ := hcase (x₀ - δ) le_rfl (by linarith)
          have := mul_le_mul_of_nonneg_left (show y - x₀ ≤ x - x₀ by linarith [hy.2]) hg
          linarith
        · obtain ⟨y, hy, hy'⟩ := hcase (x₀ + 3 * δ / 4) (by linarith) (by linarith)
          have := mul_le_mul_of_nonpos_left (show x - x₀ ≤ y - x₀ by linarith [hy.1]) hg
          linarith
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
  obtain ⟨x₁, s₁, hx₁, hs₁, hs₁', hW₁⟩ := hz (x₀ - δ / 2) (by
    rw [abs_le]; constructor <;> linarith)
  obtain ⟨x₂, s₂, hx₂, hs₂, hs₂', hW₂⟩ := hz (x₀ + δ / 2) (by
    rw [abs_le]; constructor <;> linarith)
  have hx₁' := abs_le.1 hx₁
  have hx₂' := abs_le.1 hx₂
  have k₁ := abs_le.1 (hzero x₁ s₁ (by rw [abs_le]; constructor <;> linarith) hs₁ hs₁' hW₁)
  have k₂ := abs_le.1 (hzero x₂ s₂ (by rw [abs_le]; constructor <;> linarith) hs₂ hs₂' hW₂)
  have hg₀ : |g₀| ≤ 40 * e := by
    have h1 : |g₀| * (δ / 2) ≤ 20 * (δ * e) := by
      have h2 : |g₀ * (x₂ - x₁)| ≤ 20 * (δ * e) := by
        rw [abs_le]; constructor <;> linarith [k₁.1, k₁.2, k₂.1, k₂.2]
      rw [abs_mul] at h2
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg g₀)) h2
      exact le_trans (by linarith) (le_abs_self _)
    have h3 : |g₀| * (δ / 2) ≤ 40 * e * (δ / 2) := by linarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  have hg₀x : ∀ x, |x - x₀| ≤ δ → |g₀ * (x - x₀)| ≤ 40 * (δ * e) := by
    intro x hx
    rw [abs_mul]
    calc |g₀| * |x - x₀| ≤ 40 * e * δ := mul_le_mul hg₀ hx (abs_nonneg _) (by linarith)
      _ = _ := by ring
  have hc₀ : |c| ≤ 50 * δ * e := by
    have h1 := abs_le.1 (hg₀x x₂ (by rw [abs_le]; constructor <;> linarith))
    rw [abs_le]
    constructor <;> linarith [k₂.1, k₂.2, h1.1, h1.2]
  refine ⟨hc₀, hg₀, ?_⟩
  by_contra hcon
  push Not at hcon
  have hε96 : 0 ≤ 96 / ε := by positivity
  have hg1 : (96 / ε) * e + 96 * e < g₁ := by linarith
  have hg96 : 96 * e ≤ g₁ := by linarith [mul_nonneg hε96 he]
  have hgε : 96 * e ≤ ε * g₁ := by
    have h1 : (96 / ε) * e ≤ g₁ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    have h3 : ε * (96 / ε * e) = 96 * e := by field_simp
    linarith
  have hgpos : 0 < g₁ := lt_of_le_of_lt (by positivity) hcon
  have hpos := hbar g₁ hgpos ?_
  · obtain ⟨x, s, hx, hs, hs', hW⟩ := hz x₀ (by simpa using hδ.le)
    have := hpos x s (by linarith) hs (hs'.trans hη2)
    rw [hW] at this
    exact lt_irrefl _ this
  · intro x s hx hs hs'
    have hx' := abs_le.1 hx
    have h1 := abs_le.1 (ha x ⟨by linarith, by linarith⟩ s ⟨hs, hs'⟩)
    have h2 := abs_le.1 (hg₀x x hx)
    have h3 := abs_le.1 hc₀
    have h4 := mul_le_mul_of_nonneg_left hgε hδ.le
    have h5 := mul_le_mul_of_nonneg_left hg96 hδ.le
    have h6 : g₁ * s ≤ g₁ * δ := mul_le_mul_of_nonneg_left hs' hg₁
    have h7 : 0 ≤ g₁ * s := mul_nonneg hg₁ hs
    refine ⟨by linarith [h1.1], ?_⟩
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]

/-- The cell in coordinates. -/
theorem cell_pair (x₀ δ : ℝ) :
    {p : ℝ × ℝ | (![p.1, p.2] : E2) ∈ {z : E2 | |z 0 - x₀| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ}} =
      Icc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ := by
  ext ⟨x, s⟩
  simp only [mem_ofPred_eq, cons_val_zero, cons_val_one, mem_prod, mem_Icc, mem_Ioc, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩

theorem cell_ae (x₀ δ : ℝ) : (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ : Set (ℝ × ℝ)) =ᵐ[volume]
    Icc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ := by
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc (ae_eq_refl _)

theorem integral_cell (f : E2 → ℝ) (x₀ δ : ℝ) :
    ∫ z in {z : E2 | |z 0 - x₀| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ}, f z =
      ∫ p in Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ, f ![p.1, p.2] := by
  rw [integral_half, cell_pair, setIntegral_congr_set (cell_ae x₀ δ)]

theorem integrableOn_cell (f : E2 → ℝ) (x₀ δ : ℝ) :
    IntegrableOn f {z : E2 | |z 0 - x₀| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ} ↔
      IntegrableOn (fun p : ℝ × ℝ => f ![p.1, p.2]) (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ) := by
  rw [integrableOn_pair, cell_pair, integrableOn_congr_set_ae (cell_ae x₀ δ)]

/-- On a cell of width `δ` on which every short piece of the boundary has a zero of `W` above it,
`W` and its gradient are controlled by the second derivatives. -/
theorem cell_bound_aux (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) :
    ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 16 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ η : ℝ, 0 < η ∧
      ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ → ∀ x₀ : ℝ, |x₀| ≤ 1 / 8 →
        (∀ i j : Fin 2, IntegrableOn (fun z => fderiv ℝ m.G z (Pi.single j 1) i ^ 2)
          {z ∈ box (1 / 4) | 0 < z 1}) →
        (∀ x, |x - x₀| ≤ δ → ∃ x' s, |x' - x| ≤ η ∧ 0 < s ∧ s ≤ η ∧ m.W ![x', s] = 0) →
        ∫ z in {z : E2 | |z 0 - x₀| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ}, (m.W z ^ 2 + m.G z ⬝ᵥ m.G z) ≤
          A * δ ^ 2 * ∑ i, ∑ j, ∫ z in {z : E2 | |z 0 - x₀| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ},
            fderiv ℝ m.G z (Pi.single j 1) i ^ 2 := by
  obtain ⟨ε, θ, δ₀, hε, hθ, hθ1, hδ₀, hδ₀1, hbar⟩ := barrier hlam hLam κ
  set A' : ℝ := 96 / ε + 96 with hA'
  have hA'0 : 0 < A' := by positivity
  refine ⟨2 * (96 + A') ^ 2 + 40 + 4 * (1600 + A' ^ 2), δ₀, by positivity, hδ₀, hδ₀1, ?_⟩
  intro δ hδ hδδ₀
  have hδ1 : δ ≤ 1 / 16 := hδδ₀.trans hδ₀1
  refine ⟨min (δ / 16) (θ * δ), by positivity, ?_⟩
  intro m hk x₀ hx₀ hint hz
  have hx₀' := abs_le.1 hx₀
  set Q : Set E2 := {z : E2 | |z 0 - x₀| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ} with hQ
  set E : ℝ := ∑ i, ∑ j, ∫ z in Q, fderiv ℝ m.G z (Pi.single j 1) i ^ 2 with hE
  have hQsub : Q ⊆ {z ∈ box (1 / 4) | 0 < z 1} := by
    rintro z ⟨h1, h2, h3⟩
    have h1' := abs_le.1 h1
    refine ⟨⟨?_, ?_⟩, h2⟩
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_of_pos h2]; linarith
  have hintQ : ∀ i j, IntegrableOn (fun z => fderiv ℝ m.G z (Pi.single j 1) i ^ 2) Q :=
    fun i j => (hint i j).mono_set hQsub
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun z => sq_nonneg _
  have hdom : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), |x| < 1 := fun x hx =>
    abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let S' : E2 → ℝ := fun z => ∑ i, ∑ j, fderiv ℝ m.G z (Pi.single j 1) i ^ 2
  have hS' : IntegrableOn S' Q := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hintQ i j
  have hES : ∫ z in Q, S' z = E := by
    simp only [S', hE]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hintQ i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hintQ i j]
  have hline : ∀ x : ℝ, Continuous fun s : ℝ => (![x, s] : E2) := fun x =>
    continuous_vec.comp (continuous_const.prodMk continuous_id)
  have hmaps : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), MapsTo (fun s : ℝ => (![x, s] : E2)) (Icc 0 δ)
      (box 1 ∩ {z | 0 ≤ z 1}) := fun x hx s hs =>
    ⟨mem_box (hdom x hx) hs.1 (by linarith [hs.2]), by simpa using hs.1⟩
  obtain ⟨c, g₀, g₁, ha, ⟨H, iH, eH, hH⟩, hc⟩ := cell_affine (x₀ := x₀) hδ
    (W := fun x s => m.W ![x, s]) (G := fun i x s => m.G ![x, s] i)
    (D := fun j i x s => fderiv ℝ m.G ![x, s] (Pi.single j 1) i)
    (S := fun p => S' ![p.1, p.2]) (E := E)
    (fun x hx s hs => m.hasDerivAt_W0 (hdom x hx) hs.1.le (by linarith [hs.2]))
    (fun x hx s hs => m.hasDerivAt_W1 (hdom x hx) hs.1 (by linarith [hs.2]))
    (fun i x hx s hs => m.hasDerivAt_G0 (hdom x hx) hs.1 (by linarith [hs.2]) i)
    (fun i x hx s hs => m.hasDerivAt_G1 (hdom x hx) hs.1 (by linarith [hs.2]) i)
    (fun x hx => m.cont_W.comp (hline x).continuousOn (hmaps x hx))
    (fun i x hx => (continuousOn_pi.1 m.cont_G i).comp (hline x).continuousOn (hmaps x hx))
    (fun j i x s => by
      simp only [S']
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => ∑ j, fderiv ℝ m.G ![x, s] (Pi.single j 1) i ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum
        (f := fun j => fderiv ℝ m.G ![x, s] (Pi.single j 1) i ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j))
    ((integrableOn_cell S' x₀ δ).1 hS') (by rw [← integral_cell, ← hES])
  have hsq : √E ^ 2 = E := Real.sq_sqrt hE0
  have he : 0 ≤ √E := Real.sqrt_nonneg E
  -- the bounds of the coefficients
  have hcoef : |c| ≤ 50 * δ * √E ∧ |g₀| ≤ 40 * √E ∧ |g₁| ≤ A' * √E := by
    rcases le_total 0 g₁ with hg | hg
    · obtain ⟨h1, h2, h3⟩ := m.coef_bound hlam hε hδ hδ1 hx₀
        (hbar δ hδ hδδ₀ m hk x₀ hx₀) (min_le_left _ _) (min_le_right _ _) hz he hg ha hc
      exact ⟨h1, h2, by rwa [abs_of_nonneg hg]⟩
    · have ha' : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ s ∈ Icc 0 δ,
          |(m.scale (-1)).W ![x, s] - (-c + -g₀ * (x - x₀) + -g₁ * s)| ≤ 6 * δ * √E := by
        intro x hx s hs
        have h := ha x hx s hs
        rw [← abs_neg] at h
        refine le_of_eq_of_le ?_ h
        congr 1
        simp only [scale_W]
        ring
      have hc' : ∀ p q, x₀ - δ ≤ p → p + δ / 4 ≤ q → q ≤ x₀ + δ →
          ∃ x ∈ Icc p q, |(m.scale (-1)).G ![x, 0] 1 - -g₁| ≤ 4 * √E := by
        intro p q h1 h2 h3
        obtain ⟨x, hx, h⟩ := hc p q h1 h2 h3
        refine ⟨x, hx, ?_⟩
        rw [← abs_neg] at h
        refine le_of_eq_of_le ?_ h
        congr 1
        simp only [scale_G, Pi.smul_apply, smul_eq_mul]
        ring
      obtain ⟨h1, h2, h3⟩ := (m.scale (-1)).coef_bound hlam hε hδ hδ1 hx₀
        (hbar δ hδ hδδ₀ (m.scale (-1)) hk x₀ hx₀) (min_le_left _ _) (min_le_right _ _)
        (fun x hx => by
          obtain ⟨x', s, h1, h2, h3, h4⟩ := hz x hx
          exact ⟨x', s, h1, h2, h3, by simp [h4]⟩) he (by linarith) ha' hc'
      rw [abs_neg] at h1 h2
      exact ⟨h1, h2, by rwa [abs_of_nonpos hg]⟩
  obtain ⟨hc₀, hg₀, hg₁⟩ := hcoef
  -- the integral
  rw [integral_cell]
  have hvol : (volume.restrict (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ : Set (ℝ × ℝ))).real univ =
      2 * δ ^ 2 := by
    rw [measureReal_restrict_apply_univ, Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_Ioc_of_le (by linarith), Real.volume_real_Ioc_of_le hδ.le]
    ring
  have hfin : volume (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ : Set (ℝ × ℝ)) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  set B : ℝ := (96 + A') ^ 2 * δ ^ 2 * E + 2 * (1600 + A' ^ 2) * E with hB
  have hle : ∀ᵐ p ∂volume.restrict (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ : Set (ℝ × ℝ)),
      m.W ![p.1, p.2] ^ 2 + m.G ![p.1, p.2] ⬝ᵥ m.G ![p.1, p.2] ≤ 2 * H p + B := by
    filter_upwards [hH, ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp hp'
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp'
    have hW := abs_le.1 (ha p.1 ⟨h1.le, h2⟩ p.2 ⟨h3.le, h4⟩)
    have hx : |p.1 - x₀| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
    have k1 : |g₀ * (p.1 - x₀)| ≤ 40 * √E * δ := by
      rw [abs_mul]; exact mul_le_mul hg₀ hx (abs_nonneg _) (by positivity)
    have k2 : |g₁ * p.2| ≤ A' * √E * δ := by
      rw [abs_mul, abs_of_pos h3]; exact mul_le_mul hg₁ h4 h3.le (by positivity)
    have hWa : |m.W ![p.1, p.2]| ≤ (96 + A') * δ * √E := by
      have k1' := abs_le.1 k1
      have k2' := abs_le.1 k2
      have k3' := abs_le.1 hc₀
      rw [abs_le]
      constructor <;> linarith [hW.1, hW.2]
    have hW2 : m.W ![p.1, p.2] ^ 2 ≤ (96 + A') ^ 2 * δ ^ 2 * E := by
      have := pow_le_pow_left₀ (abs_nonneg _) hWa 2
      rw [sq_abs, mul_pow, mul_pow, hsq] at this
      exact this
    have k3 : g₀ ^ 2 ≤ 1600 * E := by
      have := pow_le_pow_left₀ (abs_nonneg _) hg₀ 2
      rw [sq_abs, mul_pow, hsq] at this
      linarith
    have k4 : g₁ ^ 2 ≤ A' ^ 2 * E := by
      have := pow_le_pow_left₀ (abs_nonneg _) hg₁ 2
      rw [sq_abs, mul_pow, hsq] at this
      exact this
    rw [dot2, hB]
    nlinarith [sq_nonneg (m.G ![p.1, p.2] 0 - 2 * g₀), sq_nonneg (m.G ![p.1, p.2] 1 - 2 * g₁)]
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun p : ℝ × ℝ =>
      show 0 ≤ m.W ![p.1, p.2] ^ 2 + m.G ![p.1, p.2] ⬝ᵥ m.G ![p.1, p.2] from
        add_nonneg (sq_nonneg _) (dot_self_nonneg _))
    ((iH.const_mul 2).add (integrableOn_const hfin)) hle
  refine hmono.trans ?_
  have e1 : ∫ p in (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ : Set (ℝ × ℝ)), (2 * H p + B) =
      2 * (∫ p in (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ : Set (ℝ × ℝ)), H p) + 2 * δ ^ 2 * B := by
    rw [integral_add (iH.const_mul 2) (integrableOn_const hfin), integral_const_mul,
      integral_const, hvol, smul_eq_mul]
  refine (le_of_eq e1).trans ?_
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have h5 : (96 + A') ^ 2 * δ ^ 2 * E ≤ (96 + A') ^ 2 * 1 * E := by
    gcongr
  have h6 : 2 * δ ^ 2 * B ≤ 2 * δ ^ 2 * ((96 + A') ^ 2 * 1 * E + 2 * (1600 + A' ^ 2) * E) := by
    rw [hB]; gcongr
  calc _ ≤ 2 * (20 * δ ^ 2 * E) +
        2 * δ ^ 2 * ((96 + A') ^ 2 * 1 * E + 2 * (1600 + A' ^ 2) * E) := by linarith
    _ = _ := by ring

end HalfModel

end YauNodal.Boundary
