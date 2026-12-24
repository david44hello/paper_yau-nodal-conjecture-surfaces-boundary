-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.Drop
public import YauNodal.Boundary.NoZero

/-!
# The alternative for the parts of an interval
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

private lemma child_interval_aux {x₀ ℓ x : ℝ} {J i : ℕ}
    (hℓ : 0 ≤ ℓ) (hJ : 1 ≤ J) (hi : i < J)
    (hx : |x - child x₀ ℓ J i| ≤ (ℓ / J) / 2) :
    |x - x₀| ≤ ℓ / 2 := by
  have hJpos : (0 : ℝ) < (J : ℝ) := by
    have h : 0 < J := by omega
    exact_mod_cast h
  have hδ : 0 ≤ ℓ / (J : ℝ) := div_nonneg hℓ hJpos.le
  have hi' : (i : ℝ) + 1 ≤ (J : ℝ) := by
    have h : i + 1 ≤ J := by omega
    exact_mod_cast h
  have hlo : 0 ≤ (i : ℝ) * (ℓ / (J : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg i) hδ
  have hhi := mul_le_mul_of_nonneg_right hi' hδ
  have hJmul : (J : ℝ) * (ℓ / (J : ℝ)) = ℓ := by
    field_simp [ne_of_gt hJpos] <;> ring
  rw [hJmul] at hhi
  rcases abs_le.mp hx with ⟨hxlo, hxhi⟩
  dsimp only [child] at hxlo hxhi
  apply abs_le.mpr
  constructor <;> nlinarith only [hlo, hhi, hxlo, hxhi]

private lemma index_mono_aux {R C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {x₀ ℓ N N' : ℝ} (hidx : m.IndexLE x₀ ℓ N) (hNN : N ≤ N') :
    m.IndexLE x₀ ℓ N' := by
  intro x s r hx hs hsℓ hr hrℓ
  exact (hidx x s r hx hs hsℓ hr hrℓ).trans hNN

private lemma index_child_aux {R C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {x₀ ℓ N : ℝ} {J i : ℕ}
    (hℓ : 0 < ℓ) (hJ : 1 ≤ J) (hi : i < J)
    (hidx : m.IndexLE x₀ ℓ N) :
    m.IndexLE (child x₀ ℓ J i) (ℓ / J) N := by
  have hJreal : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hsmall : ℓ / (J : ℝ) ≤ ℓ := div_le_self hℓ.le hJreal
  intro x s r hx hs hsℓ hr hrℓ
  exact hidx x s r (child_interval_aux hℓ.le hJ hi hx)
    hs (hsℓ.trans hsmall) hr (hrℓ.trans hsmall)

private lemma child_affine_aux (x₀ μ ℓ : ℝ) (J i : ℕ) :
    x₀ + μ * child 0 ℓ J i = child x₀ (μ * ℓ) J i := by
  simp only [child]
  ring

set_option maxHeartbeats 800000 in
/-- Every part has at most the index of the interval, and one part has half the index or no zeros. -/
theorem index_alternative (hlam : 0 < lam) (hLam : lam ≤ Lam) {C₀ R : ℝ} (hC₀ : 0 < C₀)
    (hR : 0 < R) :
    ∃ (ℓm N₀ : ℝ) (J : ℕ), 0 < ℓm ∧ 1 ≤ N₀ ∧ 2 ≤ J ∧
      ∀ (m : HalfModel R lam Lam C₀) (x₁ ℓ N : ℝ), 0 < ℓ → ℓ ≤ ℓm → |x₁| ≤ R / 2 → 0 ≤ N →
        (∀ x s r, |x - x₁| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ → 0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
        m.IndexLE x₁ ℓ N →
        (∀ i < J, m.IndexLE (child x₁ ℓ J i) (ℓ / J) N) ∧
          ((N₀ < N ∧ ∃ i < J, m.IndexLE (child x₁ ℓ J i) (ℓ / J) (N / 2)) ∨
            ∃ i < J, ∀ z : E2, |z 0 - child x₁ ℓ J i| ≤ ℓ / J / 2 → 0 < z 1 → z 1 ≤ ℓ / J →
              m.W z ≠ 0) := by
  obtain ⟨ℓa, hℓa, hℓa4, hdrop⟩ := drop hlam hLam
  obtain ⟨ℓb, hℓb, hℓb4, hzero⟩ := no_zero hlam hLam
  let ℓ₀ : ℝ := min ℓa ℓb
  have hℓ₀ : 0 < ℓ₀ := by
    dsimp only [ℓ₀]
    positivity
  obtain ⟨N₀, J₀, hN₀, hJ₀, hdrop₀⟩ :=
    hdrop ℓ₀ hℓ₀ (min_le_left _ _)
  obtain ⟨J₁, hJ₁, hzero₀⟩ :=
    hzero ℓ₀ hℓ₀ (min_le_right _ _) N₀
  let J : ℕ := max J₀ J₁
  have hJ₀J : J₀ ≤ J := le_max_left _ _
  have hJ₁J : J₁ ≤ J := le_max_right _ _
  have hJ : 2 ≤ J := hJ₀.trans hJ₀J
  have hJone : 1 ≤ J := by omega
  have hJreal : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJone
  let τ : ℝ := min 1 (min (1 / C₀) (R / 2))
  have hτpos : 0 < τ := by
    dsimp only [τ]
    positivity
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτinner : τ ≤ min (1 / C₀) (R / 2) := min_le_right _ _
  have hτC : τ ≤ 1 / C₀ := hτinner.trans (min_le_left _ _)
  have hτR : τ ≤ R / 2 := hτinner.trans (min_le_right _ _)
  refine ⟨ℓ₀ * τ, N₀, J, mul_pos hℓ₀ hτpos, hN₀, hJ, ?_⟩
  intro m x₁ ℓ N hℓ hℓm hx₁ hN hpos hidx
  let μ : ℝ := ℓ / ℓ₀
  have hμ : 0 < μ := div_pos hℓ hℓ₀
  have hmul : μ * ℓ₀ = ℓ := by
    dsimp only [μ]
    field_simp [ne_of_gt hℓ₀]
  have hμτ : μ ≤ τ := by
    dsimp only [μ]
    apply (div_le_iff₀ hℓ₀).2
    calc
      ℓ ≤ ℓ₀ * τ := hℓm
      _ = τ * ℓ₀ := mul_comm _ _
  have hμ1 : μ ≤ 1 := hμτ.trans hτ1
  have hμC : μ * C₀ ≤ 1 :=
    (le_div_iff₀ hC₀).mp (hμτ.trans hτC)
  have hxR : |x₁| + μ ≤ R := by
    linarith only [hx₁, hμτ.trans hτR]
  let m₁ : HalfModel 1 lam Lam 1 :=
    m.rescale x₁ μ hμ hμ1 hμC hxR hC₀.le
  have hpos₁ :
      ∀ x s r, |x| ≤ ℓ₀ / 2 → 0 ≤ s → s ≤ ℓ₀ →
        0 < r → r ≤ 2 * ℓ₀ → 0 < m₁.ht x s r := by
    intro x s r hx hs hsℓ hr hrℓ
    have hxx : |(x₁ + μ * x) - x₁| ≤ ℓ / 2 := by
      rw [show (x₁ + μ * x) - x₁ = μ * x by ring,
        abs_mul, abs_of_pos hμ]
      have hh := mul_le_mul_of_nonneg_left hx hμ.le
      nlinarith only [hh, hmul]
    have hss : μ * s ≤ ℓ := by
      have hh := mul_le_mul_of_nonneg_left hsℓ hμ.le
      nlinarith only [hh, hmul]
    have hrr : μ * r ≤ 2 * ℓ := by
      have hh := mul_le_mul_of_nonneg_left hrℓ hμ.le
      nlinarith only [hh, hmul]
    have hp := hpos (x₁ + μ * x) (μ * s) (μ * r)
      hxx (mul_nonneg hμ.le hs) hss (mul_pos hμ hr) hrr
    rw [m.rescale_ht x₁ μ hμ hμ1 hμC hxR hC₀.le x s r hr] at hp
    change 0 < μ ^ 7 * m₁.ht x s r at hp
    by_contra hbad
    have hprod : μ ^ 7 * m₁.ht x s r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hμ.le 7)
        (le_of_not_gt hbad)
    exact (not_lt_of_ge hprod) hp
  have hidx₁ : m₁.IndexLE 0 ℓ₀ N := by
    have ht := m.rescale_index x₁ μ hμ hμ1 hμC hxR hC₀.le 0 ℓ₀ N
      (by simpa only [mul_zero, add_zero, hmul] using hpos)
    apply ht.mp
    simpa only [mul_zero, add_zero, hmul] using hidx
  have hsmall : ℓ / (J : ℝ) ≤ ℓ := div_le_self hℓ.le hJreal
  have hlength : μ * (ℓ₀ / (J : ℝ)) = ℓ / (J : ℝ) := by
    calc
      μ * (ℓ₀ / (J : ℝ)) = (μ * ℓ₀) / (J : ℝ) := by ring
      _ = ℓ / (J : ℝ) := by rw [hmul]
  have hcenter (i : ℕ) :
      x₁ + μ * child 0 ℓ₀ J i = child x₁ ℓ J i := by
    simpa only [hmul] using child_affine_aux x₁ μ ℓ₀ J i
  have hparts (i : ℕ) (hi : i < J) (M : ℝ) :
      m.IndexLE (child x₁ ℓ J i) (ℓ / J) M ↔
        m₁.IndexLE (child 0 ℓ₀ J i) (ℓ₀ / J) M := by
    have hp :
        ∀ x s r, |x - child x₁ ℓ J i| ≤ (ℓ / (J : ℝ)) / 2 →
          0 ≤ s → s ≤ ℓ / (J : ℝ) →
          0 < r → r ≤ 2 * (ℓ / (J : ℝ)) → 0 < m.ht x s r := by
      intro x s r hx hs hsℓ hr hrℓ
      exact hpos x s r (child_interval_aux hℓ.le hJone hi hx)
        hs (hsℓ.trans hsmall) hr (by linarith only [hrℓ, hsmall])
    have ht := m.rescale_index x₁ μ hμ hμ1 hμC hxR hC₀.le
      (child 0 ℓ₀ J i) (ℓ₀ / J) M
      (by simpa only [hcenter i, hlength] using hp)
    simpa only [hcenter i, hlength] using ht
  refine ⟨?_, ?_⟩
  · intro i hi
    exact index_child_aux m hℓ hJone hi hidx
  · by_cases hlarge : N₀ < N
    · obtain ⟨i, hi, hdropi⟩ :=
        hdrop₀ m₁ J N hJ₀J hlarge hpos₁ hidx₁
      exact Or.inl ⟨hlarge, i, hi, (hparts i hi (N / 2)).mpr hdropi⟩
    · have hbounded : m₁.IndexLE 0 ℓ₀ N₀ :=
        index_mono_aux m₁ hidx₁ (le_of_not_gt hlarge)
      obtain ⟨i, hi, hfree⟩ :=
        hzero₀ m₁ J hJ₁J hpos₁ hbounded
      refine Or.inr ⟨i, hi, ?_⟩
      intro z hzx hzs hzsℓ
      let x : ℝ := (z 0 - x₁) / μ
      let s : ℝ := z 1 / μ
      have hrecx : x₁ + μ * x = z 0 := by
        dsimp only [x]
        field_simp [ne_of_gt hμ] <;> ring
      have hrecs : μ * s = z 1 := by
        dsimp only [s]
        field_simp [ne_of_gt hμ] <;> ring
      have hdiff :
          z 0 - child x₁ ℓ J i = μ * (x - child 0 ℓ₀ J i) := by
        rw [← hrecx, ← hcenter i]
        ring
      have hdist :
          |z 0 - child x₁ ℓ J i| = μ * |x - child 0 ℓ₀ J i| := by
        rw [hdiff, abs_mul, abs_of_pos hμ]
      have hscaled : μ * (ℓ₀ / (J : ℝ) / 2) = ℓ / (J : ℝ) / 2 := by
        calc
          μ * (ℓ₀ / (J : ℝ) / 2) = (μ * (ℓ₀ / (J : ℝ))) / 2 := by ring
          _ = ℓ / (J : ℝ) / 2 := by rw [hlength]
      have hxx : |x - child 0 ℓ₀ J i| ≤ ℓ₀ / J / 2 := by
        by_contra hnot
        have hgt := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hμ
        rw [hscaled, ← hdist] at hgt
        exact (not_lt_of_ge hzx) hgt
      have hspos : 0 < s := div_pos hzs hμ
      have hsle : s ≤ ℓ₀ / J := by
        dsimp only [s]
        apply (div_le_iff₀ hμ).2
        calc
          z 1 ≤ ℓ / (J : ℝ) := hzsℓ
          _ = (ℓ₀ / (J : ℝ)) * μ := by
            rw [← hlength]
            ring
      have hn := hfree x s hxx hspos hsle
      change m.W ![x₁ + μ * x, μ * s] ≠ 0 at hn
      have hv : (![x₁ + μ * x, μ * s] : E2) = z := by
        funext j
        fin_cases j
        · change x₁ + μ * x = z 0
          exact hrecx
        · change μ * s = z 1
          exact hrecs
      rwa [hv] at hn

end YauNodal.Boundary.HalfModel
