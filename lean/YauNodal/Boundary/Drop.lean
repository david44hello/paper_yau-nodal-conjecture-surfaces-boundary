-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.DropCover
public import YauNodal.Boundary.DropSpread

/-!
# The doubling index drops (Lemma 4.4)
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

private lemma not_indexLE_witness {R C₀ : ℝ}
    (m : HalfModel R lam Lam C₀) (x₀ ℓ N : ℝ)
    (h : ¬ m.IndexLE x₀ ℓ N) :
    ∃ x s r, |x - x₀| ≤ ℓ / 2 ∧ 0 ≤ s ∧ s ≤ ℓ ∧
      0 < r ∧ r ≤ ℓ ∧
      N < Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r) := by
  unfold IndexLE at h
  push_neg at h
  exact h

private lemma index_center_iterate {R C₀ : ℝ}
    (m : HalfModel R lam Lam C₀) (ℓ N : ℝ)
    (hℓ : 0 < ℓ) (hidx : m.IndexLE 0 ℓ N) (q : ℕ) :
    Real.log (m.ht 0 0 ℓ) -
        Real.log (m.ht 0 0 (ℓ / (2 : ℝ) ^ q)) ≤
      (q : ℝ) * N := by
  induction q with
  | zero =>
      simp
  | succ q ih =>
      have hpow : (1 : ℝ) ≤ 2 ^ (q + 1) :=
        one_le_pow₀ (by norm_num)
      have hr : 0 < ℓ / (2 : ℝ) ^ (q + 1) :=
        div_pos hℓ (pow_pos (by norm_num) _)
      have hrℓ : ℓ / (2 : ℝ) ^ (q + 1) ≤ ℓ :=
        div_le_self hℓ.le hpow
      have htwo :
          2 * (ℓ / (2 : ℝ) ^ (q + 1)) = ℓ / (2 : ℝ) ^ q := by
        have hne : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [pow_succ]
        field_simp [hne] <;> ring
      have hstep := hidx 0 0 (ℓ / (2 : ℝ) ^ (q + 1))
        (by simpa using (half_pos hℓ).le)
        (by norm_num) hℓ.le hr hrℓ
      rw [htwo] at hstep
      simp only [Nat.cast_add, Nat.cast_one]
      nlinarith [ih, hstep]

private lemma shift_controls_k {R C₀ : ℝ}
    (m : HalfModel R lam Lam C₀) (K r N : ℝ)
    (hK : 0 < K) (hr : 0 < r) (hh : 0 < m.ht 0 0 r)
    (hd : Real.log (m.ht 0 0 (2 * r)) -
      Real.log (m.ht 0 0 r) ≤ N)
    (hs : K⁻¹ * Real.exp (m.k * r / K) * m.ht 0 0 r ≤
      m.ht 0 0 (2 * r)) :
    m.k ≤ K / r * (N + Real.log K) := by
  have hleft :
      0 < K⁻¹ * Real.exp (m.k * r / K) * m.ht 0 0 r :=
    mul_pos (mul_pos (inv_pos.mpr hK) (Real.exp_pos _)) hh
  have hlog := Real.log_le_log hleft hs
  rw [Real.log_mul
      (mul_ne_zero (inv_ne_zero (ne_of_gt hK))
        (ne_of_gt (Real.exp_pos _)))
      (ne_of_gt hh),
    Real.log_mul (inv_ne_zero (ne_of_gt hK))
      (ne_of_gt (Real.exp_pos _)),
    Real.log_inv, Real.log_exp] at hlog
  have hk : m.k * r / K ≤ N + Real.log K := by
    linarith
  have hmul : m.k * r ≤ (N + Real.log K) * K :=
    (div_le_iff₀ hK).mp hk
  calc
    m.k ≤ ((N + Real.log K) * K) / r :=
      (le_div_iff₀ hr).mpr hmul
    _ = K / r * (N + Real.log K) := by ring

private lemma index_controls_k (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧
      ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ →
        ∃ A : ℝ, 1 ≤ A ∧
          ∀ (m : HalfModel 1 lam Lam 1) (N : ℝ), 0 ≤ N →
            (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
              0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
            m.IndexLE 0 ℓ N → m.k ≤ A * (1 + N) := by
  obtain ⟨K, r₀, hK, hr₀, _, hshift⟩ :=
    ht_shift hlam hLam (by norm_num : (0 : ℝ) < 1)
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  refine ⟨min (1 / 4 : ℝ) (min r₀ (1 / (4 * K))), ?_,
    min_le_left _ _, ?_⟩
  · positivity
  · intro ℓ hℓ hℓ₀
    have hsmall : ℓ ≤ min r₀ (1 / (4 * K)) :=
      hℓ₀.trans (min_le_right _ _)
    have hℓr₀ : ℓ ≤ r₀ := hsmall.trans (min_le_left _ _)
    have hℓbox : ℓ ≤ 1 / (4 * K) :=
      hsmall.trans (min_le_right _ _)
    have hbound : ℓ * (4 * K) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 4 * K)).mp hℓbox
    have hbox : 2 * K * ℓ < 1 := by
      nlinarith
    let B : ℝ := K / ℓ * (1 + Real.log K)
    refine ⟨max 1 B, le_max_left _ _, ?_⟩
    intro m N hN hpos hidx
    have hh : 0 < m.ht 0 0 ℓ :=
      hpos 0 0 ℓ (by simpa using (half_pos hℓ).le)
        (by norm_num) hℓ.le hℓ (by linarith)
    have hd :
        Real.log (m.ht 0 0 (2 * ℓ)) -
          Real.log (m.ht 0 0 ℓ) ≤ N :=
      hidx 0 0 ℓ (by simpa using (half_pos hℓ).le)
        (by norm_num) hℓ.le hℓ le_rfl
    have hs :
        K⁻¹ * Real.exp (m.k * ℓ / K) * m.ht 0 0 ℓ ≤
          m.ht 0 0 (2 * ℓ) :=
      hshift 1 m 0 0 ℓ (by norm_num) hℓ hℓr₀
        (by simpa using hbox) (by simpa using hbox)
    have hk := shift_controls_k m K ℓ N hKpos hℓ hh hd hs
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
    have hfactor : 0 ≤ K / ℓ := (div_pos hKpos hℓ).le
    have hproduct : 0 ≤ N * Real.log K := mul_nonneg hN hlogK
    have hstep :
        N + Real.log K ≤ (1 + Real.log K) * (1 + N) := by
      nlinarith [hproduct]
    calc
      m.k ≤ K / ℓ * (N + Real.log K) := hk
      _ ≤ K / ℓ * ((1 + Real.log K) * (1 + N)) :=
        mul_le_mul_of_nonneg_left hstep hfactor
      _ = B * (1 + N) := by
        dsimp [B]
        ring
      _ ≤ max 1 B * (1 + N) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

private lemma height_decay_of_slope
    (h : ℝ → ℝ) (K r σ T N : ℝ)
    (hK : 0 < K) (hr : 0 < r)
    (hrσ : 2 * r ≤ σ) (hσT : σ < T)
    (hslope : SlopeBound K 0 T h)
    (hlarge : N / 2 < Real.log (h (2 * r)) - Real.log (h r)) :
    h σ ≤ h T *
      Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) := by
  have hσpos : 0 < σ := by linarith
  have hTpos : 0 < T := hσpos.trans hσT
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hratio : 2 * r / r = (2 : ℝ) := by
    field_simp [ne_of_gt hr]
  have hsl := hslope.2 r (2 * r) σ T hr (by linarith) hrσ hσT le_rfl
  rw [hratio] at hsl
  have hhalf :
      N / 2 / Real.log 2 ≤
        K * (K + (Real.log (h T) - Real.log (h σ)) / Real.log (T / σ)) :=
    (div_le_div_of_nonneg_right hlarge.le hlogtwo.le).trans hsl
  have hdiv :
      (N / 2 / Real.log 2) / K ≤
        K + (Real.log (h T) - Real.log (h σ)) / Real.log (T / σ) :=
    (div_le_iff₀ hK).mpr (by simpa only [mul_comm] using hhalf)
  have hnormal :
      (N / 2 / Real.log 2) / K = N / (2 * K * Real.log 2) := by
    field_simp [ne_of_gt hK, ne_of_gt hlogtwo] <;> ring
  rw [hnormal] at hdiv
  have hexponent :
      N / (2 * K * Real.log 2) - K ≤
        (Real.log (h T) - Real.log (h σ)) / Real.log (T / σ) := by
    linarith
  have hlogTS : 0 < Real.log (T / σ) :=
    Real.log_pos ((lt_div_iff₀ hσpos).mpr (by linarith))
  have hdiff := (le_div_iff₀ hlogTS).mp hexponent
  have hlogratio : Real.log (σ / T) = -Real.log (T / σ) := by
    rw [Real.log_div (ne_of_gt hσpos) (ne_of_gt hTpos),
      Real.log_div (ne_of_gt hTpos) (ne_of_gt hσpos)]
    ring
  have hlogs :
      Real.log (h σ) ≤ Real.log (h T) +
        (N / (2 * K * Real.log 2) - K) * Real.log (σ / T) := by
    rw [hlogratio]
    nlinarith only [hdiff]
  calc
    h σ = Real.exp (Real.log (h σ)) :=
      (Real.exp_log (hslope.1 σ hσpos hσT.le)).symm
    _ ≤ Real.exp (Real.log (h T) +
        (N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) :=
      Real.exp_le_exp.mpr hlogs
    _ = h T *
        Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) := by
      rw [Real.exp_add, Real.exp_log (hslope.1 T hTpos le_rfl)]

private lemma local_mass_decay_of_slope {R C₀ : ℝ}
    (m : HalfModel R lam Lam C₀) (x s K L r σ T N : ℝ)
    (hK : 0 < K) (hL : 0 < L) (hr : 0 < r)
    (hrσ : 2 * r ≤ σ) (hσT : σ < T)
    (hslope : SlopeBound K 0 T (m.ht x s))
    (hlarge : N / 2 <
      Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r))
    (hlow : L⁻¹ * σ ^ 4 * m.mass 0 x s (σ / L) ≤ m.ht x s σ)
    (hupp : m.ht x s T ≤ L * T ^ 4 * m.mass 0 x s (L * T)) :
    m.mass 0 x s (σ / L) ≤
      L ^ 2 * (T / σ) ^ 4 *
        Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) *
        m.mass 0 x s (L * T) := by
  have hσpos : 0 < σ := by linarith
  have hdecay :=
    height_decay_of_slope (m.ht x s) K r σ T N hK hr hrσ hσT hslope hlarge
  have hbound :
      L⁻¹ * σ ^ 4 * m.mass 0 x s (σ / L) ≤
        L * T ^ 4 * m.mass 0 x s (L * T) *
          Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) :=
    hlow.trans (hdecay.trans
      (mul_le_mul_of_nonneg_right hupp (Real.exp_pos _).le))
  have hfac : 0 < L⁻¹ * σ ^ 4 :=
    mul_pos (inv_pos.mpr hL) (pow_pos hσpos _)
  have halg (b E : ℝ) :
      (L * T ^ 4 * b * E) / (L⁻¹ * σ ^ 4) =
        L ^ 2 * (T / σ) ^ 4 * E * b := by
    field_simp [ne_of_gt hL, ne_of_gt hσpos] <;> ring
  calc
    m.mass 0 x s (σ / L) ≤
        (L * T ^ 4 * m.mass 0 x s (L * T) *
          Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T))) /
            (L⁻¹ * σ ^ 4) :=
      (le_div_iff₀ hfac).mpr (by simpa only [mul_comm] using hbound)
    _ = L ^ 2 * (T / σ) ^ 4 *
        Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) *
        m.mass 0 x s (L * T) := halg _ _

private lemma absorb_layer_power (B K c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧ B ≤ C ∧
      ∀ J N : ℝ, C ≤ J → C ≤ N →
        Real.exp (B * N) * J ^ (6 : ℝ) *
            Real.exp ((c * N - K) * Real.log (D / J)) ≤
          Real.exp (C * N) * J ^ (C - c * N) := by
  let F : ℝ := B + (c + |K|) * |Real.log D|
  let C : ℝ := max 1 (max B (max (6 + K) F))
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  have htail : max B (max (6 + K) F) ≤ C := le_max_right _ _
  have hinter : max (6 + K) F ≤ C :=
    (le_max_right _ _).trans htail
  have hBC : B ≤ C := (le_max_left _ _).trans htail
  have hKC : 6 + K ≤ C := (le_max_left _ _).trans hinter
  have hFC : F ≤ C := (le_max_right _ _).trans hinter
  refine ⟨C, hC1, hBC, ?_⟩
  intro J N hJ hN
  have hJ1 : 1 ≤ J := hC1.trans hJ
  have hN1 : 1 ≤ N := hC1.trans hN
  have hJpos : 0 < J := lt_of_lt_of_le (by norm_num) hJ1
  have hNnonneg : 0 ≤ N := le_trans (by norm_num) hN1
  have hlogJ : 0 ≤ Real.log J := Real.log_nonneg hJ1
  have hclog :
      c * N * Real.log D ≤ c * N * |Real.log D| :=
    mul_le_mul_of_nonneg_left (le_abs_self (Real.log D))
      (mul_nonneg hc.le hNnonneg)
  have hklog : -K * Real.log D ≤ |K| * |Real.log D| := by
    calc
      -K * Real.log D = -(K * Real.log D) := by ring
      _ ≤ |K * Real.log D| := neg_le_abs _
      _ = |K| * |Real.log D| := abs_mul _ _
  have hkN :
      |K| * |Real.log D| ≤ |K| * |Real.log D| * N := by
    have h := mul_le_mul_of_nonneg_left hN1
      (mul_nonneg (abs_nonneg K) (abs_nonneg (Real.log D)))
    simpa only [mul_one] using h
  have hFN := mul_le_mul_of_nonneg_right hFC hNnonneg
  dsimp only [F] at hFN
  have hJterm : 0 ≤ (C - (6 + K)) * Real.log J :=
    mul_nonneg (sub_nonneg.mpr hKC) hlogJ
  simp only [Real.rpow_def_of_pos hJpos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (ne_of_gt hD) (ne_of_gt hJpos)]
  nlinarith only [hclog, hklog, hkN, hFN, hJterm]

private lemma thin_layer_covering_estimate
    (K L r₀ : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (κ : ℝ) (hκ : 0 < κ)
    (hmass :
      ∀ (m : HalfModel 1 lam Lam 1) (x s r : ℝ),
        0 ≤ s → 0 < r → r ≤ r₀ →
        |x| + L * r < 1 → s + L * r < 1 →
          L⁻¹ * r ^ 4 * m.mass 0 x s (r / L) ≤ m.ht x s r ∧
          m.ht x s r ≤ L * r ^ 4 * m.mass 0 x s (L * r) ∧
          (∀ r', 0 < r' → r' ≤ r → m.ht x s r' ≤ m.ht x s r))
    (hdecay :
      ∀ (m : HalfModel 1 lam Lam 1) (x s r σ T N : ℝ),
        0 ≤ s → 0 < r → 2 * r ≤ σ → σ < T → T ≤ r₀ →
        |x| + K * T < 1 → s + K * T < 1 →
        |x| + L * T < 1 → s + L * T < 1 →
        0 < m.ht x s T →
        N / 2 < Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r) →
          m.mass 0 x s (σ / L) ≤
            L ^ 2 * (T / σ) ^ 4 *
              Real.exp ((N / (2 * K * Real.log 2) - K) * Real.log (σ / T)) *
              m.mass 0 x s (L * T)) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧
      ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ →
        ∀ A : ℝ, 1 ≤ A →
          ∃ μ C c : ℝ, 0 < μ ∧ μ ≤ κ * ℓ ∧ 1 ≤ C ∧ 0 < c ∧
            ∀ (m : HalfModel 1 lam Lam 1) (J : ℕ) (N : ℝ),
              C ≤ J → C ≤ N →
              (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
                0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
              m.k ≤ A * (1 + N) →
              (∀ q : ℕ,
                Real.log (m.ht 0 0 ℓ) -
                    Real.log (m.ht 0 0 (ℓ / (2 : ℝ) ^ q)) ≤
                  (q : ℝ) * N) →
              (∀ i < J, ∃ x s r,
                |x - child 0 ℓ J i| ≤ (ℓ / J) / 2 ∧
                0 ≤ s ∧ s ≤ ℓ / J ∧ 0 < r ∧ r ≤ ℓ / J ∧
                N / 2 < Real.log (m.ht x s (2 * r)) -
                  Real.log (m.ht x s r)) →
              ∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧
                  0 < y 2 ∧ y 2 ≤ 3 * ℓ / J}, m.vv y ^ 2 ≤
                Real.exp (C * N) * (J : ℝ) ^ (C - c * N) *
                  m.mass 0 0 0 μ := by
  obtain ⟨ℓ₀, hℓ₀, hℓ₀4, hraw⟩ :=
    thin_layer_covering_raw_estimate K L r₀ hK hL hr₀ hr₀1 κ hκ hmass hdecay
  refine ⟨ℓ₀, hℓ₀, hℓ₀4, ?_⟩
  intro ℓ hℓ hsmall A hA
  obtain ⟨μ, B, c, D, hμ, hμℓ, _, hc, hD, hbound⟩ :=
    hraw ℓ hℓ hsmall A hA
  obtain ⟨C, hC, hBC, hcoeff⟩ :=
    absorb_layer_power B K c D hc hD
  refine ⟨μ, C, c, hμ, hμℓ, hC, hc, ?_⟩
  intro m J N hJ hN hpos hk hq hw
  have hrawbound :=
    hbound m J N (hBC.trans hJ) (hBC.trans hN) hpos hk hq hw
  have hmass_nonneg : 0 ≤ m.mass 0 0 0 μ := by
    unfold mass
    exact integral_nonneg (fun _ => sq_nonneg _)
  exact hrawbound.trans
    (mul_le_mul_of_nonneg_right (hcoeff (J : ℝ) N hJ hN) hmass_nonneg)

private lemma thin_layer_from_witnesses
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) (hκ : 0 < κ) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧
      ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ →
        ∀ A : ℝ, 1 ≤ A →
          ∃ μ C c : ℝ, 0 < μ ∧ μ ≤ κ * ℓ ∧ 1 ≤ C ∧ 0 < c ∧
            ∀ (m : HalfModel 1 lam Lam 1) (J : ℕ) (N : ℝ),
              C ≤ J → C ≤ N →
              (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
                0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
              m.k ≤ A * (1 + N) →
              (∀ q : ℕ,
                Real.log (m.ht 0 0 ℓ) -
                    Real.log (m.ht 0 0 (ℓ / (2 : ℝ) ^ q)) ≤
                  (q : ℝ) * N) →
              (∀ i < J, ∃ x s r,
                |x - child 0 ℓ J i| ≤ (ℓ / J) / 2 ∧
                0 ≤ s ∧ s ≤ ℓ / J ∧ 0 < r ∧ r ≤ ℓ / J ∧
                N / 2 < Real.log (m.ht x s (2 * r)) -
                  Real.log (m.ht x s r)) →
              ∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧
                  0 < y 2 ∧ y 2 ≤ 3 * ℓ / J}, m.vv y ^ 2 ≤
                Real.exp (C * N) * (J : ℝ) ^ (C - c * N) *
                  m.mass 0 0 0 μ := by
  obtain ⟨K, rs, hK, hrs, hrs1, hslope⟩ :=
    slope hlam hLam (by norm_num : (0 : ℝ) < 1)
  obtain ⟨L, rm, hL, hrm, _, hmass⟩ :=
    ht_mass hlam hLam (by norm_num : (0 : ℝ) < 1)
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  refine thin_layer_covering_estimate K L (min rs rm) hK hL
    (by positivity) ((min_le_left _ _).trans hrs1) κ hκ ?_ ?_
  · intro m x s r hs hr hrr hx hsR
    exact hmass 1 m x s r hs hr
      (hrr.trans (min_le_right _ _)) hx hsR
  · intro m x s r σ T N hs hr hrσ hσT hTr hxK hsK hxL hsL hpos hlarge
    have hσpos : 0 < σ := by linarith
    have hTpos : 0 < T := hσpos.trans hσT
    have hTrs : T ≤ rs := hTr.trans (min_le_left _ _)
    have hTrm : T ≤ rm := hTr.trans (min_le_right _ _)
    have hσrm : σ ≤ rm := hσT.le.trans hTrm
    have hmul : L * σ < L * T :=
      mul_lt_mul_of_pos_left hσT hLpos
    have hxσ : |x| + L * σ < 1 := by linarith
    have hsσ : s + L * σ < 1 := by linarith
    have hsig := hmass 1 m x s σ hs hσpos hσrm hxσ hsσ
    have htop := hmass 1 m x s T hs hTpos hTrm hxL hsL
    have hsl := hslope 1 m x s T hs hTpos hTrs hxK hsK hpos
    exact local_mass_decay_of_slope m x s K L r σ T N
      hKpos hLpos hr hrσ hσT hsl hlarge hsig.1 htop.2.1

/-- If every part of the interval has a large index, then `v` is small in a thin layer. -/
theorem thin_layer (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) (hκ : 0 < κ) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧ ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ → ∃ μ C c : ℝ, 0 < μ ∧ μ ≤ κ * ℓ ∧ 1 ≤ C ∧ 0 < c ∧
      ∀ (m : HalfModel 1 lam Lam 1) (J : ℕ) (N : ℝ), C ≤ J → C ≤ N →
        (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ → 0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
        m.IndexLE 0 ℓ N → (∀ i < J, ¬ m.IndexLE (child 0 ℓ J i) (ℓ / J) (N / 2)) →
        ∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧ 0 < y 2 ∧ y 2 ≤ 3 * ℓ / J}, m.vv y ^ 2 ≤
          Real.exp (C * N) * (J : ℝ) ^ (C - c * N) * m.mass 0 0 0 μ := by
  obtain ⟨ℓk, hℓk, hℓk4, hk⟩ := index_controls_k hlam hLam
  obtain ⟨ℓt, hℓt, _, ht⟩ := thin_layer_from_witnesses hlam hLam κ hκ
  refine ⟨min ℓk ℓt, ?_, (min_le_left _ _).trans hℓk4, ?_⟩
  · positivity
  · intro ℓ hℓ hℓ₀
    obtain ⟨A, hA, hAest⟩ :=
      hk ℓ hℓ (hℓ₀.trans (min_le_left _ _))
    obtain ⟨μ, C, c, hμ, hμℓ, hC, hc, hest⟩ :=
      ht ℓ hℓ (hℓ₀.trans (min_le_right _ _)) A hA
    refine ⟨μ, C, c, hμ, hμℓ, hC, hc, ?_⟩
    intro m J N hJ hN hpos hidx hparts
    apply hest m J N hJ hN hpos
    · exact hAest m N (by linarith) hpos hidx
    · exact index_center_iterate m ℓ N hℓ hidx
    · intro i hi
      exact not_indexLE_witness m (child 0 ℓ J i) (ℓ / J)
        (N / 2) (hparts i hi)

private lemma center_mass_positive
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧
      ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ →
        ∀ μ : ℝ, 0 < μ → μ ≤ ℓ / 4 →
          ∀ m : HalfModel 1 lam Lam 1,
            (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
              0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
            0 < m.mass 0 0 0 μ := by
  obtain ⟨L, r₀, hL, hr₀, _, hmass⟩ :=
    ht_mass hlam hLam (by norm_num : (0 : ℝ) < 1)
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  refine ⟨min (1 / 4 : ℝ) r₀, ?_, min_le_left _ _, ?_⟩
  · positivity
  · intro ℓ hℓ hsmall μ hμ hμℓ m hpos
    have hℓ4 : ℓ ≤ 1 / 4 := hsmall.trans (min_le_left _ _)
    have hℓr₀ : ℓ ≤ r₀ := hsmall.trans (min_le_right _ _)
    let r : ℝ := μ / L
    have hr : 0 < r := div_pos hμ hLpos
    have hrμ : r ≤ μ := div_le_self hμ.le hL
    have hμleℓ : μ ≤ ℓ := by linarith
    have hrℓ : r ≤ ℓ := hrμ.trans hμleℓ
    have hμ1 : μ < 1 := by linarith
    have hLr : L * r = μ := by
      dsimp [r]
      field_simp [ne_of_gt hLpos] <;> ring
    have hheight : 0 < m.ht 0 0 r :=
      hpos 0 0 r (by simpa using (half_pos hℓ).le)
        (by norm_num) hℓ.le hr (by linarith)
    have hcomp := hmass 1 m 0 0 r (by norm_num) hr
      (hrℓ.trans hℓr₀)
      (by simpa only [abs_zero, zero_add, hLr] using hμ1)
      (by simpa only [zero_add, hLr] using hμ1)
    have hupp := hcomp.2.1
    rw [hLr] at hupp
    have hprod : 0 < L * r ^ 4 * m.mass 0 0 0 μ :=
      hheight.trans_le hupp
    have hfac : 0 ≤ L * r ^ 4 :=
      mul_nonneg hLpos.le (pow_nonneg hr.le _)
    by_contra h
    have hmnonpos : m.mass 0 0 0 μ ≤ 0 := le_of_not_gt h
    have hnonpos : L * r ^ 4 * m.mass 0 0 0 μ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac hmnonpos
    exact (not_lt_of_ge hnonpos) hprod

private lemma propagation_power_threshold (B θ : ℝ) (hθ : 0 < θ) :
    ∃ A : ℝ, 1 ≤ A ∧ B ≤ A ∧
      ∀ J N : ℝ, A ≤ J → A ≤ N →
        0 < Real.exp (-A * N) * J ^ (-A) ∧
        Real.exp (-A * N) * J ^ (-A) ≤ 1 ∧
        Real.exp (B * N) * J ^ B *
            (Real.exp (-A * N) * J ^ (-A)) ^ θ < 1 := by
  let A : ℝ := max 1 (max B ((B + 1) / θ))
  have hA1 : (1 : ℝ) ≤ A := le_max_left _ _
  have htail : max B ((B + 1) / θ) ≤ A := le_max_right _ _
  have hBA : B ≤ A := (le_max_left _ _).trans htail
  have hdiv : (B + 1) / θ ≤ A := (le_max_right _ _).trans htail
  have hAθ : B + 1 ≤ A * θ := (div_le_iff₀ hθ).mp hdiv
  have hcoeff : B - A * θ < 0 := by linarith
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA1
  refine ⟨A, hA1, hBA, ?_⟩
  intro J N hJ hN
  have hJ1 : (1 : ℝ) ≤ J := hA1.trans hJ
  have hN1 : (1 : ℝ) ≤ N := hA1.trans hN
  have hJpos : 0 < J := lt_of_lt_of_le (by norm_num) hJ1
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN1
  have hlogJ : 0 ≤ Real.log J := Real.log_nonneg hJ1
  have hsum : 0 < N + Real.log J := by linarith
  have heq :
      Real.exp (-A * N) * J ^ (-A) =
        Real.exp (-A * (N + Real.log J)) := by
    rw [Real.rpow_def_of_pos hJpos, ← Real.exp_add]
    congr 1
    ring
  have hepos : 0 < Real.exp (-A * N) * J ^ (-A) := by
    rw [heq]
    exact Real.exp_pos _
  have hneg : -A * (N + Real.log J) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hsum
  have heone : Real.exp (-A * N) * J ^ (-A) ≤ 1 := by
    rw [heq]
    calc
      Real.exp (-A * (N + Real.log J)) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr hneg.le
      _ = 1 := Real.exp_zero
  have hproduct :
      Real.exp (B * N) * J ^ B *
          (Real.exp (-A * N) * J ^ (-A)) ^ θ =
        Real.exp ((B - A * θ) * (N + Real.log J)) := by
    rw [heq, Real.rpow_def_of_pos hJpos,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  refine ⟨hepos, heone, ?_⟩
  rw [hproduct]
  calc
    Real.exp ((B - A * θ) * (N + Real.log J)) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos hcoeff hsum)
    _ = 1 := Real.exp_zero

private lemma layer_quantitative_lower_bound
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ℓ₀ κ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧
      ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ →
        ∀ μ : ℝ, 0 < μ → μ ≤ κ * ℓ →
          ∃ A : ℝ, 1 ≤ A ∧
            ∀ (m : HalfModel 1 lam Lam 1) (J : ℕ) (N : ℝ),
              A ≤ J → A ≤ N →
              (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
                0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
              m.IndexLE 0 ℓ N →
              Real.exp (-A * N) * (J : ℝ) ^ (-A) *
                  m.mass 0 0 0 μ ≤
                ∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧
                  0 < y 2 ∧ y 2 ≤ 3 * ℓ / J}, m.vv y ^ 2 := by
  obtain ⟨ℓ₀, κ, hℓ₀, hℓ₀4, hκ, hκ4, hprop⟩ :=
    layer_cauchy_propagation hlam hLam
  refine ⟨ℓ₀, κ, hℓ₀, hℓ₀4, hκ, hκ4, ?_⟩
  intro ℓ hℓ hsmall μ hμ hμℓ
  obtain ⟨B, θ, _, hθ, _, hest⟩ :=
    hprop ℓ hℓ hsmall μ hμ hμℓ
  obtain ⟨A, hA, hBA, hthreshold⟩ :=
    propagation_power_threshold B θ hθ
  refine ⟨A, hA, ?_⟩
  intro m J N hJ hN hpos hidx
  let e : ℝ := Real.exp (-A * N) * (J : ℝ) ^ (-A)
  obtain ⟨hepos, heone, hstrict⟩ :=
    hthreshold (J : ℝ) N hJ hN
  apply le_of_not_gt
  intro hcontra
  have hlayer :
      (∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧
          0 < y 2 ∧ y 2 ≤ 3 * ℓ / J}, m.vv y ^ 2) ≤
        e * m.mass 0 0 0 μ :=
    hcontra.le
  have hlarge :=
    hest m J N e (hBA.trans hJ) (hBA.trans hN)
      hpos hidx hepos heone hlayer
  exact (not_lt_of_ge hlarge) hstrict

private lemma layer_lower_bound
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ℓ₀ κ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧
      ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ →
        ∀ μ : ℝ, 0 < μ → μ ≤ κ * ℓ →
          ∃ A : ℝ, 1 ≤ A ∧
            ∀ (m : HalfModel 1 lam Lam 1) (J : ℕ) (N : ℝ),
              A ≤ J → A ≤ N →
              (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
                0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
              m.IndexLE 0 ℓ N →
              0 < m.mass 0 0 0 μ ∧
                Real.exp (-A * N) * (J : ℝ) ^ (-A) *
                    m.mass 0 0 0 μ ≤
                  ∫ y in {y : E3 | |y 0| ≤ μ ∧ |y 1| ≤ μ ∧
                    0 < y 2 ∧ y 2 ≤ 3 * ℓ / J}, m.vv y ^ 2 := by
  obtain ⟨ℓp, hℓp, hℓp4, hpositive⟩ := center_mass_positive hlam hLam
  obtain ⟨ℓq, κ, hℓq, _, hκ, hκ4, hquant⟩ := layer_quantitative_lower_bound hlam hLam
  refine ⟨min ℓp ℓq, κ, ?_, (min_le_left _ _).trans hℓp4, hκ, hκ4, ?_⟩
  · positivity
  · intro ℓ hℓ hsmall μ hμ hμℓ
    obtain ⟨A, hA, hlow⟩ :=
      hquant ℓ hℓ (hsmall.trans (min_le_right _ _)) μ hμ hμℓ
    have hμ4 : μ ≤ ℓ / 4 := by nlinarith
    refine ⟨A, hA, ?_⟩
    intro m J N hJ hN hpos hidx
    exact ⟨hpositive ℓ hℓ (hsmall.trans (min_le_left _ _)) μ hμ hμ4 m hpos,
      hlow m J N hJ hN hpos hidx⟩

private lemma power_separation (A C c : ℝ) (hc : 0 < c) :
    ∃ (N₀ : ℝ) (J₀ : ℕ), 1 ≤ N₀ ∧ 2 ≤ J₀ ∧
      ∀ (J : ℕ) (N : ℝ), J₀ ≤ J → N₀ < N →
        Real.exp (C * N) * (J : ℝ) ^ (C - c * N) <
          Real.exp (-A * N) * (J : ℝ) ^ (-A) := by
  let D : ℝ := C + A
  let H : ℝ := max 1 (2 * D / c)
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (max 2 (Real.exp H))
  refine ⟨H, J₀, le_max_left _ _, ?_, ?_⟩
  · have h : (2 : ℝ) < (J₀ : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hJ₀
    exact_mod_cast h.le
  · intro J N hJ hN
    have hJreal : (J₀ : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast hJ
    have hexpJ : Real.exp H < (J : ℝ) :=
      lt_of_lt_of_le
        (lt_of_le_of_lt (le_max_right _ _) hJ₀) hJreal
    have hJpos : 0 < (J : ℝ) :=
      lt_trans (Real.exp_pos H) hexpJ
    have hlog : H < Real.log (J : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos H) hexpJ
      simpa only [Real.log_exp] using h
    have hH1 : (1 : ℝ) ≤ H := le_max_left _ _
    have hNpos : 0 < N := by
      linarith
    have hlogpos : 0 < Real.log (J : ℝ) := by
      linarith
    have hDN : 2 * D / c < N :=
      lt_of_le_of_lt (le_max_right _ _) hN
    have hDJ : 2 * D / c < Real.log (J : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hlog
    have hDN' : 2 * D < N * c := (div_lt_iff₀ hc).mp hDN
    have hDJ' : 2 * D < Real.log (J : ℝ) * c :=
      (div_lt_iff₀ hc).mp hDJ
    have hdomN : D < c * N / 2 := by
      nlinarith
    have hdomJ : D < c * Real.log (J : ℝ) / 2 := by
      nlinarith
    have h1 := mul_lt_mul_of_pos_right hdomN hlogpos
    have h2 := mul_lt_mul_of_pos_right hdomJ hNpos
    simp only [Real.rpow_def_of_pos hJpos, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    dsimp [D] at h1 h2
    nlinarith [h1, h2]

/-- Lemma 4.4: one of the `J` parts has at most half the index. -/
theorem drop (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧ ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ → ∃ (N₀ : ℝ) (J₀ : ℕ), 1 ≤ N₀ ∧ 2 ≤ J₀ ∧
      ∀ (m : HalfModel 1 lam Lam 1) (J : ℕ) (N : ℝ), J₀ ≤ J → N₀ < N →
        (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ → 0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
        m.IndexLE 0 ℓ N → ∃ i < J, m.IndexLE (child 0 ℓ J i) (ℓ / J) (N / 2) := by
  obtain ⟨ℓl, κ, hℓl, _, hκ, _, hlower⟩ := layer_lower_bound hlam hLam
  obtain ⟨ℓt, hℓt, hℓt4, hthin⟩ := thin_layer hlam hLam κ hκ
  refine ⟨min ℓt ℓl, ?_, (min_le_left _ _).trans hℓt4, ?_⟩
  · positivity
  · intro ℓ hℓ hℓ₀
    obtain ⟨μ, C, c, hμ, hμℓ, hC, hc, hupper⟩ :=
      hthin ℓ hℓ (hℓ₀.trans (min_le_left _ _))
    obtain ⟨A, hA, hlowerμ⟩ :=
      hlower ℓ hℓ (hℓ₀.trans (min_le_right _ _)) μ hμ hμℓ
    obtain ⟨Ns, Js, hNs, hJs, hsep⟩ :=
      power_separation A C c hc
    obtain ⟨Jb, hJb⟩ := exists_nat_gt (max A C)
    refine ⟨max Ns (max A C), max Js Jb,
      hNs.trans (le_max_left _ _),
      hJs.trans (le_max_left _ _), ?_⟩
    intro m J N hJ hN hpos hidx
    have hNsN : Ns < N :=
      lt_of_le_of_lt (le_max_left _ _) hN
    have hACN : max A C < N :=
      lt_of_le_of_lt (le_max_right _ _) hN
    have hAN : A ≤ N := (le_max_left _ _).trans hACN.le
    have hCN : C ≤ N := (le_max_right _ _).trans hACN.le
    have hJbJ : Jb ≤ J := (le_max_right _ _).trans hJ
    have hJbJreal : (Jb : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast hJbJ
    have hACJ : max A C ≤ (J : ℝ) :=
      hJb.le.trans hJbJreal
    have hAJ : A ≤ (J : ℝ) := (le_max_left _ _).trans hACJ
    have hCJ : C ≤ (J : ℝ) := (le_max_right _ _).trans hACJ
    have hJsJ : Js ≤ J := (le_max_left _ _).trans hJ
    obtain ⟨hmass, hlow⟩ :=
      hlowerμ m J N hAJ hAN hpos hidx
    classical
    by_contra hnone
    have hall :
        ∀ i < J, ¬ m.IndexLE (child 0 ℓ J i) (ℓ / J) (N / 2) := by
      intro i hi hchild
      exact hnone ⟨i, hi, hchild⟩
    have hupp := hupper m J N hCJ hCN hpos hidx hall
    have hcomp := hlow.trans hupp
    have hstrict :=
      mul_lt_mul_of_pos_right (hsep J N hJsJ hNsN) hmass
    exact (not_lt_of_ge hcomp) hstrict

end YauNodal.Boundary.HalfModel
