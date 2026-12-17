-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Inputs
public import YauNodal.Proofs.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

namespace YauNodal

open MeasureTheory Metric Finset
open scoped ContDiff

/-- Stop at the first wavelength-scale generation. The predecessor gives the
strict lower bound even when the terminal scale is exactly the upper threshold. -/
public theorem terminal_depth {A : ℕ} (hA : 1 < A) {k side ε : ℝ}
    (he : 0 < ε) (hlarge : ε < k * side) :
    ∃ d : ℕ, 0 < d ∧ ε / A < k * (side / (A : ℝ)^d) ∧
      k * (side / (A : ℝ)^d) ≤ ε := by
  have ha : (1 : ℝ) < A := by exact_mod_cast hA
  have ha0 : (0 : ℝ) < A := by linarith
  have ex : ∃ d : ℕ, k * side ≤ ε * (A : ℝ)^d := by
    obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (k * side / ε) ha
    exact ⟨d, by rw [mul_comm ε]; exact ((div_lt_iff₀ he).mp hd).le⟩
  have hstop := Nat.find_spec ex
  have hd0 : 0 < Nat.find ex := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero, mul_one] at hstop
    exact hlarge.not_ge hstop
  refine ⟨Nat.find ex, hd0, ?_, ?_⟩
  · have hprev := lt_of_not_ge (Nat.find_min ex (Nat.sub_lt hd0 Nat.one_pos))
    rw [← mul_div_assoc, div_lt_div_iff₀ ha0 (by positivity)]
    have hpow : (A : ℝ)^Nat.find ex = (A : ℝ)^(Nat.find ex - 1) * A := by
      rw [← pow_succ, Nat.sub_add_cancel hd0]
    rw [hpow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hprev ha0
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact hstop

/-- Sum the local bounds before estimating the mean. The terminal scale
is common to all cells. -/
public theorem terminal_sum {ι : Type*} {cells : Finset ι} {step side k coeff : ℝ}
    (growth : ι → ℝ) (ht : 0 < step) (hk : 0 < k)
    (area : (∑ _i ∈ cells, step^2) = side^2) :
    (∑ i ∈ cells, coeff * step * (1 + growth i)) =
      coeff * (side^2 / step) +
        coeff * k * (∑ i ∈ cells, step^2 * (growth i / (k * step))) := by
  rw [← area, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by field_simp

/-- Case 2 of the multiscale bound. The coefficient of the initial growth
is independent of the frequency and the number of subdivision levels. -/
public theorem multiscale_large {ι : Type*} {cells : Finset ι}
    {step side k coeff a mean root : ℝ} (growth : ι → ℝ)
    (ht : 0 < step) (hs : 0 < side) (hk : 0 < k) (hc : 0 ≤ coeff)
    (ha : 0 < a) (hstop : a < k * step) (area : (∑ _i ∈ cells, step^2) = side^2)
    (hmean : (∑ i ∈ cells, step^2 * (growth i / (k * step))) ≤
      mean * side^2 * (1 + root / (k * side))) :
    (∑ i ∈ cells, coeff * step * (1 + growth i)) ≤
      coeff * (a⁻¹ + mean) * side^2 * k + coeff * mean * side * root := by
  have hdiv : side^2 / step ≤ side^2 * (k / a) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ht ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left hstop.le (sq_nonneg _)
  rw [terminal_sum (coeff := coeff) growth ht hk area]
  refine (add_le_add (mul_le_mul_of_nonneg_left hdiv hc)
    (mul_le_mul_of_nonneg_left hmean (mul_nonneg hc hk.le))).trans_eq ?_
  field_simp
  ring


/-- Theorem 3.3. The same constant works below and above the wavelength
threshold. In particular no upper bound on the starting index is required. -/
public theorem thm_3_3_proved (Λ₀ Λ₁ : ℝ) (_hΛ₀ : 0 < Λ₀) (_hΛ₁ : 0 < Λ₁)
    (h32 : Prop32 Λ₀ Λ₁) (h54 : Ope26Lemma54) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        Setting31 Λ₀ Λ₁ Ω q k u → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * k + C * ℓ₀ * (1 + growth u c ℓ₀)) := by
  obtain ⟨ε, CRF, A, Cst, L, H, entry, δ, J, he, _, hrf, ha, hst, hL, hLH, hδ,
    localBound, descent, witnesses⟩ := h32
  have hR : 0 < diskRatio := by norm_num [diskRatio]
  have ha' : (1 : ℝ) < A := by unfold diskRatio at ha; linarith
  have hA : 1 < A := by exact_mod_cast ha'
  have hA0 : 0 < A := Nat.zero_lt_of_lt hA
  obtain ⟨pack, packing⟩ := h54 A (20*A) δ J hA (by linarith) hδ
  let a := ε / (A : ℝ)
  let mean := H + (diskRatio+1)*Cst*(1+(|entry|+1)*|pack|)
  let C := CRF * (1 + a⁻¹ + mean)
  have hH := hL.trans hLH
  have ha0 : 0 < a := by unfold a; positivity
  have hm : 0 < mean := by unfold mean; positivity
  have hC : 0 < C := by unfold C; positivity
  have hrfC : CRF ≤ C := by
    unfold C
    exact le_mul_of_one_le_right hrf.le (by linarith [inv_pos.mpr ha0])
  refine ⟨C, hC, ?_⟩
  intro Ω q k u c s setting root
  have hk := setting.2.2.2.1
  have hs := root.1
  have hu := setting.2.2.2.2.1
  have hball : closedBall c (diskRatio*s) ⊆ Ω :=
    (closedBall_subset_ball (by nlinarith : diskRatio*s < 2*diskRatio*s)).trans root.2.2
  have hgrowth := growth_nonneg hs (hu.continuousOn.mono hball)
  rcases le_or_gt (k*s) ε with small | large
  · refine (localBound Ω q k u c s setting hs root.2.1 hball small).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrfC hs.le) (by positivity))
  obtain ⟨d, _, lower, upper⟩ := terminal_depth hA he large
  let t := cellSide A s d
  let center := cellCenter A c s d
  let E := fun i => growth u (center i) t
  have ht : 0 < t := cellSide_pos hA0 hs d
  have ht1 : t ≤ 1 := (cellSide_le hA0 hs d).trans root.2.1
  have hmean : (∑ i ∈ levelIdx A d, t^2 * (E i / (k*t))) ≤
      mean * s^2 * (1 + growth u c s / (k*s)) := by
    refine terminal_mean (entry := entry) (pack := pack) hA0 hk root hu hst hL hLH
      (descent Ω q k u c s d setting root lower.le) ?_
    intro F hF
    have ent := witnesses Ω q k u c s d F setting root lower.le hF
    exact ⟨fun Q hQ => (ent Q hQ).1, packing c s F hs (fun Q hQ => (hF.1 Q hQ).2.2)
      (fun Q hQ => (ent Q hQ).2)⟩
  have hsum := multiscale_large E ht hs hk hrf.le ha0 lower (grid_area hA0 s d) hmean
  have hn (i : Idx) (hi : i ∈ levelIdx A d) : 0 ≤ CRF * t * (1 + E i) := by
    have hei : 0 ≤ E i := growth_nonneg ht
      (hu.continuousOn.mono (cell_admissible hA0 root hi))
    positivity
  calc
    _ ≤ ∑ i ∈ levelIdx A d, μH[1] (square (center i) t ∩ nodalSet Ω u) :=
      grid_length_le hA0 c hs d _
    _ ≤ ∑ i ∈ levelIdx A d, ENNReal.ofReal (CRF * t * (1 + E i)) :=
      Finset.sum_le_sum fun i hi => localBound Ω q k u (center i) t setting ht ht1
        (cell_admissible hA0 root hi) upper
    _ = ENNReal.ofReal (∑ i ∈ levelIdx A d, CRF * t * (1 + E i)) :=
      (ENNReal.ofReal_sum_of_nonneg hn).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal (hsum.trans ?_)
      have hsumC : CRF * (a⁻¹ + mean) ≤ C := by unfold C; linarith
      have hmeanC : CRF * mean ≤ C := by
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (inv_pos.mpr ha0).le) hrf.le).trans hsumC
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsumC (sq_nonneg _)) hk.le)
        (mul_le_mul (mul_le_mul_of_nonneg_right hmeanC hs.le) (by linarith)
          hgrowth (mul_nonneg hC.le hs.le))

end YauNodal

end
