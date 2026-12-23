-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.LowerZero
public import YauNodal.Surface.LowerCircle

/-!
# The lower bound of the nodal length in a disk
-/

@[expose] public section


open MeasureTheory Set Metric Laplacian
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane)

private lemma norm_le_sum_abs (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ |x 0| + |x 1|
  simp only [Real.norm_eq_abs]
  exact Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]⟩

private lemma abs_apply_le_norm (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change |x i| ≤ √(‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
  simp only [Real.norm_eq_abs]
  fin_cases i
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

private lemma dist_le_sum_abs (x y : Plane) :
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  rw [dist_eq_norm]
  exact norm_le_sum_abs (x - y)

private lemma abs_sub_le_dist (x y : Plane) (k : Fin 2) :
    |x k - y k| ≤ dist x y := by
  rw [dist_eq_norm]
  exact abs_apply_le_norm (x - y) k

private lemma nat_eq_of_abs_sub_lt_one {m k : ℕ} (h : |(m : ℝ) - (k : ℝ)| < 1) : m = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (hlt : m + 1 ≤ k)
    linarith [neg_le_abs ((m : ℝ) - (k : ℝ))]
  · have h1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (hgt : k + 1 ≤ m)
    linarith [le_abs_self ((m : ℝ) - (k : ℝ))]

private def gridCenter (y₀ : Plane) (h : ℝ) (q : ℕ × ℕ) : Plane :=
  WithLp.toLp 2 (fun k : Fin 2 => y₀ k + if k = 0 then h * (q.1 : ℝ) else h * (q.2 : ℝ))

private lemma gridCenter_zero (y₀ : Plane) (h : ℝ) (q : ℕ × ℕ) :
    gridCenter y₀ h q 0 = y₀ 0 + h * (q.1 : ℝ) := by
  change y₀ 0 + (if (0 : Fin 2) = 0 then h * (q.1 : ℝ) else h * (q.2 : ℝ)) = _
  simp

private lemma gridCenter_one (y₀ : Plane) (h : ℝ) (q : ℕ × ℕ) :
    gridCenter y₀ h q 1 = y₀ 1 + h * (q.2 : ℝ) := by
  change y₀ 1 + (if (1 : Fin 2) = 0 then h * (q.1 : ℝ) else h * (q.2 : ℝ)) = _
  simp

/-- The nodal length in a fixed disk is at least `c √λ` for large `λ`. -/
theorem planar_lower (L r : ℝ) (hL : 1 ≤ L) (hr : 0 < r) :
    ∃ c lam₀ : ℝ, 0 < c ∧ 0 < lam₀ ∧ ∀ (lam : ℝ), lam₀ ≤ lam → ∀ (y₀ : Plane) (U p : Plane → ℝ),
      ContDiffOn ℝ ∞ U (ball y₀ r) → (∀ w ∈ ball y₀ r, Δ U w = -(p w * lam * U w)) →
      (∀ w ∈ ball y₀ r, L⁻¹ ≤ p w ∧ p w ≤ L) →
        ENNReal.ofReal (c * Real.sqrt lam) ≤ μH[1] {w : Plane | w ∈ ball y₀ r ∧ U w = 0} := by
  have hLpos : 0 < L := by linarith
  let a : ℝ := Real.sqrt (5 * L)
  let b : ℝ := 1 / Real.sqrt L
  let A : ℝ := 2 * a + 3 * b
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hsqrtL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hb : 0 < b := div_pos one_pos hsqrtL
  have hA : 0 < A := by dsimp only [A]; linarith
  refine ⟨r ^ 2 * b / (64 * A ^ 2), (4 * A / r) ^ 2, by positivity, by positivity, ?_⟩
  intro lam hlam₀ y₀ U p hU heq hp
  have hlam₀_pos : 0 < (4 * A / r) ^ 2 := by positivity
  have hlam : 0 < lam := lt_of_lt_of_le hlam₀_pos hlam₀
  let s : ℝ := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  have h4Ar : 4 * A / r ≤ s := Real.le_sqrt_of_sq_le hlam₀
  let ρ : ℝ := a / s
  let t : ℝ := b / s
  let h : ℝ := 2 * (ρ + t) + t
  have hρ : 0 < ρ := div_pos ha hs
  have ht : 0 < t := div_pos hb hs
  have hh_eq : h = A / s := by dsimp only [h, ρ, t, A]; ring
  have hh : 0 < h := by dsimp only [h]; linarith
  have h4hr : 4 * h ≤ r := by
    have h1 : 4 * A ≤ s * r := (div_le_iff₀ hr).mp h4Ar
    rw [hh_eq, show 4 * (A / s) = 4 * A / s by ring, div_le_iff₀ hs]
    linarith [mul_comm r s]
  have h1_le : 1 ≤ r / (4 * h) := (one_le_div (by positivity)).mpr h4hr
  let n : ℕ := ⌊r / (4 * h)⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast h1_le)
  have hn_le : (n : ℝ) ≤ r / (4 * h) := Nat.floor_le (by positivity)
  have h4hn : 4 * (h * (n : ℝ)) ≤ r := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * h)).mp hn_le
    linarith [show 4 * (h * (n : ℝ)) = (n : ℝ) * (4 * h) by ring]
  have hn_ge : r / (8 * h) ≤ (n : ℝ) := by
    have hlt : r / (4 * h) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hdiv : r / (8 * h) = r / (4 * h) / 2 := by
      rw [show (8 : ℝ) * h = 4 * h * 2 by ring, div_mul_eq_div_div]
    linarith
  have hbig : 5 * L ≤ lam * ρ ^ 2 := by
    have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam.le
    have ha2 : a ^ 2 = 5 * L := Real.sq_sqrt (by linarith)
    have : lam * ρ ^ 2 = 5 * L := by
      dsimp only [ρ]
      rw [div_pow, ← hs2, mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne'), ha2]
    linarith
  have hsmall : lam * L * t ^ 2 ≤ 1 := by
    have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam.le
    have hL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
    have hb2 : L * b ^ 2 = 1 := by
      dsimp only [b]
      rw [div_pow, one_pow, hL2, mul_one_div_cancel hLpos.ne']
    have : lam * L * t ^ 2 = 1 := by
      dsimp only [t]
      rw [div_pow, show lam * L * (b ^ 2 / s ^ 2) = (lam / s ^ 2) * (L * b ^ 2) by ring,
        ← hs2, div_self (pow_ne_zero 2 hs.ne'), hb2, mul_one]
    linarith
  let I : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range n
  have hcenter_dist : ∀ q ∈ I, dist (gridCenter y₀ h q) y₀ ≤ r / 2 - 2 * h := by
    intro q hq
    have hq1 : q.1 < n := Finset.mem_range.mp (Finset.mem_product.mp hq).1
    have hq2 : q.2 < n := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h1 : (q.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (hq1 : q.1 + 1 ≤ n)
    have h2 : (q.2 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (hq2 : q.2 + 1 ≤ n)
    have hm1 : h * (q.1 : ℝ) + h ≤ h * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hh.le
      rw [mul_add, mul_one] at this
      exact this
    have hm2 : h * (q.2 : ℝ) + h ≤ h * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hh.le
      rw [mul_add, mul_one] at this
      exact this
    have hd := dist_le_sum_abs (gridCenter y₀ h q) y₀
    rw [gridCenter_zero, gridCenter_one] at hd
    have habs1 : |y₀ 0 + h * (q.1 : ℝ) - y₀ 0| = h * (q.1 : ℝ) := by
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have habs2 : |y₀ 1 + h * (q.2 : ℝ) - y₀ 1| = h * (q.2 : ℝ) := by
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    rw [habs1, habs2] at hd
    linarith
  have hsq_sub : ∀ q ∈ I, {w : Plane | ∀ k, |w k - gridCenter y₀ h q k| ≤ ρ} ⊆ ball y₀ r := by
    intro q hq w hw
    rw [mem_ball]
    have h1 : dist w (gridCenter y₀ h q) ≤ 2 * ρ := by
      have := dist_le_sum_abs w (gridCenter y₀ h q)
      linarith [hw 0, hw 1]
    have h2 := hcenter_dist q hq
    have htri := dist_triangle w (gridCenter y₀ h q) y₀
    dsimp only [h] at h2 ⊢
    linarith
  have hz_ex : ∀ q : ℕ × ℕ, ∃ z : Plane,
      q ∈ I → (∀ k, |z k - gridCenter y₀ h q k| ≤ ρ) ∧ U z = 0 := by
    intro q
    by_cases hq : q ∈ I
    · obtain ⟨z, hz1, hz2⟩ := exists_zero_square L lam ρ hL hlam hρ hbig
        (ball y₀ r) isOpen_ball U p hU heq (fun w hw => (hp w hw).1)
        (gridCenter y₀ h q) (hsq_sub q hq)
      exact ⟨z, fun _ => ⟨hz1, hz2⟩⟩
    · exact ⟨y₀, fun h => (hq h).elim⟩
  choose z hz using hz_ex
  have hcb_sub : ∀ q ∈ I, closedBall (z q) t ⊆ ball y₀ r := by
    intro q hq w hw
    rw [mem_closedBall] at hw
    rw [mem_ball]
    have hzc : dist (z q) (gridCenter y₀ h q) ≤ 2 * ρ := by
      have := dist_le_sum_abs (z q) (gridCenter y₀ h q)
      linarith [(hz q hq).1 0, (hz q hq).1 1]
    have hc := hcenter_dist q hq
    have htri1 := dist_triangle w (z q) y₀
    have htri2 := dist_triangle (z q) (gridCenter y₀ h q) y₀
    dsimp only [h] at hc ⊢
    linarith
  let N : ℕ × ℕ → Set Plane := fun q => {w : Plane | w ∈ closedBall (z q) t ∧ U w = 0}
  have hdisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint N := by
    intro q hq q' hq' hne
    rw [Finset.mem_coe] at hq hq'
    refine Set.disjoint_left.mpr fun w hw1 hw2 => hne ?_
    have hdiff : ∀ k : Fin 2, |gridCenter y₀ h q k - gridCenter y₀ h q' k| < h := by
      intro k
      have hwz1 : |w k - z q k| ≤ t := (abs_sub_le_dist w (z q) k).trans (mem_closedBall.mp hw1.1)
      have hwz2 : |w k - z q' k| ≤ t := (abs_sub_le_dist w (z q') k).trans (mem_closedBall.mp hw2.1)
      have hzc1 : |z q k - gridCenter y₀ h q k| ≤ ρ := (hz q hq).1 k
      have hzc2 : |z q' k - gridCenter y₀ h q' k| ≤ ρ := (hz q' hq').1 k
      have htri : |gridCenter y₀ h q k - gridCenter y₀ h q' k| ≤
          |z q k - gridCenter y₀ h q k| + |w k - z q k| +
          |w k - z q' k| + |z q' k - gridCenter y₀ h q' k| := by
        have h1 : |gridCenter y₀ h q k - w k| ≤ |z q k - gridCenter y₀ h q k| + |w k - z q k| := by
          rw [show gridCenter y₀ h q k - w k =
            -(z q k - gridCenter y₀ h q k) + -(w k - z q k) by ring]
          exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
        have h2 : |w k - gridCenter y₀ h q' k| ≤ |w k - z q' k| + |z q' k - gridCenter y₀ h q' k| := by
          rw [show w k - gridCenter y₀ h q' k =
            (w k - z q' k) + (z q' k - gridCenter y₀ h q' k) by ring]
          exact abs_add_le _ _
        have h3 : |gridCenter y₀ h q k - gridCenter y₀ h q' k| ≤
            |gridCenter y₀ h q k - w k| + |w k - gridCenter y₀ h q' k| := by
          rw [show gridCenter y₀ h q k - gridCenter y₀ h q' k =
            (gridCenter y₀ h q k - w k) + (w k - gridCenter y₀ h q' k) by ring]
          exact abs_add_le _ _
        linarith
      dsimp only [h]
      linarith
    have h0 := hdiff 0
    have h1 := hdiff 1
    rw [gridCenter_zero, gridCenter_zero] at h0
    rw [gridCenter_one, gridCenter_one] at h1
    have h0' : |(q.1 : ℝ) - (q'.1 : ℝ)| < 1 := by
      have : |y₀ 0 + h * (q.1 : ℝ) - (y₀ 0 + h * (q'.1 : ℝ))| =
          h * |(q.1 : ℝ) - (q'.1 : ℝ)| := by
        rw [show y₀ 0 + h * (q.1 : ℝ) - (y₀ 0 + h * (q'.1 : ℝ)) =
          h * ((q.1 : ℝ) - (q'.1 : ℝ)) by ring, abs_mul, abs_of_pos hh]
      rw [this] at h0
      exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using h0) hh.le
    have h1' : |(q.2 : ℝ) - (q'.2 : ℝ)| < 1 := by
      have : |y₀ 1 + h * (q.2 : ℝ) - (y₀ 1 + h * (q'.2 : ℝ))| =
          h * |(q.2 : ℝ) - (q'.2 : ℝ)| := by
        rw [show y₀ 1 + h * (q.2 : ℝ) - (y₀ 1 + h * (q'.2 : ℝ)) =
          h * ((q.2 : ℝ) - (q'.2 : ℝ)) by ring, abs_mul, abs_of_pos hh]
      rw [this] at h1
      exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using h1) hh.le
    exact Prod.ext (nat_eq_of_abs_sub_lt_one h0') (nat_eq_of_abs_sub_lt_one h1')
  have hmeas : ∀ q ∈ I, MeasurableSet (N q) := by
    intro q hq
    have hN_eq : N q = closedBall (z q) t ∩ U ⁻¹' {0} := by
      ext w
      simp [N]
    rw [hN_eq]
    exact ((hU.continuousOn.mono (hcb_sub q hq)).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_singleton).measurableSet
  have hlen : ∀ q ∈ I, ENNReal.ofReal t ≤ μH[1] (N q) := by
    intro q hq
    exact length_near_zero L lam t hL hlam ht hsmall (ball y₀ r) isOpen_ball U p hU heq
      (fun w hw => ⟨lt_of_lt_of_le (inv_pos.mpr hLpos) (hp w hw).1, (hp w hw).2⟩)
      (z q) (hcb_sub q hq) (hz q hq).2
  have hsub : (⋃ q ∈ I, N q) ⊆ {w : Plane | w ∈ ball y₀ r ∧ U w = 0} :=
    Set.iUnion₂_subset fun q hq w hw => ⟨hcb_sub q hq hw.1, hw.2⟩
  have hcard : (I.card : ℝ) = (n : ℝ) ^ 2 := by
    simp [I, sq]
  have h_real : r ^ 2 * b / (64 * A ^ 2) * s ≤ (I.card : ℝ) * t := by
    rw [hcard]
    have hsq : (r / (8 * h)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hpos : 0 ≤ r / (8 * h) := by positivity
      nlinarith
    have hmul : (r / (8 * h)) ^ 2 * t ≤ (n : ℝ) ^ 2 * t :=
      mul_le_mul_of_nonneg_right hsq ht.le
    have h_alg : r ^ 2 * b / (64 * A ^ 2) * s = (r / (8 * h)) ^ 2 * t := by
      have hr8 : r / (8 * h) = r * s / (8 * A) := by
        rw [div_eq_div_iff (by positivity : (0 : ℝ) < 8 * h).ne'
          (by positivity : (0 : ℝ) < 8 * A).ne']
        have hsA : 8 * h * s = 8 * A := by
          rw [hh_eq, show 8 * (A / s) * s = 8 * A * (s / s) by ring, div_self hs.ne', mul_one]
        rw [show r * s * (8 * h) = r * (8 * h * s) by ring, hsA]
      rw [hr8]
      dsimp only [t]
      rw [div_pow, mul_pow, mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num]
      have : r ^ 2 * s ^ 2 / (64 * A ^ 2) * (b / s) =
          r ^ 2 * b / (64 * A ^ 2) * s * (s / s) := by ring
      rw [this, div_self hs.ne', mul_one]
    linarith
  calc ENNReal.ofReal (r ^ 2 * b / (64 * A ^ 2) * Real.sqrt lam)
      ≤ ENNReal.ofReal ((I.card : ℝ) * t) := ENNReal.ofReal_le_ofReal h_real
    _ = ∑ _q ∈ I, ENNReal.ofReal t := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ∑ q ∈ I, μH[1] (N q) := Finset.sum_le_sum hlen
    _ = μH[1] (⋃ q ∈ I, N q) := (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ μH[1] {w : Plane | w ∈ ball y₀ r ∧ U w = 0} := measure_mono hsub

end YauNodal.Surface
