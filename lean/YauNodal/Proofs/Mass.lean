-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Proofs.Entries
public import YauNodal.Proofs.Paths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

namespace YauNodal

open MeasureTheory Metric Finset
open scoped ContDiff

/-!
## Excursion summation

Charge a terminal index only to those subtrees in which the stopped path
reaches the bottom. A cover suffices because all charges are nonnegative.
The root is counted separately, so it needs no uniform entry bound.
-/

/-- The average over descendants becomes an area-weighted sum when multiplied
by the area of the subtree root. -/
private theorem subtree_area {A j d : ℕ} (hA : 0 < A) (hjd : j ≤ d) (s : ℝ) :
    cellSide A s d ^ 2 * ((A : ℝ)^2)^(d-j) = cellSide A s j ^ 2 := by
  have ha : (A : ℝ) ≠ 0 := by positivity
  have heq : (A : ℝ)^d = (A : ℝ)^j * (A : ℝ)^(d-j) := by
    rw [← pow_add, Nat.add_sub_of_le hjd]
  unfold cellSide
  rw [heq, ← pow_mul, Nat.mul_comm 2, pow_mul, ← mul_pow]
  field_simp

private def charge (A : ℕ) (k : ℝ) (u : Plane → ℝ) (c : Plane)
    (s L : ℝ) (d : ℕ) (Q : Node) (i : Idx) : ℝ :=
  if ancFrom A d Q.1 i = Q.2 ∧ stopDepth A k u c s L Q.1 d i = d then
    cellSide A s d ^ 2 * nodeFreq A k u c s (d,i)
  else 0

private theorem subtree_charge {A d : ℕ} {k s L Cst : ℝ} {Ω : Set Plane}
    {c : Plane} {u : Plane → ℝ} {Q : Node} (hA : 0 < A)
    (hk : 0 < k) (hr : RootSquare Ω c s) (hu : ContDiffOn ℝ ∞ u Ω) (hjd : Q.1 ≤ d)
    (hdescent : ∃ b : ℕ → Idx → Plane, b Q.1 Q.2 = 0 ∧
      (∑ i ∈ (levelIdx A d).filter (fun i => ancFrom A d Q.1 i = Q.2),
          pathCost A k u c s L Q.1 d b i) / ((A : ℝ)^2)^(d-Q.1) ≤
        Cst * (nodeFreq A k u c s Q + 1)) :
    (∑ i ∈ levelIdx A d, charge A k u c s L d Q i) ≤
      (diskRatio+1) * Cst * cellSide A s Q.1 ^ 2 * (nodeFreq A k u c s Q + 1) := by
  obtain ⟨b, hb, hcost⟩ := hdescent
  have hR : 0 < diskRatio := by norm_num [diskRatio]
  let coeff := cellSide A s d ^ 2 * (diskRatio+1)
  have hcoeff : 0 ≤ coeff := by unfold coeff; positivity
  let cost := pathCost A k u c s L Q.1 d b
  calc
    _ ≤ coeff * ∑ i ∈ levelIdx A d with ancFrom A d Q.1 i = Q.2, cost i := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases ha : ancFrom A d Q.1 i = Q.2
      · have hp := path_control L b hA hk hr hu hi hjd (by rw [ha]; exact hb)
        rw [ite_eq_left ha]
        unfold charge
        split
        · next h =>
          unfold coeff cost
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hp.2 h.2) (sq_nonneg _)
        · exact mul_nonneg hcoeff hp.1
      · simp [charge, ha]
    _ ≤ coeff * (Cst * (nodeFreq A k u c s Q + 1) * ((A : ℝ)^2)^(d-Q.1)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hcost) hcoeff
    _ = _ := by
      unfold coeff
      rw [← subtree_area hA hjd s]
      ring

private theorem total_charge {A d : ℕ} {k s L H : ℝ} {Ω : Set Plane}
    {c : Plane} {u : Plane → ℝ} {G : Finset Node}
    (hA : 0 < A) (hk : 0 < k) (hr : RootSquare Ω c s) (hu : ContDiffOn ℝ ∞ u Ω)
    (hH : 0 ≤ H)
    (cover : ∀ i ∈ levelIdx A d, H < nodeFreq A k u c s (d,i) →
      ∃ Q ∈ G, ancFrom A d Q.1 i = Q.2 ∧ stopDepth A k u c s L Q.1 d i = d) :
    (∑ i ∈ levelIdx A d, cellSide A s d^2 * nodeFreq A k u c s (d,i)) ≤
      H * s^2 + ∑ Q ∈ G, ∑ i ∈ levelIdx A d, charge A k u c s L d Q i := by
  conv_rhs => rw [← grid_area hA s d, Finset.mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hnn : ∀ Q ∈ G, 0 ≤ charge A k u c s L d Q i := by
    intro Q _
    unfold charge
    split
    · exact mul_nonneg (sq_nonneg _) (node_nonneg hA hk hr hu hi)
    · exact le_rfl
  rcases le_or_gt (nodeFreq A k u c s (d,i)) H with hsmall | hbig
  · refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg hnn)
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
  · obtain ⟨Q, hQ, hreach⟩ := cover i hi hbig
    have hsingle := Finset.single_le_sum hnn hQ
    rw [show charge A k u c s L d Q i = _ from ite_eq_left hreach] at hsingle
    exact le_add_of_nonneg_of_le (mul_nonneg hH (sq_nonneg _)) hsingle

private theorem root_index (A : ℕ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ) :
    nodeFreq A k u c s (0,0) = freq k u c s := by
  have hcenter : cellCenter A c s 0 0 = c := by
    ext t
    simp [cellCenter, cellSide]
    ring
  simp [nodeFreq, hcenter, cellSide]

/-- The area-weighted terminal mean bound. The only tree estimates used here
are stopped descent, the post-root entry bound and packing. -/
public theorem terminal_mean {A d : ℕ} {k s L H Cst entry pack : ℝ} {Ω : Set Plane}
    {c : Plane} {u : Plane → ℝ} (hA : 0 < A) (hk : 0 < k)
    (hr : RootSquare Ω c s) (hu : ContDiffOn ℝ ∞ u Ω)
    (hC : 0 < Cst) (hL : 0 < L) (hLH : L < H)
    (desc : ∀ j ≤ d, ∀ i₀ ∈ levelIdx A j, ∃ b : ℕ → Idx → Plane, b j i₀ = 0 ∧
      (∑ i ∈ (levelIdx A d).filter (fun i => ancFrom A d j i = i₀),
        pathCost A k u c s L j d b i) / ((A : ℝ)^2)^(d-j) ≤
        Cst * (nodeFreq A k u c s (j,i₀) + 1))
    (packed : ∀ F, EntryFamily A k u c s L H d F →
      (∀ Q ∈ F, nodeFreq A k u c s Q ≤ entry) ∧
      (∑ Q ∈ F, cellSide A s Q.1 ^ 2) ≤ pack * s^2) :
    (∑ i ∈ levelIdx A d, cellSide A s d ^ 2 * nodeFreq A k u c s (d,i)) ≤
      (H + (diskRatio+1)*Cst*(1+(|entry|+1)*|pack|)) * s^2 * (1 + freq k u c s) := by
  obtain ⟨F, family, cover⟩ := entries_cover (d := d) hA k u c s hLH
  obtain ⟨hentry, hpack⟩ := packed F family
  have hr0 : (0 : Idx) ∈ levelIdx A 0 := by simp [mem_levelIdx_iff]
  have hroot := subtree_charge (Q := (0,0)) hA hk hr hu (Nat.zero_le d)
    (desc 0 (Nat.zero_le d) 0 hr0)
  have hroot' : nodeFreq A k u c s (0,0) = freq k u c s := root_index A k u c s
  have hnn : 0 ≤ freq k u c s := hroot' ▸ node_nonneg hA hk hr hu hr0
  have hs0 : cellSide A s 0 = s := by simp [cellSide]
  change (∑ i ∈ levelIdx A d, charge A k u c s L d (0,0) i) ≤
    (diskRatio+1)*Cst*cellSide A s 0 ^ 2 * (nodeFreq A k u c s (0,0) + 1) at hroot
  rw [hroot', hs0] at hroot
  have hR : 0 < diskRatio := by norm_num [diskRatio]
  have hpost : (∑ Q ∈ F, ∑ i ∈ levelIdx A d, charge A k u c s L d Q i) ≤
      (diskRatio+1)*Cst*(|entry|+1) * (|pack| * s^2) := by
    calc
      _ ≤ ∑ Q ∈ F, (diskRatio+1)*Cst*(|entry|+1) * cellSide A s Q.1 ^ 2 := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨_, hd, hi⟩ := family.1 Q hQ
        refine (subtree_charge (Q := Q) hA hk hr hu hd (desc Q.1 hd Q.2 hi)).trans ?_
        rw [mul_right_comm ((diskRatio + 1)*Cst)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add ((hentry Q hQ).trans (le_abs_self entry)) le_rfl) (by positivity))
          (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hpack.trans
          (mul_le_mul_of_nonneg_right (le_abs_self pack) (sq_nonneg _))) (by positivity)
  have hH := hL.trans hLH
  have htot := total_charge hA hk hr hu hH.le cover
  have hnot : ((0,0) : Node) ∉ F := fun h => Nat.not_succ_le_zero _ (family.1 _ h).1
  rw [sum_insert hnot] at htot
  refine (htot.trans (add_le_add le_rfl (add_le_add hroot hpost))).trans ?_
  have rest : 0 ≤ (H + (diskRatio + 1)*Cst*(|entry|+1)*|pack|) * s^2 * freq k u c s :=
    by positivity
  linarith only [rest]

end YauNodal

end
