-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Proofs.Cells
public import YauNodal.Proofs.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

namespace YauNodal

open MeasureTheory Metric Finset
open scoped ContDiff

/-! ## Comparison of terminal indices with stopped path costs -/

private theorem stop_le (A : ℕ) (k : ℝ) (u : Plane → ℝ) (c : Plane)
    (s L : ℝ) (j d : ℕ) (i : Idx) :
    stopDepth A k u c s L j d i ≤ d := by
  unfold stopDepth
  exact min'_le _ d (mem_insert_self _ _)

/-- The total movement of a sequence of tilts that starts at zero bounds
the norm of its last element. -/
private theorem tilt_movement (b : ℕ → Plane) {j d : ℕ} (hjd : j ≤ d) (hj : b j = 0) :
    ‖b d‖ ≤ ∑ m ∈ Ico j d, ‖b (m+1) - b m‖ := by
  have h := norm_sum_le (Ico j d) (fun m => b (m+1) - b m)
  rwa [sum_Ico_sub b hjd, hj, sub_zero] at h

public theorem node_nonneg {A d : ℕ} {k s : ℝ} {Ω : Set Plane} {c : Plane}
    {i : Idx} {u : Plane → ℝ} (hA : 0 < A) (hk : 0 < k) (hr : RootSquare Ω c s)
    (hu : ContDiffOn ℝ ∞ u Ω) (hi : i ∈ levelIdx A d) :
    0 ≤ nodeFreq A k u c s (d,i) := by
  have hside := cellSide_pos hA hr.1 d
  exact div_nonneg (growth_nonneg hside (hu.continuousOn.mono (cell_admissible hA hr hi)))
    (mul_pos hk hside).le

/-- Costs are nonnegative on all paths. On a path reaching the terminal
level use the normalized tilt comparison and the total movement of the tilt. -/
public theorem path_control {A j d : ℕ} {k s : ℝ} (L : ℝ) {Ω : Set Plane}
    {c : Plane} {u : Plane → ℝ} {i : Idx} (b : ℕ → Idx → Plane)
    (hA : 0 < A) (hk : 0 < k) (hr : RootSquare Ω c s) (hu : ContDiffOn ℝ ∞ u Ω)
    (hi : i ∈ levelIdx A d) (hjd : j ≤ d) (hb : b j (ancFrom A d j i) = 0) :
    0 ≤ pathCost A k u c s L j d b i ∧
      (stopDepth A k u c s L j d i = d →
        nodeFreq A k u c s (d,i) ≤ (diskRatio+1) * pathCost A k u c s L j d b i) := by
  let a (m : ℕ) := ancFrom A d m i
  let v (m : ℕ) := b m (a m)
  let tilted (m : ℕ) := nodeTilted A k u c s (m, a m) (v m)
  have htilt (m : ℕ) (hm : m ≤ d) : 0 ≤ tilted m := by
    have hsm := cellSide_pos hA hr.1 m
    exact div_nonneg (lemma_3_1_nonneg_proved Ω k u _ _ _ hsm
      (cell_admissible hA hr (anc_mem_level hA hi hm)) hu) (mul_pos hk hsm).le
  constructor
  · unfold pathCost
    exact add_nonneg (sum_nonneg fun m hm => htilt m
        ((mem_Icc.mp hm).2.trans (stop_le _ _ _ _ _ _ _ _ _)))
      (sum_nonneg fun _ _ => norm_nonneg _)
  · intro hreach
    have hlast := Finset.single_le_sum (s := Icc j d) (f := tilted)
      (fun m hm => htilt m (mem_Icc.mp hm).2) (mem_Icc.mpr ⟨hjd, le_rfl⟩)
    have hmove := tilt_movement v hjd hb
    have hcmp : nodeFreq A k u c s (d,i) ≤ tilted d + (diskRatio+1) * ‖v d‖ := by
      unfold tilted nodeTilted
      rw [show a d = i from anc_self A d i]
      exact lemma_3_1_eq_3_3_proved Ω k u _ _ _ hk (cellSide_pos hA hr.1 d)
        (cell_admissible hA hr hi) hu
    unfold pathCost
    rw [hreach]
    change _ ≤ (diskRatio+1) *
      ((∑ m ∈ Icc j d, tilted m) + ∑ m ∈ Ico j d, ‖v (m+1) - v m‖)
    have hnn := htilt d le_rfl
    unfold diskRatio at hcmp ⊢
    linarith

end YauNodal

end
