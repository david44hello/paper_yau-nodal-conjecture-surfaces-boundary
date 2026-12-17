-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

namespace YauNodal

open MeasureTheory Metric Finset

/-- Coordinate characterization of an index on level j. -/
public theorem mem_levelIdx_iff {A j : ℕ} {i : Idx} :
    i ∈ levelIdx A j ↔ ∀ t, i t < A^j := by
  simp only [levelIdx, Fintype.mem_piFinset, Finset.mem_range]

public theorem cellSide_pos {A : ℕ} (hA : 0 < A) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    0 < cellSide A s j := by
  unfold cellSide
  positivity

public theorem cellSide_le {A : ℕ} (hA : 0 < A) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    cellSide A s j ≤ s :=
  div_le_self hs.le (one_le_pow₀ (by exact_mod_cast hA))

public theorem cellSide_mul {A : ℕ} (hA : 0 < A) (s : ℝ) (j : ℕ) :
    ((A^j : ℕ) : ℝ) * cellSide A s j = s := by
  rw [Nat.cast_pow, cellSide, mul_div_cancel₀ _ (by positivity)]

public theorem anc_mem_level {A j d : ℕ} {i : Idx} (hA : 0 < A)
    (hi : i ∈ levelIdx A d) (hj : j ≤ d) : ancFrom A d j i ∈ levelIdx A j := by
  refine mem_levelIdx_iff.mpr fun t => (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
  rw [← pow_add, Nat.add_sub_of_le hj]
  exact mem_levelIdx_iff.mp hi t

public theorem anc_trans {A a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) (i : Idx) :
    ancFrom A b a (ancFrom A d b i) = ancFrom A d a i := by
  funext t
  simp only [ancFrom, Nat.div_div_eq_div_mul, ← pow_add, show d - b + (b - a) = d - a by omega]

@[simp] public theorem anc_self (A d : ℕ) (i : Idx) : ancFrom A d d i = i := by
  funext t
  simp [ancFrom]

public theorem anc_zero {A d : ℕ} {i : Idx} (hi : i ∈ levelIdx A d) :
    ancFrom A d 0 i = 0 := by
  funext t
  simp [ancFrom, Nat.div_eq_of_lt (mem_levelIdx_iff.mp hi t)]

private theorem unit_cell {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 0 ≤ x) (hxn : x ≤ n) :
    ∃ i : Fin n, (i.val : ℝ) ≤ x ∧ x ≤ (i.val : ℝ) + 1 := by
  rcases lt_or_eq_of_le hxn with h | h
  · exact ⟨⟨⌊x⌋₊, (Nat.floor_lt hx).mpr h⟩, Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
  · refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_⟩
    change (↑(n - 1) : ℝ) ≤ x ∧ x ≤ ↑(n - 1) + (1 : ℝ)
    rw [Nat.cast_sub hn, Nat.cast_one]
    constructor <;> linarith

private theorem coord_iff {side step c x : ℝ} {n : ℕ} (i : Fin n) :
    |x - (c - side / 2 + (i.val + 1/2) * step)| ≤ step/2 ↔
      (i.val : ℝ) * step ≤ x - (c - side/2) ∧
      x - (c - side/2) ≤ (i.val + 1 : ℝ) * step := by
  rw [abs_le]
  constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> linarith

/-- Each coordinate of the closed interval belongs to a cell, including the
right endpoint, which is assigned to the last cell. -/
private theorem cover_coord {side step c x : ℝ} {n : ℕ} (hn : 0 < n)
    (ht : 0 < step) (heq : (n : ℝ) * step = side)
    (hx : |x - c| ≤ side / 2) :
    ∃ i : Fin n, |x - (c - side / 2 + (i.val + 1/2) * step)| ≤ step/2 := by
  have h := abs_le.mp hx
  have lo : 0 ≤ (x - (c - side/2)) / step := div_nonneg (by linarith) ht.le
  have hi : (x - (c - side/2)) / step ≤ n := (div_le_iff₀ ht).mpr (by linarith)
  obtain ⟨i, h₁, h₂⟩ := unit_cell hn lo hi
  exact ⟨i, (coord_iff i).mpr ⟨(le_div_iff₀ ht).mp h₁, (div_le_iff₀ ht).mp h₂⟩⟩


/-- Every descendant square, including its edges, lies in the root. -/
public theorem cell_subset {A d : ℕ} {i : Idx} {s : ℝ} (c : Plane)
    (hA : 0 < A) (hs : 0 < s) (hi : i ∈ levelIdx A d) :
    square (cellCenter A c s d i) (cellSide A s d) ⊆ square c s := by
  intro x hx t
  let j : Fin (A^d) := ⟨i t, mem_levelIdx_iff.mp hi t⟩
  have h : |x t - (c t - s / 2 + (j.val + 1/2) * cellSide A s d)| ≤ cellSide A s d/2 :=
    hx t
  obtain ⟨lo,up⟩ := (coord_iff j).mp h
  have hle : (j.val : ℝ) + 1 ≤ ((A^d : ℕ) : ℝ) := by exact_mod_cast j.isLt
  have ht := cellSide_pos hA hs d
  have hup := mul_le_mul_of_nonneg_right hle ht.le
  rw [cellSide_mul hA] at hup
  have hlo : 0 ≤ (j.val : ℝ) * cellSide A s d := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The whole closed root square is covered by every generation. -/
public theorem grid_cover {A : ℕ} (hA : 0 < A) (c : Plane) {s : ℝ}
    (hs : 0 < s) (d : ℕ) :
    square c s = ⋃ i ∈ levelIdx A d, square (cellCenter A c s d i) (cellSide A s d) := by
  apply Set.Subset.antisymm
  · intro x hx
    choose i hi using fun t => cover_coord (pow_pos hA d) (cellSide_pos hA hs d)
      (cellSide_mul hA s d) (hx t)
    exact Set.mem_iUnion₂.mpr ⟨fun t => (i t).val,
      mem_levelIdx_iff.mpr (fun t => (i t).isLt), fun t => hi t⟩
  · exact Set.iUnion₂_subset fun i hi => cell_subset c hA hs hi

/-- Hausdorff subadditivity needs no nullity assumption on the grid edges. -/
public theorem grid_length_le {A : ℕ} (hA : 0 < A) (c : Plane) {s : ℝ}
    (hs : 0 < s) (d : ℕ) (Z : Set Plane) :
    μH[1] (square c s ∩ Z) ≤
      ∑ i ∈ levelIdx A d, μH[1] (square (cellCenter A c s d i) (cellSide A s d) ∩ Z) := by
  refine (measure_mono ?_).trans (measure_biUnion_finset_le (levelIdx A d)
    (fun i => square (cellCenter A c s d i) (cellSide A s d) ∩ Z))
  rintro x ⟨hx,hz⟩
  rw [grid_cover hA c hs d] at hx
  obtain ⟨i, hi, hcell⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨i,hi,hcell,hz⟩

/-- A point in a coordinate square is within one side length of its center
in Euclidean distance. -/
public theorem square_dist {c x : Plane} {s : ℝ} (hs : 0 < s) (hx : x ∈ square c s) :
    dist x c ≤ s := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨hs.le, ?_⟩
  have h (t : Fin 2) : ‖(x-c) t‖ ^ 2 ≤ (s/2)^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx t) _
  nlinarith [h 0, h 1]

/-- The doubled margin of the root secures the entire closed outer disk
of every descendant. -/
public theorem cell_admissible {A d : ℕ} {i : Idx} {s : ℝ} {c : Plane} {Ω : Set Plane}
    (hA : 0 < A) (hr : RootSquare Ω c s) (hi : i ∈ levelIdx A d) :
    closedBall (cellCenter A c s d i) (diskRatio * cellSide A s d) ⊆ Ω := by
  have ht := cellSide_pos hA hr.1 d
  have hself : cellCenter A c s d i ∈ square (cellCenter A c s d i) (cellSide A s d) := by
    intro t
    rw [sub_self, abs_zero]
    positivity
  have hc := square_dist hr.1 (cell_subset c hA hr.1 hi hself)
  intro x hx
  apply hr.2.2
  apply mem_ball.mpr
  have hb := mem_closedBall.mp hx
  have htriangle := dist_triangle x (cellCenter A c s d i) c
  unfold diskRatio at hb ⊢
  linarith [cellSide_le hA hr.1 d, hr.1]

/-- Counting the grid cells gives the root area exactly. -/
public theorem grid_area {A : ℕ} (hA : 0 < A) (s : ℝ) (d : ℕ) :
    (∑ _i ∈ levelIdx A d, cellSide A s d ^ 2) = s^2 := by
  simp only [Finset.sum_const, levelIdx, Fintype.card_piFinset, Finset.card_range,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_pow]
  simpa only [Nat.cast_pow] using congrArg (fun v : ℝ => v^2) (cellSide_mul hA s d)

/-- Every descendant is admissible in the doubled-margin root domain. -/
public theorem sec3_1_tree_admissible_proved (Ω : Set Plane) (c : Plane) (ℓ₀ : ℝ)
    (A : ℕ) (hA : 2 ≤ A) (hroot : RootSquare Ω c ℓ₀)
    (j : ℕ) (i : Idx) (hi : i ∈ levelIdx A j) :
    cellSide A ℓ₀ j ≤ 1 ∧
      closedBall (cellCenter A c ℓ₀ j i) (diskRatio * cellSide A ℓ₀ j) ⊆ Ω := by
  have hA0 : 0 < A := by omega
  exact ⟨(cellSide_le hA0 hroot.1 j).trans hroot.2.1, cell_admissible hA0 hroot hi⟩

end YauNodal

end
