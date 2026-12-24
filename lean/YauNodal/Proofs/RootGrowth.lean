-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- The proofs in this file are adapted from OAI/Analysis/NodalLength/Excursions.lean,
-- TerminalGrid.lean and PlaneLength.lean (https://github.com/openai/math, Apache License 2.0).
module

public import OAI.Analysis.NodalLength.PlaneLength

/-!
# Mean terminal growth and nodal length with an arbitrary growth at the root

The source bounds the mean growth of the terminal squares when the growth of the root is at most
a fixed constant. Here the growth `N₀` of the root is arbitrary and the bound is `C (1 + N₀)`:
if `N₀ > H`, the root itself is an entry, its excursion costs `C (1 + N₀)`, and all other entries
have a parent with growth at most `H`, as in the source.

* `terminal_mean_root`: the sum over the terminal squares, for any root.
* `terminal_growth_linear`: the mean of the terminal growth is at most `C (1 + N₀)`.
* `square_grid_length`: from the mean growth to the length in the closed unit square.
* `square_length_linear`: length in the closed unit square at most `B (K + K N₀)`.
-/

@[expose] public section


noncomputable section

namespace YauNodal.Bridge

open Set Filter Metric MeasureTheory
open OAI OAI.SharpNodal OAI.SharpNodal.Profiles OAI.SharpNodal.Grid
open scoped BigOperators Classical ENNReal

/-- `Σ_x N(x) ≤ H |Q₀| + Σ_Q Σ_{x active for Q} N(x)`, the sum over the entries `Q`. -/
theorem terminal_sum_split {A : ℕ} (hA : 0 < A) (root : Cell) (N : Cell → ℝ) {L H : ℝ}
    (hLH : L ≤ H) (hH : 0 ≤ H) (hN : ∀ x ∈ root.points A, 0 ≤ N (atLevel A 0 x)) :
    (∑ x ∈ root.points A, N (atLevel A 0 x)) ≤
      H * (root.points A).card + ∑ Q ∈ entries A (fullTree A root) N L H,
        ∑ x ∈ activeSet A (fullTree A root) N L Q, N (atLevel A 0 x) := by
  have hsub : ∀ Q ∈ entries A (fullTree A root) N L H,
      activeSet A (fullTree A root) N L Q ⊆ root.points A := fun Q hQ =>
    (Finset.filter_subset _ _).trans ((mem_fullTree hA).mp (entries_subset _ _ _ _ _ hQ)).2
  have hpoint : ∀ x ∈ root.points A, N (atLevel A 0 x) ≤
      H + ∑ Q ∈ entries A (fullTree A root) N L H,
        if x ∈ activeSet A (fullTree A root) N L Q then N (atLevel A 0 x) else 0 := by
    intro x hx
    have hnon : ∀ Q : Cell, 0 ≤
        (if x ∈ activeSet A (fullTree A root) N L Q then N (atLevel A 0 x) else 0) := by
      intro Q
      split_ifs
      · exact hN x hx
      · exact le_rfl
    by_cases ht : N (atLevel A 0 x) ≤ H
    · exact ht.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun Q _ => hnon Q))
    · obtain ⟨Q, hQ, hxQ⟩ := terminal_has_active_entry hA root N hLH hx (lt_of_not_ge ht)
      have hsingle := Finset.single_le_sum (s := entries A (fullTree A root) N L H)
        (fun P _ => hnon P) hQ
      rw [ite_eq_left hxQ] at hsingle
      exact hsingle.trans (le_add_of_nonneg_left hH)
  refine (Finset.sum_le_sum hpoint).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub Q hQ h, h⟩⟩

/-- `entry_witness` of the source for an entry below the root, with no bound on the root. -/
theorem entry_witness_below {A M : ℕ} {Cp a₀ L H : ℝ} (hA : 2 ≤ A)
    (hpersist : ∀ (D : UnitWave Cp a₀) (i : GridIndex A) (depth : ℕ),
      a₀ ≤ D.K / (A : ℝ) ^ depth → D.growth 0 ≤ H →
      H < massExcess (centeredMass 0 D.U (gridCenter A i) (1000 * (A : ℝ)⁻¹))
        (centeredMass 0 D.U (gridCenter A i) (A : ℝ)⁻¹) / (D.K * (A : ℝ)⁻¹) →
      depth ≤ M ∨ PersistentSquare A L D depth M)
    (t : ℝ) (U : Plane → ℝ) (K : ℝ) (root : Cell) (hbottom : a₀ ≤ K * t)
    (hW : ∀ Q ∈ fullTree A root, ∃ E : ScaledWave Cp a₀,
      E.U = U ∘ cellMap A t Q ∧ E.K = K * cellScale A t Q)
    (Q : Cell) (hQ : Q ∈ entries A (fullTree A root) (gridGrowth A t U K) L H)
    (hlt : Q.level < root.level) :
    ∃ Y : Finset Point, Y ⊆ Q.near A (5 * A) ∧
      (Q.points A).card ≤ (2 * A ^ (2 * M)) * Y.card ∧
      ∀ x ∈ Y, (Q.smallerAt A (entries A (fullTree A root) (gridGrowth A t U K) L H) x).card ≤
        M + 1 := by
  have hAp : 0 < A := by omega
  have hAr : (0 : ℝ) < A := by exact_mod_cast hAp
  have hQF := entries_subset A (fullTree A root) (gridGrowth A t U K) L H hQ
  have hQhigh := entry_high hQ
  let P := Q.parent A
  have hPF : P ∈ fullTree A root := Cell.parent_mem_fullTree hAp hQF hlt
  have hPlow : gridGrowth A t U K P ≤ H := entry_parent_low hQ hPF rfl (Q.subset_parent hAp)
  obtain ⟨D, hDU, hDK⟩ := hW P hPF
  have hbot : a₀ ≤ D.K / (A : ℝ) ^ P.level := by
    rw [hDK, cellScale]
    have he : K * (t * (A : ℝ) ^ P.level) / (A : ℝ) ^ P.level = K * t := by field_simp
    rwa [he]
  have hDlow : D.growth 0 ≤ H := by
    simpa only [UnitWave.growth_zero, hDU, hDK, gridGrowth] using hPlow
  have hDhigh : H < massExcess
      (centeredMass 0 D.U (gridCenter A (cellDigit hAp Q)) (1000 * (A : ℝ)⁻¹))
      (centeredMass 0 D.U (gridCenter A (cellDigit hAp Q)) (A : ℝ)⁻¹) / (D.K * (A : ℝ)⁻¹) := by
    rw [hDU, hDK, ← gridGrowth_child hAp t U K Q]
    exact hQhigh
  rcases hpersist D.toUnitWave (cellDigit hAp Q) P.level hbot hDlow hDhigh with hshallow | hp
  · refine ⟨Q.points A, square_subset_neighborhood _ _ _, ?_, ?_⟩
    · have hpow : 1 ≤ A ^ (2 * M) := one_le_pow₀ (by omega)
      nlinarith
    · intro x _
      exact (Q.smallerAt_card_le hAp _ x).trans (by dsimp only [P, Cell.parent] at hshallow; omega)
  · rcases hp with ⟨m, _hm2, hmM, hmd, p, hy, _hr, E, hEU, hEK, _hs, hprob⟩
    let n := P.level - m
    let S : Cell := ⟨n, offsetPos A m P.pos p⟩
    have hP : (Cell.mk (n + m) P.pos) = P := Cell.ext (Nat.sub_add_cancel hmd) rfl
    have hmap : cellMap A t S = cellMap A t P ∘
        rescaleMap (extendedGridCenter (((A : ℝ)⁻¹) ^ m) p) (((A : ℝ)⁻¹) ^ m) := by
      have hh := cellMap_offset hAp t n m P.pos p
      rwa [hP] at hh
    have hscale : cellScale A t S = cellScale A t P * ((A : ℝ)⁻¹) ^ m := by
      have hh := cellScale_offset hAp t n m P.pos p
      rwa [hP] at hh
    have hEUg : E.U = U ∘ cellMap A t S := by rw [hEU, hDU, hmap]; rfl
    have hEKg : E.K = K * cellScale A t S := by rw [hEK, hDK, hscale]; ring
    let Y := goodWordPoints A n S.pos (HighWavePath A L n E)
    have hY : Y ⊆ S.points A := goodWordPoints_subset A n S.pos (HighWavePath A L n E)
    have hSc : (S.points A).card ≤ 2 * Y.card := goodWordPoints_card hAp n S.pos _ hprob
    have hcomp := side_card_comparison (by omega : 1 ≤ A) (Q := Q) (P := P) (S := S) rfl
      (show S.level + m = P.level from Nat.sub_add_cancel hmd) hmM
    refine ⟨Y, ?_, ?_, ?_⟩
    · have hh := offset_points_near (by omega : 1 ≤ A) n m P.pos p hy
      rw [hP] at hh
      exact hY.trans (hh.trans (Q.parent_near hAp))
    · calc
        (Q.points A).card ≤ A ^ (2 * M) * (S.points A).card := hcomp
        _ ≤ A ^ (2 * M) * (2 * Y.card) := Nat.mul_le_mul_left _ hSc
        _ = (2 * A ^ (2 * M)) * Y.card := by ring
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hgood := HighWavePath.raw (Finset.mem_filter.mp hw).2
      rw [hEUg, hEKg, pathHigh_grid hAp] at hgood
      have hh := smaller_entries_high_suffix hAp (fullTree A root) (gridGrowth A t U K) L H Q n
        (wordPoint A n S.pos w) (fun R _ => hgood R)
      exact hh.trans (by dsimp only [n, P, Cell.parent] at hmd ⊢; omega)

/-- `terminal_mean_grid` of the source for a root of any growth: the root adds one excursion. -/
theorem terminal_mean_root {A M : ℕ} {Cp a₀ C₀ C₁ L H : ℝ} (hA : 2 ≤ A)
    (ha₀ : 0 < a₀) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hL : 0 ≤ L) (hLH : L ≤ H)
    (hrule : DescentRule A Cp a₀ C₀ C₁ L)
    (hpersist : ∀ (D : UnitWave Cp a₀) (i : GridIndex A) (depth : ℕ),
      a₀ ≤ D.K / (A : ℝ) ^ depth → D.growth 0 ≤ H →
      H < massExcess (centeredMass 0 D.U (gridCenter A i) (1000 * (A : ℝ)⁻¹))
        (centeredMass 0 D.U (gridCenter A i) (A : ℝ)⁻¹) / (D.K * (A : ℝ)⁻¹) →
      depth ≤ M ∨ PersistentSquare A L D depth M)
    (t : ℝ) (U : Plane → ℝ) (K : ℝ) (root : Cell) (hbottom : a₀ ≤ K * t)
    (hW : ∀ Q ∈ fullTree A root, ∃ E : ScaledWave Cp a₀,
      E.U = U ∘ cellMap A t Q ∧ E.K = K * cellScale A t Q) :
    (∑ x ∈ root.points A, gridGrowth A t U K (atLevel A 0 x)) ≤
      (H + excursionCostConstant C₀ C₁ a₀ * (entryBound A C₀ C₁ L a₀ H + 1) *
          packingConstant (5 * A) (2 * A ^ (2 * M)) (M + 1) +
        excursionCostConstant C₀ C₁ a₀ * (gridGrowth A t U K root + 1)) *
        (root.points A).card := by
  have hAp : 0 < A := by omega
  have hH : 0 ≤ H := hL.trans hLH
  have hcost := excursionCostConstant_nonneg hC₀ hC₁ ha₀
  have hB := entryBound_nonneg A hC₀ hC₁ hL ha₀ hH
  set N := gridGrowth A t U K with hNdef
  set F := entries A (fullTree A root) N L H with hF
  set C := excursionCostConstant C₀ C₁ a₀ * (entryBound A C₀ C₁ L a₀ H + 1) with hCdef
  have hC : 0 ≤ C := mul_nonneg hcost (by linarith)
  have hrootF : root ∈ fullTree A root := (mem_fullTree hAp).mpr ⟨le_rfl, subset_rfl⟩
  have hgrow : ∀ Q ∈ fullTree A root, 0 ≤ N Q := by
    intro Q hQ
    obtain ⟨E, hEU, hEK⟩ := hW Q hQ
    have hh := E.toUnitWave.growth_nonneg ha₀ 0
    simpa only [UnitWave.growth_zero, hEU, hEK, gridGrowth, hNdef] using hh
  have hN : ∀ x ∈ root.points A, 0 ≤ N (atLevel A 0 x) := fun x hx =>
    hgrow _ (atLevel_mem_fullTree hAp hx (Nat.zero_le _))
  have hlevel : ∀ Q ∈ F.erase root, Q.level < root.level := by
    intro Q hQ
    obtain ⟨hne, hQE⟩ := Finset.mem_erase.mp hQ
    have hQF := (mem_fullTree hAp).mp (entries_subset _ _ _ _ _ hQE)
    refine lt_of_le_of_ne hQF.1 fun he => hne ?_
    obtain ⟨x, hx⟩ := Finset.card_pos.mp
      (by rw [Cell.card_points]; exact pow_pos (Q.side_pos hAp) 2)
    exact Cell.equal_level_eq_of_intersection hAp he hx (hQF.2 hx)
  have hlocal : ∀ Q ∈ F.erase root,
      (∑ x ∈ activeSet A (fullTree A root) N L Q, N (atLevel A 0 x)) ≤ C * (Q.points A).card := by
    intro Q hQ
    have hQE := Finset.mem_of_mem_erase hQ
    have hQF := entries_subset _ _ _ _ _ hQE
    obtain ⟨E, hEU, hEK⟩ := hW Q hQF
    have hPF := Cell.parent_mem_fullTree hAp hQF (hlevel Q hQ)
    obtain ⟨D, hDU, hDK⟩ := hW (Q.parent A) hPF
    have hPlow := entry_parent_low hQE hPF rfl (Q.subset_parent hAp)
    have hentry := entry_growth_grid hA ha₀ hC₀ hC₁ hL hrule t U K Q D hDU hDK hPlow hbottom
    have hs := active_grid_sum hA ha₀ hC₀ hC₁ hrule t U K hQF E hEU hEK hbottom
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add hentry le_rfl) hcost) (Nat.cast_nonneg _))
  have hwit : ∀ Q : Cell, ∃ Y : Finset Point, Q ∈ F.erase root →
      Y ⊆ Q.near A (5 * A) ∧ (Q.points A).card ≤ (2 * A ^ (2 * M)) * Y.card ∧
        ∀ x ∈ Y, (Q.smallerAt A (F.erase root) x).card ≤ M + 1 := by
    intro Q
    by_cases hQ : Q ∈ F.erase root
    · obtain ⟨Y, hY1, hY2, hY3⟩ := entry_witness_below hA hpersist t U K root hbottom hW Q
        (Finset.mem_of_mem_erase hQ) (hlevel Q hQ)
      refine ⟨Y, fun _ => ⟨hY1, hY2, fun x hx => (Finset.card_le_card ?_).trans (hY3 x hx)⟩⟩
      exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    · exact ⟨∅, fun h => (hQ h).elim⟩
  choose Y hY using hwit
  have hpack := nearby_witness_packing hA (F.erase root) root Y
    (fun Q hQ => (mem_fullTree hAp).mp
      (entries_subset _ _ _ _ _ (Finset.mem_of_mem_erase hQ)))
    (fun Q hQ => (hY Q hQ).1) (fun Q hQ => (hY Q hQ).2.1) (fun Q hQ => (hY Q hQ).2.2)
  have hpack' : (∑ Q ∈ F.erase root, ((Q.points A).card : ℝ)) ≤
      (packingConstant (5 * A) (2 * A ^ (2 * M)) (M + 1) : ℝ) * (root.points A).card := by
    exact_mod_cast hpack
  have hbelow : (∑ Q ∈ F.erase root,
      ∑ x ∈ activeSet A (fullTree A root) N L Q, N (atLevel A 0 x)) ≤
      C * ((packingConstant (5 * A) (2 * A ^ (2 * M)) (M + 1) : ℝ) * (root.points A).card) := by
    refine (Finset.sum_le_sum hlocal).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hpack' hC
  have hrootTerm : (∑ Q ∈ F, ∑ x ∈ activeSet A (fullTree A root) N L Q, N (atLevel A 0 x)) ≤
      excursionCostConstant C₀ C₁ a₀ * (N root + 1) * (root.points A).card +
        ∑ Q ∈ F.erase root, ∑ x ∈ activeSet A (fullTree A root) N L Q, N (atLevel A 0 x) := by
    by_cases hr : root ∈ F
    · rw [← Finset.add_sum_erase F _ hr]
      obtain ⟨E, hEU, hEK⟩ := hW root hrootF
      exact add_le_add (active_grid_sum hA ha₀ hC₀ hC₁ hrule t U K hrootF E hEU hEK hbottom) le_rfl
    · rw [Finset.erase_eq_of_notMem hr]
      have hr0 := hgrow root hrootF
      exact le_add_of_nonneg_left (by positivity)
  have hsplit := terminal_sum_split hAp root N hLH hH hN
  calc
    _ ≤ H * (root.points A).card + (excursionCostConstant C₀ C₁ a₀ * (N root + 1) *
        (root.points A).card + C * ((packingConstant (5 * A) (2 * A ^ (2 * M)) (M + 1) : ℝ) *
          (root.points A).card)) :=
      hsplit.trans (add_le_add le_rfl (hrootTerm.trans (add_le_add le_rfl hbelow)))
    _ = _ := by ring

/-- `uniform_terminal_growth` of the source without a bound on the growth `N₀` of the root: the
mean growth of the terminal squares is at most `C (1 + N₀)`. -/
theorem terminal_growth_linear : ∃ A : ℕ, 10000 < A ∧
    ∀ Cp : ℝ, 0 ≤ Cp → ∀ a₀ : ℝ, 0 < a₀ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ScaledWave Cp a₀) (n : ℕ), a₀ ≤ D.K / (A : ℝ) ^ n →
      (𝔼 w : GridWord A n, pathGrowth A n D.U D.K w) ≤ C * (1 + D.growth 0) := by
  obtain ⟨A, hA, C₁, hC₁, hdescent⟩ := actual_descent_rule
  refine ⟨A, hA, ?_⟩
  intro Cp hCp a₀ ha₀
  obtain ⟨C₀, L, hC₀, hL, hdescent⟩ := hdescent Cp hCp
  have hC₀' : 0 ≤ C₀ := by linarith
  have hrule := hdescent a₀ ha₀
  obtain ⟨H, hH, M, hpersist⟩ :=
    uniform_persistence_alternative hCp ha₀ hC₀' hC₁.le hL.le hA hrule L
  have hLH : L ≤ H := (le_max_right 1 L).trans hH.le
  have hH0 : 0 ≤ H := hL.le.trans hLH
  have hcost := excursionCostConstant_nonneg hC₀' hC₁.le ha₀
  have hB := entryBound_nonneg A hC₀' hC₁.le hL.le ha₀ hH0
  set S := H + excursionCostConstant C₀ C₁ a₀ * (entryBound A C₀ C₁ L a₀ H + 1) *
    packingConstant (5 * A) (2 * A ^ (2 * M)) (M + 1) with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨S + excursionCostConstant C₀ C₁ a₀, by positivity, ?_⟩
  intro D n hbottom
  have hAp : 0 < A := by omega
  let t : ℝ := ((A : ℝ) ^ n)⁻¹
  let root : Cell := ⟨n, 0⟩
  have hscale : cellScale A t root = 1 := cellScale_root hAp n
  have hmap : cellMap A t root = id := cellMap_root hAp n
  have hDU : D.U = D.U ∘ cellMap A t root := by rw [hmap]; rfl
  have hDK : D.K = D.K * cellScale A t root := by rw [hscale, mul_one]
  have hbottom' : a₀ ≤ D.K * t := by simpa only [t, div_eq_mul_inv] using hbottom
  have hgroot : gridGrowth A t D.U D.K root = D.growth 0 := by
    rw [gridGrowth, ← hDU, ← hDK, ← UnitWave.growth_zero]
  have hwaves := aligned_waves (by omega : 2 ≤ A) ha₀ hL.le hrule t D.U D.K root D hDU hDK hbottom'
  have hsum := terminal_mean_root (by omega : 2 ≤ A) ha₀ hC₀' hC₁.le hL.le hLH hrule hpersist
    t D.U D.K root hbottom' hwaves
  rw [hgroot, ← hS] at hsum
  have hg := D.toUnitWave.growth_nonneg ha₀ 0
  have hpath (w : GridWord A n) : pathGrowth A n D.U D.K w =
      gridGrowth A t D.U D.K (atLevel A 0 (wordPoint A n 0 w)) := by
    have hh := pathGrowth_grid hAp t D.U D.K n 0 w
    rw [← hDU, ← hDK] at hh
    exact hh
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [hpath]
  rw [sum_wordPoint A n 0 (fun x => gridGrowth A t D.U D.K (atLevel A 0 x)), gridWord_card]
  have hcard : (0 : ℝ) < ((A ^ n) ^ 2 : ℕ) := by exact_mod_cast pow_pos (pow_pos hAp n) 2
  apply (div_le_iff₀ hcard).mpr
  have hrc : ((root.points A).card : ℝ) = ((A ^ n) ^ 2 : ℕ) := by
    simp only [root, Cell.card_points, Cell.side]
  rw [hrc] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ hcard.le)
  nlinarith [mul_nonneg hS0 hg]

/-- The disks of radius `1/N` about the centers of the `N × N` grid cover the closed unit
square. -/
theorem grid_square_cover {N : ℕ} (hN : 0 < N) {x : Plane} (hx : ∀ j, |x j| ≤ 1 / 2) :
    ∃ p : GridIndex N, x ∈ ball (gridCenter N p) (N : ℝ)⁻¹ := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord : ∀ j : Fin 2, ∃ m : Fin N, |(N : ℝ) * (x j + 1 / 2) - (m : ℝ) - 1 / 2| ≤ 1 / 2 := by
    intro j
    have hl := (abs_le.mp (hx j)).1
    have hu := (abs_le.mp (hx j)).2
    have h0 : 0 ≤ (N : ℝ) * (x j + 1 / 2) := mul_nonneg hNr.le (by linarith)
    by_cases hlt : (N : ℝ) * (x j + 1 / 2) < N
    · refine ⟨⟨⌊(N : ℝ) * (x j + 1 / 2)⌋₊, (Nat.floor_lt h0).mpr hlt⟩, ?_⟩
      have h1 := Nat.floor_le h0
      have h2 := Nat.lt_floor_add_one ((N : ℝ) * (x j + 1 / 2))
      dsimp only
      rw [abs_le]
      constructor <;> linarith
    · have heq : (N : ℝ) * (x j + 1 / 2) = N :=
        le_antisymm (by nlinarith) (not_lt.mp hlt)
      refine ⟨⟨N - 1, by omega⟩, ?_⟩
      dsimp only
      rw [heq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, abs_le]
      constructor <;> linarith
  choose p hp using hcoord
  refine ⟨p, ?_⟩
  have hd (j : Fin 2) : |(x - gridCenter N p) j| ≤ (N : ℝ)⁻¹ / 2 := by
    change |x j - (((p j : ℝ) + 1 / 2) / (N : ℝ) - 1 / 2)| ≤ (N : ℝ)⁻¹ / 2
    have he : x j - (((p j : ℝ) + 1 / 2) / (N : ℝ) - 1 / 2) =
        ((N : ℝ) * (x j + 1 / 2) - (p j : ℝ) - 1 / 2) / (N : ℝ) := by field_simp; ring
    rw [he, abs_div, abs_of_pos hNr]
    apply (div_le_div_of_nonneg_right (hp j) hNr.le).trans_eq
    ring
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hd 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hd 1) 2
  rw [sq_abs] at h0 h1
  have hn := EuclideanSpace.real_norm_sq_eq (x - gridCenter N p)
  rw [Fin.sum_univ_two] at hn
  rw [mem_ball, dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) (inv_nonneg.mpr hNr.le)).mp
  have hs : ‖x - gridCenter N p‖ ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 / 2 := by nlinarith only [h0, h1, hn]
  exact hs.trans_lt (by nlinarith only [sq_pos_of_pos (inv_pos.mpr hNr)])

theorem word_square_cover {A : ℕ} (hA : 0 < A) (n : ℕ) {x : Plane} (hx : ∀ j, |x j| ≤ 1 / 2) :
    ∃ w : GridWord A n, x ∈ ball (wordCenter A n w) ((A : ℝ) ^ n)⁻¹ := by
  obtain ⟨p, hp⟩ := grid_square_cover (pow_pos hA n) hx
  obtain ⟨w, rfl⟩ := wordIndex_surjective A n p
  exact ⟨w, by simpa only [wordCenter, Nat.cast_pow] using hp⟩

/-- `terminal_grid_length` of the source on the closed unit square. -/
theorem square_grid_length {A : ℕ} (hA : 10000 < A) {Cp a₀ L δ C : ℝ}
    (ha₀ : 0 < a₀) (hL : 0 ≤ L)
    (hlen : ∀ {Cp a₀ : ℝ} (D : UnitWave Cp a₀), D.K ^ 2 * Cp ≤ δ →
      Measure.hausdorffMeasure 1 {x | x ∈ ball (0 : Plane) 1 ∧ D.U x = 0} ≤
        ENNReal.ofReal (L * (1 + D.excess 0)))
    (D : ScaledWave Cp a₀) (n : ℕ)
    (hbottom : a₀ ≤ D.K / (A : ℝ) ^ n) (hsmall : (D.K / (A : ℝ) ^ n) ^ 2 * Cp ≤ δ)
    (hmean : (𝔼 w : GridWord A n, pathGrowth A n D.U D.K w) ≤ C)
    (hmass : ∀ y r, 0 < r → ball y r ⊆ ball (0 : Plane) 1000 → centeredMass 0 D.U y r ≠ 0) :
    Measure.hausdorffMeasure 1 {x : Plane | (∀ j, |x j| ≤ 1 / 2) ∧ D.U x = 0} ≤
      ENNReal.ofReal (L * (a₀⁻¹ + C) * D.K) := by
  have hAp : 0 < A := by omega
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  let N : ℝ := (A : ℝ) ^ n
  let r : ℝ := N⁻¹
  have hN : 0 < N := pow_pos (by positivity) _
  have hN1 : 1 ≤ N := one_le_pow₀ hAr
  have hr : 0 < r := inv_pos.mpr hN
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hK : 0 < D.K := ha₀.trans_le D.frequency_lower
  have hmargin (w : GridWord A n) : ‖wordCenter A n w‖ + 1000 * r ≤ 1000 := word_margin hA n w
  have hmaps (w : GridWord A n) : ball (wordCenter A n w) (1000 * r) ⊆ ball (0 : Plane) 1000 := by
    intro x hx
    have hn : ‖x‖ ≤ ‖x - wordCenter A n w‖ + ‖wordCenter A n w‖ := by
      simpa using norm_add_le (x - wordCenter A n w) (wordCenter A n w)
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    linarith [hmargin w]
  have hin (w : GridWord A n) : centeredMass 0 D.U (wordCenter A n w) r ≠ 0 :=
    hmass _ _ hr ((ball_subset_ball (by linarith)).trans (hmaps w))
  have hout (w : GridWord A n) : centeredMass 0 D.U (wordCenter A n w) (1000 * r) ≠ ⊤ := by
    apply ne_top_of_le_ne_top D.outer_finite
    rw [← plainMass_center, ← plainMass_center]
    exact plainMass_mono _ (hmaps w)
  have hbot : a₀ ≤ D.K * r := by simpa only [r, N, div_eq_mul_inv] using hbottom
  let E (w : GridWord A n) := D.rebase (wordCenter A n w) r hr hr1 (hmargin w) hbot (hin w) (hout w)
  have hexc (w : GridWord A n) : (E w).excess 0 = (D.K * r) * pathGrowth A n D.U D.K w := by
    have hp : pathGrowth A n D.U D.K w = (E w).growth 0 := by
      rw [pathGrowth_rescale hAp, UnitWave.growth_zero]
      simp only [E, ScaledWave.rebase, r, N, div_eq_mul_inv]
    rw [hp, UnitWave.growth]
    exact (mul_div_cancel₀ _ (mul_ne_zero hK.ne' hr.ne')).symm
  have hg (w : GridWord A n) : 0 ≤ pathGrowth A n D.U D.K w := by
    have hh := (E w).excess_nonneg 0
    rw [hexc] at hh
    exact nonneg_of_mul_nonneg_right hh (mul_pos hK hr)
  have hpiece (w : GridWord A n) :
      Measure.hausdorffMeasure 1 {x | x ∈ ball (wordCenter A n w) r ∧ D.U x = 0} ≤
      ENNReal.ofReal (r * L * (1 + D.K * r * pathGrowth A n D.U D.K w)) := by
    have hl := hlen (E w).toUnitWave
      (by simpa only [E, ScaledWave.rebase, div_eq_mul_inv, r, N] using hsmall)
    rw [hexc] at hl
    have hLip := (rescaleMap_lipschitz (wordCenter A n w) hr.le).hausdorffMeasure_image_le
      (d := 1) (by norm_num) {x | x ∈ ball (0 : Plane) 1 ∧ (E w).U x = 0}
    rw [ENNReal.rpow_one] at hLip
    change _ ≤ ENNReal.ofReal r * _ at hLip
    apply (measure_mono (localized_zero_image (U := D.U) (wordCenter A n w) hr)).trans
      (hLip.trans _)
    apply (mul_le_mul' le_rfl hl).trans
    rw [← ENNReal.ofReal_mul hr.le]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by ring)
  have hcover : {x : Plane | (∀ j, |x j| ≤ 1 / 2) ∧ D.U x = 0} ⊆
      ⋃ w : GridWord A n, {x | x ∈ ball (wordCenter A n w) r ∧ D.U x = 0} := by
    intro x hx
    obtain ⟨w, hw⟩ := word_square_cover hAp n hx.1
    exact mem_iUnion.mpr ⟨w, hw, hx.2⟩
  apply (measure_mono hcover).trans (measure_iUnion_fintype_le _ _ |>.trans
    ((Finset.sum_le_sum (fun w _ => hpiece w)).trans _))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => by have := hg w; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : (Fintype.card (GridWord A n) : ℝ) = N ^ 2 := by rw [gridWord_card]; simp [N]
  have hsum : (∑ w : GridWord A n, pathGrowth A n D.U D.K w) ≤ N ^ 2 * C := by
    rw [Fintype.expect_eq_sum_div_card, hcard] at hmean
    exact ((div_le_iff₀ (sq_pos_of_pos hN)).mp hmean).trans_eq (mul_comm _ _)
  have hNbound : N ≤ D.K / a₀ := by
    apply (le_div_iff₀ ha₀).mpr
    exact (mul_comm N a₀).trans_le ((le_div_iff₀ hN).mp hbottom)
  calc
    _ = r * L * (N ^ 2 + D.K * r * ∑ w : GridWord A n, pathGrowth A n D.U D.K w) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard, ← Finset.mul_sum]
      simp only [mul_one]
    _ ≤ r * L * (N ^ 2 + D.K * r * (N ^ 2 * C)) := by gcongr
    _ = L * (N + D.K * C) := by dsimp [r]; field_simp
    _ ≤ L * (D.K / a₀ + D.K * C) := by gcongr
    _ = L * (a₀⁻¹ + C) * D.K := by ring

/-- `uniform_plane_length` of the source on the closed unit square and with any growth at the
root: the zero set has length at most `B (K + E)`, where `E = K N₀` is the logarithmic growth. -/
theorem square_length_linear {Cp T : ℝ} (hCp : 0 ≤ Cp) (hT : 0 < T) :
    ∃ a₀ B : ℝ, 0 < a₀ ∧ a₀ ≤ T ∧ 0 ≤ B ∧ ∀ D : ScaledWave Cp a₀,
      (∀ y r, 0 < r → ball y r ⊆ ball (0 : Plane) 1000 → centeredMass 0 D.U y r ≠ 0) →
      Measure.hausdorffMeasure 1 {x : Plane | (∀ j, |x j| ≤ 1 / 2) ∧ D.U x = 0} ≤
        ENNReal.ofReal (B * (D.K + D.excess 0)) := by
  obtain ⟨δ, L, hδ, hL, hlen⟩ := unit_wave_length
  obtain ⟨A, hA, hmean⟩ := terminal_growth_linear
  have hAr : (1 : ℝ) < A := by exact_mod_cast (show 1 < A by omega)
  have hAp : 0 < (A : ℝ) := by linarith
  let a₀ := min T (min 1 (δ / ((A : ℝ) ^ 2 * (Cp + 1))))
  have ha₀ : 0 < a₀ := lt_min hT (lt_min (by norm_num) (by positivity))
  have haT : a₀ ≤ T := min_le_left _ _
  have ha1 : a₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have had : a₀ ≤ δ / ((A : ℝ) ^ 2 * (Cp + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : ((A : ℝ) * a₀) ^ 2 * Cp ≤ δ := by
    have hd := (le_div_iff₀ (by positivity : 0 < (A : ℝ) ^ 2 * (Cp + 1))).mp had
    have ha2 : a₀ ^ 2 ≤ a₀ := by nlinarith
    calc
      _ = (A : ℝ) ^ 2 * a₀ ^ 2 * Cp := by ring
      _ ≤ (A : ℝ) ^ 2 * a₀ * (Cp + 1) := by gcongr; linarith
      _ ≤ δ := by nlinarith only [hd]
  obtain ⟨C, hC, hCb⟩ := hmean Cp hCp a₀ ha₀
  refine ⟨a₀, L * (a₀⁻¹ + C), ha₀, haT, by positivity, ?_⟩
  intro D hmass
  have hK : 0 < D.K := ha₀.trans_le D.frequency_lower
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div ha₀).mpr D.frequency_lower) hAr
  have hpow : 0 < (A : ℝ) ^ n := pow_pos hAp _
  have hbottom : a₀ ≤ D.K / (A : ℝ) ^ n := by
    apply (le_div_iff₀ hpow).mpr
    have hh := (le_div_iff₀ ha₀).mp hn
    nlinarith only [hh]
  have hupper : D.K / (A : ℝ) ^ n < (A : ℝ) * a₀ := by
    apply (div_lt_iff₀ hpow).mpr
    have hh := (div_lt_iff₀ ha₀).mp hn'
    rw [pow_succ] at hh
    nlinarith only [hh]
  have hterminal : (D.K / (A : ℝ) ^ n) ^ 2 * Cp ≤ δ :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_pos hK hpow).le hupper.le 2) hCp).trans hsmall
  refine (square_grid_length hA ha₀ hL.le hlen D n hbottom hterminal (hCb D n hbottom)
    hmass).trans (ENNReal.ofReal_le_ofReal ?_)
  have hE := D.toUnitWave.excess_nonneg 0
  have hKg : D.K * D.growth 0 = D.excess 0 := by
    rw [UnitWave.growth]
    exact mul_div_cancel₀ _ hK.ne'
  calc
    L * (a₀⁻¹ + C * (1 + D.growth 0)) * D.K =
        L * (a₀⁻¹ * D.K + C * (D.K + D.K * D.growth 0)) := by ring
    _ = L * (a₀⁻¹ * D.K + C * (D.K + D.excess 0)) := by rw [hKg]
    _ ≤ L * (a₀⁻¹ * (D.K + D.excess 0) + C * (D.K + D.excess 0)) := by
      have : 0 ≤ a₀⁻¹ := (inv_pos.mpr ha₀).le
      gcongr
      linarith
    _ = L * (a₀⁻¹ + C) * (D.K + D.excess 0) := by ring

end YauNodal.Bridge
