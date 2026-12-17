-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Proofs.Cells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

namespace YauNodal

open MeasureTheory Metric Finset

/-!
## The excursions that can pay for a high terminal cell

On a high terminal path pick the first high node after which the path
stays above the low threshold. It is either the root or a post-root
entry. The criterion for entering depends only on ancestors, so the
post-root family is independent of the choice of terminal path.
-/

private def isEntry (A : ℕ) (N : Node → ℝ) (L H : ℝ) (Q : Node) : Prop :=
  H < N Q ∧ ∀ j < Q.1, H < N (j, ancFrom A Q.1 j Q.2) →
    ∃ m, j < m ∧ m < Q.1 ∧ N (m, ancFrom A Q.1 m Q.2) ≤ L

private theorem entry_parent {A : ℕ} {N : Node → ℝ} {L H : ℝ} {Q : Node}
    (hQ : isEntry A N L H Q) (hpos : 1 ≤ Q.1) : N (parent A Q) ≤ H := by
  by_contra! h
  obtain ⟨m, hm, hm', _⟩ := hQ.2 (Q.1-1) (by omega) h
  omega

private theorem first_persistent {A d : ℕ} (i : Idx) (N : Node → ℝ) {L H : ℝ}
    (hLH : L < H) (h : H < N (d, i)) :
    ∃ j ≤ d, isEntry A N L H (j, ancFrom A d j i) ∧
      ∀ m ∈ Icc j d, L < N (m, ancFrom A d m i) := by
  classical
  let good (j : ℕ) := j ≤ d ∧ H < N (j, ancFrom A d j i) ∧
    ∀ m ∈ Icc j d, L < N (m, ancFrom A d m i)
  have hex : ∃ j, good j := by
    refine ⟨d, le_rfl, by simpa using h, ?_⟩
    intro m hm
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hm
    simpa [le_antisymm h₂ h₁] using hLH.trans h
  let j := Nat.find hex
  obtain ⟨hjd, hjhi, hjlo⟩ := Nat.find_spec hex
  refine ⟨j, hjd, ⟨hjhi, ?_⟩, hjlo⟩
  change ∀ a < j, H < N (a, ancFrom A j a (ancFrom A d j i)) →
    ∃ m, a < m ∧ m < j ∧ N (m, ancFrom A j m (ancFrom A d j i)) ≤ L
  intro a haj ha
  rw [anc_trans haj.le hjd] at ha
  by_contra! hnone
  apply Nat.find_min hex haj
  refine ⟨haj.le.trans hjd, ha, ?_⟩
  intro m hm
  obtain ⟨ham, hmd⟩ := mem_Icc.mp hm
  rcases ham.eq_or_lt with rfl | ham'
  · exact hLH.trans ha
  rcases lt_or_ge m j with hmj | hjm
  · have hgood := hnone m ham' hmj
    rwa [anc_trans hmj.le hjd] at hgood
  · exact hjlo m (mem_Icc.mpr ⟨hjm,hmd⟩)

private theorem stop_at_bottom {A j d : ℕ} {k s L : ℝ} {u : Plane → ℝ}
    {i : Idx} {c : Plane}
    (persist : ∀ m ∈ Icc j d, L < nodeFreq A k u c s (m, ancFrom A d m i)) :
    stopDepth A k u c s L j d i = d := by
  classical
  unfold stopDepth
  apply le_antisymm
  · exact min'_le _ d (mem_insert_self _ _)
  · apply le_min'
    intro m hm
    rcases mem_insert.mp hm with rfl | hm
    · exact le_rfl
    · obtain ⟨hm', hmlo⟩ := mem_filter.mp hm
      exact ((persist m hm').not_ge hmlo).elim

/-- Every terminal cell with high index has a path reaching the last level
from the root or from one of the entries. This is a cover, so the nonnegative
costs can be summed without requiring a disjoint partition. -/
public theorem entries_cover {A d : ℕ} (hA : 0 < A)
    (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ) {L H : ℝ} (hLH : L < H) :
    ∃ F : Finset Node, EntryFamily A k u c s L H d F ∧
      ∀ i ∈ levelIdx A d, H < nodeFreq A k u c s (d, i) →
        ∃ Q ∈ insert ((0,0) : Node) F, ancFrom A d Q.1 i = Q.2 ∧
          stopDepth A k u c s L Q.1 d i = d := by
  classical
  let N := nodeFreq A k u c s
  let nodes : Finset Node := (Icc 1 d).biUnion fun j =>
    (levelIdx A j).image (fun i => (j,i))
  let F := nodes.filter (isEntry A N L H)
  have mem (Q : Node) : Q ∈ F ↔
      (1 ≤ Q.1 ∧ Q.1 ≤ d ∧ Q.2 ∈ levelIdx A Q.1) ∧ isEntry A N L H Q := by
    unfold F
    rw [mem_filter]
    apply and_congr_left
    intro _
    constructor
    · intro hn
      obtain ⟨j, hj, hi⟩ := mem_biUnion.mp hn
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hi
      exact ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2, hi'⟩
    · rintro ⟨h1,h2,h3⟩
      exact mem_biUnion.mpr ⟨Q.1, mem_Icc.mpr ⟨h1,h2⟩, mem_image.mpr ⟨Q.2,h3,rfl⟩⟩
  refine ⟨F, ⟨fun Q h => ((mem Q).mp h).1, ?_, ?_⟩, ?_⟩
  · intro Q h
    obtain ⟨hnode,hentry⟩ := (mem Q).mp h
    exact ⟨entry_parent hentry hnode.1, hentry.1⟩
  · intro Q hQ P hP hqp hanc
    apply ((mem P).mp hP).2.2 Q.1 hqp
    rw [hanc]
    exact ((mem Q).mp hQ).2.1
  · intro i hi hhigh
    obtain ⟨j,hjd,hentry,hstays⟩ := first_persistent (A := A) i N hLH hhigh
    refine ⟨(j,ancFrom A d j i), ?_, rfl, stop_at_bottom hstays⟩
    by_cases hj : j = 0
    · simp [hj, anc_zero hi]
    · exact mem_insert_of_mem ((mem _).mpr
        ⟨⟨Nat.one_le_iff_ne_zero.mpr hj, hjd, anc_mem_level hA hi hjd⟩,hentry⟩)

end YauNodal

end
