-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Inputs
public import YauNodal.Proofs.Cells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

namespace YauNodal

open MeasureTheory Metric Finset

open scoped ENNReal
open scoped Classical

/-!
## Packing from nearby witnesses

We use a largest-first selection on the *witness sets*. For each selected
square, consider all smaller or equal squares whose witnesses overlap its
witness in positive area. Their concentric half-squares have bounded overlap:
at a common point choose a smallest square, then use the selected witness
at a point shared with the smallest one's witness. All but a bounded number
of the scales are counted by the witness condition at that point.
-/

namespace Packing

private theorem square_preimage (c : Plane) (s : ℝ) :
    square c s = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
      Set.Icc (fun t => c t - s/2) (fun t => c t + s/2) := by
  ext x
  change (∀ t, |x t - c t| ≤ s/2) ↔ (∀ t, c t - s/2 ≤ x t) ∧ (∀ t, x t ≤ c t + s/2)
  constructor
  · intro hx
    constructor <;> intro t <;> linarith [(abs_le.mp (hx t)).1, (abs_le.mp (hx t)).2]
  · rintro ⟨h₁, h₂⟩ t
    exact abs_le.mpr ⟨by linarith [h₁ t], by linarith [h₂ t]⟩

private theorem measurable_square (c : Plane) (s : ℝ) : MeasurableSet (square c s) := by
  rw [square_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin 2)).measurable measurableSet_Icc

private theorem area_square (c : Plane) {s : ℝ} (hs : 0 ≤ s) :
    volume (square c s) = ENNReal.ofReal (s^2) := by
  rw [square_preimage, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [show ∀ t : Fin 2, c t + s / 2 - (c t - s / 2) = s from fun t => by ring,
    Finset.prod_const, card_univ, Fintype.card_fin, ENNReal.ofReal_pow hs]

private theorem overlap_integral {T : Finset Node} (boxes : Node → Set Plane)
    {B : Set Plane} (hm : ∀ P ∈ T, MeasurableSet (boxes P)) (hb : MeasurableSet B)
    (inside : ∀ P ∈ T, boxes P ⊆ B) {K : ℕ}
    (overlap : ∀ x, (T.filter fun P => x ∈ boxes P).card ≤ K) :
    ∑ P ∈ T, volume (boxes P) ≤ K * volume B := by
  let f := fun P => (boxes P).indicator (fun _ => (1 : ℝ≥0∞))
  calc
    _ = ∑ P ∈ T, ∫⁻ x, f P x := by
      exact Finset.sum_congr rfl fun P hP => (lintegral_indicator_one (hm P hP)).symm
    _ = ∫⁻ x, ∑ P ∈ T, f P x :=
      (lintegral_finsetSum T (f := f) (fun P hP => measurable_const.indicator (hm P hP))).symm
    _ ≤ ∫⁻ x, B.indicator (fun _ => (K : ℝ≥0∞)) x := by
      refine lintegral_mono fun x => ?_
      simp only [f, Set.indicator_apply, Finset.sum_boole]
      split
      · exact Nat.cast_le.mpr (overlap x)
      · next hx =>
        have hempty : (T.filter fun P => x ∈ boxes P) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun P hP hmem => hx (inside P hP hmem)
        simp [hempty]
    _ = _ := lintegral_indicator_const hb _

private theorem shared_point {U V : Set Plane} {p : Plane → Prop}
    (h : ¬AEDisjoint volume U V) (hp : ∀ᵐ y ∂volume, y ∈ U → p y) :
    ∃ y ∈ U ∩ V, p y := by
  by_contra! none
  apply h
  exact measure_mono_null (t := {y | ¬(y ∈ U → p y)})
    (fun y hy hc => none y hy (hc hy.1)) (ae_iff.mp hp)

/-- Pick a largest square and discard all witnesses that overlap its witness.
The reduced family consists exactly of the almost-everywhere disjoint ones. -/
private theorem greedy (Y : Node → Set Plane) (w : Node → ℝ) (B : ℝ)
    (F : Finset Node) (pos : ∀ Q ∈ F, volume (Y Q) ≠ 0)
    (bound : ∀ Q ∈ F, ∀ T : Finset Node, T ⊆ F →
      (∀ P ∈ T, Q.1 ≤ P.1 ∧ ¬AEDisjoint volume (Y Q) (Y P)) →
      (∑ P ∈ T, w P) ≤ B * w Q) :
    ∃ S : Finset Node, S ⊆ F ∧
      (∀ Q ∈ S, ∀ P ∈ S, Q ≠ P → AEDisjoint volume (Y Q) (Y P)) ∧
      (∑ P ∈ F, w P) ≤ B * ∑ Q ∈ S, w Q := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp⟩
    obtain ⟨Q,hQ,hmin⟩ := Finset.exists_min_image F Prod.fst hne
    let disj (P : Node) := AEDisjoint volume (Y Q) (Y P)
    have hself : ¬disj Q := by
      intro h
      apply pos Q hQ
      simpa only [Set.inter_self] using (show volume (Y Q ∩ Y Q) = 0 from h)
    have hsub : F.filter disj ⊂ F := by
      refine ⟨Finset.filter_subset _ _, fun h => hself ?_⟩
      exact (mem_filter.mp (h hQ)).2
    obtain ⟨S,hS,hpair,hweight⟩ := ih _ hsub (fun P h => pos P (hsub.1 h))
      (fun P h T hT => bound P (hsub.1 h) T (hT.trans hsub.1))
    have hnot : Q ∉ S := fun h => hself (mem_filter.mp (hS h)).2
    refine ⟨insert Q S, insert_subset hQ (hS.trans hsub.1), ?_, ?_⟩
    · intro X hX Z hZ hxz
      rcases mem_insert.mp hX with hXeq | hXin <;> rcases mem_insert.mp hZ with hZeq | hZin
      · exact (hxz (hXeq.trans hZeq.symm)).elim
      · subst X
        exact (mem_filter.mp (hS hZin)).2
      · subst Z
        exact AEDisjoint.symm (mem_filter.mp (hS hXin)).2
      · exact hpair X hXin Z hZin hxz
    · have hrest := bound Q hQ (F.filter fun P => ¬ disj P) (filter_subset _ _)
        (fun P h => ⟨hmin P (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
      rw [sum_insert hnot, mul_add, add_comm, ← sum_filter_add_sum_filter_not F disj w]
      exact add_le_add hweight hrest

private def core (A : ℕ) (c : Plane) (s : ℝ) (Q : Node) : Set Plane :=
  square (cellCenter A c s Q.1 Q.2) (cellSide A s Q.1 / 2)

/-- The concentric half-squares at a fixed level are genuinely disjoint,
including on the grid lines. -/
private theorem depth_injective {A : ℕ} {s : ℝ} {c x : Plane} {P Q : Node}
    (ha : 0 < A) (hs : 0 < s) (hp : x ∈ core A c s P) (hq : x ∈ core A c s Q)
    (he : P.1 = Q.1) : P = Q := by
  rcases P with ⟨j,i⟩
  rcases Q with ⟨l,k⟩
  change j = l at he
  subst l
  suffices i = k by rw [this]
  funext t
  have ht := cellSide_pos ha hs j
  have h₁ : |x t - (c t - s/2 + ((i t : ℝ)+1/2)*cellSide A s j)| ≤
      cellSide A s j / 2 / 2 := hp t
  have h₂ : |x t - (c t - s/2 + ((k t : ℝ)+1/2)*cellSide A s j)| ≤
      cellSide A s j / 2 / 2 := hq t
  rw [abs_le] at h₁ h₂
  rcases lt_trichotomy (i t) (k t) with h | h | h
  · have hh : (i t : ℝ) + 1 ≤ k t := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hh ht.le]
  · exact h
  · have hh : (k t : ℝ) + 1 ≤ i t := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hh ht.le]

private theorem side_strict {A : ℕ} {s : ℝ} (ha : 2 ≤ A) (hs : 0 < s) :
    StrictAnti (cellSide A s) := by
  intro j d hj
  have ha' : 1 < (A : ℝ) := by exact_mod_cast (show 1 < A from ha)
  exact div_lt_div_of_pos_left hs (by positivity) (pow_lt_pow_right₀ ha' hj)

private theorem side_separation {A a b M : ℕ} {s D : ℝ}
    (ha : 2 ≤ A) (hs : 0 < s) (hM : 2*D+1 ≤ (A : ℝ)^M) (hdepth : a + M ≤ b) :
    (2*D+1)*cellSide A s b ≤ cellSide A s a := by
  have hA : 0 < A := by omega
  have hp : (A : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ (A : ℝ)^M * cellSide A s b :=
      mul_le_mul_of_nonneg_right hM (cellSide_pos hA hs b).le
    _ ≤ (A : ℝ)^M * cellSide A s (a+M) :=
      mul_le_mul_of_nonneg_left ((side_strict ha hs).antitone hdepth) (by positivity)
    _ = _ := by unfold cellSide; rw [pow_add]; field_simp

/-- A point in the dilate of the smallest cell belongs to any square
whose half-square contains the same test point and whose side is sufficiently large. -/
private theorem nearby_mem {A : ℕ} {s D : ℝ} {c x y : Plane} {P R : Node}
    (hp : x ∈ core A c s P) (hr : x ∈ core A c s R)
    (hy : y ∈ square (cellCenter A c s P.1 P.2) (D*cellSide A s P.1))
    (hsep : (2*D+1)*cellSide A s P.1 ≤ cellSide A s R.1) :
    y ∈ nodeSquare A c s R := by
  intro t
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hp t)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hr t)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hy t)
  apply abs_le.mpr
  constructor <;> linarith

private theorem nearby_center {A : ℕ} {s D : ℝ} {c x y : Plane} {P Q : Node}
    (ha : 2 ≤ A) (hs : 0 < s) (hD : 1 ≤ D) (hpq : Q.1 ≤ P.1)
    (hp : x ∈ core A c s P)
    (hy : y ∈ square (cellCenter A c s P.1 P.2) (D*cellSide A s P.1))
    (hz : y ∈ square (cellCenter A c s Q.1 Q.2) (D*cellSide A s Q.1)) :
    x ∈ square (cellCenter A c s Q.1 Q.2) ((2*D+1)*cellSide A s Q.1) := by
  intro t
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hp t)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hy t)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hz t)
  have hle := (side_strict ha hs).antitone hpq
  have hDle := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ D)
  have hnn := cellSide_pos (by omega : 0 < A) hs Q.1
  apply abs_le.mpr
  constructor <;> linarith

private theorem cluster_overlap {A M J : ℕ} {s D : ℝ} {c : Plane} {Q : Node}
    {F T : Finset Node} (ha : 2 ≤ A) (hs : 0 < s)
    (hM : 2*D+1 ≤ (A : ℝ)^M) (ht : T ⊆ F)
    (near : ∀ P ∈ T, Q.1 ≤ P.1 ∧
      ∃ y ∈ square (cellCenter A c s P.1 P.2) (D*cellSide A s P.1),
        (F.filter fun R => cellSide A s R.1 < cellSide A s Q.1 ∧
          y ∈ nodeSquare A c s R).card ≤ J) (x : Plane) :
    (T.filter fun P => x ∈ core A c s P).card ≤ J + M + 2 := by
  let U := T.filter fun P => x ∈ core A c s P
  change U.card ≤ _
  rcases U.eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  obtain ⟨P,hP,deepest⟩ := U.exists_max_image Prod.fst hne
  obtain ⟨hp,hxp⟩ := mem_filter.mp hP
  obtain ⟨_, y, hy, hycount⟩ := near P hp
  let small := F.filter fun R => cellSide A s R.1 < cellSide A s Q.1 ∧
    y ∈ nodeSquare A c s R
  let depths := (small.image Prod.fst) ∪ insert Q.1 (Icc (P.1-M) P.1)
  have inj : Set.InjOn Prod.fst (↑U : Set Node) := by
    intro R hR S hS he
    exact depth_injective (by omega : 0 < A) hs
      (mem_filter.mp hR).2 (mem_filter.mp hS).2 he
  have into : Set.MapsTo Prod.fst (↑U : Set Node) (↑depths : Set ℕ) := by
    intro R hR
    obtain ⟨hr,hxr⟩ := mem_filter.mp hR
    have hd := deepest R hR
    rcases (near R hr).1.eq_or_lt with he | hlt
    · exact mem_union_right _ (mem_insert.mpr (Or.inl he.symm))
    by_cases sep : R.1 + M ≤ P.1
    · have hmem : R ∈ small := mem_filter.mpr ⟨ht hr, side_strict ha hs hlt,
        nearby_mem hxp hxr hy (side_separation ha hs hM sep)⟩
      exact mem_union_left _ (mem_image_of_mem _ hmem)
    · exact mem_union_right _ (mem_insert_of_mem (mem_Icc.mpr ⟨by omega,hd⟩))
  have hcount : small.card ≤ J := hycount
  refine (card_le_card_of_injOn Prod.fst into inj).trans ?_
  unfold depths
  refine (card_union_le _ _).trans ?_
  have hfirst : (small.image Prod.fst).card ≤ J := card_image_le.trans hcount
  have hrest := card_insert_le Q.1 (Icc (P.1-M) P.1)
  rw [Nat.card_Icc] at hrest
  omega

private theorem cluster_area {A M J : ℕ} {s D : ℝ} {c : Plane} {Q : Node}
    {F T : Finset Node} (ha : 2 ≤ A) (hs : 0 < s) (hD : 1 ≤ D)
    (hM : 2*D+1 ≤ (A : ℝ)^M) (ht : T ⊆ F)
    (near : ∀ P ∈ T, Q.1 ≤ P.1 ∧
      ∃ y ∈ square (cellCenter A c s P.1 P.2) (D*cellSide A s P.1),
        y ∈ square (cellCenter A c s Q.1 Q.2) (D*cellSide A s Q.1) ∧
        (F.filter fun R => cellSide A s R.1 < cellSide A s Q.1 ∧
          y ∈ nodeSquare A c s R).card ≤ J) :
    (∑ P ∈ T, cellSide A s P.1 ^ 2) ≤
      (4 * ((J+M+2 : ℕ) : ℝ) * (2*D+1)^2) * cellSide A s Q.1 ^ 2 := by
  have ha0 : 0 < A := by omega
  let B := square (cellCenter A c s Q.1 Q.2) ((2*D+1)*cellSide A s Q.1)
  have inside : ∀ P ∈ T, core A c s P ⊆ B := by
    intro P hP x hx
    obtain ⟨hd,y,hy,hz,_⟩ := near P hP
    exact nearby_center ha hs hD hd hx hy hz
  have count (x : Plane) : (T.filter fun P => x ∈ core A c s P).card ≤ J + M + 2 := by
    apply cluster_overlap (Q := Q) ha hs hM ht _ x
    intro P hP
    obtain ⟨hd,y,hy,_,hc⟩ := near P hP
    exact ⟨hd,y,hy,hc⟩
  have hint := overlap_integral (core A c s) (fun P _ => measurable_square _ _)
    (measurable_square _ _) inside count
  have hnn := cellSide_pos ha0 hs Q.1
  have hD0 : 0 < D := by linarith
  have haSum : (∑ P ∈ T, (cellSide A s P.1/2)^2) ≤
      ((J+M+2 : ℕ) : ℝ) * ((2*D+1)*cellSide A s Q.1)^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    rw [area_square _ (by positivity)] at hint
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hint
    intro P _
    have hp := cellSide_pos ha0 hs P.1
    exact (area_square _ (by positivity : 0 ≤ cellSide A s P.1/2)).symm
  calc
    _ = 4 * ∑ P ∈ T, (cellSide A s P.1/2)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * (((J+M+2 : ℕ) : ℝ) * ((2*D+1)*cellSide A s Q.1)^2) :=
      mul_le_mul_of_nonneg_left haSum (by norm_num)
    _ = _ := by ring

private theorem in_enlarged_root {A : ℕ} {s D : ℝ} {c : Plane} {Q : Node}
    (ha : 0 < A) (hs : 0 < s) (hD : 0 ≤ D) (hQ : Q.2 ∈ levelIdx A Q.1) :
    square (cellCenter A c s Q.1 Q.2) (D * cellSide A s Q.1) ⊆ square c ((D+1)*s) := by
  have hcenter : cellCenter A c s Q.1 Q.2 ∈ square c s := by
    apply cell_subset c ha hs hQ
    intro t
    have ht := cellSide_pos ha hs Q.1
    rw [sub_self, abs_zero]
    positivity
  intro x hx t
  obtain ⟨hl,hu⟩ := abs_le.mp (hx t)
  obtain ⟨hcl,hcu⟩ := abs_le.mp (hcenter t)
  have hside := mul_le_mul_of_nonneg_left (cellSide_le ha hs Q.1) hD
  apply abs_le.mpr
  constructor <;> linarith

private theorem selected_area {A : ℕ} {s D δ : ℝ} {c : Plane} {S : Finset Node}
    {Y : Node → Set Plane} (ha : 0 < A) (hs : 0 < s) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hidx : ∀ Q ∈ S, Q.2 ∈ levelIdx A Q.1)
    (hmeas : ∀ Q ∈ S, MeasurableSet (Y Q))
    (hsub : ∀ Q ∈ S, Y Q ⊆ square (cellCenter A c s Q.1 Q.2) (D * cellSide A s Q.1))
    (hvol : ∀ Q ∈ S, ENNReal.ofReal (δ * cellSide A s Q.1 ^ 2) ≤ volume (Y Q))
    (hpair : ∀ Q ∈ S, ∀ P ∈ S, Q ≠ P → AEDisjoint volume (Y Q) (Y P)) :
    (∑ Q ∈ S, cellSide A s Q.1 ^ 2) ≤ ((D+1)^2 / δ) * s^2 := by
  have hsum : δ * ∑ Q ∈ S, cellSide A s Q.1 ^ 2 ≤ ((D+1)*s)^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    calc
      _ ≤ ∑ Q ∈ S, volume (Y Q) := Finset.sum_le_sum hvol
      _ = volume (⋃ Q ∈ S, Y Q) :=
        (measure_biUnion_finset₀ (fun p hp q hq ne => hpair p hp q hq ne)
          (fun p hp => (hmeas p hp).nullMeasurableSet)).symm
      _ ≤ volume (square c ((D+1)*s)) := measure_mono (Set.iUnion₂_subset fun p hp =>
        (hsub p hp).trans (in_enlarged_root ha hs hD (hidx p hp)))
      _ = _ := area_square _ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith only [hsum]

end Packing

open Packing

/-- Packing from nearby witnesses [Ope26, Lemma 5.4]. A direct proof via
largest-first selection and bounded overlap of concentric half-squares. -/
public theorem ope26_lemma_5_4_proved : Ope26Lemma54 := by
  intro A D δ J ha hD hδ
  have ha0 : 0 < A := by omega
  have ha' : 1 < (A : ℝ) := by exact_mod_cast (show 1 < A from ha)
  have hD0 : 0 < D := by linarith
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (2*D+1) ha'
  let B := 4 * ((J+M+2 : ℕ) : ℝ) * (2*D+1)^2
  refine ⟨B * ((D+1)^2 / δ), ?_⟩
  intro c s F hs idx wit
  unfold HasWitness at wit
  choose! Y hmeas hsub hvol hw using wit
  have pos (Q : Node) (hQ : Q ∈ F) : volume (Y Q) ≠ 0 := by
    have hq := cellSide_pos ha0 hs Q.1
    exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (hvol Q hQ))
  have bound (Q : Node) (hQ : Q ∈ F) (T : Finset Node) (ht : T ⊆ F)
      (over : ∀ P ∈ T, Q.1 ≤ P.1 ∧ ¬AEDisjoint volume (Y Q) (Y P)) :
      (∑ P ∈ T, cellSide A s P.1 ^ 2) ≤ B * cellSide A s Q.1 ^ 2 := by
    apply cluster_area (c := c) (J := J) ha hs hD hM.le ht
    intro P hP
    obtain ⟨hd,hover⟩ := over P hP
    obtain ⟨y,hy,hcount⟩ := shared_point hover (hw Q hQ)
    refine ⟨hd,y,hsub P (ht hP) hy.2,hsub Q hQ hy.1,?_⟩
    have sameCount (p : Node → Prop) (a b : DecidablePred p)
        (h : (@Finset.filter Node p a F).card ≤ J) :
        (@Finset.filter Node p b F).card ≤ J := by
      rwa [Subsingleton.elim b a]
    exact sameCount _ _ _ hcount
  obtain ⟨S, hS, hpair, hweight⟩ :=
    greedy Y (fun Q => cellSide A s Q.1 ^ 2) B F pos bound
  refine hweight.trans ?_
  rw [mul_assoc B ((D+1)^2 / δ)]
  have hB : 0 ≤ B := by unfold B; positivity
  apply mul_le_mul_of_nonneg_left _ hB
  exact selected_area ha0 hs hD0.le hδ (fun Q hQ => idx Q (hS hQ))
      (fun Q hQ => hmeas Q (hS hQ)) (fun Q hQ => hsub Q (hS hQ))
      (fun Q hQ => hvol Q (hS hQ)) hpair

end YauNodal

end
