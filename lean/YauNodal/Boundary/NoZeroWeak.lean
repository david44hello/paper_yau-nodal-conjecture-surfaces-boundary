-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroBasic

/-!
# The weak form of the equation on the half plane, for Lemma 4.5
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

/-- The open half plane. -/
def half : Set E2 := {z | 0 < z 1}

theorem measurableSet_half : MeasurableSet half :=
  measurableSet_lt measurable_const (measurable_pi_apply 1)

theorem isOpen_half : IsOpen half := isOpen_lt continuous_const (continuous_apply 1)

theorem half_subset : half ⊆ {z | 0 ≤ z 1} := fun z hz => le_of_lt (show 0 < z 1 from hz)

/-- The integral over the half plane as an integral over pairs. -/
theorem integral_half (f : E2 → ℝ) (S : Set E2) :
    ∫ z in S, f z = ∫ p in {p : ℝ × ℝ | ![p.1, p.2] ∈ S}, f ![p.1, p.2] := by
  have h := ((volume_preserving_finTwoArrow ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) f S
  rw [← h]
  rfl

theorem integrableOn_pair (f : E2 → ℝ) (S : Set E2) :
    IntegrableOn f S ↔ IntegrableOn (fun p : ℝ × ℝ => f ![p.1, p.2]) {p | ![p.1, p.2] ∈ S} := by
  have h := ((volume_preserving_finTwoArrow ℝ).symm _).integrableOn_comp_preimage
    (MeasurableEquiv.measurableEmbedding _) (f := f) (s := S)
  rw [← h]
  rfl

theorem hasFDerivAt_pair {P : E2 → ℝ} {g : E2} {p : ℝ × ℝ}
    (h : HasFDerivAt P (lin g) ![p.1, p.2]) :
    HasFDerivAt (fun p : ℝ × ℝ => P ![p.1, p.2])
      ((lin g).comp ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm : ℝ × ℝ →L[ℝ] E2)) p := by
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (![p.1, p.2] : E2))
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm : ℝ × ℝ →L[ℝ] E2) p :=
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm : ℝ × ℝ →L[ℝ] E2).hasFDerivAt
  exact h.comp p h2

/-- Divergence theorem on the half plane. -/
theorem half_divergence {P Q : E2 → ℝ} {P' Q' : E2 → E2} {r : ℝ} (hr : 0 < r)
    (cP : ContinuousOn P {z | 0 ≤ z 1}) (cQ : ContinuousOn Q {z | 0 ≤ z 1})
    (dP : ∀ z, 0 < z 1 → HasFDerivAt P (lin (P' z)) z)
    (dQ : ∀ z, 0 < z 1 → HasFDerivAt Q (lin (Q' z)) z)
    (zP : ∀ z, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → P z = 0)
    (zQ : ∀ z, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → Q z = 0)
    (hi : IntegrableOn (fun z => P' z 0 + Q' z 1) half) :
    ∫ z in half, (P' z 0 + Q' z 1) = - ∫ x, Q ![x, 0] := by
  set r' := r + 1 with hr'
  have hv : ∀ {p : ℝ × ℝ}, ![p.1, p.2] ∈ {z : E2 | 0 ≤ z 1} ↔ 0 ≤ p.2 := by intro p; simp
  -- the divergence vanishes outside
  have zero' : ∀ {F : E2 → ℝ} {F' : E2 → E2}, (∀ z, 0 < z 1 → HasFDerivAt F (lin (F' z)) z) →
      (∀ z, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → F z = 0) →
      ∀ z, 0 < z 1 → (r < |z 0| ∨ r < z 1) → ∀ i, F' z i = 0 := by
    intro F F' dF zF z hz h i
    have hopen : IsOpen {w : E2 | 0 < w 1 ∧ (r < |w 0| ∨ r < w 1)} := by
      refine isOpen_half.inter (IsOpen.union ?_ ?_)
      · exact isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 0))
      · exact isOpen_lt continuous_const (continuous_apply 1)
    have hev : F =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds ⟨hz, h⟩] with w hw
      exact zF w hw.1.le (hw.2.imp le_of_lt le_of_lt)
    have h0 : HasFDerivAt F (0 : E2 →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
    have := (dF z hz).unique h0
    rw [← lin_single (F' z) i, this]; rfl
  have hab : ((-r', 0) : ℝ × ℝ) ≤ (r', r') := ⟨by simp only; linarith, by simp only; linarith⟩
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun p : ℝ × ℝ => P ![p.1, p.2]) (fun p : ℝ × ℝ => Q ![p.1, p.2])
    (fun p => (lin (P' ![p.1, p.2])).comp
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm : ℝ × ℝ →L[ℝ] E2))
    (fun p => (lin (Q' ![p.1, p.2])).comp
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm : ℝ × ℝ →L[ℝ] E2)) (-r', 0) (r', r') hab
  have e0 : ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm : ℝ × ℝ →L[ℝ] E2) (1, 0) =
      Pi.single 0 1 := by ext i; fin_cases i <;> simp
  have e1 : ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm : ℝ × ℝ →L[ℝ] E2) (0, 1) =
      Pi.single 1 1 := by ext i; fin_cases i <;> simp
  simp only [ContinuousLinearMap.comp_apply, e0, e1, lin_single] at hdiv
  -- the integral over the half plane
  have hset : {p : ℝ × ℝ | (![p.1, p.2] : E2) ∈ half} = {p : ℝ × ℝ | 0 < p.2} := by
    ext p; simp [half]
  have hmeas : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have hae : (Ioc (-r') r' ×ˢ Ioc 0 r' : Set (ℝ × ℝ)) =ᵐ[volume] Icc (-r', 0) (r', r') := by
    rw [← Icc_prod_Icc, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc
  have hsub : (Ioc (-r') r' ×ˢ Ioc 0 r' : Set (ℝ × ℝ)) ⊆ {p : ℝ × ℝ | 0 < p.2} :=
    fun p hp => hp.2.1
  have hzero : ∀ p ∈ {p : ℝ × ℝ | 0 < p.2} \ (Ioc (-r') r' ×ˢ Ioc 0 r' : Set (ℝ × ℝ)),
      P' ![p.1, p.2] 0 + Q' ![p.1, p.2] 1 = 0 := by
    rintro ⟨x, s⟩ ⟨hs, hn⟩
    have hs' : 0 < s := hs
    have hout : r < |(![x, s] : E2) 0| ∨ r < (![x, s] : E2) 1 := by
      by_contra hcon
      push Not at hcon
      have h1 : |x| ≤ r := by simpa using hcon.1
      have h2 : s ≤ r := by simpa using hcon.2
      have h3 := abs_le.1 h1
      exact hn ⟨⟨by simp only; linarith [h3.1], by simp only; linarith [h3.2]⟩,
        ⟨hs', by simp only; linarith⟩⟩
    have hpos : 0 < (![x, s] : E2) 1 := by simpa using hs'
    simp only [zero' dP zP _ hpos hout, zero' dQ zQ _ hpos hout, add_zero]
  have hInt : ∫ z in half, (P' z 0 + Q' z 1) =
      ∫ p in Icc ((-r', 0) : ℝ × ℝ) (r', r'), (P' ![p.1, p.2] 0 + Q' ![p.1, p.2] 1) := by
    rw [integral_half, hset, ← setIntegral_congr_set hae]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsub hzero).symm ▸ rfl
  have hcont : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : E2)) := continuous_vec
  have hmaps : MapsTo (fun p : ℝ × ℝ => (![p.1, p.2] : E2)) (Icc (-r', 0) (r', r'))
      {z : E2 | 0 ≤ z 1} := fun p hp => by simpa using hp.1.2
  rw [hInt, hdiv]
  · have b1 : ∀ x : ℝ, Q ![x, r'] = 0 := fun x =>
      zQ _ (by simp; linarith) (Or.inr (by simp; linarith))
    have b2 : ∀ y ∈ uIcc (0 : ℝ) r', P ![r', y] = 0 := fun y hy => by
      rw [uIcc_of_le (by linarith)] at hy
      exact zP _ (by simpa using hy.1) (Or.inl (by
        simp only [cons_val_zero]; rw [abs_of_pos (by linarith)]; linarith))
    have b3 : ∀ y ∈ uIcc (0 : ℝ) r', P ![-r', y] = 0 := fun y hy => by
      rw [uIcc_of_le (by linarith)] at hy
      exact zP _ (by simpa using hy.1) (Or.inl (by
        simp only [cons_val_zero]; rw [abs_neg, abs_of_pos (by linarith)]; linarith))
    rw [intervalIntegral.integral_congr b2, intervalIntegral.integral_congr b3]
    simp only [b1, intervalIntegral.integral_zero, zero_sub, add_zero, sub_zero]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    refine zQ _ (by simp) (Or.inl ?_)
    simp only [cons_val_zero]
    by_contra hcon
    push Not at hcon
    have h3 := abs_lt.1 hcon
    exact hx ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · exact cP.comp hcont.continuousOn hmaps
  · exact cQ.comp hcont.continuousOn hmaps
  · intro p hp
    exact hasFDerivAt_pair (dP _ (by simpa using hp.2.1))
  · intro p hp
    exact hasFDerivAt_pair (dQ _ (by simpa using hp.2.1))
  · rw [← integrableOn_congr_set_ae hae]
    exact ((integrableOn_pair _ _).1 hi).mono_set (by rw [hset]; exact hsub)

/-- Functions that vanish off a rectangle and are continuous up to `s = 0` are integrable. -/
theorem integrableOn_half {u : E2 → ℝ} {r : ℝ} (cu : ContinuousOn u {z | 0 ≤ z 1})
    (zu : ∀ z, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → u z = 0) : IntegrableOn u half := by
  have hK : IsCompact (Icc (![-r, 0] : E2) ![r, r]) := isCompact_Icc
  have hKs : Icc (![-r, 0] : E2) ![r, r] ⊆ {z : E2 | 0 ≤ z 1} := fun z hz => by
    simpa using hz.1 1
  refine ((cu.mono hKs).integrableOn_compact hK).of_forall_sdiff_eq_zero measurableSet_half ?_
  rintro z ⟨hz, hn⟩
  have hz' : 0 < z 1 := hz
  refine zu z hz'.le ?_
  by_contra hcon
  push Not at hcon
  have h3 := abs_lt.1 hcon.1
  refine hn ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith [hcon.2]

theorem integrable_line {u : E2 → ℝ} {r : ℝ} (cu : ContinuousOn u {z | 0 ≤ z 1})
    (zu : ∀ z, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → u z = 0) :
    Integrable (fun x : ℝ => u ![x, 0]) := by
  have hc : Continuous (fun x : ℝ => u ![x, 0]) := by
    rw [← continuousOn_univ]
    refine cu.comp (continuous_vec.comp (continuous_id.prodMk continuous_const)).continuousOn ?_
    intro x _; simp
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) fun x hx => ?_)
  refine zu _ (by simp) (Or.inl ?_)
  simp only [cons_val_zero]
  by_contra hcon
  push Not at hcon
  have h3 := abs_lt.1 hcon
  exact hx ⟨h3.1.le, h3.2.le⟩

/-- A function that is `C¹` up to `s = 0` in a box, with its gradient. -/
structure HalfC1 (R : ℝ) (u : E2 → ℝ) (g : E2 → E2) : Prop where
  cont : ContinuousOn u (box R ∩ {z | 0 ≤ z 1})
  contg : ContinuousOn g (box R ∩ {z | 0 ≤ z 1})
  grad : ∀ z ∈ box R, 0 < z 1 → HasFDerivAt u (lin (g z)) z

/-- A test function on the half plane that vanishes off a rectangle, with its gradient. -/
structure Test (r : ℝ) (φ : E2 → ℝ) (g : E2 → E2) : Prop where
  cont : ContinuousOn φ {z | 0 ≤ z 1}
  contg : ContinuousOn g {z | 0 ≤ z 1}
  grad : ∀ z, 0 < z 1 → HasFDerivAt φ (lin (g z)) z
  zero : ∀ z, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → φ z = 0 ∧ g z = 0

theorem not_mem_box {R : ℝ} {z : E2} (h0 : 0 ≤ z 1) (hz : z ∉ box R) : R ≤ |z 0| ∨ R ≤ z 1 := by
  by_contra hcon
  push Not at hcon
  exact hz ⟨hcon.1, by rw [abs_of_nonneg h0]; exact hcon.2⟩

/-- The product of a function that vanishes off a small rectangle with a function on a box. -/
theorem cont_mul_local {φ F : E2 → ℝ} {r R : ℝ} (hrR : r < R)
    (cφ : ContinuousOn φ {z | 0 ≤ z 1})
    (zφ : ∀ z, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → φ z = 0)
    (cF : ContinuousOn F (box R ∩ {z | 0 ≤ z 1})) :
    ContinuousOn (fun z => φ z * F z) {z | 0 ≤ z 1} := by
  intro z hz
  by_cases hb : z ∈ box R
  · refine (cφ z hz).mul ?_
    refine (cF z ⟨hb, hz⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem (mem_nhdsWithin_of_mem_nhds ((isOpen_box R).mem_nhds hb)) self_mem_nhdsWithin
  · have hopen : IsOpen {w : E2 | r < |w 0| ∨ r < w 1} := by
      refine IsOpen.union ?_ ?_
      · exact isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 0))
      · exact isOpen_lt continuous_const (continuous_apply 1)
    have hmem : z ∈ {w : E2 | r < |w 0| ∨ r < w 1} :=
      (not_mem_box hz hb).imp (lt_of_lt_of_le hrR) (lt_of_lt_of_le hrR)
    have hev : (fun z => φ z * F z) =ᶠ[𝓝[{z | 0 ≤ z 1}] z] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin]
        with w hw hw0
      rw [zφ w hw0 (hw.imp le_of_lt le_of_lt), zero_mul]
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hev ?_
    rw [zφ z hz (hmem.imp le_of_lt le_of_lt), zero_mul]

theorem measurable_dvg2 (F : E2 → E2) : Measurable (dvg2 F) := by
  unfold dvg2
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ F (Pi.single i 1))

namespace Test

variable {r : ℝ} {φ : E2 → ℝ} {g : E2 → E2}

theorem contg_apply (T : Test r φ g) (i : Fin 2) : ContinuousOn (fun z => g z i) {z | 0 ≤ z 1} :=
  continuousOn_pi.1 T.contg i

theorem mono (T : Test r φ g) {r' : ℝ} (h : r ≤ r') : Test r' φ g :=
  ⟨T.cont, T.contg, T.grad, fun z hz h' => T.zero z hz (h'.imp h.trans h.trans)⟩

theorem shift (T : Test r φ g) (h : ℝ) :
    Test (r + |h|) (fun z => φ (z + Pi.single 0 h)) (fun z => g (z + Pi.single 0 h)) := by
  have hc : Continuous fun z : E2 => z + (Pi.single 0 h : E2) := continuous_id.add continuous_const
  have h1 : ∀ z : E2, (z + (Pi.single 0 h : E2)) 1 = z 1 := fun z => by simp
  have h0 : ∀ z : E2, (z + (Pi.single 0 h : E2)) 0 = z 0 + h := fun z => by simp
  have hm : MapsTo (fun z : E2 => z + (Pi.single 0 h : E2)) {z | 0 ≤ z 1} {z | 0 ≤ z 1} :=
    fun z hz => by
      show 0 ≤ (z + (Pi.single 0 h : E2)) 1
      rw [h1]; exact hz
  refine ⟨T.cont.comp hc.continuousOn hm, T.contg.comp hc.continuousOn hm, ?_, ?_⟩
  · intro z hz
    have h2 : 0 < (z + (Pi.single 0 h : E2)) 1 := by rw [h1]; exact hz
    exact (T.grad _ h2).comp z ((hasFDerivAt_id z).add_const (Pi.single 0 h : E2))
  · intro z hz h'
    refine T.zero _ (by rw [h1]; exact hz) ?_
    rw [h1, h0]
    refine h'.imp (fun hh => ?_) (fun hh => ?_)
    · have := abs_sub_abs_le_abs_sub (z 0) (-h)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    · linarith [abs_nonneg h]

theorem sub (T : Test r φ g) {φ' : E2 → ℝ} {g' : E2 → E2} (T' : Test r φ' g') :
    Test r (fun z => φ z - φ' z) (fun z => g z - g' z) := by
  refine ⟨T.cont.sub T'.cont, T.contg.sub T'.contg, ?_, ?_⟩
  · intro z hz
    rw [lin_sub]
    exact (T.grad z hz).sub (T'.grad z hz)
  · intro z hz h
    simp [T.zero z hz h, T'.zero z hz h]

theorem const_mul (T : Test r φ g) (t : ℝ) :
    Test r (fun z => t * φ z) (fun z => t • g z) := by
  refine ⟨continuousOn_const.mul T.cont, T.contg.const_smul t, ?_, ?_⟩
  · intro z hz
    rw [lin_smul]
    exact (T.grad z hz).const_mul t
  · intro z hz h
    simp [T.zero z hz h]

end Test

/-- The gradient of a cutoff function. -/
def dcut (ζ : E2 → ℝ) (z : E2) : E2 := fun i => fderiv ℝ ζ z (Pi.single i 1)

/-- Smooth cutoff functions. -/
theorem exists_cutoff {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ ζ : E2 → ℝ, ContDiff ℝ 1 ζ ∧ (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ z, |z 0| ≤ r₁ → |z 1| ≤ r₁ → ζ z = 1) ∧
      (∀ z, (r₂ ≤ |z 0| ∨ r₂ ≤ |z 1|) → ζ z = 0) ∧
      (∀ z, (r₂ ≤ |z 0| ∨ r₂ ≤ |z 1|) → dcut ζ z = 0) ∧
      ∃ C, 0 < C ∧ ∀ z i, |dcut ζ z i| ≤ C := by
  let b : ContDiffBump (0 : E2) := ⟨r₁, r₂, h1, h12⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  have hz : ∀ z : E2, (r₂ ≤ |z 0| ∨ r₂ ≤ |z 1|) → b z = 0 := by
    intro z h
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right]
    rcases h with h | h
    · exact h.trans (norm_le_pi_norm z 0)
    · exact h.trans (norm_le_pi_norm z 1)
  refine ⟨b, hb, fun z => ⟨b.nonneg, b.le_one⟩, ?_, hz, ?_, ?_⟩
  · intro z h0 h1'
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h1.le]
    intro i
    fin_cases i
    · exact h0
    · exact h1'
  · intro z h
    have hmin : IsLocalMin b z := Eventually.of_forall fun w => by rw [hz z h]; exact b.nonneg
    ext i
    simp [dcut, hmin.fderiv_eq_zero]
  · obtain ⟨C, hC⟩ := (hb.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (b.hasCompactSupport.fderiv (𝕜 := ℝ))
    refine ⟨|C| + 1, by positivity, fun z i => ?_⟩
    have h2 := (fderiv ℝ b z).le_opNorm (Pi.single i 1)
    have h3 : ‖(Pi.single i 1 : E2)‖ = 1 := by rw [Pi.norm_single]; simp
    rw [h3, mul_one, Real.norm_eq_abs] at h2
    exact h2.trans ((hC z).trans ((le_abs_self C).trans (by linarith)))

/-- `ζ² u` is a test function. -/
theorem HalfC1.cutoff {R r : ℝ} {u : E2 → ℝ} {g : E2 → E2} (hu : HalfC1 R u g) (hrR : r < R)
    {ζ : E2 → ℝ} (hζ : ContDiff ℝ 1 ζ) (hz : ∀ z, (r ≤ |z 0| ∨ r ≤ |z 1|) → ζ z = 0) :
    Test r (fun z => ζ z ^ 2 * u z)
      (fun z => (2 * ζ z * u z) • dcut ζ z + ζ z ^ 2 • g z) := by
  have hz' : ∀ z : E2, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → ζ z = 0 := fun z h0 h =>
    hz z (h.imp id fun h => h.trans (le_abs_self _))
  have cζ : Continuous ζ := hζ.continuous
  have cd : ∀ i, Continuous fun z => dcut ζ z i := fun i =>
    (hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsq : ContinuousOn (fun z => ζ z ^ 2) {z : E2 | 0 ≤ z 1} := (cζ.pow 2).continuousOn
  have zsq : ∀ z : E2, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → ζ z ^ 2 = 0 := fun z h0 h => by
    rw [hz' z h0 h]; ring
  refine ⟨cont_mul_local hrR hsq zsq hu.cont, ?_, ?_, ?_⟩
  · refine continuousOn_pi.2 fun i => ?_
    have c1 := cont_mul_local (φ := fun z => 2 * ζ z * dcut ζ z i) hrR
      ((continuous_const.mul cζ).mul (cd i)).continuousOn
      (fun z h0 h => by rw [hz' z h0 h]; ring) hu.cont
    have c2 := cont_mul_local hrR hsq zsq (continuousOn_pi.1 hu.contg i)
    refine (c1.add c2).congr fun z _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro z h0
    have dζ : HasFDerivAt ζ (lin (dcut ζ z)) z := by
      have := ((hζ.differentiable one_ne_zero) z).hasFDerivAt
      rwa [eq_lin (fderiv ℝ ζ z)] at this
    by_cases hb : z ∈ box R
    · have := (dζ.pow 2).mul (hu.grad z hb h0)
      refine this.congr_fderiv ?_
      ext v
      simp [lin_apply]
      ring
    · have hopen : IsOpen {w : E2 | r < |w 0| ∨ r < |w 1|} := by
        refine IsOpen.union ?_ ?_
        · exact isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 0))
        · exact isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 1))
      have hmem : z ∈ {w : E2 | r < |w 0| ∨ r < |w 1|} :=
        (not_mem_box h0.le hb).imp (lt_of_lt_of_le hrR)
          fun h => (lt_of_lt_of_le hrR h).trans_le (le_abs_self _)
      have hev : (fun z => ζ z ^ 2 * u z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        rw [hz w (hw.imp le_of_lt le_of_lt)]; ring
      have h1 : lin ((2 * ζ z * u z) • dcut ζ z + ζ z ^ 2 • g z) = 0 := by
        rw [hz z (hmem.imp le_of_lt le_of_lt)]
        ext v; simp [lin_apply]
      rw [h1]
      exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
  · intro z h0 h
    rw [hz' z h0 h]
    simp

namespace HalfModel

variable {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)

theorem halfC1 : HalfC1 R m.W m.G := ⟨m.cont_W, m.cont_G, fun _ hz h0 => m.hasFDerivAt_W hz h0⟩

theorem flux_test_cont {r : ℝ} (hrR : r < R) {φ : E2 → ℝ} {g : E2 → E2} (T : Test r φ g) :
    ContinuousOn (fun z => g z ⬝ᵥ m.flux z) {z | 0 ≤ z 1} := by
  simp only [dot2]
  have h := fun i => cont_mul_local hrR (T.contg_apply i)
    (fun z h0 h => by rw [(T.zero z h0 h).2]; rfl) (continuousOn_pi.1 m.cont_flux i)
  exact (h 0).add (h 1)

theorem flux_test_integrable {r : ℝ} (hrR : r < R) {φ : E2 → ℝ} {g : E2 → E2} (T : Test r φ g) :
    IntegrableOn (fun z => g z ⬝ᵥ m.flux z) half :=
  integrableOn_half (r := r) (m.flux_test_cont hrR T) fun z h0 h => by
    rw [(T.zero z h0 h).2]; simp

theorem dvg_test_integrable (hlam : 0 ≤ lam) {r : ℝ} (hrR : r < R) {φ : E2 → ℝ} {g : E2 → E2}
    (T : Test r φ g) : IntegrableOn (fun z => φ z * dvg2 m.flux z) half := by
  have zφ : ∀ z, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → φ z = 0 := fun z h0 h => (T.zero z h0 h).1
  have h1 : IntegrableOn (fun z => (C₀ + Lam * m.k ^ 2) * ‖φ z * m.W z‖) half :=
    (integrableOn_half (r := r) (cont_mul_local hrR T.cont zφ m.cont_W)
      fun z h0 h => by rw [zφ z h0 h, zero_mul]).norm.const_mul _
  refine h1.mono' ?_ ?_
  · exact ((T.cont.mono half_subset).aestronglyMeasurable measurableSet_half).mul
      (measurable_dvg2 _).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_half).2 (Eventually.of_forall fun z hz => ?_)
    have hz' : 0 < z 1 := hz
    by_cases hb : z ∈ box R
    · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have := m.abs_dvg_flux hb hz' hlam le_rfl
      nlinarith [abs_nonneg (φ z)]
    · rw [zφ z hz'.le ((not_mem_box hz'.le hb).imp hrR.le.trans hrR.le.trans)]
      simp

/-- The weak form of the equation. -/
theorem weak (hlam : 0 ≤ lam) {r : ℝ} (hr : 0 < r) (hrR : r < R) {φ : E2 → ℝ} {g : E2 → E2}
    (T : Test r φ g) :
    ∫ z in half, (g z ⬝ᵥ m.flux z + φ z * dvg2 m.flux z) =
      - ∫ x, φ ![x, 0] * m.flux ![x, 0] 1 := by
  have zφ : ∀ z, 0 ≤ z 1 → (r ≤ |z 0| ∨ r ≤ z 1) → φ z = 0 := fun z h0 h => (T.zero z h0 h).1
  have cont : ∀ i, ContinuousOn (fun z => φ z * m.flux z i) {z | 0 ≤ z 1} := fun i =>
    cont_mul_local hrR T.cont zφ (continuousOn_pi.1 m.cont_flux i)
  let D : Fin 2 → E2 → E2 := fun i z =>
    m.flux z i • g z + φ z • fun j => fderiv ℝ m.flux z (Pi.single j 1) i
  have deriv : ∀ i z, 0 < z 1 → HasFDerivAt (fun z => φ z * m.flux z i) (lin (D i z)) z := by
    intro i z h0
    by_cases hb : z ∈ box R
    · have h1 := hasFDerivAt_pi'.1 (m.diff_flux hb h0).hasFDerivAt i
      have h2 := (T.grad z h0).mul h1
      refine h2.congr_fderiv ?_
      have h3 := eq_lin ((ContinuousLinearMap.proj i : E2 →L[ℝ] ℝ).comp (fderiv ℝ m.flux z))
      simp only [D]
      rw [h3, lin_add, lin_smul, lin_smul, add_comm]
      rfl
    · have hmem := not_mem_box h0.le hb
      have hopen : IsOpen {w : E2 | 0 < w 1 ∧ (r < |w 0| ∨ r < w 1)} := by
        refine isOpen_half.inter (IsOpen.union ?_ ?_)
        · exact isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 0))
        · exact isOpen_lt continuous_const (continuous_apply 1)
      have hev : (fun z => φ z * m.flux z i) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds
          ⟨h0, hmem.imp (lt_of_lt_of_le hrR) (lt_of_lt_of_le hrR)⟩] with w hw
        rw [zφ w hw.1.le (hw.2.imp le_of_lt le_of_lt), zero_mul]
      have hz0 := T.zero z h0.le (hmem.imp hrR.le.trans hrR.le.trans)
      have h1 : lin (D i z) = 0 := by
        simp only [D]
        rw [hz0.1, hz0.2]
        ext v; simp [lin_apply]
      rw [h1]
      exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
  have hdiv : ∀ z, D 0 z 0 + D 1 z 1 = g z ⬝ᵥ m.flux z + φ z * dvg2 m.flux z := by
    intro z
    simp only [D, dvg2, dot2, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have key := half_divergence (P := fun z => φ z * m.flux z 0) (Q := fun z => φ z * m.flux z 1)
    (P' := D 0) (Q' := D 1) hr (cont 0) (cont 1) (deriv 0) (deriv 1)
    (fun z h0 h => by simp only [zφ z h0 h, zero_mul])
    (fun z h0 h => by simp only [zφ z h0 h, zero_mul]) ?_
  · simpa only [hdiv] using key
  · simp only [hdiv]
    exact (m.flux_test_integrable hrR T).add (m.dvg_test_integrable hlam hrR T)

end HalfModel

end YauNodal.Boundary
