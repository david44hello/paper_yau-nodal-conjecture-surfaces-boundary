-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.ThreeBall
public import YauNodal.Surface.GlobalAbstract

/-!
# Growth at a fixed scale
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Metric
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

private lemma growth_area_finite (M : Set S) (hM : IsCompact M) :
    letI : MeasurableSpace S := borel S
    letI : BorelSpace S := ⟨rfl⟩
    μH[2] M < ⊤ := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hlocal : ∀ x : S, ∃ r : ℝ, 0 < r ∧ μH[2] (Metric.ball x r) < ⊤ := by
    intro x
    obtain ⟨B⟩ := exists_interiorChart x
    have hAv : volume (Metric.ball (B.e x) B.r) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall (B.e x) B.r).measure_lt_top
    have hcompare :=
      area_compare_plane (B.e.symm : Plane → S) (Metric.ball (B.e x) B.r)
        B.L B.L_one measurableSet_ball hAv
        (fun z hz z' hz' =>
          B.bilip z (Metric.ball_subset_closedBall hz)
            z' (Metric.ball_subset_closedBall hz'))
        (fun _ => (0 : ℝ)) continuousOn_const
        (by
          refine ⟨0, ?_⟩
          intro y hy
          simp)
    refine ⟨B.r / B.L, div_pos B.r_pos (by linarith [B.L_one]), ?_⟩
    exact (measure_mono B.near).trans_lt hcompare.2.1
  choose r hrpos hrfin using hlocal
  obtain ⟨t, ht⟩ :=
    hM.elim_finite_subcover (fun x : S => Metric.ball x (r x))
      (fun _ => Metric.isOpen_ball)
      (by
        intro x hx
        exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrpos x)⟩)
  have hfinite : ∀ t : Finset S,
      μH[2] (⋃ x ∈ t, Metric.ball x (r x)) < ⊤ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hxt ih =>
        have hset :
            (⋃ y ∈ insert x t, Metric.ball y (r y)) =
              Metric.ball x (r x) ∪ ⋃ y ∈ t, Metric.ball y (r y) := by
          ext y
          simp
        rw [hset]
        exact (measure_union_le _ _).trans_lt
          (ENNReal.add_lt_top.mpr ⟨hrfin x, ih⟩)
  exact (measure_mono ht).trans_lt (hfinite t)

private lemma growth_square_integrable {M : Set S} (hM : IsCompact M)
    {u : S → ℝ} (hu : ContinuousOn u M) :
    letI : MeasurableSpace S := borel S
    letI : BorelSpace S := ⟨rfl⟩
    IntegrableOn (fun x => u x ^ 2) M μH[2] := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  letI : IsFiniteMeasure (μH[2].restrict M) :=
    ⟨by simpa using growth_area_finite M hM⟩
  obtain ⟨B, hB⟩ := hM.exists_bound_of_continuousOn (hu.pow 2)
  refine (integrable_const B).mono'
    ((hu.pow 2).aestronglyMeasurable hM.measurableSet) ?_
  filter_upwards [ae_restrict_mem hM.measurableSet] with x hx
  first
  | exact hB x hx
  | exact (hB x hx).le

private lemma growth_mass_nonneg (u : S → ℝ) (A : Set S) :
    0 ≤ areaL2 u A := by
  unfold areaL2
  exact Real.sqrt_nonneg _

private lemma growth_nonzero_near {M : Set S} {u : S → ℝ}
    (hu : ContinuousOn u M) {x : S} (hx : x ∈ M) (hux : u x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ M, dist y x < δ → u y ≠ 0 := by
  have habs : 0 < |u x| := abs_pos.mpr hux
  obtain ⟨δ, hδ, hclose⟩ :=
    (Metric.continuousWithinAt_iff.mp (hu x hx)) (|u x| / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyd hzero
  have hh : dist (u y) (u x) < |u x| / 2 := by
    first
    | exact hclose hy hyd
    | exact hclose y hy hyd
  simp only [Real.dist_eq, hzero, zero_sub, abs_neg] at hh
  linarith

private lemma growth_nonzero_interior {M : Set S} (hM : IsC11Domain M)
    {u : S → ℝ} (hu : ContinuousOn u M) (hne : ∃ x ∈ M, u x ≠ 0) :
    ∃ x ∈ interior M, u x ≠ 0 := by
  classical
  obtain ⟨x, hx, hux⟩ := hne
  by_cases hxi : x ∈ interior M
  · exact ⟨x, hxi, hux⟩
  have hxf : x ∈ frontier M :=
    show x ∈ closure M \ interior M from ⟨subset_closure hx, hxi⟩
  obtain ⟨B, hbase, hcover⟩ :=
    exists_bdryChart M hM (fun _ : S => (0 : ℝ))
      contMDiffOn_const (fun _ : S => (1 : ℝ)) (fun _ : S => (0 : ℝ))
      (by
        refine ⟨0, ?_⟩
        intro y hy z hz
        simp)
      (by
        intro y hy
        norm_num)
      (by
        refine ⟨0, ?_⟩
        intro y hy z hz
        simp)
      x hxf
  obtain ⟨δ, hδ, hδnz⟩ := growth_nonzero_near hu hx hux
  have hK : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  let s : ℝ := min (B.R / 2) (δ / (2 * B.K))
  have hs : 0 < s := by
    dsimp only [s]
    exact lt_min (by linarith [B.R_pos]) (div_pos hδ (by positivity))
  have hsR : s < B.R := by
    have hh : s ≤ B.R / 2 := min_le_left _ _
    linarith [B.R_pos]
  have hKs : B.K * s < δ := by
    have hh : s ≤ δ / (2 * B.K) := min_le_right _ _
    have hh' : s * (2 * B.K) ≤ δ := (le_div_iff₀ (by positivity)).mp hh
    nlinarith
  let z : E2 := ![0, s]
  have hz : z ∈ halfBox B.R := by
    refine ⟨?_, ?_⟩
    · change |z 0| < B.R ∧ |z 1| < B.R
      simpa [z, abs_of_pos hs] using
        (show 0 < B.R ∧ s < B.R from ⟨B.R_pos, hsR⟩)
    · simpa [z] using hs.le
  have hz0 : (0 : E2) ∈ halfBox B.R := by
    simp [halfBox, box, B.R_pos]
  have hzn : ‖z - (0 : E2)‖ ≤ s := by
    rw [sub_zero]
    apply (pi_norm_le_iff_of_nonneg hs.le).2
    intro j
    fin_cases j <;> simp [z, Real.norm_eq_abs, abs_of_pos hs, hs.le]
  have hydist : dist (B.Φ z) x < δ := by
    rw [← hbase]
    exact (B.bilip z hz 0 hz0).1.trans_lt
      ((mul_le_mul_of_nonneg_left hzn hK.le).trans_lt hKs)
  have hyi : B.Φ z ∈ interior M :=
    B.inside z hz (by simpa [z] using hs)
  exact ⟨B.Φ z, hyi, hδnz _ (interior_subset hyi) hydist⟩

private lemma growth_mass_pos {M : Set S} (hM : IsC11Domain M)
    {u : S → ℝ} (hu : ContinuousOn u M) (hne : ∃ x ∈ M, u x ≠ 0) :
    0 < areaL2 u M := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  obtain ⟨x, hxi, hux⟩ := growth_nonzero_interior hM hu hne
  obtain ⟨δ, hδ, hδnz⟩ := growth_nonzero_near hu (interior_subset hxi) hux
  obtain ⟨ε, hε, hεsub⟩ :=
    Metric.isOpen_iff.mp (show IsOpen (interior M) from isOpen_interior) x hxi
  let d : ℝ := min ε δ
  have hd : 0 < d := lt_min hε hδ
  have hBM : Metric.ball x d ⊆ M := by
    intro y hy
    apply interior_subset
    apply hεsub
    exact Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))
  obtain ⟨B⟩ := exists_interiorChart x
  have hL : 0 < B.L := lt_of_lt_of_le zero_lt_one B.L_one
  let a : ℝ := min B.r (d / (2 * B.L))
  have ha : 0 < a := lt_min B.r_pos (div_pos hd (by positivity))
  have har : a ≤ B.r := min_le_left _ _
  have hLa : B.L * a < d := by
    have hh : a ≤ d / (2 * B.L) := min_le_right _ _
    have hh' : a * (2 * B.L) ≤ d := (le_div_iff₀ (by positivity)).mp hh
    nlinarith
  let A : Set Plane := Metric.ball (B.e x) a
  have hA : A ⊆ Metric.closedBall (B.e x) B.r := by
    intro z hz
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans har)
  have hmap : ∀ z ∈ A, B.e.symm z ∈ Metric.ball x d := by
    intro z hz
    have hc := (B.bilip z (hA hz) (B.e x)
      (by
        change dist (B.e x) (B.e x) ≤ B.r
        simpa using B.r_pos.le)).1
    rw [B.e.left_inv B.mem] at hc
    have hnorm : ‖z - B.e x‖ < a := by
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz)
    exact Metric.mem_ball.mpr
      (hc.trans_lt ((mul_lt_mul_of_pos_left hnorm hL).trans hLa))
  have hIM : B.e.symm '' A ⊆ M := by
    rintro y ⟨z, hz, rfl⟩
    exact hBM (hmap z hz)
  have hnonzero : ∀ z ∈ A, u (B.e.symm z) ≠ 0 := by
    intro z hz
    exact hδnz _ (hBM (hmap z hz))
      ((Metric.mem_ball.mp (hmap z hz)).trans_le (min_le_right _ _))
  have hbound : ∃ b : ℝ, ∀ y ∈ B.e.symm '' A, |u y| ≤ b := by
    obtain ⟨b, hb⟩ := hM.isCompact.exists_bound_of_continuousOn hu
    refine ⟨b, ?_⟩
    intro y hy
    first
    | simpa only [Real.norm_eq_abs] using hb y (hIM hy)
    | exact (by
        simpa only [Real.norm_eq_abs] using hb y (hIM hy) :
          |u y| < b).le
  have hAv : volume A < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (B.e x) a).measure_lt_top
  obtain ⟨hImgMeas, hImgFin, hImgInt, hPlaneInt, hPlaneLe, hImgLe⟩ :=
    area_compare_plane (B.e.symm : Plane → S) A B.L B.L_one
      measurableSet_ball hAv
      (fun z hz z' hz' => B.bilip z (hA hz) z' (hA hz'))
      u (hu.mono hIM) hbound
  have hPlanePos : 0 < ∫ z in A, u (B.e.symm z) ^ 2 := by
    apply (integral_pos_iff_support_of_nonneg
      (fun z => sq_nonneg (u (B.e.symm z))) hPlaneInt).2
    have hsupport : A ⊆ Function.support (fun z => u (B.e.symm z) ^ 2) := by
      intro z hz
      change u (B.e.symm z) ^ 2 ≠ 0
      exact pow_ne_zero 2 (hnonzero z hz)
    have hvol : 0 < (volume : Measure Plane) A := by
      dsimp only [A]
      first
      | exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr ha)
      | exact Metric.isOpen_ball.measure_pos (Metric.nonempty_ball.mpr ha)
      | exact measure_ball_pos volume _ ha
    have hvol' : 0 < (volume.restrict A) A := by
      simpa using hvol
    exact hvol'.trans_le (measure_mono hsupport)
  have hImgPos : 0 < ∫ y in B.e.symm '' A, u y ^ 2 ∂μH[2] := by
    by_contra hn
    have hnonpos : (∫ y in B.e.symm '' A, u y ^ 2 ∂μH[2]) ≤ 0 :=
      le_of_not_gt hn
    have hprod := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 4 * B.L ^ 2 by positivity) hnonpos
    linarith
  have hmono :
      (∫ y in B.e.symm '' A, u y ^ 2 ∂μH[2]) ≤
        ∫ y in M, u y ^ 2 ∂μH[2] :=
    integral_mono_measure (Measure.restrict_mono hIM le_rfl)
      (Filter.Eventually.of_forall fun y => sq_nonneg (u y))
      (growth_square_integrable hM.isCompact hu)
  change 0 < Real.sqrt (∫ y in M, u y ^ 2 ∂μH[2])
  exact Real.sqrt_pos.2 (hImgPos.trans_le hmono)

private lemma growth_mass_mono {M : Set S} (hM : IsCompact M)
    {u : S → ℝ} (hu : ContinuousOn u M) {A B : Set S}
    (hAB : A ⊆ B) (hBM : B ⊆ M) :
    areaL2 u A ≤ areaL2 u B := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hInt : IntegrableOn (fun x => u x ^ 2) M μH[2] :=
    growth_square_integrable hM hu
  change Real.sqrt (∫ x in A, u x ^ 2 ∂μH[2]) ≤
    Real.sqrt (∫ x in B, u x ^ 2 ∂μH[2])
  apply Real.sqrt_le_sqrt
  exact integral_mono_measure (Measure.restrict_mono hAB le_rfl)
    (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
    (hInt.mono_set hBM)

private lemma growth_mass_union {M : Set S} (hM : IsCompact M)
    {u : S → ℝ} (hu : ContinuousOn u M) {A B : Set S}
    (hAM : A ⊆ M) (hBM : B ⊆ M) :
    areaL2 u (A ∪ B) ≤ areaL2 u A + areaL2 u B := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  have hInt : IntegrableOn (fun x => u x ^ 2) M μH[2] :=
    growth_square_integrable hM hu
  have hIA : IntegrableOn (fun x => u x ^ 2) A μH[2] :=
    hInt.mono_set hAM
  have hIB : IntegrableOn (fun x => u x ^ 2) B μH[2] :=
    hInt.mono_set hBM
  have hIadd : Integrable (fun x => u x ^ 2)
      (μH[2].restrict A + μH[2].restrict B) := by
    first
    | exact hIA.add_measure hIB
    | exact integrable_add_measure.mpr ⟨hIA, hIB⟩
    | exact (integrable_add_measure (fun x => u x ^ 2)).mpr ⟨hIA, hIB⟩
  let a : ℝ := ∫ x in A, u x ^ 2 ∂μH[2]
  let b : ℝ := ∫ x in B, u x ^ 2 ∂μH[2]
  let c : ℝ := ∫ x in A ∪ B, u x ^ 2 ∂μH[2]
  have ha : 0 ≤ a := integral_nonneg fun x => sq_nonneg (u x)
  have hb : 0 ≤ b := integral_nonneg fun x => sq_nonneg (u x)
  have hc : 0 ≤ c := integral_nonneg fun x => sq_nonneg (u x)
  have hcab : c ≤ a + b := by
    calc
      c ≤ ∫ x, u x ^ 2 ∂(μH[2].restrict A + μH[2].restrict B) :=
        integral_mono_measure (Measure.restrict_union_le A B)
          (Filter.Eventually.of_forall fun x => sq_nonneg (u x)) hIadd
      _ = a + b := integral_add_measure hIA hIB
  change Real.sqrt c ≤ Real.sqrt a + Real.sqrt b
  apply (sq_le_sq₀ (Real.sqrt_nonneg c)
    (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))).mp
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma growth_normalize_three {a b c E q : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b)
    (h : a ≤ E * b ^ q * c ^ (1 - q)) :
    a / c ≤ E * (b / c) ^ q := by
  have hpow : c ^ q * c ^ (1 - q) = c := by
    calc
      c ^ q * c ^ (1 - q) = c ^ (q + (1 - q)) :=
        (Real.rpow_add hc _ _).symm
      _ = c := by
        rw [show q + (1 - q) = 1 by ring, Real.rpow_one]
  have hcn : c ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
  rw [Real.div_rpow hb hc.le]
  apply (div_le_iff₀ hc).2
  calc
    a ≤ E * b ^ q * c ^ (1 - q) := h
    _ = E * (b ^ q / c ^ q) * (c ^ q * c ^ (1 - q)) := by
      field_simp [hcn] <;> ring
    _ = E * (b ^ q / c ^ q) * c := by rw [hpow]

private lemma growth_denormalize {b c t : ℝ} (hc : 0 < c)
    (h : Real.exp (-t) ≤ b / c) :
    c ≤ Real.exp t * b := by
  have hmul := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hc).mp h) (Real.exp_pos t).le
  calc
    c = Real.exp t * (Real.exp (-t) * c) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp t * b := hmul

/-- Growth at a fixed scale: the mass of `u` near any point of `M` is at least `e^{-C(1+√λ)}` times
the whole mass. -/
theorem global_growth (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ), ConstOnBoundaryComponents M α →
      IsEigenfunction M V α σ τ ev u → 0 < areaL2 u M ∧ ∀ x ∈ M,
        areaL2 u M ≤ Real.exp (C * (1 + Real.sqrt (max ev 0))) *
          areaL2 u (Metric.ball x ρ ∩ M) := by
  let ι : Type _ :=
    {d : ℝ × (S → ENNReal) × (S → ℝ) //
      ConstOnBoundaryComponents M d.2.1 ∧
        IsEigenfunction M V d.2.1 σ τ d.1 d.2.2}
  let κ : ι → ℝ := fun i => 1 + Real.sqrt (max i.1.1 0)
  let m : ι → Set S → ℝ := fun i A =>
    areaL2 i.1.2.2 (A ∩ M) / areaL2 i.1.2.2 M
  have hcont (i : ι) : ContinuousOn i.1.2.2 M :=
    i.2.2.contMDiffOn.continuousOn
  have hpos (i : ι) : 0 < areaL2 i.1.2.2 M :=
    growth_mass_pos hM (hcont i) i.2.2.nontrivial
  have hκ : ∀ i, 1 ≤ κ i := by
    intro i
    dsimp only [κ]
    linarith [Real.sqrt_nonneg (max i.1.1 0)]
  have hm_nonneg : ∀ i A, 0 ≤ m i A := by
    intro i A
    exact div_nonneg (growth_mass_nonneg _ _) (hpos i).le
  have hm_one : ∀ i, m i M = 1 := by
    intro i
    change areaL2 i.1.2.2 (M ∩ M) / areaL2 i.1.2.2 M = 1
    rw [inter_self, div_self (ne_of_gt (hpos i))]
  have hm_mono :
      ∀ i A B, A ⊆ B → B ⊆ M → m i A ≤ m i B := by
    intro i A B hAB hBM
    have hAB' : A ∩ M ⊆ B ∩ M := fun x hx => ⟨hAB hx.1, hx.2⟩
    exact div_le_div_of_nonneg_right
      (growth_mass_mono hM.isCompact (hcont i) hAB' inter_subset_right)
      (hpos i).le
  have hm_union :
      ∀ i A B, A ⊆ M → B ⊆ M → m i (A ∪ B) ≤ m i A + m i B := by
    intro i A B hAM hBM
    change
      areaL2 i.1.2.2 ((A ∪ B) ∩ M) / areaL2 i.1.2.2 M ≤
        areaL2 i.1.2.2 (A ∩ M) / areaL2 i.1.2.2 M +
          areaL2 i.1.2.2 (B ∩ M) / areaL2 i.1.2.2 M
    rw [union_inter_distrib_right]
    simpa only [add_div] using
      div_le_div_of_nonneg_right
        (growth_mass_union hM.isCompact (hcont i)
          (show A ∩ M ⊆ M from inter_subset_right)
          (show B ∩ M ⊆ M from inter_subset_right))
        (hpos i).le
  have hthree :
      ∀ x₀ ∈ M, ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ r, 0 < r → ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ ≤ 1 ∧
          ∀ i, ∀ y ∈ M, dist y x₀ < r₀ →
            m i (Metric.ball y r₀ ∩ M) ≤
              Real.exp (C * κ i) * m i (Metric.ball y r ∩ M) ^ ϑ := by
    intro x₀ hx₀
    obtain ⟨r₀, hr₀, hlocal⟩ :=
      three_ball M hM V hV σ τ hσ hσ0 hτ x₀ hx₀
    refine ⟨r₀, hr₀, ?_⟩
    intro r hr
    obtain ⟨C, ϑ, hC, hϑ, hϑ1, hineq⟩ := hlocal r hr
    refine ⟨C, ϑ, hC, hϑ, hϑ1, ?_⟩
    intro i y hy hdist
    have ht := hineq i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 y hy hdist
    simpa only [m, κ, inter_assoc, inter_self] using
      growth_normalize_three (hpos i)
        (growth_mass_nonneg i.1.2.2 (Metric.ball y r ∩ M)) ht
  obtain ⟨C, hC, hglobal⟩ :=
    global_of_three_ball M hM.isCompact hM.isConnected κ hκ m
      hm_nonneg hm_one hm_mono hm_union hthree ρ hρ
  refine ⟨C, hC, ?_⟩
  intro ev α u hα hu
  let i : ι := ⟨(ev, α, u), hα, hu⟩
  refine ⟨hpos i, ?_⟩
  intro x hx
  have hlower :
      Real.exp (-(C * (1 + Real.sqrt (max ev 0)))) ≤
        areaL2 u (Metric.ball x ρ ∩ M) / areaL2 u M := by
    simpa only [m, κ, i, inter_assoc, inter_self] using hglobal i x hx
  exact growth_denormalize (hpos i) hlower

end YauNodal.Surface
