-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Areas under bi-Lipschitz coordinates
-/

@[expose] public section


open MeasureTheory Set

noncomputable section

namespace YauNodal.Surface

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma integrableOn_sq_of_continuousOn_bounded
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s) (hsf : μ s < ⊤)
    {f : X → ℝ} (hf : ContinuousOn f s) {B : ℝ} (hB : ∀ x ∈ s, |f x| ≤ B) :
    IntegrableOn (fun x => f x ^ 2) s μ := by
  haveI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hsf⟩
  refine (integrable_const (B ^ 2)).mono' ((hf.pow 2).aestronglyMeasurable hs) ?_
  exact (ae_restrict_mem hs).mono fun x hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hB x hx
    nlinarith [abs_nonneg (f x), sq_abs (f x)]

private lemma measurable_indicator_of_continuousOn
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : Set X} (hs : MeasurableSet s) {φ : X → ENNReal} (hφ : ContinuousOn φ s) :
    Measurable (s.indicator φ) := by
  intro t ht
  have hφ_cont : Continuous (s.restrict φ) := continuousOn_iff_continuous_restrict.mp hφ
  have h1 : MeasurableSet ((Subtype.val : s → X) '' ((s.restrict φ) ⁻¹' t)) :=
    (MeasurableEmbedding.subtype_coe hs).measurableSet_image' (hφ_cont.measurable ht)
  by_cases h0 : (0 : ENNReal) ∈ t
  · have heq : s.indicator φ ⁻¹' t =
        ((Subtype.val : s → X) '' ((s.restrict φ) ⁻¹' t)) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s
      · have hind : s.indicator φ x = φ x := by simp [hx]
        simp only [mem_preimage, hind, mem_union, mem_image, mem_compl_iff]
        constructor
        · intro hxt
          exact Or.inl ⟨⟨x, hx⟩, hxt, rfl⟩
        · rintro (⟨⟨y, hy⟩, hyt, rfl⟩ | hnot)
          · exact hyt
          · exact absurd hx hnot
      · have hind : s.indicator φ x = 0 := by simp [hx]
        simp only [mem_preimage, hind, mem_union, mem_image, mem_compl_iff]
        exact ⟨fun _ => Or.inr hx, fun _ => h0⟩
    rw [heq]
    exact h1.union hs.compl
  · have heq : s.indicator φ ⁻¹' t =
        (Subtype.val : s → X) '' ((s.restrict φ) ⁻¹' t) := by
      ext x
      by_cases hx : x ∈ s
      · have hind : s.indicator φ x = φ x := by simp [hx]
        simp only [mem_preimage, hind, mem_image]
        constructor
        · intro hxt
          exact ⟨⟨x, hx⟩, hxt, rfl⟩
        · rintro ⟨⟨y, hy⟩, hyt, rfl⟩
          exact hyt
      · have hind : s.indicator φ x = 0 := by simp [hx]
        simp only [mem_preimage, hind, mem_image]
        constructor
        · intro h
          exact absurd h h0
        · rintro ⟨⟨y, hy⟩, _, rfl⟩
          exact absurd hy hx
    rw [heq]
    exact h1

/-- Integrals of `u²` for the two-dimensional Hausdorff measure and in bi-Lipschitz coordinates,
with the maximum norm on the plane. -/
theorem area_compare (Φ : (Fin 2 → ℝ) → S) (A : Set (Fin 2 → ℝ)) (K : ℝ) (hK : 1 ≤ K)
    (hA : MeasurableSet A) (hAv : volume A < ⊤)
    (hΦ : ∀ z ∈ A, ∀ z' ∈ A, dist (Φ z) (Φ z') ≤ K * ‖z - z'‖ ∧ ‖z - z'‖ ≤ K * dist (Φ z) (Φ z'))
    (u : S → ℝ) (hu : ContinuousOn u (Φ '' A)) (hb : ∃ B, ∀ x ∈ Φ '' A, |u x| ≤ B) :
    MeasurableSet (Φ '' A) ∧ μH[2] (Φ '' A) < ⊤ ∧
      IntegrableOn (fun x => u x ^ 2) (Φ '' A) μH[2] ∧ IntegrableOn (fun z => u (Φ z) ^ 2) A ∧
      ∫ z in A, u (Φ z) ^ 2 ≤ K ^ 2 * ∫ x in Φ '' A, u x ^ 2 ∂μH[2] ∧
      ∫ x in Φ '' A, u x ^ 2 ∂μH[2] ≤ K ^ 2 * ∫ z in A, u (Φ z) ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  let Knn : NNReal := Real.toNNReal K
  have hKnn : (Knn : ℝ) = K := Real.coe_toNNReal K hK0
  have hKnn_enn : (Knn : ENNReal) = ENNReal.ofReal K := by
    rw [← hKnn]
    simp
  have hK2 : (Knn : ENNReal) ^ (2 : ℝ) = ENNReal.ofReal (K ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow hK0, hKnn_enn]
  have hμH_vol : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
    simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 2))
  have hΦ_lip : LipschitzOnWith Knn Φ A := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz z' hz'
    rw [hKnn, dist_eq_norm]
    exact (hΦ z hz z' hz').1
  have hΦ_cont : ContinuousOn Φ A := hΦ_lip.continuousOn
  have hΦ_inj : InjOn Φ A := by
    intro z hz z' hz' hEq
    have hle := (hΦ z hz z' hz').2
    rw [hEq, dist_self, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hμH_le : ∀ E ⊆ A, μH[2] (Φ '' E) ≤ ENNReal.ofReal (K ^ 2) * volume E := by
    intro E hE
    have h1 := (hΦ_lip.mono hE).hausdorffMeasure_image_le (d := 2) (by norm_num)
    try rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)] at h1
    rwa [hK2, hμH_vol] at h1
  classical
  let Ψ : S → (Fin 2 → ℝ) := fun x => if hx : x ∈ Φ '' A then hx.choose else 0
  have hΨ_mem : ∀ {x}, (hx : x ∈ Φ '' A) → Ψ x ∈ A := by
    intro x hx
    simp only [Ψ, dif_pos hx]
    exact hx.choose_spec.1
  have hΨ_apply : ∀ {x}, (hx : x ∈ Φ '' A) → Φ (Ψ x) = x := by
    intro x hx
    simp only [Ψ, dif_pos hx]
    exact hx.choose_spec.2
  have hΨ_left : ∀ z ∈ A, Ψ (Φ z) = z := by
    intro z hz
    have hx : Φ z ∈ Φ '' A := ⟨z, hz, rfl⟩
    exact hΦ_inj (hΨ_mem hx) hz (hΨ_apply hx)
  have hΨ_lip : LipschitzOnWith Knn Ψ (Φ '' A) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hle := (hΦ (Ψ x) (hΨ_mem hx) (Ψ y) (hΨ_mem hy)).2
    rw [hΨ_apply hx, hΨ_apply hy] at hle
    rw [hKnn, dist_eq_norm]
    exact hle
  have hvol_le : ∀ E ⊆ A, volume E ≤ ENNReal.ofReal (K ^ 2) * μH[2] (Φ '' E) := by
    intro E hE
    have h1 := (hΨ_lip.mono (image_mono hE)).hausdorffMeasure_image_le (d := 2) (by norm_num)
    try rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have hΨ_img : Ψ '' (Φ '' E) = E := by
      ext z
      constructor
      · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
        rwa [hΨ_left w (hE hw)]
      · intro hz
        exact ⟨Φ z, ⟨z, hz, rfl⟩, hΨ_left z (hE hz)⟩
    rwa [hΨ_img, hK2, hμH_vol] at h1
  have hΦ_meas_img : ∀ E ⊆ A, MeasurableSet E → MeasurableSet (Φ '' E) := fun E hE hEm =>
    hEm.image_of_continuousOn_injOn (hΦ_cont.mono hE) (hΦ_inj.mono hE)
  have hΦA_meas : MeasurableSet (Φ '' A) := hΦ_meas_img A Subset.rfl hA
  have hμH_fin : μH[2] (Φ '' A) < ⊤ :=
    lt_of_le_of_lt (hμH_le A Subset.rfl)
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAv.ne))
  rcases hb with ⟨B, hB⟩
  have hint_S : IntegrableOn (fun x => u x ^ 2) (Φ '' A) μH[2] :=
    integrableOn_sq_of_continuousOn_bounded hΦA_meas hμH_fin hu hB
  have hint_A : IntegrableOn (fun z => u (Φ z) ^ 2) A :=
    integrableOn_sq_of_continuousOn_bounded hA hAv (hu.comp hΦ_cont (mapsTo_image Φ A))
      fun z hz => hB (Φ z) ⟨z, hz, rfl⟩
  let ι : A → (Fin 2 → ℝ) := Subtype.val
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hA
  let Φ_A : A → S := fun z => Φ z
  have hΦ_A_cont : Continuous Φ_A := continuousOn_iff_continuous_restrict.mp hΦ_cont
  have hΦ_A_emb : MeasurableEmbedding Φ_A :=
    { injective := fun z z' h => Subtype.ext (hΦ_inj z.2 z'.2 h)
      measurable := hΦ_A_cont.measurable
      measurableSet_image' := fun t ht => by
        have ht' : MeasurableSet (ι '' t) := hι.measurableSet_image' ht
        have hsub : ι '' t ⊆ A := by
          rintro _ ⟨w, _, rfl⟩
          exact w.2
        have himg : Φ_A '' t = Φ '' (ι '' t) := by
          ext x
          simp [Φ_A, ι]
        rw [himg]
        exact hΦ_meas_img _ hsub ht' }
  let μA : Measure A := Measure.comap ι volume
  let ν₁ : Measure S := μA.map Φ_A
  let ν₂ : Measure S := μH[2].restrict (Φ '' A)
  have hν_eq : ∀ T : Set S, MeasurableSet T →
      ν₁ T = volume (ι '' (Φ_A ⁻¹' T)) ∧ ν₂ T = μH[2] (Φ '' (ι '' (Φ_A ⁻¹' T))) := by
    intro T hT
    have hpre : MeasurableSet (Φ_A ⁻¹' T) := hΦ_A_emb.measurable hT
    have h1 : ν₁ T = volume (ι '' (Φ_A ⁻¹' T)) := by
      rw [Measure.map_apply hΦ_A_emb.measurable hT]
      exact Measure.comap_apply ι Subtype.val_injective (fun s hs => hι.measurableSet_image' hs)
        volume hpre
    have himgT : Φ '' (ι '' (Φ_A ⁻¹' T)) = T ∩ Φ '' A := by
      ext x
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨hw, w.1, w.2, rfl⟩
      · rintro ⟨hxT, z, hz, rfl⟩
        exact ⟨z, ⟨⟨z, hz⟩, hxT, rfl⟩, rfl⟩
    have h2 : ν₂ T = μH[2] (Φ '' (ι '' (Φ_A ⁻¹' T))) := by
      rw [himgT, Measure.restrict_apply hT]
    exact ⟨h1, h2⟩
  have hν₂_le : ν₂ ≤ ENNReal.ofReal (K ^ 2) • ν₁ := by
    rw [Measure.le_iff]
    intro T hT
    rcases hν_eq T hT with ⟨h1, h2⟩
    have hsub : ι '' (Φ_A ⁻¹' T) ⊆ A := by
      rintro _ ⟨w, _, rfl⟩
      exact w.2
    rw [h2, Measure.smul_apply, smul_eq_mul, h1]
    exact hμH_le _ hsub
  have hν₁_le : ν₁ ≤ ENNReal.ofReal (K ^ 2) • ν₂ := by
    rw [Measure.le_iff]
    intro T hT
    rcases hν_eq T hT with ⟨h1, h2⟩
    have hsub : ι '' (Φ_A ⁻¹' T) ⊆ A := by
      rintro _ ⟨w, _, rfl⟩
      exact w.2
    rw [h1, Measure.smul_apply, smul_eq_mul, h2]
    exact hvol_le _ hsub
  have hμA_map : μA.map ι = volume.restrict A := by
    ext s hs
    rw [Measure.map_apply hι.measurable hs, Measure.restrict_apply hs]
    rw [Measure.comap_apply ι Subtype.val_injective (fun t ht => hι.measurableSet_image' ht)
      volume (hι.measurable hs)]
    congr 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.2⟩
    · rintro ⟨hzs, hzA⟩
      exact ⟨⟨z, hzA⟩, hzs, rfl⟩
  let f : S → ENNReal := (Φ '' A).indicator (fun x => ENNReal.ofReal (u x ^ 2))
  have hf_meas : Measurable f :=
    measurable_indicator_of_continuousOn hΦA_meas
      (ENNReal.continuous_ofReal.comp_continuousOn (hu.pow 2))
  let g : (Fin 2 → ℝ) → ENNReal := A.indicator (fun z => ENNReal.ofReal (u (Φ z) ^ 2))
  have hg_meas : Measurable g :=
    measurable_indicator_of_continuousOn hA
      (ENNReal.continuous_ofReal.comp_continuousOn ((hu.comp hΦ_cont (mapsTo_image Φ A)).pow 2))
  have hI_S_eq : ∫⁻ x, f x ∂ν₂ = ∫⁻ x in Φ '' A, ENNReal.ofReal (u x ^ 2) ∂μH[2] := by
    refine lintegral_congr_ae ?_
    exact (ae_restrict_mem hΦA_meas).mono fun x hx => by
      simp [f, indicator_apply, hx]
  have hI_A_eq : ∫⁻ x, f x ∂ν₁ = ∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2) := by
    calc ∫⁻ x, f x ∂ν₁
        = ∫⁻ w : A, f (Φ_A w) ∂μA := lintegral_map hf_meas hΦ_A_emb.measurable
      _ = ∫⁻ w : A, g (ι w) ∂μA := by
          refine lintegral_congr fun w => ?_
          have hwS : Φ_A w ∈ Φ '' A := ⟨w.1, w.2, rfl⟩
          simp [f, g, Φ_A, ι, indicator_apply, hwS, w.2]
      _ = ∫⁻ z, g z ∂(μA.map ι) := (lintegral_map hg_meas hι.measurable).symm
      _ = ∫⁻ z in A, g z := by rw [hμA_map]
      _ = ∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2) := by
          refine lintegral_congr_ae ?_
          exact (ae_restrict_mem hA).mono fun z hz => by
            simp [g, indicator_apply, hz]
  have hlint_1 : ∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2) ≤
      ENNReal.ofReal (K ^ 2) * ∫⁻ x in Φ '' A, ENNReal.ofReal (u x ^ 2) ∂μH[2] := by
    rw [← hI_A_eq, ← hI_S_eq]
    calc ∫⁻ x, f x ∂ν₁
        ≤ ∫⁻ x, f x ∂(ENNReal.ofReal (K ^ 2) • ν₂) := lintegral_mono' hν₁_le le_rfl
      _ = ENNReal.ofReal (K ^ 2) * ∫⁻ x, f x ∂ν₂ := lintegral_smul_measure _ _
  have hlint_2 : ∫⁻ x in Φ '' A, ENNReal.ofReal (u x ^ 2) ∂μH[2] ≤
      ENNReal.ofReal (K ^ 2) * ∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2) := by
    rw [← hI_A_eq, ← hI_S_eq]
    calc ∫⁻ x, f x ∂ν₂
        ≤ ∫⁻ x, f x ∂(ENNReal.ofReal (K ^ 2) • ν₁) := lintegral_mono' hν₂_le le_rfl
      _ = ENNReal.ofReal (K ^ 2) * ∫⁻ x, f x ∂ν₁ := lintegral_smul_measure _ _
  have hI_S_lt : ∫⁻ x in Φ '' A, ENNReal.ofReal (u x ^ 2) ∂μH[2] < ⊤ := by
    calc ∫⁻ x in Φ '' A, ENNReal.ofReal (u x ^ 2) ∂μH[2]
        ≤ ∫⁻ _ in Φ '' A, ENNReal.ofReal (B ^ 2) ∂μH[2] := by
          refine lintegral_mono_ae ?_
          exact (ae_restrict_mem hΦA_meas).mono fun x hx =>
            ENNReal.ofReal_le_ofReal (by
              have := hB x hx
              nlinarith [abs_nonneg (u x), sq_abs (u x)])
      _ = ENNReal.ofReal (B ^ 2) * μH[2] (Φ '' A) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμH_fin.ne)
  have hI_A_lt : ∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2) < ⊤ := by
    calc ∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2)
        ≤ ∫⁻ _ in A, ENNReal.ofReal (B ^ 2) := by
          refine lintegral_mono_ae ?_
          exact (ae_restrict_mem hA).mono fun z hz =>
            ENNReal.ofReal_le_ofReal (by
              have := hB (Φ z) ⟨z, hz, rfl⟩
              nlinarith [abs_nonneg (u (Φ z)), sq_abs (u (Φ z))])
      _ = ENNReal.ofReal (B ^ 2) * volume A := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAv.ne)
  have hboch_S : ∫ x in Φ '' A, u x ^ 2 ∂μH[2] =
      (∫⁻ x in Φ '' A, ENNReal.ofReal (u x ^ 2) ∂μH[2]).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
      ((hu.pow 2).aestronglyMeasurable hΦA_meas)
  have hboch_A : ∫ z in A, u (Φ z) ^ 2 =
      (∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => sq_nonneg (u (Φ z)))
      (((hu.comp hΦ_cont (mapsTo_image Φ A)).pow 2).aestronglyMeasurable hA)
  have hle_1 : ∫ z in A, u (Φ z) ^ 2 ≤ K ^ 2 * ∫ x in Φ '' A, u x ^ 2 ∂μH[2] := by
    rw [hboch_A, hboch_S]
    calc (∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2)).toReal
        ≤ (ENNReal.ofReal (K ^ 2) * ∫⁻ x in Φ '' A, ENNReal.ofReal (u x ^ 2) ∂μH[2]).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_S_lt.ne) hlint_1
      _ = K ^ 2 * (∫⁻ x in Φ '' A, ENNReal.ofReal (u x ^ 2) ∂μH[2]).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg K)]
  have hle_2 : ∫ x in Φ '' A, u x ^ 2 ∂μH[2] ≤ K ^ 2 * ∫ z in A, u (Φ z) ^ 2 := by
    rw [hboch_A, hboch_S]
    calc (∫⁻ x in Φ '' A, ENNReal.ofReal (u x ^ 2) ∂μH[2]).toReal
        ≤ (ENNReal.ofReal (K ^ 2) * ∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_A_lt.ne) hlint_2
      _ = K ^ 2 * (∫⁻ z in A, ENNReal.ofReal (u (Φ z) ^ 2)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg K)]
  exact ⟨hΦA_meas, hμH_fin, hint_S, hint_A, hle_1, hle_2⟩

/-- The same with the Euclidean norm on the plane. -/
theorem area_compare_plane (Φ : EuclideanSpace ℝ (Fin 2) → S) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (K : ℝ) (hK : 1 ≤ K) (hA : MeasurableSet A) (hAv : volume A < ⊤)
    (hΦ : ∀ z ∈ A, ∀ z' ∈ A, dist (Φ z) (Φ z') ≤ K * ‖z - z'‖ ∧ ‖z - z'‖ ≤ K * dist (Φ z) (Φ z'))
    (u : S → ℝ) (hu : ContinuousOn u (Φ '' A)) (hb : ∃ B, ∀ x ∈ Φ '' A, |u x| ≤ B) :
    MeasurableSet (Φ '' A) ∧ μH[2] (Φ '' A) < ⊤ ∧
      IntegrableOn (fun x => u x ^ 2) (Φ '' A) μH[2] ∧ IntegrableOn (fun z => u (Φ z) ^ 2) A ∧
      ∫ z in A, u (Φ z) ^ 2 ≤ 4 * K ^ 2 * ∫ x in Φ '' A, u x ^ 2 ∂μH[2] ∧
      ∫ x in Φ '' A, u x ^ 2 ∂μH[2] ≤ 4 * K ^ 2 * ∫ z in A, u (Φ z) ^ 2 := by
  let e : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have he : MeasurePreserving e volume volume :=
    MeasurePreserving.symm e.symm
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have he_sub : ∀ z z' : Fin 2 → ℝ, e z - e z' = e (z - z') := fun z z' => by
    ext i
    simp [e]
  have hnorm_eq : ∀ w : Fin 2 → ℝ, ‖e w‖ = Real.sqrt (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := fun w => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e]
  have hnorm_le : ∀ w : Fin 2 → ℝ, ‖w‖ ≤ ‖e w‖ := fun w =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg (e w))).mpr (Fin.forall_fin_two.mpr
      ⟨by rw [hnorm_eq]
          exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
            (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w 1‖])),
       by rw [hnorm_eq]
          exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
            (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w 0‖]))⟩)
  have hnorm_ge : ∀ w : Fin 2 → ℝ, ‖e w‖ ≤ 2 * ‖w‖ := fun w => by
    rw [hnorm_eq]
    have h0 : ‖w 0‖ ≤ ‖w‖ := norm_le_pi_norm w 0
    have h1 : ‖w 1‖ ≤ ‖w‖ := norm_le_pi_norm w 1
    have hsq : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
      nlinarith [norm_nonneg (w 0), norm_nonneg (w 1), norm_nonneg w]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  let A' : Set (Fin 2 → ℝ) := e ⁻¹' A
  have hA' : MeasurableSet A' := e.measurable hA
  have hA'v : volume A' < ⊤ := by
    rw [he.measure_preimage_emb e.measurableEmbedding A]
    exact hAv
  have himg : (Φ ∘ e) '' A' = Φ '' A := by
    rw [Set.image_comp, Set.image_preimage_eq A e.surjective]
  have hΦ' : ∀ z ∈ A', ∀ z' ∈ A',
      dist ((Φ ∘ e) z) ((Φ ∘ e) z') ≤ (2 * K) * ‖z - z'‖ ∧
        ‖z - z'‖ ≤ (2 * K) * dist ((Φ ∘ e) z) ((Φ ∘ e) z') := by
    intro z hz z' hz'
    have h12 := hΦ (e z) hz (e z') hz'
    have hsub : e z - e z' = e (z - z') := he_sub z z'
    have hle := hnorm_le (z - z')
    have hge := hnorm_ge (z - z')
    rw [hsub] at h12
    constructor
    · calc dist (Φ (e z)) (Φ (e z'))
          ≤ K * ‖e (z - z')‖ := h12.1
        _ ≤ K * (2 * ‖z - z'‖) := mul_le_mul_of_nonneg_left hge (by linarith)
        _ = (2 * K) * ‖z - z'‖ := by ring
    · calc ‖z - z'‖
          ≤ ‖e (z - z')‖ := hle
        _ ≤ K * dist (Φ (e z)) (Φ (e z')) := h12.2
        _ ≤ (2 * K) * dist (Φ (e z)) (Φ (e z')) :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  rcases area_compare (Φ ∘ e) A' (2 * K) (by linarith) hA' hA'v hΦ' u
      (by rwa [himg]) (by rwa [himg]) with
    ⟨hmeas, hfin, hint_S, _, hle1, hle2⟩
  rw [himg] at hmeas hfin hint_S hle1 hle2
  have hΦ_cont : ContinuousOn Φ A := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    refine ⟨ε / K, div_pos hε (by linarith), fun z' hz' hlt => ?_⟩
    have hK_ne : K ≠ 0 := by linarith
    calc dist (Φ z') (Φ z)
        ≤ K * ‖z' - z‖ := (hΦ z' hz' z hz).1
      _ = K * dist z' z := by rw [← dist_eq_norm]
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hlt (by linarith)
      _ = ε := by field_simp <;> ring
  rcases hb with ⟨B, hB⟩
  have hint_A : IntegrableOn (fun z => u (Φ z) ^ 2) A :=
    integrableOn_sq_of_continuousOn_bounded hA hAv
      (hu.comp hΦ_cont (mapsTo_image Φ A))
      fun z hz => hB (Φ z) ⟨z, hz, rfl⟩
  have hint_eq : ∫ z in A', u ((Φ ∘ e) z) ^ 2 = ∫ z in A, u (Φ z) ^ 2 :=
    he.setIntegral_preimage_emb e.measurableEmbedding (fun z => u (Φ z) ^ 2) A
  have h4 : (2 * K) ^ 2 = 4 * K ^ 2 := by ring
  rw [hint_eq, h4] at hle1 hle2
  exact ⟨hmeas, hfin, hint_S, hint_A, hle1, hle2⟩

end YauNodal.Surface
