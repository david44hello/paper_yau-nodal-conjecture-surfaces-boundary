-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Affine approximation on a cell, from square integrable second derivatives
-/

@[expose] public section


open MeasureTheory Set Filter Topology

noncomputable section

namespace YauNodal.Boundary

/-- Cauchy-Schwarz against the constant one. -/
theorem sq_integral_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  have key : ∀ c : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 * μ.real univ := by
    intro c
    have h1 : ∫ x, (f x - c) ^ 2 ∂μ =
        (∫ x, f x ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 * μ.real univ := by
      have : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
        ext x; ring
      have i1 : Integrable (fun x => f x ^ 2 - 2 * c * f x) μ := hf2.sub (hf.const_mul _)
      rw [this, integral_add i1 (integrable_const _),
        integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const]
      simp [mul_comm]
    rw [← h1]
    exact integral_nonneg fun x => sq_nonneg _
  have hL : 0 ≤ μ.real univ := measureReal_nonneg
  rcases hL.eq_or_lt with hL | hL
  · have h0 : μ = 0 := by
      have : μ univ = 0 := by
        rw [measureReal_def] at hL
        exact (ENNReal.toReal_eq_zero_iff _).1 hL.symm |>.resolve_right (measure_ne_top _ _)
      exact Measure.measure_univ_eq_zero.1 this
    simp [h0]
  · have h := key ((∫ x, f x ∂μ) / μ.real univ)
    have h2 : (∫ x, f x ^ 2 ∂μ) - 2 * ((∫ x, f x ∂μ) / μ.real univ) * (∫ x, f x ∂μ) +
        ((∫ x, f x ∂μ) / μ.real univ) ^ 2 * μ.real univ =
        (μ.real univ * (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2) / μ.real univ := by
      field_simp
      ring
    rw [h2, le_div_iff₀ hL] at h
    linarith

/-- The increment of a function is controlled by the square integral of its derivative. -/
theorem ftc_sq {f f' S : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hS : IntegrableOn S (Ioc a b))
    (hle : ∀ᵐ x ∂volume.restrict (Ioc a b), f' x ^ 2 ≤ S x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (f x - f y) ^ 2 ≤ (b - a) * ∫ x in Ioc a b, S x := by
  have hS0 : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 ≤ S x := by
    filter_upwards [hle] with x hx
    exact (sq_nonneg _).trans hx
  -- the ordered case
  have key : ∀ y x, a ≤ y → y ≤ x → x ≤ b →
      (f x - f y) ^ 2 ≤ (b - a) * ∫ x in Ioc a b, S x := by
    intro y x hay hyx hxb
    have hsub : Ioc y x ⊆ Ioc a b := Ioc_subset_Ioc hay hxb
    have hm : AEStronglyMeasurable f' (volume.restrict (Ioc y x)) := by
      have h1 : f' =ᵐ[volume.restrict (Ioo y x)] deriv f := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact (hd r ⟨hay.trans_lt hr.1, hr.2.trans_le hxb⟩).deriv.symm
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ((measurable_deriv f).aestronglyMeasurable).congr h1.symm
    have hle' : ∀ᵐ x ∂volume.restrict (Ioc y x), f' x ^ 2 ≤ S x :=
      ae_restrict_of_ae_restrict_of_subset hsub hle
    have hS' : IntegrableOn S (Ioc y x) := hS.mono_set hsub
    have hi2 : Integrable (fun x => f' x ^ 2) (volume.restrict (Ioc y x)) := by
      refine hS'.mono' (hm.pow 2) ?_
      filter_upwards [hle'] with r hr
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hi1 : Integrable f' (volume.restrict (Ioc y x)) := by
      refine (hi2.add (integrable_const (1 : ℝ))).mono' hm ?_
      refine Eventually.of_forall fun r => ?_
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [sq_abs (f' r), sq_nonneg (|f' r| - 1), abs_nonneg (f' r)]
    have hftc : ∫ r in Ioc y x, f' r = f x - f y := by
      rw [← intervalIntegral.integral_of_le hyx]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
        (hc.mono (Icc_subset_Icc hay hxb)) ?_ ?_
      · intro r hr
        exact hd r ⟨hay.trans_lt hr.1, hr.2.trans_le hxb⟩
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hyx).2 hi1
    have hcs := sq_integral_le_mul hi1 hi2
    rw [hftc] at hcs
    have hvol : (volume.restrict (Ioc y x)).real univ = x - y := by
      simp [measureReal_def, hyx]
    rw [hvol] at hcs
    have h1 : ∫ r in Ioc y x, f' r ^ 2 ≤ ∫ r in Ioc y x, S r := integral_mono_ae hi2 hS' hle'
    have h2 : ∫ r in Ioc y x, S r ≤ ∫ r in Ioc a b, S r :=
      setIntegral_mono_set hS hS0 hsub.eventuallyLE
    have h3 : 0 ≤ ∫ r in Ioc a b, S r := integral_nonneg_of_ae hS0
    calc (f x - f y) ^ 2 ≤ (x - y) * ∫ r in Ioc y x, f' r ^ 2 := hcs
      _ ≤ (x - y) * ∫ r in Ioc a b, S r :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h3
  intro x hx y hy
  rcases le_total y x with h | h
  · exact key y x hy.1 h hx.2
  · have := key x y hx.1 h hy.2
    nlinarith

/-- A point of an interval at which a function is at most its mean, off a null set. -/
theorem exists_good_point {F : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hF : IntegrableOn F (Ioc a b))
    {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), p x) :
    ∃ x ∈ Ioc a b, p x ∧ (b - a) * F x ≤ ∫ x in Ioc a b, F x := by
  have hne : volume.restrict (Ioc a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    simpa using hab
  have hnull : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Ioc a b ∧ p x := by
    filter_upwards [hp, ae_restrict_mem measurableSet_Ioc] with x h1 h2 using ⟨h2, h1⟩
  obtain ⟨x, hx, hle⟩ := exists_notMem_null_le_average hne hF (ae_iff.1 hnull)
  simp only [mem_ofPred_eq, not_not] at hx
  refine ⟨x, hx.1, hx.2, ?_⟩
  rw [average_eq] at hle
  have hvol : (volume.restrict (Ioc a b)).real univ = b - a := by
    simp [measureReal_def, hab.le]
  rw [hvol, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (by linarith)] at hle
  linarith

/-- Affine approximation on the cell `[x₀ - δ, x₀ + δ] × [0, δ]`. -/
theorem cell_affine {x₀ δ : ℝ} (hδ : 0 < δ) {W : ℝ → ℝ → ℝ} {G : Fin 2 → ℝ → ℝ → ℝ}
    {D : Fin 2 → Fin 2 → ℝ → ℝ → ℝ} {S : ℝ × ℝ → ℝ} {E : ℝ}
    (hW0 : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ s ∈ Ioc 0 δ,
      HasDerivAt (fun x => W x s) (G 0 x s) x)
    (hW1 : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ s ∈ Ioc 0 δ,
      HasDerivAt (fun s => W x s) (G 1 x s) s)
    (hG0 : ∀ i, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ s ∈ Ioc 0 δ,
      HasDerivAt (fun x => G i x s) (D 0 i x s) x)
    (hG1 : ∀ i, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ s ∈ Ioc 0 δ,
      HasDerivAt (fun s => G i x s) (D 1 i x s) s)
    (cW : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ContinuousOn (fun s => W x s) (Icc 0 δ))
    (cG : ∀ i, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ContinuousOn (fun s => G i x s) (Icc 0 δ))
    (hDS : ∀ j i x s, D j i x s ^ 2 ≤ S (x, s))
    (hS : IntegrableOn S (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ))
    (hE : ∫ p in Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ, S p ≤ E) :
    ∃ c g₀ g₁ : ℝ,
      (∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ s ∈ Icc 0 δ,
        |W x s - (c + g₀ * (x - x₀) + g₁ * s)| ≤ 6 * δ * √E) ∧
      (∃ H : ℝ × ℝ → ℝ, IntegrableOn H (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ) ∧
        ∫ p in Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ, H p ≤ 20 * δ ^ 2 * E ∧
        ∀ᵐ p ∂volume.restrict (Ioc (x₀ - δ) (x₀ + δ) ×ˢ Ioc 0 δ),
          (G 0 p.1 p.2 - g₀) ^ 2 + (G 1 p.1 p.2 - g₁) ^ 2 ≤ H p) ∧
      (∀ p q, x₀ - δ ≤ p → p + δ / 4 ≤ q → q ≤ x₀ + δ →
        ∃ x ∈ Icc p q, |G 1 x 0 - g₁| ≤ 4 * √E) := by
  set I := Ioc (x₀ - δ) (x₀ + δ) with hI
  set J := Ioc 0 δ with hJ
  have hS0 : ∀ p, 0 ≤ S p := fun p => (sq_nonneg _).trans (hDS 0 0 p.1 p.2)
  have hE0 : 0 ≤ E := (integral_nonneg fun p => hS0 p).trans hE
  have hsq : √E ^ 2 = E := Real.sq_sqrt hE0
  have hS' : Integrable S ((volume.restrict I).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]; exact hS
  set 𝒜 : ℝ → ℝ := fun s => ∫ x in I, S (x, s) with h𝒜
  set ℬ : ℝ → ℝ := fun x => ∫ s in J, S (x, s) with hℬ
  have h𝒜0 : ∀ s, 0 ≤ 𝒜 s := fun s => integral_nonneg fun x => hS0 _
  have hℬ0 : ∀ x, 0 ≤ ℬ x := fun x => integral_nonneg fun s => hS0 _
  have i𝒜 : IntegrableOn 𝒜 J := hS'.integral_prod_right
  have iℬ : IntegrableOn ℬ I := hS'.integral_prod_left
  have e𝒜 : ∫ s in J, 𝒜 s ≤ E := by
    refine le_trans (le_of_eq ?_) hE
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hS']
  have eℬ : ∫ x in I, ℬ x ≤ E := by
    refine le_trans (le_of_eq ?_) hE
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hS']
  have sl𝒜 : ∀ᵐ s ∂volume.restrict J, IntegrableOn (fun x => S (x, s)) I := hS'.prod_left_ae
  have slℬ : ∀ᵐ x ∂volume.restrict I, IntegrableOn (fun s => S (x, s)) J := hS'.prod_right_ae
  -- increments along the two directions
  have hor : ∀ i, ∀ s ∈ J, IntegrableOn (fun x => S (x, s)) I →
      ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ y ∈ Icc (x₀ - δ) (x₀ + δ),
        (G i x s - G i y s) ^ 2 ≤ 2 * δ * 𝒜 s := by
    intro i s hs hint x hx y hy
    have h := ftc_sq (f := fun x => G i x s) (f' := fun x => D 0 i x s)
      (fun r hr => (hG0 i r hr s hs).continuousAt.continuousWithinAt)
      (fun r hr => hG0 i r ⟨hr.1.le, hr.2.le⟩ s hs) hint
      (Eventually.of_forall fun r => hDS 0 i r s) x hx y hy
    calc _ ≤ _ := h
      _ = 2 * δ * 𝒜 s := by rw [h𝒜]; ring
  have ver : ∀ i, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), IntegrableOn (fun s => S (x, s)) J →
      ∀ s ∈ Icc 0 δ, ∀ s' ∈ Icc 0 δ, (G i x s - G i x s') ^ 2 ≤ δ * ℬ x := by
    intro i x hx hint s hs s' hs'
    have h := ftc_sq (f := fun s => G i x s) (f' := fun s => D 1 i x s) (cG i x hx)
      (fun r hr => hG1 i x hx r ⟨hr.1, hr.2.le⟩) hint
      (Eventually.of_forall fun r => hDS 1 i x r) s hs s' hs'
    calc _ ≤ _ := h
      _ = δ * ℬ x := by rw [hℬ]; ring
  -- a good point
  obtain ⟨s₁, hs₁, hint₁, hle₁⟩ := exists_good_point hδ i𝒜 sl𝒜
  obtain ⟨x₁, hx₁, hint₂, hle₂⟩ := exists_good_point (show x₀ - δ < x₀ + δ by linarith) iℬ slℬ
  have hA₁ : δ * 𝒜 s₁ ≤ E := by
    have : (δ - 0) * 𝒜 s₁ ≤ E := hle₁.trans e𝒜
    linarith
  have hB₁ : 2 * δ * ℬ x₁ ≤ E := by
    have : (x₀ + δ - (x₀ - δ)) * ℬ x₁ ≤ E := hle₂.trans eℬ
    linarith
  have hx₁' : x₁ ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨hx₁.1.le, hx₁.2⟩
  have hs₁' : s₁ ∈ Icc 0 δ := ⟨hs₁.1.le, hs₁.2⟩
  -- the gradient on almost every horizontal line
  have grad : ∀ i, ∀ s ∈ J, IntegrableOn (fun x => S (x, s)) I →
      ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), (G i x s - G i x₁ s₁) ^ 2 ≤ 4 * δ * 𝒜 s + E := by
    intro i s hs hint x hx
    have h1 := hor i s hs hint x hx x₁ hx₁'
    have h2 := ver i x₁ hx₁' hint₂ s ⟨hs.1.le, hs.2⟩ s₁ hs₁'
    nlinarith [sq_nonneg ((G i x s - G i x₁ s) - (G i x₁ s - G i x₁ s₁))]
  have iS₂ : IntegrableOn (fun s => 4 * δ * 𝒜 s + E) J :=
    (i𝒜.const_mul (4 * δ)).add (integrableOn_const (by simp [hJ]))
  have eS₂ : ∫ s in J, (4 * δ * 𝒜 s + E) ≤ 5 * δ * E := by
    rw [integral_add (i𝒜.const_mul (4 * δ)) (integrableOn_const (by simp [hJ])),
      integral_const_mul, setIntegral_const]
    have hv : volume.real J = δ := by simp [hJ, measureReal_def, hδ.le]
    rw [hv, smul_eq_mul]
    nlinarith
  refine ⟨W x₁ s₁ + G 0 x₁ s₁ * (x₀ - x₁) - G 1 x₁ s₁ * s₁, G 0 x₁ s₁, G 1 x₁ s₁, ?_, ?_, ?_⟩
  · intro x hx s hs
    have h1 := ftc_sq (f := fun s => W x s - G 1 x₁ s₁ * s)
      (f' := fun s => G 1 x s - G 1 x₁ s₁) (S := fun s => 4 * δ * 𝒜 s + E)
      ((cW x hx).sub (by fun_prop))
      (fun r hr => by
        exact ((hW1 x hx r ⟨hr.1, hr.2.le⟩).sub
          ((hasDerivAt_id' r).const_mul (G 1 x₁ s₁))).congr_deriv (by simp))
      iS₂ (by
        filter_upwards [sl𝒜, ae_restrict_mem measurableSet_Ioc] with r hr hr'
        exact grad 1 r hr' hr x hx) s hs s₁ hs₁'
    have h2 := ftc_sq (f := fun x => W x s₁ - G 0 x₁ s₁ * x)
      (f' := fun x => G 0 x s₁ - G 0 x₁ s₁) (S := fun _ => 2 * E)
      (a := x₀ - δ) (b := x₀ + δ)
      (fun r hr => ((hW0 r hr s₁ hs₁).continuousAt.continuousWithinAt).sub (by fun_prop))
      (fun r hr => by
        exact ((hW0 r ⟨hr.1.le, hr.2.le⟩ s₁ hs₁).sub
          ((hasDerivAt_id' r).const_mul (G 0 x₁ s₁))).congr_deriv (by simp))
      (integrableOn_const (by simp)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have := hor 0 s₁ hs₁ hint₁ r ⟨hr.1.le, hr.2⟩ x₁ hx₁'
        linarith) x hx x₁ hx₁'
    have hv : volume.real (Ioc (x₀ - δ) (x₀ + δ)) = 2 * δ := by
      rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
    rw [setIntegral_const, hv, smul_eq_mul] at h2
    have h1' : ((W x s - G 1 x₁ s₁ * s) - (W x s₁ - G 1 x₁ s₁ * s₁)) ^ 2 ≤ (3 * δ * √E) ^ 2 := by
      refine h1.trans ?_
      have h3 : (3 * δ * √E) ^ 2 = 9 * δ ^ 2 * E := by rw [mul_pow, hsq]; ring
      rw [h3, sub_zero]
      have h4 := mul_le_mul_of_nonneg_left eS₂ hδ.le
      nlinarith [mul_nonneg (sq_nonneg δ) hE0]
    have h2' : ((W x s₁ - G 0 x₁ s₁ * x) - (W x₁ s₁ - G 0 x₁ s₁ * x₁)) ^ 2 ≤
        (3 * δ * √E) ^ 2 := by
      refine h2.trans ?_
      have h3 : (3 * δ * √E) ^ 2 = 9 * δ ^ 2 * E := by rw [mul_pow, hsq]; ring
      rw [h3]
      nlinarith [mul_nonneg (sq_nonneg δ) hE0]
    have hnn : 0 ≤ 3 * δ * √E := by positivity
    have a1 := abs_le.1 (abs_le_of_sq_le_sq h1' hnn)
    have a2 := abs_le.1 (abs_le_of_sq_le_sq h2' hnn)
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · refine ⟨fun p => 2 * (4 * δ * 𝒜 p.2 + E), ?_, ?_, ?_⟩
    · have h1 : Integrable (fun p : ℝ × ℝ => 2 * (4 * δ * 𝒜 p.2 + E))
          ((volume.restrict I).prod (volume.restrict J)) :=
        (iS₂.comp_snd (volume.restrict I)).const_mul 2
      rwa [Measure.prod_restrict] at h1
    · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_const_mul,
        integral_fun_snd (μ := volume.restrict I) (ν := volume.restrict J)
          (fun s => 4 * δ * 𝒜 s + E)]
      have hv : (volume.restrict I).real univ = 2 * δ := by
        rw [measureReal_restrict_apply_univ, hI, Real.volume_real_Ioc_of_le (by linarith)]; ring
      rw [hv, smul_eq_mul]
      nlinarith
    · have h1 : ∀ᵐ p ∂(volume.restrict I).prod (volume.restrict J),
          IntegrableOn (fun x => S (x, p.2)) I :=
        Measure.quasiMeasurePreserving_snd.ae sl𝒜
      rw [Measure.prod_restrict] at h1
      filter_upwards [h1, ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp hp'
      have a0 := grad 0 p.2 hp'.2 hp p.1 ⟨hp'.1.1.le, hp'.1.2⟩
      have a1 := grad 1 p.2 hp'.2 hp p.1 ⟨hp'.1.1.le, hp'.1.2⟩
      linarith
  · intro p q hp hpq hq
    have hsub : Ioc p q ⊆ I := Ioc_subset_Ioc hp hq
    obtain ⟨x, hx, hint, hle⟩ := exists_good_point (show p < q by linarith) (iℬ.mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub slℬ)
    have hx' : x ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨hp.trans hx.1.le, hx.2.trans hq⟩
    refine ⟨x, ⟨hx.1.le, hx.2⟩, ?_⟩
    have h1 : ∫ x in Ioc p q, ℬ x ≤ E :=
      (setIntegral_mono_set iℬ (Eventually.of_forall hℬ0) hsub.eventuallyLE).trans eℬ
    have h2 : δ * ℬ x ≤ 4 * E := by
      have := mul_le_mul_of_nonneg_right (show δ / 4 ≤ q - p by linarith) (hℬ0 x)
      linarith
    have h3 := ver 1 x hx' hint 0 ⟨le_rfl, hδ.le⟩ s₁ hs₁'
    have h4 := hor 1 s₁ hs₁ hint₁ x hx' x₁ hx₁'
    have h5 : (G 1 x 0 - G 1 x₁ s₁) ^ 2 ≤ (4 * √E) ^ 2 := by
      rw [mul_pow, hsq]
      nlinarith [sq_nonneg ((G 1 x 0 - G 1 x s₁) - (G 1 x s₁ - G 1 x₁ s₁))]
    exact abs_le_of_sq_le_sq h5 (by positivity)

end YauNodal.Boundary
