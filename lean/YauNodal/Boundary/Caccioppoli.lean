-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.ModelCenter
public import YauNodal.Boundary.HalfSpace

/-!
# The energy inequality of Caccioppoli, and a good level
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary

private lemma side_subset_closed (δ : ℝ) : side δ ⊆ {y | δ ≤ y 2} := by
  intro y hy
  change δ < y 2 at hy
  change δ ≤ y 2
  exact le_of_lt hy

private lemma eventually_zero_of_not_tsupport {ζ : E3 → ℝ} {y : E3} (hy : y ∉ tsupport ζ) :
    ζ =ᶠ[nhds y] fun _ => 0 :=
  Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hy) fun x hx =>
    by_contra fun h => hx (subset_closure h)

private lemma fderiv_eq_zero_of_not_tsupport {ζ : E3 → ℝ} {y : E3} (hy : y ∉ tsupport ζ) :
    fderiv ℝ ζ y = 0 :=
  ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
    (eventually_zero_of_not_tsupport hy)).fderiv

private lemma continuousOn_of_tsupport_subset {β : Type*} [TopologicalSpace β] [Zero β]
    {U S K : Set E3} (hU : IsOpen U) (hKU : K ∩ S ⊆ U)
    {f : E3 → β} (hfU : ContinuousOn f (U ∩ S)) (hf0 : ∀ y, y ∉ K → f =ᶠ[nhds y] fun _ => 0) :
    ContinuousOn f S := by
  intro y hy
  by_cases hyK : y ∈ K
  · have hyU : y ∈ U := hKU ⟨hyK, hy⟩
    have h := hfU y ⟨hyU, hy⟩
    rw [ContinuousWithinAt,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hU.mem_nhds hyU))] at h
    exact h
  · have h0 : ContinuousAt f y := by
      rw [ContinuousAt, Filter.tendsto_congr' (hf0 y hyK), (hf0 y hyK).eq_of_nhds]
      exact tendsto_const_nhds
    exact h0.continuousWithinAt

private lemma integrableOn_side_of_tsupport_subset {δ : ℝ} {K : Set E3} (hK : IsCompact K)
    {f : E3 → ℝ} (hfc : ContinuousOn f {y | δ ≤ y 2}) (hf0 : ∀ y, y ∉ K → f y = 0) :
    IntegrableOn f (side δ) := by
  have hclosed : IsClosed {y : E3 | δ ≤ y 2} :=
    isClosed_le continuous_const (continuous_apply 2)
  have hKc : IsCompact (K ∩ {y : E3 | δ ≤ y 2}) := hK.inter_right hclosed
  have hintK : IntegrableOn f (K ∩ {y : E3 | δ ≤ y 2}) :=
    (hfc.mono inter_subset_right).integrableOn_compact hKc
  have hint1 : IntegrableOn f (side δ ∩ K) :=
    hintK.mono_set fun y ⟨hy1, hy2⟩ => ⟨hy2, side_subset_closed δ hy1⟩
  have hside_meas : MeasurableSet (side δ) :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  have hint2 : IntegrableOn f (side δ ∩ Kᶜ) :=
    (integrableOn_zero (s := side δ ∩ Kᶜ) (μ := volume)).congr_fun
      (fun y hy => (hf0 y hy.2).symm)
      (hside_meas.inter hK.isClosed.isOpen_compl.measurableSet)
  have hunion : side δ ∩ K ∪ side δ ∩ Kᶜ = side δ := by
    ext y
    by_cases hy : y ∈ K <;> simp [hy]
  rw [← hunion]
  exact hint1.union hint2

private lemma continuousOn_P {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) :
    ContinuousOn S.P (U ∩ {y | δ ≤ y 2}) := by
  refine continuousOn_pi.mpr fun i => ?_
  have hEq : (fun y => S.P y i) =
      fun y => S.A y i 0 * S.g y 0 + S.A y i 1 * S.g y 1 + S.A y i 2 * S.g y 2 := by
    funext y
    simp [OneSided.P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hEq]
  have hg : ∀ j : Fin 3, ContinuousOn (fun y => S.g y j) (U ∩ {y | δ ≤ y 2}) := fun j =>
    (continuous_apply j).comp_continuousOn S.contg
  exact (((S.contA i 0).mul (hg 0)).add ((S.contA i 1).mul (hg 1))).add
    ((S.contA i 2).mul (hg 2))

private lemma differentiableAt_P {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) {y : E3} (hy : y ∈ U) (hyδ : δ < y 2) :
    DifferentiableAt ℝ S.P y := by
  refine differentiableAt_pi.mpr fun i => ?_
  have hEq : (fun x => S.P x i) =
      fun x => S.A x i 0 * S.g x 0 + S.A x i 1 * S.g x 1 + S.A x i 2 * S.g x 2 := by
    funext x
    simp [OneSided.P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hEq]
  have hg : ∀ j : Fin 3, DifferentiableAt ℝ (fun x => S.g x j) y :=
    differentiableAt_pi.mp (S.diffg y hy hyδ)
  exact (((S.diffA y hy hyδ i 0).mul (hg 0)).add
    ((S.diffA y hy hyδ i 1).mul (hg 1))).add
    ((S.diffA y hy hyδ i 2).mul (hg 2))

private lemma aestronglyMeasurable_dvg {δ : ℝ} {F : E3 → E3}
    (hFc : ContinuousOn F {y | δ ≤ y 2})
    (hFd : ∀ y, δ < y 2 → DifferentiableAt ℝ F y) :
    AEStronglyMeasurable (dvg F) (volume.restrict (side δ)) := by
  have hside_meas : MeasurableSet (side δ) :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  have hpart : ∀ i : Fin 3,
      AEStronglyMeasurable (fun y => fderiv ℝ F y (Pi.single i 1) i)
        (volume.restrict (side δ)) := by
    intro i
    let q : ℕ → E3 → ℝ := fun n y =>
      ((n : ℝ) + 1) * (F (y + ((n : ℝ) + 1)⁻¹ • Pi.single i 1) i - F y i)
    have hq_meas : ∀ n, AEStronglyMeasurable (q n) (volume.restrict (side δ)) := by
      intro n
      have hshift_cont : Continuous (fun y : E3 => y + ((n : ℝ) + 1)⁻¹ • Pi.single i 1) :=
        continuous_id.add continuous_const
      have hshift_maps : MapsTo (fun y : E3 => y + ((n : ℝ) + 1)⁻¹ • Pi.single i 1)
          (side δ) {y | δ ≤ y 2} := by
        intro y hy
        change δ < y 2 at hy
        change δ ≤ y 2 + ((n : ℝ) + 1)⁻¹ * (Pi.single i (1 : ℝ) : E3) 2
        have h1 : 0 ≤ (Pi.single i (1 : ℝ) : E3) 2 := by
          fin_cases i <;> simp
        have h2 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
        have h3 : 0 ≤ ((n : ℝ) + 1)⁻¹ * (Pi.single i (1 : ℝ) : E3) 2 := mul_nonneg h2 h1
        linarith
      have hF1 : ContinuousOn (fun y => F (y + ((n : ℝ) + 1)⁻¹ • Pi.single i 1) i) (side δ) :=
        (continuous_apply i).comp_continuousOn (hFc.comp hshift_cont.continuousOn hshift_maps)
      have hF2 : ContinuousOn (fun y => F y i) (side δ) :=
        (continuous_apply i).comp_continuousOn (hFc.mono (side_subset_closed δ))
      exact (continuousOn_const.mul (hF1.sub hF2)).aestronglyMeasurable hside_meas
    have hq_tendsto : ∀ᵐ y ∂(volume.restrict (side δ)),
        Filter.Tendsto (fun n => q n y) Filter.atTop
          (nhds (fderiv ℝ F y (Pi.single i 1) i)) := by
      refine ae_restrict_of_forall_mem hside_meas fun y hy => ?_
      have hline : HasDerivAt (fun t : ℝ => y + t • (Pi.single i 1 : E3)) (Pi.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : E3)).const_add y
      have hFd0 : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • (Pi.single i 1 : E3)) := by
        simpa using (hFd y hy).hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ => F (y + t • (Pi.single i 1 : E3)))
          (fderiv ℝ F y (Pi.single i 1)) 0 :=
        hFd0.comp_hasDerivAt 0 hline
      have hcoord : HasDerivAt (fun t : ℝ => F (y + t • (Pi.single i 1 : E3)) i)
          (fderiv ℝ F y (Pi.single i 1) i) 0 :=
        (ContinuousLinearMap.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hcomp
      have hslope := hcoord.tendsto_slope_zero_right
      have htn : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop
          (nhdsWithin 0 (Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa [one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0))
        · exact Filter.Eventually.of_forall fun n => by
            show (0 : ℝ) < ((n : ℝ) + 1)⁻¹
            positivity
      have ht := hslope.comp htn
      refine ht.congr fun n => ?_
      simp [q, smul_eq_mul]
    exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hq_meas hq_tendsto
  have hEq : dvg F = fun y =>
      fderiv ℝ F y (Pi.single 0 1) 0 + fderiv ℝ F y (Pi.single 1 1) 1 +
        fderiv ℝ F y (Pi.single 2 1) 2 := by
    funext y
    simp [dvg, Fin.sum_univ_three]
  rw [hEq]
  exact ((hpart 0).add (hpart 1)).add (hpart 2)

private lemma dvg_field_eq {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ}
    (S : OneSided δ U lam Lam C₀) {ζ : E3 → ℝ} (hζ : ContDiff ℝ 1 ζ)
    {y : E3} (hy : y ∈ U) (hyδ : δ < y 2) :
    DifferentiableAt ℝ (fun y => (ζ y ^ 2 * S.v y) • S.P y) y ∧
      dvg (fun y => (ζ y ^ 2 * S.v y) • S.P y) y =
        ζ y ^ 2 * (S.g y ⬝ᵥ S.P y) + ζ y ^ 2 * S.c y * S.v y ^ 2 +
          2 * ζ y * S.v y * (∑ i, fderiv ℝ ζ y (Pi.single i 1) * S.P y i) := by
  have hFeq : (fun x => (ζ x ^ 2 * S.v x) • S.P x) = (((ζ • ζ) • S.v) • S.P) := by
    funext x
    change (ζ x ^ 2 * S.v x) • S.P x = ((ζ x • ζ x) • S.v x) • S.P x
    simp [sq, smul_eq_mul]
  rw [hFeq]
  have hζd : HasFDerivAt ζ (fderiv ℝ ζ y) y := (hζ.differentiable (by simp) y).hasFDerivAt
  have hvd : HasFDerivAt S.v (fderiv ℝ S.v y) y := (S.gradv y hy hyδ).1.hasFDerivAt
  have hPd : HasFDerivAt S.P (fderiv ℝ S.P y) y := (differentiableAt_P S hy hyδ).hasFDerivAt
  have hFd := ((hζd.smul hζd).smul hvd).smul hPd
  refine ⟨hFd.differentiableAt, ?_⟩
  have hval1 : ((ζ • ζ) • S.v) y = ζ y ^ 2 * S.v y := by
    change (ζ y • ζ y) • S.v y = _
    simp [sq, smul_eq_mul]
  have hval2 : (ζ • ζ) y = ζ y ^ 2 := by
    change ζ y • ζ y = _
    simp [sq, smul_eq_mul]
  have hcoord : ∀ i : Fin 3,
      fderiv ℝ (((ζ • ζ) • S.v) • S.P) y (Pi.single i 1) i =
        (ζ y ^ 2 * S.v y) * fderiv ℝ S.P y (Pi.single i 1) i +
          ζ y ^ 2 * (S.g y i * S.P y i) +
          2 * ζ y * S.v y * (fderiv ℝ ζ y (Pi.single i 1) * S.P y i) := by
    intro i
    rw [hFd.fderiv, hval1, hval2]
    simp [smul_eq_mul]
    rw [(S.gradv y hy hyδ).2 i]
    ring
  have heqn : ∑ i : Fin 3, fderiv ℝ S.P y (Pi.single i 1) i = S.c y * S.v y :=
    S.eqn y hy hyδ
  simp only [dvg, hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [heqn]
  simp only [dotProduct]
  ring

private lemma quad_bound {lam : ℝ} (hlam : 0 < lam) {A : Mat3} (hAsymm : Aᵀ = A)
    (hAlow : ∀ ξ : E3, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) (g dζ : E3) (ζy v : ℝ) :
    -(1 / 2) * (ζy ^ 2 * (g ⬝ᵥ (A *ᵥ g))) - 2 * (v ^ 2 * (dζ ⬝ᵥ (A *ᵥ dζ))) ≤
      2 * ζy * v * (dζ ⬝ᵥ (A *ᵥ g)) := by
  let w : E3 := ζy • g + (2 * v) • dζ
  have hw_nonneg : 0 ≤ w ⬝ᵥ w :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hAw : 0 ≤ w ⬝ᵥ (A *ᵥ w) :=
    le_trans (mul_nonneg hlam.le hw_nonneg) (hAlow w)
  have hsym : g ⬝ᵥ (A *ᵥ dζ) = dζ ⬝ᵥ (A *ᵥ g) := by
    simp only [dotProduct, Matrix.mulVec]
    calc ∑ i, g i * ∑ j, A i j * dζ j
        = ∑ i, ∑ j, g i * (A i j * dζ j) := by simp_rw [Finset.mul_sum]
      _ = ∑ j, ∑ i, g i * (A i j * dζ j) := Finset.sum_comm
      _ = ∑ j, ∑ i, dζ j * (A j i * g i) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hAij : A i j = A j i := congr_fun (congr_fun hAsymm j) i
          rw [hAij]; ring
      _ = ∑ j, dζ j * ∑ i, A j i * g i := by simp_rw [Finset.mul_sum]
  have hexp : w ⬝ᵥ (A *ᵥ w) =
      ζy ^ 2 * (g ⬝ᵥ (A *ᵥ g)) + 2 * (2 * ζy * v * (dζ ⬝ᵥ (A *ᵥ g))) +
        4 * (v ^ 2 * (dζ ⬝ᵥ (A *ᵥ dζ))) := by
    dsimp only [w]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, hsym]
    ring
  linarith

/-- Caccioppoli's inequality with a cutoff `ζ`. On the plane only the sign of `ζ² v P₃` matters. -/
theorem caccioppoli {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (U : Set E3) (S : OneSided δ U lam Lam C₀) (ζ : E3 → ℝ),
      ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ∩ {y | δ ≤ y 2} ⊆ U →
      (∀ z, 0 ≤ ζ (onPlane δ z) ^ 2 * (S.v (onPlane δ z) * S.P (onPlane δ z) 2)) →
      ∫ y in side δ, ζ y ^ 2 * (S.g y ⬝ᵥ S.g y) ≤
        C * ∫ y in side δ, (ζ y ^ 2 + ∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * S.v y ^ 2 := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  refine ⟨2 * (C₀ + 2 * Lam) / lam, by positivity, ?_⟩
  intro δ U S ζ hζ hζc hsupp hsign
  let F : E3 → E3 := fun y => (ζ y ^ 2 * S.v y) • S.P y
  let LHS : E3 → ℝ := fun y => ζ y ^ 2 * (S.g y ⬝ᵥ S.g y)
  let RHS : E3 → ℝ := fun y => (ζ y ^ 2 + ∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * S.v y ^ 2
  let G : E3 → ℝ := fun y =>
    |ζ y ^ 2 * (S.g y ⬝ᵥ S.P y)| + C₀ * (ζ y ^ 2 * S.v y ^ 2) +
      |2 * ζ y * S.v y * (∑ i, fderiv ℝ ζ y (Pi.single i 1) * S.P y i)|
  have hζ_cont : Continuous ζ := hζ.continuous
  have hζ_fderiv_cont : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv (by simp)
  have hdζ_cont : ∀ i : Fin 3, Continuous (fun y => fderiv ℝ ζ y (Pi.single i 1)) := fun i =>
    hζ_fderiv_cont.clm_apply continuous_const
  have hP_cont : ContinuousOn S.P (U ∩ {y | δ ≤ y 2}) := continuousOn_P S
  have hPi_cont : ∀ i : Fin 3, ContinuousOn (fun y => S.P y i) (U ∩ {y | δ ≤ y 2}) := fun i =>
    (continuous_apply i).comp_continuousOn hP_cont
  have hgi_cont : ∀ i : Fin 3, ContinuousOn (fun y => S.g y i) (U ∩ {y | δ ≤ y 2}) := fun i =>
    (continuous_apply i).comp_continuousOn S.contg
  have hF_cont : ContinuousOn F {y | δ ≤ y 2} := by
    refine continuousOn_of_tsupport_subset S.isOpen hsupp ?_ ?_
    · exact ((hζ_cont.continuousOn.pow 2).mul S.contv).smul hP_cont
    · intro y hyK
      exact (eventually_zero_of_not_tsupport hyK).mono fun x hx => by simp [F, hx]
  have hF_diff : ∀ y, δ < y 2 → DifferentiableAt ℝ F y := by
    intro y hyδ
    by_cases hyK : y ∈ tsupport ζ
    · exact (dvg_field_eq S hζ (hsupp ⟨hyK, le_of_lt hyδ⟩) hyδ).1
    · have hF0 : F =ᶠ[nhds y] fun _ => 0 :=
        (eventually_zero_of_not_tsupport hyK).mono fun x hx => by simp [F, hx]
      exact ((hasFDerivAt_const (0 : E3) y).congr_of_eventuallyEq hF0).differentiableAt
  have hdvg_zero : ∀ y, y ∉ tsupport ζ → dvg F y = 0 := by
    intro y hyK
    have hF0 : F =ᶠ[nhds y] fun _ => 0 :=
      (eventually_zero_of_not_tsupport hyK).mono fun x hx => by simp [F, hx]
    have hfd : fderiv ℝ F y = 0 :=
      ((hasFDerivAt_const (0 : E3) y).congr_of_eventuallyEq hF0).fderiv
    simp [dvg, hfd]
  have hG_cont : ContinuousOn G {y | δ ≤ y 2} := by
    refine continuousOn_of_tsupport_subset S.isOpen hsupp ?_ ?_
    · have hgp : ContinuousOn (fun y => S.g y ⬝ᵥ S.P y) (U ∩ {y | δ ≤ y 2}) := by
        have hEq : (fun y => S.g y ⬝ᵥ S.P y) =
            fun y => S.g y 0 * S.P y 0 + S.g y 1 * S.P y 1 + S.g y 2 * S.P y 2 := by
          funext y; simp [dotProduct, Fin.sum_univ_three]
        rw [hEq]
        exact (((hgi_cont 0).mul (hPi_cont 0)).add ((hgi_cont 1).mul (hPi_cont 1))).add
          ((hgi_cont 2).mul (hPi_cont 2))
      have hdp : ContinuousOn (fun y => ∑ i, fderiv ℝ ζ y (Pi.single i 1) * S.P y i)
          (U ∩ {y | δ ≤ y 2}) := by
        have hEq : (fun y => ∑ i, fderiv ℝ ζ y (Pi.single i 1) * S.P y i) =
            fun y => fderiv ℝ ζ y (Pi.single 0 1) * S.P y 0 +
              fderiv ℝ ζ y (Pi.single 1 1) * S.P y 1 +
              fderiv ℝ ζ y (Pi.single 2 1) * S.P y 2 := by
          funext y; simp [Fin.sum_univ_three]
        rw [hEq]
        exact ((((hdζ_cont 0).continuousOn.mul (hPi_cont 0)).add
          ((hdζ_cont 1).continuousOn.mul (hPi_cont 1)))).add
          ((hdζ_cont 2).continuousOn.mul (hPi_cont 2))
      have ht1 : ContinuousOn (fun y => |ζ y ^ 2 * (S.g y ⬝ᵥ S.P y)|) (U ∩ {y | δ ≤ y 2}) :=
        continuous_abs.comp_continuousOn ((hζ_cont.continuousOn.pow 2).mul hgp)
      have ht2 : ContinuousOn (fun y => C₀ * (ζ y ^ 2 * S.v y ^ 2)) (U ∩ {y | δ ≤ y 2}) :=
        continuousOn_const.mul ((hζ_cont.continuousOn.pow 2).mul (S.contv.pow 2))
      have ht3 : ContinuousOn
          (fun y => |2 * ζ y * S.v y * (∑ i, fderiv ℝ ζ y (Pi.single i 1) * S.P y i)|)
          (U ∩ {y | δ ≤ y 2}) :=
        continuous_abs.comp_continuousOn
          (((continuousOn_const.mul hζ_cont.continuousOn).mul S.contv).mul hdp)
      exact (ht1.add ht2).add ht3
    · intro y hyK
      exact (eventually_zero_of_not_tsupport hyK).mono fun x hx => by simp [G, hx]
  have hG_int : IntegrableOn G (side δ) :=
    integrableOn_side_of_tsupport_subset hζc hG_cont fun y hyK => by
      have hζ0 : ζ y = 0 := (eventually_zero_of_not_tsupport hyK).eq_of_nhds
      simp [G, hζ0]
  have hLHS_cont : ContinuousOn LHS {y | δ ≤ y 2} := by
    refine continuousOn_of_tsupport_subset S.isOpen hsupp ?_ ?_
    · have hgg : ContinuousOn (fun y => S.g y ⬝ᵥ S.g y) (U ∩ {y | δ ≤ y 2}) := by
        have hEq : (fun y => S.g y ⬝ᵥ S.g y) =
            fun y => S.g y 0 * S.g y 0 + S.g y 1 * S.g y 1 + S.g y 2 * S.g y 2 := by
          funext y; simp [dotProduct, Fin.sum_univ_three]
        rw [hEq]
        exact (((hgi_cont 0).mul (hgi_cont 0)).add ((hgi_cont 1).mul (hgi_cont 1))).add
          ((hgi_cont 2).mul (hgi_cont 2))
      exact (hζ_cont.continuousOn.pow 2).mul hgg
    · intro y hyK
      exact (eventually_zero_of_not_tsupport hyK).mono fun x hx => by simp [LHS, hx]
  have hLHS_int : IntegrableOn LHS (side δ) :=
    integrableOn_side_of_tsupport_subset hζc hLHS_cont fun y hyK => by
      have hζ0 : ζ y = 0 := (eventually_zero_of_not_tsupport hyK).eq_of_nhds
      simp [LHS, hζ0]
  have hRHS_cont : ContinuousOn RHS {y | δ ≤ y 2} := by
    refine continuousOn_of_tsupport_subset S.isOpen hsupp ?_ ?_
    · have hd2 : ContinuousOn (fun y => ∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2)
          (U ∩ {y | δ ≤ y 2}) := by
        have hEq : (fun y => ∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) =
            fun y => fderiv ℝ ζ y (Pi.single 0 1) ^ 2 +
              fderiv ℝ ζ y (Pi.single 1 1) ^ 2 +
              fderiv ℝ ζ y (Pi.single 2 1) ^ 2 := by
          funext y; simp [Fin.sum_univ_three]
        rw [hEq]
        exact ((((hdζ_cont 0).continuousOn.pow 2).add ((hdζ_cont 1).continuousOn.pow 2))).add
          ((hdζ_cont 2).continuousOn.pow 2)
      exact ((hζ_cont.continuousOn.pow 2).add hd2).mul (S.contv.pow 2)
    · intro y hyK
      refine Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hyK) fun x hx => ?_
      have hζ0 : ζ x = 0 := (eventually_zero_of_not_tsupport hx).eq_of_nhds
      have hfd0 : fderiv ℝ ζ x = 0 := fderiv_eq_zero_of_not_tsupport hx
      simp [RHS, hζ0, hfd0]
  have hRHS_int : IntegrableOn RHS (side δ) :=
    integrableOn_side_of_tsupport_subset hζc hRHS_cont fun y hyK => by
      have hζ0 : ζ y = 0 := (eventually_zero_of_not_tsupport hyK).eq_of_nhds
      have hfd0 : fderiv ℝ ζ y = 0 := fderiv_eq_zero_of_not_tsupport hyK
      simp [RHS, hζ0, hfd0]
  have hside_meas : MeasurableSet (side δ) :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  have hdvg_meas : AEStronglyMeasurable (dvg F) (volume.restrict (side δ)) :=
    aestronglyMeasurable_dvg hF_cont hF_diff
  have hdvg_bound : ∀ y ∈ side δ, ‖dvg F y‖ ≤ G y := by
    intro y hyδ
    change δ < y 2 at hyδ
    rw [Real.norm_eq_abs]
    by_cases hyK : y ∈ tsupport ζ
    · have hyU : y ∈ U := hsupp ⟨hyK, le_of_lt hyδ⟩
      have heq := (dvg_field_eq S hζ hyU hyδ).2
      change |dvg F y| ≤ G y
      rw [show dvg F y = ζ y ^ 2 * (S.g y ⬝ᵥ S.P y) + ζ y ^ 2 * S.c y * S.v y ^ 2 +
          2 * ζ y * S.v y * (∑ i, fderiv ℝ ζ y (Pi.single i 1) * S.P y i) from heq]
      have hc : |ζ y ^ 2 * S.c y * S.v y ^ 2| ≤ C₀ * (ζ y ^ 2 * S.v y ^ 2) := by
        calc |ζ y ^ 2 * S.c y * S.v y ^ 2|
            = |S.c y| * (ζ y ^ 2 * S.v y ^ 2) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ζ y)),
                  abs_of_nonneg (sq_nonneg (S.v y))]
                ring
          _ ≤ C₀ * (ζ y ^ 2 * S.v y ^ 2) :=
              mul_le_mul_of_nonneg_right (S.boundc y hyU hyδ) (by positivity)
      have htri1 := abs_add_le
        (ζ y ^ 2 * (S.g y ⬝ᵥ S.P y) + ζ y ^ 2 * S.c y * S.v y ^ 2)
        (2 * ζ y * S.v y * (∑ i, fderiv ℝ ζ y (Pi.single i 1) * S.P y i))
      have htri2 := abs_add_le (ζ y ^ 2 * (S.g y ⬝ᵥ S.P y)) (ζ y ^ 2 * S.c y * S.v y ^ 2)
      dsimp only [G]
      linarith
    · have hζ0 : ζ y = 0 := (eventually_zero_of_not_tsupport hyK).eq_of_nhds
      rw [hdvg_zero y hyK]
      simp [G, hζ0]
  have hdvg_int : IntegrableOn (dvg F) (side δ) :=
    hG_int.mono' hdvg_meas (ae_restrict_of_forall_mem hside_meas hdvg_bound)
  have hζc_compact : IsCompact (tsupport ζ) := hζc
  obtain ⟨R₀, hR₀⟩ := hζc_compact.isBounded.subset_closedBall (0 : E3)
  have hF_far : ∀ y, δ ≤ y 2 → R₀ + 1 ≤ ‖y‖ → F y = 0 := by
    intro y _ hyR
    have hyK : y ∉ tsupport ζ := by
      intro hyK
      have hle : ‖y‖ ≤ R₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hyK
      linarith
    have hζ0 : ζ y = 0 := (eventually_zero_of_not_tsupport hyK).eq_of_nhds
    simp [F, hζ0]
  have hdiv : ∫ y in side δ, dvg F y = - ∫ z : Fin 2 → ℝ, F (onPlane δ z) 2 :=
    half_space_divergence δ F ∅ countable_empty (R₀ + 1) hF_cont (fun y hyδ _ => hF_diff y hyδ)
      hF_far hdvg_int
  have hbdry : 0 ≤ ∫ z : Fin 2 → ℝ, F (onPlane δ z) 2 :=
    integral_nonneg fun z => by simpa [F, Pi.smul_apply, smul_eq_mul, mul_assoc] using hsign z
  have hdvg_le : ∫ y in side δ, dvg F y ≤ 0 := by linarith
  have hpt : ∀ y ∈ side δ, (lam / 2) * LHS y ≤ dvg F y + (C₀ + 2 * Lam) * RHS y := by
    intro y hyδ
    change δ < y 2 at hyδ
    by_cases hyK : y ∈ tsupport ζ
    · have hyU : y ∈ U := hsupp ⟨hyK, le_of_lt hyδ⟩
      have heq : dvg F y =
          ζ y ^ 2 * (S.g y ⬝ᵥ S.P y) + ζ y ^ 2 * S.c y * S.v y ^ 2 +
            2 * ζ y * S.v y * (∑ i, fderiv ℝ ζ y (Pi.single i 1) * S.P y i) :=
        (dvg_field_eq S hζ hyU hyδ).2
      let dζ : E3 := fun i => fderiv ℝ ζ y (Pi.single i 1)
      have hquad := quad_bound hlam (S.symm y hyU (le_of_lt hyδ)) (S.lower y hyU (le_of_lt hyδ))
        (S.g y) dζ (ζ y) (S.v y)
      have hlow : (lam / 2) * (ζ y ^ 2 * (S.g y ⬝ᵥ S.g y)) ≤
          (1 / 2) * (ζ y ^ 2 * (S.g y ⬝ᵥ (S.A y *ᵥ S.g y))) := by
        have h1 := S.lower y hyU (le_of_lt hyδ) (S.g y)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2) * ζ y ^ 2)
        calc (lam / 2) * (ζ y ^ 2 * (S.g y ⬝ᵥ S.g y))
            = (1 / 2) * ζ y ^ 2 * (lam * (S.g y ⬝ᵥ S.g y)) := by ring
          _ ≤ (1 / 2) * ζ y ^ 2 * (S.g y ⬝ᵥ (S.A y *ᵥ S.g y)) := h2
          _ = (1 / 2) * (ζ y ^ 2 * (S.g y ⬝ᵥ (S.A y *ᵥ S.g y))) := by ring
      have hup : 2 * (S.v y ^ 2 * (dζ ⬝ᵥ (S.A y *ᵥ dζ))) ≤
          2 * Lam * ((∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * S.v y ^ 2) := by
        have h1 := S.upper y hyU (le_of_lt hyδ) dζ
        have hdot : dζ ⬝ᵥ dζ = ∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2 := by
          simp [dotProduct, dζ, sq]
        rw [hdot] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * S.v y ^ 2)
        calc 2 * (S.v y ^ 2 * (dζ ⬝ᵥ (S.A y *ᵥ dζ)))
            = 2 * S.v y ^ 2 * (dζ ⬝ᵥ (S.A y *ᵥ dζ)) := by ring
          _ ≤ 2 * S.v y ^ 2 * (Lam * ∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) := h2
          _ = 2 * Lam * ((∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * S.v y ^ 2) := by ring
      have hc : -(C₀ * (ζ y ^ 2 * S.v y ^ 2)) ≤ ζ y ^ 2 * S.c y * S.v y ^ 2 := by
        have h1 : -C₀ ≤ S.c y := (abs_le.mp (S.boundc y hyU hyδ)).1
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ζ y ^ 2 * S.v y ^ 2)
        calc -(C₀ * (ζ y ^ 2 * S.v y ^ 2))
            = -C₀ * (ζ y ^ 2 * S.v y ^ 2) := by ring
          _ ≤ S.c y * (ζ y ^ 2 * S.v y ^ 2) := h2
          _ = ζ y ^ 2 * S.c y * S.v y ^ 2 := by ring
      have hdot_dζP : ∑ i, fderiv ℝ ζ y (Pi.single i 1) * S.P y i =
          dζ ⬝ᵥ (S.A y *ᵥ S.g y) := rfl
      have hsum_nonneg : 0 ≤ ∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hextra1 : 0 ≤ C₀ * ((∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * S.v y ^ 2) := by
        positivity
      have hextra2 : 0 ≤ 2 * Lam * (ζ y ^ 2 * S.v y ^ 2) := by positivity
      have hrhs_expand :
          (C₀ + 2 * Lam) * ((ζ y ^ 2 + ∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * S.v y ^ 2) =
            C₀ * (ζ y ^ 2 * S.v y ^ 2) +
              C₀ * ((∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * S.v y ^ 2) +
              2 * Lam * (ζ y ^ 2 * S.v y ^ 2) +
              2 * Lam * ((∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * S.v y ^ 2) := by ring
      dsimp only [LHS, RHS]
      rw [heq, hdot_dζP]
      change (lam / 2) * (ζ y ^ 2 * (S.g y ⬝ᵥ S.g y)) ≤
        ζ y ^ 2 * (S.g y ⬝ᵥ (S.A y *ᵥ S.g y)) + ζ y ^ 2 * S.c y * S.v y ^ 2 +
          2 * ζ y * S.v y * (dζ ⬝ᵥ (S.A y *ᵥ S.g y)) +
        (C₀ + 2 * Lam) * ((ζ y ^ 2 + ∑ i, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * S.v y ^ 2)
      rw [hrhs_expand]
      linarith
    · have hζ0 : ζ y = 0 := (eventually_zero_of_not_tsupport hyK).eq_of_nhds
      have hfd0 : fderiv ℝ ζ y = 0 := fderiv_eq_zero_of_not_tsupport hyK
      rw [hdvg_zero y hyK]
      simp [LHS, RHS, hζ0, hfd0]
  have hint_le : ∫ y in side δ, (lam / 2) * LHS y ≤
      ∫ y in side δ, (dvg F y + (C₀ + 2 * Lam) * RHS y) :=
    integral_mono_ae (hLHS_int.const_mul _) (hdvg_int.add (hRHS_int.const_mul _))
      (ae_restrict_of_forall_mem hside_meas hpt)
  rw [integral_const_mul, integral_add hdvg_int (hRHS_int.const_mul _),
    integral_const_mul] at hint_le
  have h1 : (lam / 2) * ∫ y in side δ, LHS y ≤ (C₀ + 2 * Lam) * ∫ y in side δ, RHS y := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / lam)
  calc ∫ y in side δ, LHS y
      = (2 / lam * (lam / 2)) * ∫ y in side δ, LHS y := by
          rw [div_mul_div_comm, mul_comm 2 lam,
            div_self (mul_ne_zero hlam.ne' two_ne_zero), one_mul]
    _ = 2 / lam * ((lam / 2) * ∫ y in side δ, LHS y) := by ring
    _ ≤ 2 / lam * ((C₀ + 2 * Lam) * ∫ y in side δ, RHS y) := h2
    _ = 2 * (C₀ + 2 * Lam) / lam * ∫ y in side δ, RHS y := by ring

/-- In a slab there is a level on which the integral of `f ≥ 0` is at most its mean. -/
theorem good_level (f : E3 → ℝ) (B : Set (Fin 2 → ℝ)) (hB : IsCompact B) (δ₁ δ₂ : ℝ)
    (h12 : δ₁ < δ₂) (hf0 : ∀ y, 0 ≤ f y)
    (hf : ContinuousOn f {y | ![y 0, y 1] ∈ B ∧ δ₁ ≤ y 2 ∧ y 2 ≤ δ₂}) :
    ∃ δ, δ₁ < δ ∧ δ < δ₂ ∧ ∫ z in B, f (onPlane δ z) ≤
      (δ₂ - δ₁)⁻¹ * ∫ y in {y : E3 | ![y 0, y 1] ∈ B ∧ δ₁ < y 2 ∧ y 2 < δ₂}, f y := by
  let e : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hs0 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have hs1 : (2 : Fin 3).succAbove 1 = 1 := by decide
  have he_symm : ∀ (s : ℝ) (z : Fin 2 → ℝ), e.symm (s, z) = onPlane s z := by
    intro s z
    apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · simp [e, onPlane]
    · ext j
      fin_cases j
      · simp [e, onPlane, Fin.removeNth, hs0]
      · simp [e, onPlane, Fin.removeNth, hs1]
  let S : Set E3 := {y : E3 | ![y 0, y 1] ∈ B ∧ δ₁ < y 2 ∧ y 2 < δ₂}
  have hpre : e.symm ⁻¹' S = Ioo δ₁ δ₂ ×ˢ B := by
    ext ⟨s, z⟩
    have hz : ![z 0, z 1] = z := by
      ext i
      fin_cases i <;> rfl
    simp only [mem_preimage, mem_setOf_eq, mem_prod, mem_Ioo, he_symm, S]
    have h0 : onPlane s z 0 = z 0 := rfl
    have h1 : onPlane s z 1 = z 1 := rfl
    have h2 : onPlane s z 2 = s := rfl
    rw [h0, h1, h2, hz]
    tauto
  let φ : ℝ × (Fin 2 → ℝ) → E3 := fun p => onPlane p.1 p.2
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun p : ℝ × (Fin 2 → ℝ) => p.2 0
      exact (continuous_apply 0).comp continuous_snd
    · change Continuous fun p : ℝ × (Fin 2 → ℝ) => p.2 1
      exact (continuous_apply 1).comp continuous_snd
    · exact continuous_fst
  have hφ_maps : MapsTo φ (Icc δ₁ δ₂ ×ˢ B) {y | ![y 0, y 1] ∈ B ∧ δ₁ ≤ y 2 ∧ y 2 ≤ δ₂} := by
    rintro ⟨s, z⟩ ⟨⟨hs1, hs2⟩, hzB⟩
    have hz : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
    change ![onPlane s z 0, onPlane s z 1] ∈ B ∧ δ₁ ≤ onPlane s z 2 ∧ onPlane s z 2 ≤ δ₂
    have h0 : onPlane s z 0 = z 0 := rfl
    have h1 : onPlane s z 1 = z 1 := rfl
    have h2 : onPlane s z 2 = s := rfl
    rw [h0, h1, h2, hz]
    exact ⟨hzB, hs1, hs2⟩
  have hint_cc : IntegrableOn (f ∘ φ) (Icc δ₁ δ₂ ×ˢ B) :=
    (hf.comp hφ_cont.continuousOn hφ_maps).integrableOn_compact (isCompact_Icc.prod hB)
  have hint_oo : IntegrableOn (f ∘ φ) (Ioo δ₁ δ₂ ×ˢ B) :=
    hint_cc.mono_set (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hint_prod : Integrable (f ∘ φ)
      ((volume.restrict (Ioo δ₁ δ₂)).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hint_oo
  let g : ℝ → ℝ := fun s => ∫ z in B, f (onPlane s z)
  have hg_int : IntegrableOn g (Ioo δ₁ δ₂) := hint_prod.integral_prod_left
  have hInt_eq : ∫ s in Ioo δ₁ δ₂, g s = ∫ y in S, f y := by
    have h1 : ∫ y in S, f y = ∫ p in Ioo δ₁ δ₂ ×ˢ B, f (onPlane p.1 p.2) := by
      conv_lhs => rw [← hmp.symm.map_eq]
      rw [e.symm.measurableEmbedding.setIntegral_map, hpre]
      refine setIntegral_congr_fun (measurableSet_Ioo.prod hB.isClosed.measurableSet) fun p _ => ?_
      rw [he_symm p.1 p.2]
    rw [h1]
    have h2 := integral_prod (f ∘ φ) hint_prod
    rw [Measure.prod_restrict] at h2
    exact h2.symm
  let M : ℝ := (δ₂ - δ₁)⁻¹ * ∫ y in S, f y
  by_contra h
  push_neg at h
  haveI : IsFiniteMeasure (volume.restrict (Ioo δ₁ δ₂)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hsub_int : Integrable (fun s => g s - M) (volume.restrict (Ioo δ₁ δ₂)) :=
    hg_int.sub (integrable_const M)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo δ₁ δ₂)] (fun s => g s - M) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      le_of_lt (sub_pos.mpr (h s hs.1 hs.2))
  have hsupp : Ioo δ₁ δ₂ ⊆ Function.support (fun s => g s - M) := fun s hs =>
    ne_of_gt (sub_pos.mpr (h s hs.1 hs.2))
  have hpos_meas : 0 < (volume.restrict (Ioo δ₁ δ₂)) (Function.support (fun s => g s - M)) := by
    calc 0 < volume (Ioo δ₁ δ₂) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h12)
      _ = (volume.restrict (Ioo δ₁ δ₂)) (Ioo δ₁ δ₂) := by
          rw [Measure.restrict_apply measurableSet_Ioo, inter_self]
      _ ≤ (volume.restrict (Ioo δ₁ δ₂)) (Function.support (fun s => g s - M)) :=
          measure_mono hsupp
  have hint_pos : 0 < ∫ s in Ioo δ₁ δ₂, (g s - M) :=
    (integral_pos_iff_support_of_nonneg_ae hnn hsub_int).mpr hpos_meas
  have hint_const : ∫ _ in Ioo δ₁ δ₂, M = ∫ y in S, f y := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h12.le), smul_eq_mul]
    dsimp only [M]
    exact mul_inv_cancel_left₀ (sub_ne_zero.mpr h12.ne') _
  have hint_zero : ∫ s in Ioo δ₁ δ₂, (g s - M) = 0 := by
    rw [integral_sub hg_int (integrable_const M), hInt_eq, hint_const, sub_self]
  linarith

end YauNodal.Boundary
