-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.CenterBounds

/-!
# The divergences of the three weighted fields
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary

private def projE3 (i : Fin 3) : E3 →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma hasFDerivAt_eval (i : Fin 3) (y : E3) :
    HasFDerivAt (fun x : E3 => x i) (projE3 i) y :=
  (projE3 i).hasFDerivAt

private lemma differentiableAt_eval (i : Fin 3) (y : E3) :
    DifferentiableAt ℝ (fun x : E3 => x i) y :=
  (hasFDerivAt_eval i y).differentiableAt

private lemma hasFDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ}
    {f' : ι → E3 →L[ℝ] ℝ} {y : E3} (h : ∀ i ∈ s, HasFDerivAt (f i) (f' i) y) :
    HasFDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℝ) y
  | insert a s ha ih =>
    have ha' : HasFDerivAt (f a) (f' a) y := h a (Finset.mem_insert_self a s)
    have hs' : HasFDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) y :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) :=
      funext fun x => by rw [Pi.add_apply]; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact ha'.add hs'

private lemma differentiableAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ} {y : E3}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    DifferentiableAt ℝ (fun x => ∑ i ∈ s, f i x) y :=
  (hasFDerivAt_finset_sum s (fun i hi => (h i hi).hasFDerivAt)).differentiableAt

private lemma fderiv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ} {y : E3}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) (v : E3) :
    fderiv ℝ (fun x => ∑ i ∈ s, f i x) y v = ∑ i ∈ s, fderiv ℝ (f i) y v := by
  rw [(hasFDerivAt_finset_sum s (fun i hi => (h i hi).hasFDerivAt)).fderiv]
  simp only [ContinuousLinearMap.sum_apply]

private lemma fderiv_mul_apply {f g : E3 → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (v : E3) :
    fderiv ℝ (fun x => f x * g x) y v = f y * fderiv ℝ g y v + g y * fderiv ℝ f y v := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  have hv := congrArg (fun (T : E3 →L[ℝ] ℝ) => T v) h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hv
  change fderiv ℝ (fun x => f x * g x) y v = _ at hv
  rw [hv]

private lemma fderiv_const_mul_apply (c : ℝ) {f : E3 → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f y) (v : E3) :
    fderiv ℝ (fun x => c * f x) y v = c * fderiv ℝ f y v := by
  have h := (hf.hasFDerivAt.const_mul c).fderiv
  have hv := congrArg (fun (T : E3 →L[ℝ] ℝ) => T v) h
  simpa [smul_eq_mul] using hv

private lemma fderiv_apply_coord {F : E3 → E3} {y : E3} (hF : DifferentiableAt ℝ F y)
    (v : E3) (i : Fin 3) :
    fderiv ℝ F y v i = fderiv ℝ (fun x => F x i) y v := by
  have h1 : HasFDerivAt F (ContinuousLinearMap.pi (fun j => fderiv ℝ (fun x => F x j) y)) y :=
    hasFDerivAt_pi.mpr (fun j => (differentiableAt_pi.mp hF j).hasFDerivAt)
  rw [h1.fderiv]
  rfl

private lemma dvg_smul {f : E3 → ℝ} {F : E3 → E3} {y : E3}
    (hf : DifferentiableAt ℝ f y) (hF : DifferentiableAt ℝ F y) :
    dvg (fun x => f x • F x) y =
      f y * dvg F y + ∑ i : Fin 3, fderiv ℝ f y (Pi.single i 1) * F y i := by
  have hsmul : HasFDerivAt (fun x => f x • F x)
      (f y • fderiv ℝ F y + (fderiv ℝ f y).smulRight (F y)) y :=
    hf.hasFDerivAt.smul hF.hasFDerivAt
  unfold dvg
  rw [hsmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

private lemma dvg_sub {F G : E3 → E3} {y : E3}
    (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) :
    dvg (fun x => F x - G x) y = dvg F y - dvg G y := by
  have hsub : HasFDerivAt (fun x => F x - G x) (fderiv ℝ F y - fderiv ℝ G y) y :=
    hF.hasFDerivAt.sub hG.hasFDerivAt
  unfold dvg
  rw [hsub.fderiv]
  simp only [ContinuousLinearMap.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]

private lemma dotProduct_mulVec_symm {A : Mat3} (hA : Aᵀ = A) (u v : E3) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsym : A j i = A i j := congrArg (fun N : Mat3 => N i j) hA
  rw [hsym]
  ring

private lemma rho_eq_sum (M : Mat3) (p x : E3) :
    rho M p x = ∑ i : Fin 3, ∑ j : Fin 3, M i j * ((x i - p i) * (x j - p j)) := by
  simp only [rho, dotProduct, mulVec, Pi.sub_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma differentiableAt_rho (M : Mat3) (p y : E3) :
    DifferentiableAt ℝ (rho M p) y := by
  have h : rho M p = fun x => ∑ i : Fin 3, ∑ j : Fin 3, M i j * ((x i - p i) * (x j - p j)) :=
    funext (rho_eq_sum M p)
  rw [h]
  refine differentiableAt_finset_sum Finset.univ fun i _ =>
    differentiableAt_finset_sum Finset.univ fun j _ => ?_
  exact (((differentiableAt_eval i y).sub (differentiableAt_const (p i))).mul
    ((differentiableAt_eval j y).sub (differentiableAt_const (p j)))).const_mul (M i j)

private lemma fderiv_rho (M : Mat3) (hM : Mᵀ = M) (p y : E3) (k : Fin 3) :
    fderiv ℝ (rho M p) y (Pi.single k 1) = 2 * zz M p y k := by
  have h : rho M p = fun x => ∑ i : Fin 3, ∑ j : Fin 3, M i j * ((x i - p i) * (x j - p j)) :=
    funext (rho_eq_sum M p)
  rw [h]
  have hdiff_sub : ∀ m : Fin 3, DifferentiableAt ℝ (fun x : E3 => x m - p m) y := fun m =>
    (differentiableAt_eval m y).sub (differentiableAt_const (p m))
  have hdiff_prod : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun x : E3 => (x i - p i) * (x j - p j)) y := fun i j =>
    (hdiff_sub i).mul (hdiff_sub j)
  have hdiff_ij : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun x : E3 => M i j * ((x i - p i) * (x j - p j))) y := fun i j =>
    (hdiff_prod i j).const_mul (M i j)
  rw [fderiv_finset_sum Finset.univ
    (fun i _ => differentiableAt_finset_sum Finset.univ fun j _ => hdiff_ij i j)]
  have hsub : ∀ m : Fin 3,
      fderiv ℝ (fun x : E3 => x m - p m) y (Pi.single k 1) = (Pi.single k 1 : E3) m := by
    intro m
    have hd : HasFDerivAt (fun x : E3 => x m - p m) (projE3 m - 0) y :=
      (hasFDerivAt_eval m y).sub (hasFDerivAt_const (p m) y)
    rw [hd.fderiv]
    simp [projE3]
  have hinner : ∀ i : Fin 3,
      fderiv ℝ (fun x => ∑ j : Fin 3, M i j * ((x i - p i) * (x j - p j))) y (Pi.single k 1) =
        ∑ j : Fin 3, (M i j * ((y i - p i) * (Pi.single k 1 : E3) j) +
          M i j * ((y j - p j) * (Pi.single k 1 : E3) i)) := by
    intro i
    rw [fderiv_finset_sum Finset.univ (fun j _ => hdiff_ij i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul_apply (M i j) (hdiff_prod i j)]
    rw [fderiv_mul_apply (hdiff_sub i) (hdiff_sub j)]
    rw [hsub i, hsub j]
    ring
  simp_rw [hinner, Finset.sum_add_distrib]
  have hsym : ∀ i j : Fin 3, M i j = M j i := fun i j =>
    congrArg (fun N : Mat3 => N j i) hM
  have h1 : (∑ i : Fin 3, ∑ j : Fin 3, M i j * ((y i - p i) * (Pi.single k 1 : E3) j)) =
      zz M p y k := by
    have h1i : ∀ i : Fin 3,
        (∑ j : Fin 3, M i j * ((y i - p i) * (Pi.single k 1 : E3) j)) = M k i * (y i - p i) := by
      intro i
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [hsym i k]
    simp_rw [h1i]
    rfl
  have h2 : (∑ i : Fin 3, ∑ j : Fin 3, M i j * ((y j - p j) * (Pi.single k 1 : E3) i)) =
      zz M p y k := by
    rw [Finset.sum_comm]
    have h2j : ∀ j : Fin 3,
        (∑ i : Fin 3, M i j * ((y j - p j) * (Pi.single k 1 : E3) i)) = M k j * (y j - p j) := by
      intro j
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    simp_rw [h2j]
    rfl
  rw [h1, h2]
  ring

private lemma hasDerivAt_max_zero_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ (n + 2)) (((n : ℝ) + 2) * max t 0 ^ (n + 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ => max s 0 ^ (n + 2)) =ᶠ[nhds t] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_right (le_of_lt hs), zero_pow (Nat.succ_ne_zero _)]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    have hval : ((n : ℝ) + 2) * max t 0 ^ (n + 1) = 0 := by
      rw [max_eq_right (le_of_lt ht), zero_pow (Nat.succ_ne_zero _), mul_zero]
    rw [hval]
    exact h0.congr_of_eventuallyEq hev
  · have hval : ((n : ℝ) + 2) * max (0 : ℝ) 0 ^ (n + 1) = 0 := by
      rw [max_self, zero_pow (Nat.succ_ne_zero _), mul_zero]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ s : ℝ,
        ‖s⁻¹ • (max (0 + s) 0 ^ (n + 2) - max (0 : ℝ) 0 ^ (n + 2))‖ ≤ |s| ^ (n + 1) := by
      intro s
      simp only [zero_add, max_self, zero_pow (Nat.succ_ne_zero _), sub_zero, smul_eq_mul,
        Real.norm_eq_abs]
      by_cases hs : 0 < s
      · rw [max_eq_left hs.le, abs_mul, abs_inv, abs_pow, abs_of_pos hs, pow_succ',
          ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      · rw [max_eq_right (le_of_not_gt hs), zero_pow (Nat.succ_ne_zero _), mul_zero, abs_zero]
        positivity
    have htend : Filter.Tendsto (fun s : ℝ => |s| ^ (n + 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Continuous (fun s : ℝ => |s| ^ (n + 1)) := continuous_abs.pow (n + 1)
      have h0 := hc.tendsto 0
      simpa [zero_pow (Nat.succ_ne_zero n)] using h0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm hbound htend
  · have hev : (fun s : ℝ => max s 0 ^ (n + 2)) =ᶠ[nhds t] (fun s : ℝ => s ^ (n + 2)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_left (le_of_lt hs)]
    have hp : HasDerivAt (fun s : ℝ => s ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * t ^ (n + 1)) t := by
      simpa using hasDerivAt_pow (n + 2) t
    have hval : ((n : ℝ) + 2) * max t 0 ^ (n + 1) = ((n + 2 : ℕ) : ℝ) * t ^ (n + 1) := by
      rw [max_eq_left (le_of_lt ht)]
      push_cast
      rfl
    rw [hval]
    exact hp.congr_of_eventuallyEq hev

private lemma hasFDerivAt_wt_pow (n : ℕ) (M : Mat3) (p : E3) (r : ℝ) (y : E3) :
    HasFDerivAt (fun x => wt M p r x ^ (n + 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (((n : ℝ) + 2) * wt M p r y ^ (n + 1))).comp
        (0 - fderiv ℝ (rho M p) y)) y := by
  have h1 := hasDerivAt_max_zero_pow n (r ^ 2 - rho M p y)
  have h2 : HasFDerivAt (fun x => r ^ 2 - rho M p x) (0 - fderiv ℝ (rho M p) y) y :=
    (hasFDerivAt_const (r ^ 2) y).sub (differentiableAt_rho M p y).hasFDerivAt
  exact h1.hasFDerivAt.comp y h2

private lemma differentiableAt_wt_pow (n : ℕ) (M : Mat3) (p : E3) (r : ℝ) (y : E3) :
    DifferentiableAt ℝ (fun x => wt M p r x ^ (n + 2)) y :=
  (hasFDerivAt_wt_pow n M p r y).differentiableAt

private lemma fderiv_wt_pow (n : ℕ) (M : Mat3) (hM : Mᵀ = M) (p : E3) (r : ℝ) (y : E3)
    (k : Fin 3) :
    fderiv ℝ (fun x => wt M p r x ^ (n + 2)) y (Pi.single k 1) =
      -(2 * ((n : ℝ) + 2)) * wt M p r y ^ (n + 1) * zz M p y k := by
  rw [(hasFDerivAt_wt_pow n M p r y).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, zero_sub, smul_eq_mul]
  rw [fderiv_rho M hM p y k]
  ring

private lemma fderiv_wt_sq (M : Mat3) (hM : Mᵀ = M) (p : E3) (r : ℝ) (y : E3) (k : Fin 3) :
    fderiv ℝ (fun x => wt M p r x ^ 2) y (Pi.single k 1) =
      -4 * wt M p r y * zz M p y k := by
  have h := fderiv_wt_pow 0 M hM p r y k
  simp only [Nat.zero_add, Nat.cast_zero, zero_add, pow_one] at h
  linarith

private lemma fderiv_wt_cube (M : Mat3) (hM : Mᵀ = M) (p : E3) (r : ℝ) (y : E3) (k : Fin 3) :
    fderiv ℝ (fun x => wt M p r x ^ 3) y (Pi.single k 1) =
      -6 * wt M p r y ^ 2 * zz M p y k := by
  have h := fderiv_wt_pow 1 M hM p r y k
  have h12 : (1 : ℕ) + 2 = 3 := rfl
  have h11 : (1 : ℕ) + 1 = 2 := rfl
  simp only [h12, h11, Nat.cast_one] at h
  linarith

private lemma differentiableAt_P {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) {y : E3} (hy : y ∈ U) (hyδ : δ < y 2) :
    DifferentiableAt ℝ S.P y := by
  rw [differentiableAt_pi]
  intro i
  have hg := differentiableAt_pi.mp (S.diffg y hy hyδ)
  exact differentiableAt_finset_sum Finset.univ fun j _ =>
    (S.diffA y hy hyδ i j).mul (hg j)

private lemma en_eq_sum {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (x : E3) :
    S.en x = ∑ i : Fin 3, ∑ j : Fin 3, S.A x i j * (S.g x i * S.g x j) := by
  simp only [OneSided.en, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma differentiableAt_en {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) {y : E3} (hy : y ∈ U) (hyδ : δ < y 2) :
    DifferentiableAt ℝ S.en y := by
  have h : S.en = fun x => ∑ i : Fin 3, ∑ j : Fin 3, S.A x i j * (S.g x i * S.g x j) :=
    funext (en_eq_sum S)
  rw [h]
  have hg := differentiableAt_pi.mp (S.diffg y hy hyδ)
  refine differentiableAt_finset_sum Finset.univ fun i _ =>
    differentiableAt_finset_sum Finset.univ fun j _ => ?_
  exact (S.diffA y hy hyδ i j).mul ((hg i).mul (hg j))

private lemma fderiv_en {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) {y : E3} (hy : y ∈ U) (hyδ : δ < y 2) (k : Fin 3) :
    fderiv ℝ S.en y (Pi.single k 1) =
      (∑ i : Fin 3, ∑ j : Fin 3,
          fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j) +
        2 * ∑ j : Fin 3, S.P y j * fderiv ℝ (fun x => S.g x j) y (Pi.single k 1) := by
  have h : S.en = fun x => ∑ i : Fin 3, ∑ j : Fin 3, S.A x i j * (S.g x i * S.g x j) :=
    funext (en_eq_sum S)
  rw [h]
  have hg := differentiableAt_pi.mp (S.diffg y hy hyδ)
  have hdiff_ij : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun x => S.A x i j * (S.g x i * S.g x j)) y := fun i j =>
    (S.diffA y hy hyδ i j).mul ((hg i).mul (hg j))
  rw [fderiv_finset_sum Finset.univ
    (fun i _ => differentiableAt_finset_sum Finset.univ fun j _ => hdiff_ij i j)]
  have hinner : ∀ i : Fin 3,
      fderiv ℝ (fun x => ∑ j : Fin 3, S.A x i j * (S.g x i * S.g x j)) y (Pi.single k 1) =
        ∑ j : Fin 3,
          (fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j +
            S.A y i j * S.g y i * fderiv ℝ (fun x => S.g x j) y (Pi.single k 1) +
            S.A y i j * S.g y j * fderiv ℝ (fun x => S.g x i) y (Pi.single k 1)) := by
    intro i
    rw [fderiv_finset_sum Finset.univ (fun j _ => hdiff_ij i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgigj : DifferentiableAt ℝ (fun x => S.g x i * S.g x j) y := (hg i).mul (hg j)
    rw [fderiv_mul_apply (S.diffA y hy hyδ i j) hgigj]
    rw [fderiv_mul_apply (hg i) (hg j)]
    ring
  simp_rw [hinner, Finset.sum_add_distrib]
  have hsym : ∀ i j : Fin 3, S.A y i j = S.A y j i := fun i j =>
    congrArg (fun N : Mat3 => N j i) (S.symm y hy hyδ.le)
  have hsum1 :
      (∑ i : Fin 3, ∑ j : Fin 3,
          S.A y i j * S.g y i * fderiv ℝ (fun x => S.g x j) y (Pi.single k 1)) =
        ∑ j : Fin 3, S.P y j * fderiv ℝ (fun x => S.g x j) y (Pi.single k 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [OneSided.P, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym i j]
  have hsum2 :
      (∑ i : Fin 3, ∑ j : Fin 3,
          S.A y i j * S.g y j * fderiv ℝ (fun x => S.g x i) y (Pi.single k 1)) =
        ∑ j : Fin 3, S.P y j * fderiv ℝ (fun x => S.g x j) y (Pi.single k 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [OneSided.P, mulVec, dotProduct, Finset.sum_mul]
  rw [hsum1, hsum2]
  ring

private def dotCLM : E3 →L[ℝ] (E3 →L[ℝ] ℝ) :=
  ∑ i : Fin 3, (projE3 i).smulRight (projE3 i)

private lemma dotCLM_apply (u v : E3) : dotCLM u v = ∑ i : Fin 3, u i * v i := by
  simp only [dotCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rfl

private lemma dotCLM_apply_single (u : E3) (k : Fin 3) :
    dotCLM u (Pi.single k 1) = u k := by
  rw [dotCLM_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma hasFDerivAt_v_eq_dotCLM {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) {z : E3} (hz : z ∈ U) (hzδ : δ < z 2) :
    HasFDerivAt S.v (dotCLM (S.g z)) z := by
  obtain ⟨hv, hgrad⟩ := S.gradv z hz hzδ
  have hEq : fderiv ℝ S.v z = dotCLM (S.g z) := by
    ext ξ
    have hξ : ξ = ∑ i : Fin 3, ξ i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
    conv_lhs => rw [hξ]
    rw [map_sum, dotCLM_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hgrad i, mul_comm]
  rw [← hEq]
  exact hv.hasFDerivAt

private lemma fderiv_g_symm {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) {y : E3} (hy : y ∈ U) (hyδ : δ < y 2) (i k : Fin 3) :
    fderiv ℝ (fun x => S.g x k) y (Pi.single i 1) =
      fderiv ℝ (fun x => S.g x i) y (Pi.single k 1) := by
  have hopen : IsOpen (U ∩ {z : E3 | δ < z 2}) :=
    S.isOpen.inter (isOpen_lt continuous_const (continuous_apply 2))
  have hfv : ∀ᶠ z in nhds y, HasFDerivAt S.v (dotCLM (S.g z)) z := by
    filter_upwards [hopen.mem_nhds ⟨hy, hyδ⟩] with z hz
    exact hasFDerivAt_v_eq_dotCLM S hz.1 hz.2
  have hg : DifferentiableAt ℝ S.g y := S.diffg y hy hyδ
  have hf' : HasFDerivAt (fun z => dotCLM (S.g z)) (dotCLM.comp (fderiv ℝ S.g y)) y :=
    dotCLM.hasFDerivAt.comp y hg.hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually hfv hf' (Pi.single i 1) (Pi.single k 1)
  simp only [ContinuousLinearMap.comp_apply, dotCLM_apply_single] at hsym
  rw [← fderiv_apply_coord hg, ← fderiv_apply_coord hg]
  exact hsym

private lemma dvg_Xi {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) (hX : DifferentiableAt ℝ (S.X Ap p) y) :
    DifferentiableAt ℝ (S.Xi Ap p) y ∧
      dvg (S.Xi Ap p) y =
        S.en y * dvg (S.X Ap p) y +
          (∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
            S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j) -
          2 * (∑ i : Fin 3, ∑ k : Fin 3,
            S.P y i * fderiv ℝ (S.X Ap p) y (Pi.single i 1) k * S.g y k) -
          2 * (S.X Ap p y ⬝ᵥ S.g y) * (S.c y * S.v y) := by
  have hen : DifferentiableAt ℝ S.en y := differentiableAt_en S hy hyδ
  have hP : DifferentiableAt ℝ S.P y := differentiableAt_P S hy hyδ
  have hX_coord := differentiableAt_pi.mp hX
  have hg_coord := differentiableAt_pi.mp (S.diffg y hy hyδ)
  have hXg_term : ∀ k : Fin 3, DifferentiableAt ℝ (fun x => S.X Ap p x k * S.g x k) y := fun k =>
    (hX_coord k).mul (hg_coord k)
  have hXg : DifferentiableAt ℝ (fun x => S.X Ap p x ⬝ᵥ S.g x) y :=
    differentiableAt_finset_sum Finset.univ fun k _ => hXg_term k
  have h1 : DifferentiableAt ℝ (fun x => S.en x • S.X Ap p x) y := hen.smul hX
  have h2s : DifferentiableAt ℝ (fun x => 2 * (S.X Ap p x ⬝ᵥ S.g x)) y := hXg.const_mul 2
  have h2 : DifferentiableAt ℝ (fun x => (2 * (S.X Ap p x ⬝ᵥ S.g x)) • S.P x) y := h2s.smul hP
  refine ⟨h1.sub h2, ?_⟩
  show dvg (fun x => S.en x • S.X Ap p x - (2 * (S.X Ap p x ⬝ᵥ S.g x)) • S.P x) y = _
  rw [dvg_sub h1 h2, dvg_smul hen hX, dvg_smul h2s hP]
  have hdvgP : dvg S.P y = S.c y * S.v y := S.eqn y hy hyδ
  rw [hdvgP]
  have hsum_en :
      (∑ k : Fin 3, fderiv ℝ S.en y (Pi.single k 1) * S.X Ap p y k) =
        (∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j) +
        2 * (∑ k : Fin 3, ∑ j : Fin 3,
          S.X Ap p y k * S.P y j * fderiv ℝ (fun x => S.g x j) y (Pi.single k 1)) := by
    have hterm : ∀ k : Fin 3,
        fderiv ℝ S.en y (Pi.single k 1) * S.X Ap p y k =
          (∑ i : Fin 3, ∑ j : Fin 3,
            S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j) +
          2 * (∑ j : Fin 3,
            S.X Ap p y k * S.P y j * fderiv ℝ (fun x => S.g x j) y (Pi.single k 1)) := by
      intro k
      rw [fderiv_en S hy hyδ k, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_Xg :
      (∑ i : Fin 3,
          fderiv ℝ (fun x => 2 * (S.X Ap p x ⬝ᵥ S.g x)) y (Pi.single i 1) * S.P y i) =
        2 * (∑ i : Fin 3, ∑ k : Fin 3,
          S.P y i * S.X Ap p y k * fderiv ℝ (fun x => S.g x k) y (Pi.single i 1)) +
        2 * (∑ i : Fin 3, ∑ k : Fin 3,
          S.P y i * fderiv ℝ (S.X Ap p) y (Pi.single i 1) k * S.g y k) := by
    have hterm : ∀ i : Fin 3,
        fderiv ℝ (fun x => 2 * (S.X Ap p x ⬝ᵥ S.g x)) y (Pi.single i 1) * S.P y i =
          2 * (∑ k : Fin 3,
            S.P y i * S.X Ap p y k * fderiv ℝ (fun x => S.g x k) y (Pi.single i 1)) +
          2 * (∑ k : Fin 3,
            S.P y i * fderiv ℝ (S.X Ap p) y (Pi.single i 1) k * S.g y k) := by
      intro i
      rw [fderiv_const_mul_apply 2 hXg]
      have hfXg :
          fderiv ℝ (fun x => S.X Ap p x ⬝ᵥ S.g x) y (Pi.single i 1) =
            ∑ k : Fin 3,
              (S.X Ap p y k * fderiv ℝ (fun x => S.g x k) y (Pi.single i 1) +
                S.g y k * fderiv ℝ (S.X Ap p) y (Pi.single i 1) k) := by
        change fderiv ℝ (fun x => ∑ k : Fin 3, S.X Ap p x k * S.g x k) y (Pi.single i 1) = _
        rw [fderiv_finset_sum Finset.univ (fun k _ => hXg_term k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [fderiv_mul_apply (hX_coord k) (hg_coord k), ← fderiv_apply_coord hX]
      rw [hfXg, Finset.sum_add_distrib, mul_add, add_mul, mul_assoc, mul_assoc,
        Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> (congr 1; refine Finset.sum_congr rfl fun k _ => by ring)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcancel :
      (∑ k : Fin 3, ∑ j : Fin 3,
          S.X Ap p y k * S.P y j * fderiv ℝ (fun x => S.g x j) y (Pi.single k 1)) =
        (∑ i : Fin 3, ∑ k : Fin 3,
          S.P y i * S.X Ap p y k * fderiv ℝ (fun x => S.g x k) y (Pi.single i 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_g_symm S hy hyδ i k]
    ring
  rw [hsum_en, hsum_Xg, hcancel]
  ring

/-- The field `w² v² A Z`. -/
theorem field_one {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (δ : ℝ) (U : Set E3) (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3),
      Center S p Ap → ∀ r : ℝ, 0 < r → ∀ y ∈ U, δ < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
      DifferentiableAt ℝ (fun y => (wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) • (S.A y *ᵥ zz Ap⁻¹ p y)) y ∧
        |dvg (fun y => (wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) • (S.A y *ᵥ zz Ap⁻¹ p y)) y -
          (3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 + 2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
            4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2)| ≤
          K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 := by
  obtain ⟨K₁, hK₁, hcb⟩ := center_bounds hlam hLam hC₀
  obtain ⟨K₂, hK₂, hcd⟩ := center_derivative hlam hLam hC₀
  refine ⟨K₂, hK₂, fun δ U S p Ap hS r _hr y hy hyδ hyp hy1 => ?_⟩
  obtain ⟨hM, _, _, _, hrho_bound, _, _⟩ := hcb δ U S p Ap hS
  obtain ⟨⟨hAZ_diff, hAZ_dvg⟩, _⟩ := hcd δ U S p Ap hS y hy hyδ hyp hy1
  obtain ⟨hv, hgrad⟩ := S.gradv y hy hyδ
  have hw2 : DifferentiableAt ℝ (fun x => wt Ap⁻¹ p r x ^ 2) y :=
    differentiableAt_wt_pow 0 Ap⁻¹ p r y
  have hv2 : DifferentiableAt ℝ (fun x => S.v x ^ 2) y := by
    have : (fun x => S.v x ^ 2) = fun x => S.v x * S.v x := funext fun x => sq (S.v x)
    rw [this]
    exact hv.mul hv
  have hw2v2 : DifferentiableAt ℝ (fun x => wt Ap⁻¹ p r x ^ 2 * S.v x ^ 2) y := hw2.mul hv2
  refine ⟨hw2v2.smul hAZ_diff, ?_⟩
  have hfv2 : ∀ i : Fin 3,
      fderiv ℝ (fun x => S.v x ^ 2) y (Pi.single i 1) = 2 * S.v y * S.g y i := by
    intro i
    have : (fun x => S.v x ^ 2) = fun x => S.v x * S.v x := funext fun x => sq (S.v x)
    rw [this, fderiv_mul_apply hv hv, hgrad i]
    ring
  have hrho_ne : rho Ap⁻¹ p y ≠ 0 := by
    have hpos : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyp))
    have hle : ‖y - p‖ ^ 2 ≤ K₁ * rho Ap⁻¹ p y := (hrho_bound y).1
    intro h0
    rw [h0, mul_zero] at hle
    linarith
  have hZAZ : zz Ap⁻¹ p y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y) = rho Ap⁻¹ p y * S.gam Ap p y := by
    rw [OneSided.gam, mul_div_cancel₀ _ hrho_ne]
  have hgAZ : S.g y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y) = S.zP Ap p y :=
    dotProduct_mulVec_symm (S.symm y hy hyδ.le) (S.g y) (zz Ap⁻¹ p y)
  have hdvg :
      dvg (fun x => (wt Ap⁻¹ p r x ^ 2 * S.v x ^ 2) • (S.A x *ᵥ zz Ap⁻¹ p x)) y =
        wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 * dvg (fun x => S.A x *ᵥ zz Ap⁻¹ p x) y +
          2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
          4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2 := by
    rw [dvg_smul hw2v2 hAZ_diff]
    have hsum :
        (∑ i : Fin 3, fderiv ℝ (fun x => wt Ap⁻¹ p r x ^ 2 * S.v x ^ 2) y (Pi.single i 1) *
            (S.A y *ᵥ zz Ap⁻¹ p y) i) =
          2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
            4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2 := by
      have hterm : ∀ i : Fin 3,
          fderiv ℝ (fun x => wt Ap⁻¹ p r x ^ 2 * S.v x ^ 2) y (Pi.single i 1) *
              (S.A y *ᵥ zz Ap⁻¹ p y) i =
            (2 * wt Ap⁻¹ p r y ^ 2 * S.v y) * (S.g y i * (S.A y *ᵥ zz Ap⁻¹ p y) i) -
              (4 * wt Ap⁻¹ p r y * S.v y ^ 2) * (zz Ap⁻¹ p y i * (S.A y *ᵥ zz Ap⁻¹ p y) i) := by
        intro i
        rw [fderiv_mul_apply hw2 hv2, hfv2 i, fderiv_wt_sq Ap⁻¹ hM p r y i]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (2 * wt Ap⁻¹ p r y ^ 2 * S.v y) * (S.g y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y)) -
        (4 * wt Ap⁻¹ p r y * S.v y ^ 2) * (zz Ap⁻¹ p y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y)) = _
      rw [hgAZ, hZAZ]
      ring
    rw [hsum]
    ring
  rw [hdvg]
  have hdiff :
      wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 * dvg (fun x => S.A x *ᵥ zz Ap⁻¹ p x) y +
          2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
          4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2 -
        (3 * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 + 2 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y -
          4 * wt Ap⁻¹ p r y * rho Ap⁻¹ p y * S.gam Ap p y * S.v y ^ 2) =
        (wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2) * (dvg (fun x => S.A x *ᵥ zz Ap⁻¹ p x) y - 3) := by
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2)]
  calc wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 * |dvg (fun x => S.A x *ᵥ zz Ap⁻¹ p x) y - 3|
      ≤ wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 * (K₂ * ‖y - p‖) :=
        mul_le_mul_of_nonneg_left hAZ_dvg (by positivity)
    _ = K₂ * ‖y - p‖ * wt Ap⁻¹ p r y ^ 2 * S.v y ^ 2 := by ring

/-- The field `w³ v P`. -/
theorem field_two {lam Lam C₀ : ℝ} (hlam : 0 < lam) (δ : ℝ) (U : Set E3)
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (hS : Center S p Ap) (r : ℝ) (y : E3)
    (hy : y ∈ U) (hyδ : δ < y 2) :
    DifferentiableAt ℝ (fun y => (wt Ap⁻¹ p r y ^ 3 * S.v y) • S.P y) y ∧
      dvg (fun y => (wt Ap⁻¹ p r y ^ 3 * S.v y) • S.P y) y =
        wt Ap⁻¹ p r y ^ 3 * (S.en y + S.c y * S.v y ^ 2) -
          6 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y := by
  have _ := hlam
  have hM : (Ap⁻¹)ᵀ = Ap⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS.symm]
  have hw3 : DifferentiableAt ℝ (fun x => wt Ap⁻¹ p r x ^ 3) y :=
    differentiableAt_wt_pow 1 Ap⁻¹ p r y
  obtain ⟨hv, hgrad⟩ := S.gradv y hy hyδ
  have hP : DifferentiableAt ℝ S.P y := differentiableAt_P S hy hyδ
  have hw3v : DifferentiableAt ℝ (fun x => wt Ap⁻¹ p r x ^ 3 * S.v x) y := hw3.mul hv
  refine ⟨hw3v.smul hP, ?_⟩
  rw [dvg_smul hw3v hP]
  have hdvgP : dvg S.P y = S.c y * S.v y := S.eqn y hy hyδ
  rw [hdvgP]
  have hsum :
      (∑ i : Fin 3, fderiv ℝ (fun x => wt Ap⁻¹ p r x ^ 3 * S.v x) y (Pi.single i 1) * S.P y i) =
        wt Ap⁻¹ p r y ^ 3 * S.en y - 6 * wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y := by
    have hterm : ∀ i : Fin 3,
        fderiv ℝ (fun x => wt Ap⁻¹ p r x ^ 3 * S.v x) y (Pi.single i 1) * S.P y i =
          wt Ap⁻¹ p r y ^ 3 * (S.g y i * S.P y i) -
            (6 * wt Ap⁻¹ p r y ^ 2 * S.v y) * (zz Ap⁻¹ p y i * S.P y i) := by
      intro i
      rw [fderiv_mul_apply hw3 hv, hgrad i, fderiv_wt_cube Ap⁻¹ hM p r y i]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change wt Ap⁻¹ p r y ^ 3 * S.en y - (6 * wt Ap⁻¹ p r y ^ 2 * S.v y) * S.zP Ap p y = _
    ring
  rw [hsum]
  ring

private lemma abs_mul_abs_le_of_sq_le {a b M : ℝ} (ha : a ^ 2 ≤ M) (hb : b ^ 2 ≤ M) :
    |a| * |b| ≤ M := by
  have hsq : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
  have h1a : |a| ^ 2 = a ^ 2 := sq_abs a
  have h1b : |b| ^ 2 = b ^ 2 := sq_abs b
  have hexp : (|a| - |b|) ^ 2 = |a| ^ 2 - 2 * (|a| * |b|) + |b| ^ 2 := by ring
  linarith only [ha, hb, hsq, h1a, h1b, hexp]

private lemma two_mul_abs_le {lam a b e : ℝ} (hlam : 0 < lam) (he : 0 ≤ e) (ha : a ^ 2 ≤ e / lam) :
    2 * |a| * |b| ≤ (lam⁻¹ + 1) * (e + b ^ 2) := by
  have hsq : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
  have h1a : |a| ^ 2 = a ^ 2 := sq_abs a
  have h1b : |b| ^ 2 = b ^ 2 := sq_abs b
  have hexp1 : (|a| - |b|) ^ 2 = |a| ^ 2 - 2 * |a| * |b| + |b| ^ 2 := by ring
  have h1 : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by linarith only [hsq, h1a, h1b, hexp1]
  have hprod : 0 ≤ lam⁻¹ * b ^ 2 := mul_nonneg (inv_pos.mpr hlam).le (sq_nonneg b)
  have hexp2 : (lam⁻¹ + 1) * (e + b ^ 2) = e / lam + b ^ 2 + e + lam⁻¹ * b ^ 2 := by
    rw [div_eq_inv_mul]; ring
  linarith only [h1, ha, he, hprod, hexp2]

private lemma en_nonneg {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (hlam : 0 < lam) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) :
    0 ≤ S.en y := by
  have hgg_nonneg : 0 ≤ S.g y ⬝ᵥ S.g y :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (S.g y i)
  exact le_trans (mul_nonneg hlam.le hgg_nonneg) (S.lower y hy hyδ.le (S.g y))

private lemma g_sq_le_en_div {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (hlam : 0 < lam) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) (k : Fin 3) :
    S.g y k ^ 2 ≤ S.en y / lam := by
  have hlower : lam * (S.g y ⬝ᵥ S.g y) ≤ S.en y := S.lower y hy hyδ.le (S.g y)
  have hle : S.g y k ^ 2 ≤ S.g y ⬝ᵥ S.g y := by
    rw [sq]
    exact Finset.single_le_sum (f := fun i => S.g y i * S.g y i)
      (fun i _ => mul_self_nonneg (S.g y i)) (Finset.mem_univ k)
  rw [le_div_iff₀ hlam]
  calc S.g y k ^ 2 * lam = lam * S.g y k ^ 2 := mul_comm _ _
    _ ≤ lam * (S.g y ⬝ᵥ S.g y) := mul_le_mul_of_nonneg_left hle hlam.le
    _ ≤ S.en y := hlower

private lemma P_mul_g_le {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (hlam : 0 < lam) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) {K₁ : ℝ} (hK₁ : 0 < K₁)
    (hA_bound : ∀ i j, |S.A y i j| ≤ K₁) (i k : Fin 3) :
    |S.P y i| * |S.g y k| ≤ 3 * K₁ * (S.en y / lam) := by
  have hPi : |S.P y i| ≤ ∑ j : Fin 3, K₁ * |S.g y j| := by
    calc |S.P y i| = |∑ j : Fin 3, S.A y i j * S.g y j| := rfl
      _ ≤ ∑ j : Fin 3, |S.A y i j * S.g y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 3, K₁ * |S.g y j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hA_bound i j) (abs_nonneg _)
  calc |S.P y i| * |S.g y k|
      ≤ (∑ j : Fin 3, K₁ * |S.g y j|) * |S.g y k| :=
        mul_le_mul_of_nonneg_right hPi (abs_nonneg _)
    _ = ∑ j : Fin 3, K₁ * (|S.g y j| * |S.g y k|) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ _ : Fin 3, K₁ * (S.en y / lam) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (abs_mul_abs_le_of_sq_le (g_sq_le_en_div S hlam hy hyδ j)
              (g_sq_le_en_div S hlam hy hyδ k)) hK₁.le
    _ = 3 * K₁ * (S.en y / lam) := by simp only [Fin.sum_univ_three]; ring

private lemma z_dot_Xi {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2)
    (hZX : zz Ap⁻¹ p y ⬝ᵥ S.X Ap p y = rho Ap⁻¹ p y) :
    zz Ap⁻¹ p y ⬝ᵥ S.Xi Ap p y =
      rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y := by
  have hXg_eq : S.X Ap p y ⬝ᵥ S.g y = S.zP Ap p y / S.gam Ap p y := by
    simp only [OneSided.X, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm, dotProduct_mulVec_symm (S.symm y hy hyδ.le)]
    change (S.gam Ap p y)⁻¹ * S.zP Ap p y = S.zP Ap p y / S.gam Ap p y
    rw [div_eq_inv_mul]
  simp only [OneSided.Xi, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hZX, hXg_eq]
  change S.en y * rho Ap⁻¹ p y - 2 * (S.zP Ap p y / S.gam Ap p y) * S.zP Ap p y = _
  ring

private lemma dvg_wt_cube_Xi_sub {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (r : ℝ) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) (hM : (Ap⁻¹)ᵀ = Ap⁻¹)
    (hXi_diff : DifferentiableAt ℝ (S.Xi Ap p) y)
    (hZX : zz Ap⁻¹ p y ⬝ᵥ S.X Ap p y = rho Ap⁻¹ p y) :
    dvg (fun x => wt Ap⁻¹ p r x ^ 3 • S.Xi Ap p x) y -
        (wt Ap⁻¹ p r y ^ 3 * S.en y - 6 * wt Ap⁻¹ p r y ^ 2 *
          (rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y)) =
      wt Ap⁻¹ p r y ^ 3 * (dvg (S.Xi Ap p) y - S.en y) := by
  have hw3 : DifferentiableAt ℝ (fun x => wt Ap⁻¹ p r x ^ 3) y :=
    differentiableAt_wt_pow 1 Ap⁻¹ p r y
  rw [dvg_smul hw3 hXi_diff]
  have hsum :
      (∑ i : Fin 3, fderiv ℝ (fun x => wt Ap⁻¹ p r x ^ 3) y (Pi.single i 1) *
          S.Xi Ap p y i) =
        -6 * wt Ap⁻¹ p r y ^ 2 *
          (rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y) := by
    have hterm : ∀ i : Fin 3,
        fderiv ℝ (fun x => wt Ap⁻¹ p r x ^ 3) y (Pi.single i 1) * S.Xi Ap p y i =
          (-6 * wt Ap⁻¹ p r y ^ 2) * (zz Ap⁻¹ p y i * S.Xi Ap p y i) := by
      intro i
      rw [fderiv_wt_cube Ap⁻¹ hM p r y i]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change (-6 * wt Ap⁻¹ p r y ^ 2) * (zz Ap⁻¹ p y ⬝ᵥ S.Xi Ap p y) = _
    rw [z_dot_Xi S p Ap hy hyδ hZX]
  rw [hsum]
  ring

private lemma bound_Xi_T1 {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (hlam : 0 < lam) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) {K₂ : ℝ}
    (hDX : ∀ i k, |fderiv ℝ (S.X Ap p) y (Pi.single k 1) i - (if i = k then 1 else 0)| ≤
      K₂ * ‖y - p‖) :
    |S.en y * (dvg (S.X Ap p) y - 3)| ≤ 3 * K₂ * ‖y - p‖ * S.en y := by
  have hen_nonneg : 0 ≤ S.en y := en_nonneg S hlam hy hyδ
  have hdvgX : |dvg (S.X Ap p) y - 3| ≤ 3 * K₂ * ‖y - p‖ := by
    have hsub : dvg (S.X Ap p) y - 3 =
        ∑ i : Fin 3, (fderiv ℝ (S.X Ap p) y (Pi.single i 1) i - (if i = i then 1 else 0)) := by
      simp only [dvg, ↓reduceIte, Finset.sum_sub_distrib, Fin.sum_univ_three]
      ring
    rw [hsub]
    calc |∑ i : Fin 3, (fderiv ℝ (S.X Ap p) y (Pi.single i 1) i - (if i = i then 1 else 0))|
        ≤ ∑ i : Fin 3, |fderiv ℝ (S.X Ap p) y (Pi.single i 1) i - (if i = i then 1 else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 3, (K₂ * ‖y - p‖) := Finset.sum_le_sum fun i _ => hDX i i
      _ = 3 * K₂ * ‖y - p‖ := by simp only [Fin.sum_univ_three]; ring
  rw [abs_mul, abs_of_nonneg hen_nonneg]
  calc S.en y * |dvg (S.X Ap p) y - 3|
      ≤ S.en y * (3 * K₂ * ‖y - p‖) := mul_le_mul_of_nonneg_left hdvgX hen_nonneg
    _ = 3 * K₂ * ‖y - p‖ * S.en y := by ring

private lemma bound_Xi_T2 {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (hlam : 0 < lam) (hC₀ : 0 < C₀) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) {K₁ : ℝ} (hK₁ : 0 < K₁)
    (hX_norm : ‖S.X Ap p y‖ ≤ K₁ * ‖y - p‖) :
    |∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j| ≤
      27 * K₁ * C₀ / lam * ‖y - p‖ * S.en y := by
  have hX_coord_bound : ∀ k : Fin 3, |S.X Ap p y k| ≤ K₁ * ‖y - p‖ := fun k => by
    calc |S.X Ap p y k| = ‖S.X Ap p y k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖S.X Ap p y‖ := norm_le_pi_norm (S.X Ap p y) k
      _ ≤ K₁ * ‖y - p‖ := hX_norm
  calc |∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j|
      ≤ ∑ k : Fin 3, |∑ i : Fin 3, ∑ j : Fin 3,
          S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 3, ∑ i : Fin 3, |∑ j : Fin 3,
          S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j| :=
        Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          |S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j| :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ∑ _ : Fin 3,
          (K₁ * ‖y - p‖ * C₀ * (S.en y / lam)) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => ?_
        have hmul :
            |S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j| =
            (|S.X Ap p y k| * |fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1)|) *
              (|S.g y i| * |S.g y j|) := by
          simp only [abs_mul]; ring
        rw [hmul]
        have h12 : |S.X Ap p y k| * |fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1)| ≤
            K₁ * ‖y - p‖ * C₀ :=
          mul_le_mul (hX_coord_bound k) (S.boundDA y hy hyδ i j k) (abs_nonneg _) (by positivity)
        have hgg := abs_mul_abs_le_of_sq_le (g_sq_le_en_div S hlam hy hyδ i)
          (g_sq_le_en_div S hlam hy hyδ j)
        exact mul_le_mul h12 hgg (by positivity) (by positivity)
    _ = 27 * K₁ * C₀ / lam * ‖y - p‖ * S.en y := by
        simp only [Fin.sum_univ_three]; ring

private lemma bound_Xi_T3 {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (hlam : 0 < lam) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hA_bound : ∀ i j, |S.A y i j| ≤ K₁)
    (hDX : ∀ i k, |fderiv ℝ (S.X Ap p) y (Pi.single k 1) i - (if i = k then 1 else 0)| ≤
      K₂ * ‖y - p‖) :
    |2 * (∑ i : Fin 3, ∑ k : Fin 3,
        S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) *
          S.g y k)| ≤
      54 * K₁ * K₂ / lam * ‖y - p‖ * S.en y := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : |∑ i : Fin 3, ∑ k : Fin 3,
      S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) * S.g y k| ≤
      27 * K₁ * K₂ / lam * ‖y - p‖ * S.en y := by
    calc |∑ i : Fin 3, ∑ k : Fin 3,
            S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) *
              S.g y k|
        ≤ ∑ i : Fin 3, |∑ k : Fin 3,
            S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) *
              S.g y k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ k : Fin 3,
            |S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) *
              S.g y k| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3,
            (K₂ * ‖y - p‖ * (3 * K₁ * (S.en y / lam))) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
          have hmul :
              |S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) *
                S.g y k| =
              |fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)| *
                (|S.P y i| * |S.g y k|) := by
            simp only [abs_mul]; ring
          rw [hmul]
          exact mul_le_mul (hDX k i) (P_mul_g_le S hlam hy hyδ hK₁ hA_bound i k)
            (by positivity) (by positivity)
      _ = 27 * K₁ * K₂ / lam * ‖y - p‖ * S.en y := by
          simp only [Fin.sum_univ_three]; ring
  calc 2 * |∑ i : Fin 3, ∑ k : Fin 3,
          S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) *
            S.g y k|
      ≤ 2 * (27 * K₁ * K₂ / lam * ‖y - p‖ * S.en y) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 54 * K₁ * K₂ / lam * ‖y - p‖ * S.en y := by ring

private lemma bound_Xi_T4 {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (hlam : 0 < lam) (hC₀ : 0 < C₀) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) {K₁ : ℝ} (hK₁ : 0 < K₁)
    (hX_norm : ‖S.X Ap p y‖ ≤ K₁ * ‖y - p‖) :
    |2 * (S.X Ap p y ⬝ᵥ S.g y) * (S.c y * S.v y)| ≤
      3 * K₁ * C₀ * (lam⁻¹ + 1) * ‖y - p‖ * (S.en y + S.v y ^ 2) := by
  have hen_nonneg : 0 ≤ S.en y := en_nonneg S hlam hy hyδ
  have hX_coord_bound : ∀ k : Fin 3, |S.X Ap p y k| ≤ K₁ * ‖y - p‖ := fun k => by
    calc |S.X Ap p y k| = ‖S.X Ap p y k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖S.X Ap p y‖ := norm_le_pi_norm (S.X Ap p y) k
      _ ≤ K₁ * ‖y - p‖ := hX_norm
  have hXg_bound : |S.X Ap p y ⬝ᵥ S.g y| ≤ ∑ k : Fin 3, (K₁ * ‖y - p‖) * |S.g y k| := by
    calc |S.X Ap p y ⬝ᵥ S.g y| = |∑ k : Fin 3, S.X Ap p y k * S.g y k| := rfl
      _ ≤ ∑ k : Fin 3, |S.X Ap p y k * S.g y k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 3, (K₁ * ‖y - p‖) * |S.g y k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hX_coord_bound k) (abs_nonneg _)
  have hcv : |S.c y * S.v y| ≤ C₀ * |S.v y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (S.boundc y hy hyδ) (abs_nonneg _)
  have h2gv : ∀ k : Fin 3, 2 * |S.g y k| * |S.v y| ≤ (lam⁻¹ + 1) * (S.en y + S.v y ^ 2) :=
    fun k => two_mul_abs_le hlam hen_nonneg (g_sq_le_en_div S hlam hy hyδ k)
  calc |2 * (S.X Ap p y ⬝ᵥ S.g y) * (S.c y * S.v y)|
      = 2 * |S.X Ap p y ⬝ᵥ S.g y| * |S.c y * S.v y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * (∑ k : Fin 3, (K₁ * ‖y - p‖) * |S.g y k|) * (C₀ * |S.v y|) := by
        have h12 : 2 * |S.X Ap p y ⬝ᵥ S.g y| ≤
            2 * (∑ k : Fin 3, (K₁ * ‖y - p‖) * |S.g y k|) :=
          mul_le_mul_of_nonneg_left hXg_bound (by norm_num)
        exact mul_le_mul h12 hcv (abs_nonneg _)
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity))
    _ = K₁ * C₀ * ‖y - p‖ * ∑ k : Fin 3, (2 * |S.g y k| * |S.v y|) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ K₁ * C₀ * ‖y - p‖ * ∑ _ : Fin 3, ((lam⁻¹ + 1) * (S.en y + S.v y ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h2gv k) (by positivity)
    _ = 3 * K₁ * C₀ * (lam⁻¹ + 1) * ‖y - p‖ * (S.en y + S.v y ^ 2) := by
        simp only [Fin.sum_univ_three]; ring

private lemma dvg_Xi_est {δ lam Lam C₀ : ℝ} {U : Set E3}
    (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3) (hlam : 0 < lam) (hC₀ : 0 < C₀) {y : E3}
    (hy : y ∈ U) (hyδ : δ < y 2) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hA_bound : ∀ i j, |S.A y i j| ≤ K₁)
    (hX_norm : ‖S.X Ap p y‖ ≤ K₁ * ‖y - p‖)
    (hX_diff : DifferentiableAt ℝ (S.X Ap p) y)
    (hDX : ∀ i k, |fderiv ℝ (S.X Ap p) y (Pi.single k 1) i - (if i = k then 1 else 0)| ≤
      K₂ * ‖y - p‖) :
    |dvg (S.Xi Ap p) y - S.en y| ≤
      (3 * K₂ + 27 * K₁ * C₀ / lam + 54 * K₁ * K₂ / lam + 3 * K₁ * C₀ * (lam⁻¹ + 1)) *
        ‖y - p‖ * (S.en y + S.v y ^ 2) := by
  have hdvgXi := (dvg_Xi S p Ap hy hyδ hX_diff).2
  let T₁ : ℝ := S.en y * (dvg (S.X Ap p) y - 3)
  let T₂ : ℝ := ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
    S.X Ap p y k * fderiv ℝ (fun x => S.A x i j) y (Pi.single k 1) * S.g y i * S.g y j
  let T₃ : ℝ := 2 * (∑ i : Fin 3, ∑ k : Fin 3,
    S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) * S.g y k)
  let T₄ : ℝ := 2 * (S.X Ap p y ⬝ᵥ S.g y) * (S.c y * S.v y)
  have hdecomp : dvg (S.Xi Ap p) y - S.en y = T₁ + T₂ - T₃ - T₄ := by
    have hkronecker :
        (∑ i : Fin 3, ∑ k : Fin 3,
            S.P y i * (if k = i then (1 : ℝ) else 0) * S.g y k) = S.en y := by
      have hinner : ∀ i : Fin 3,
          (∑ k : Fin 3, S.P y i * (if k = i then (1 : ℝ) else 0) * S.g y k) =
            S.g y i * S.P y i := by
        intro i
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [hinner]
      rfl
    have hT3_eq :
        (∑ i : Fin 3, ∑ k : Fin 3,
            S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) *
              S.g y k) =
          (∑ i : Fin 3, ∑ k : Fin 3,
            S.P y i * fderiv ℝ (S.X Ap p) y (Pi.single i 1) k * S.g y k) - S.en y := by
      have hsub : ∀ i k : Fin 3,
          S.P y i * (fderiv ℝ (S.X Ap p) y (Pi.single i 1) k - (if k = i then 1 else 0)) *
              S.g y k =
            S.P y i * fderiv ℝ (S.X Ap p) y (Pi.single i 1) k * S.g y k -
              S.P y i * (if k = i then (1 : ℝ) else 0) * S.g y k := fun i k => by ring
      simp_rw [hsub, Finset.sum_sub_distrib]
      rw [hkronecker]
    dsimp only [T₁, T₂, T₃, T₄]
    rw [hdvgXi, hT3_eq]
    ring
  have hT1 : |T₁| ≤ 3 * K₂ * ‖y - p‖ * S.en y := bound_Xi_T1 S p Ap hlam hy hyδ hDX
  have hT2 : |T₂| ≤ 27 * K₁ * C₀ / lam * ‖y - p‖ * S.en y :=
    bound_Xi_T2 S p Ap hlam hC₀ hy hyδ hK₁ hX_norm
  have hT3 : |T₃| ≤ 54 * K₁ * K₂ / lam * ‖y - p‖ * S.en y :=
    bound_Xi_T3 S p Ap hlam hy hyδ hK₁ hK₂ hA_bound hDX
  have hT4 : |T₄| ≤ 3 * K₁ * C₀ * (lam⁻¹ + 1) * ‖y - p‖ * (S.en y + S.v y ^ 2) :=
    bound_Xi_T4 S p Ap hlam hC₀ hy hyδ hK₁ hX_norm
  have htri : |dvg (S.Xi Ap p) y - S.en y| ≤ |T₁| + |T₂| + |T₃| + |T₄| := by
    rw [hdecomp]
    have h1 : |T₁ + T₂ - T₃ - T₄| ≤ |T₁ + T₂ - T₃| + |T₄| := by
      have h := abs_add_le (T₁ + T₂ - T₃) (-T₄)
      rwa [abs_neg, ← sub_eq_add_neg] at h
    have h2 : |T₁ + T₂ - T₃| ≤ |T₁ + T₂| + |T₃| := by
      have h := abs_add_le (T₁ + T₂) (-T₃)
      rwa [abs_neg, ← sub_eq_add_neg] at h
    have h3 : |T₁ + T₂| ≤ |T₁| + |T₂| := abs_add_le _ _
    linarith only [h1, h2, h3]
  have hle : S.en y ≤ S.en y + S.v y ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hT1' : |T₁| ≤ 3 * K₂ * ‖y - p‖ * (S.en y + S.v y ^ 2) :=
    hT1.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have hT2' : |T₂| ≤ 27 * K₁ * C₀ / lam * ‖y - p‖ * (S.en y + S.v y ^ 2) :=
    hT2.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have hT3' : |T₃| ≤ 54 * K₁ * K₂ / lam * ‖y - p‖ * (S.en y + S.v y ^ 2) :=
    hT3.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  calc |dvg (S.Xi Ap p) y - S.en y|
      ≤ |T₁| + |T₂| + |T₃| + |T₄| := htri
    _ ≤ 3 * K₂ * ‖y - p‖ * (S.en y + S.v y ^ 2) +
        27 * K₁ * C₀ / lam * ‖y - p‖ * (S.en y + S.v y ^ 2) +
        54 * K₁ * K₂ / lam * ‖y - p‖ * (S.en y + S.v y ^ 2) +
        3 * K₁ * C₀ * (lam⁻¹ + 1) * ‖y - p‖ * (S.en y + S.v y ^ 2) :=
        add_le_add (add_le_add (add_le_add hT1' hT2') hT3') hT4
    _ = (3 * K₂ + 27 * K₁ * C₀ / lam + 54 * K₁ * K₂ / lam + 3 * K₁ * C₀ * (lam⁻¹ + 1)) *
          ‖y - p‖ * (S.en y + S.v y ^ 2) := by ring

/-- The Rellich field `w³ Ξ`. -/
theorem field_three {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (δ : ℝ) (U : Set E3) (S : OneSided δ U lam Lam C₀) (p : E3) (Ap : Mat3),
      Center S p Ap → ∀ r : ℝ, 0 < r → ∀ y ∈ U, δ < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
      DifferentiableAt ℝ (fun y => wt Ap⁻¹ p r y ^ 3 • S.Xi Ap p y) y ∧
        |dvg (fun y => wt Ap⁻¹ p r y ^ 3 • S.Xi Ap p y) y -
          (wt Ap⁻¹ p r y ^ 3 * S.en y - 6 * wt Ap⁻¹ p r y ^ 2 *
            (rho Ap⁻¹ p y * S.en y - 2 * S.zP Ap p y ^ 2 / S.gam Ap p y))| ≤
          K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2) := by
  obtain ⟨K₁, hK₁, hcb⟩ := center_bounds hlam hLam hC₀
  obtain ⟨K₂, hK₂, hcd⟩ := center_derivative hlam hLam hC₀
  have hK₁_pos : 0 < K₁ := by linarith
  let K : ℝ := 3 * K₂ + 27 * K₁ * C₀ / lam + 54 * K₁ * K₂ / lam + 3 * K₁ * C₀ * (lam⁻¹ + 1)
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun δ U S p Ap hS r _hr y hy hyδ hyp hy1 => ?_⟩
  obtain ⟨hM, _, _, hA_bound, _, _, hgamX⟩ := hcb δ U S p Ap hS
  obtain ⟨_, _, _, hX_norm, hZX⟩ := hgamX y hy hyδ.le hyp
  obtain ⟨_, ⟨hX_diff, hDX⟩⟩ := hcd δ U S p Ap hS y hy hyδ hyp hy1
  have hXi_diff : DifferentiableAt ℝ (S.Xi Ap p) y := (dvg_Xi S p Ap hy hyδ hX_diff).1
  have hw3 : DifferentiableAt ℝ (fun x => wt Ap⁻¹ p r x ^ 3) y :=
    differentiableAt_wt_pow 1 Ap⁻¹ p r y
  refine ⟨hw3.smul hXi_diff, ?_⟩
  have hdvg_wtXi := dvg_wt_cube_Xi_sub S p Ap r hy hyδ hM hXi_diff hZX
  have hXi_est : |dvg (S.Xi Ap p) y - S.en y| ≤ K * ‖y - p‖ * (S.en y + S.v y ^ 2) :=
    dvg_Xi_est S p Ap hlam hC₀ hy hyδ hK₁_pos hK₂ (hA_bound y hy hyδ.le) hX_norm hX_diff hDX
  rw [hdvg_wtXi, abs_mul]
  have hwt_nonneg : 0 ≤ wt Ap⁻¹ p r y := le_max_right _ _
  rw [abs_of_nonneg (pow_nonneg hwt_nonneg 3)]
  calc wt Ap⁻¹ p r y ^ 3 * |dvg (S.Xi Ap p) y - S.en y|
      ≤ wt Ap⁻¹ p r y ^ 3 * (K * ‖y - p‖ * (S.en y + S.v y ^ 2)) :=
        mul_le_mul_of_nonneg_left hXi_est (pow_nonneg hwt_nonneg 3)
    _ = K * ‖y - p‖ * wt Ap⁻¹ p r y ^ 3 * (S.en y + S.v y ^ 2) := by ring

end YauNodal.Boundary
