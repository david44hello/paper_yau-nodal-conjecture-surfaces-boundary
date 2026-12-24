-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.ModelProps
public import YauNodal.Boundary.Caccioppoli

/-!
# Smallness in a thin layer gives small Cauchy data on one level
-/

@[expose] public section


open MeasureTheory Set Matrix
open scoped Topology

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

/-! ### Elementary `C¹` smoothstep and 1D bump function -/

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private def smoothstep (t : ℝ) : ℝ := 3 * clamp01 t ^ 2 - 2 * clamp01 t ^ 3

private lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

private lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma clamp01_eq_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  unfold clamp01
  rw [min_eq_right (by linarith), max_eq_left ht]

private lemma clamp01_eq_one {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01
  rw [min_eq_left ht, max_eq_right zero_le_one]

private lemma clamp01_eq_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

private lemma clamp01_one_sub (t : ℝ) : clamp01 (1 - t) = 1 - clamp01 t := by
  by_cases h0 : t ≤ 0
  · rw [clamp01_eq_zero h0, clamp01_eq_one (by linarith)]
    ring
  · push_neg at h0
    by_cases h1 : 1 ≤ t
    · rw [clamp01_eq_one h1, clamp01_eq_zero (by linarith)]
      ring
    · push_neg at h1
      rw [clamp01_eq_self h0.le h1.le, clamp01_eq_self (by linarith) (by linarith)]

private lemma smoothstep_one_sub (t : ℝ) : smoothstep (1 - t) = 1 - smoothstep t := by
  unfold smoothstep
  rw [clamp01_one_sub]
  ring

private lemma smoothstep_nonneg (t : ℝ) : 0 ≤ smoothstep t := by
  have h0 : 0 ≤ clamp01 t := clamp01_nonneg t
  have h1 : clamp01 t ≤ 1 := clamp01_le_one t
  unfold smoothstep
  nlinarith [sq_nonneg (clamp01 t)]

private lemma smoothstep_le_one (t : ℝ) : smoothstep t ≤ 1 := by
  have h0 : 0 ≤ clamp01 t := clamp01_nonneg t
  have h1 : clamp01 t ≤ 1 := clamp01_le_one t
  unfold smoothstep
  nlinarith [sq_nonneg (1 - clamp01 t)]

private lemma smoothstep_eq_zero {t : ℝ} (ht : t ≤ 0) : smoothstep t = 0 := by
  unfold smoothstep
  rw [clamp01_eq_zero ht]
  norm_num

private lemma smoothstep_eq_one {t : ℝ} (ht : 1 ≤ t) : smoothstep t = 1 := by
  unfold smoothstep
  rw [clamp01_eq_one ht]
  norm_num

private lemma smoothstep_le_three_sq (t : ℝ) : smoothstep t ≤ 3 * t ^ 2 := by
  by_cases ht : t ≤ 0
  · rw [smoothstep_eq_zero ht]
    positivity
  · push_neg at ht
    have hu0 : 0 ≤ clamp01 t := clamp01_nonneg t
    have hut : clamp01 t ≤ t := max_le ht.le (min_le_right 1 t)
    unfold smoothstep
    nlinarith [sq_nonneg (clamp01 t), sq_nonneg (t - clamp01 t)]

private lemma hasDerivAt_smoothstep_zero : HasDerivAt smoothstep 0 0 := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun x : ℝ => 3 * |x|) (fun x => by positivity) (fun x => ?_) ?_
  · simp only [sub_zero, smul_zero, smoothstep_eq_zero le_rfl, Real.norm_eq_abs]
    rw [abs_of_nonneg (smoothstep_nonneg x)]
    by_cases hx : x = 0
    · subst hx
      simp
    · have hpos : 0 < |x| := abs_pos.2 hx
      have h1 : smoothstep x ≤ 3 * |x| ^ 2 := by
        simpa [sq_abs] using smoothstep_le_three_sq x
      calc |x|⁻¹ * smoothstep x ≤ |x|⁻¹ * (3 * |x| ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)
        _ = 3 * (|x|⁻¹ * |x|) * |x| := by ring
        _ = 3 * 1 * |x| := by rw [inv_mul_cancel₀ hpos.ne']
        _ = 3 * |x| := by ring
  · have hlim : Filter.Tendsto (fun x : ℝ => 3 * |x|) (𝓝 0) (𝓝 (3 * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using hlim

private lemma hasDerivAt_smoothstep_one : HasDerivAt smoothstep 0 1 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 1 := by
    have h : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) 1 :=
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp)
    simpa using h
  have h0 : HasDerivAt smoothstep 0 ((1 : ℝ) - 1) := by
    simpa using hasDerivAt_smoothstep_zero
  have h2 : HasDerivAt (fun t : ℝ => smoothstep (1 - t)) 0 1 := by
    have hc : HasDerivAt (fun t : ℝ => smoothstep (1 - t)) (0 * -1) 1 := h0.comp (1 : ℝ) h1
    simpa using hc
  have h3 : HasDerivAt (fun t : ℝ => 1 - smoothstep (1 - t)) 0 1 := by
    have h : HasDerivAt (fun t : ℝ => 1 - smoothstep (1 - t)) (0 - 0) 1 :=
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp)
    simpa using h
  have heq : (fun t : ℝ => 1 - smoothstep (1 - t)) = smoothstep := by
    funext t
    rw [smoothstep_one_sub]
    ring
  rwa [heq] at h3

private lemma hasDerivAt_smoothstep (t : ℝ) :
    HasDerivAt smoothstep (6 * clamp01 t * (1 - clamp01 t)) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : smoothstep =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.Eventually.mono (Iio_mem_nhds ht0) fun x hx => smoothstep_eq_zero (le_of_lt hx)
    have h := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    simpa [clamp01_eq_zero ht0.le] using h
  · simpa [clamp01_eq_zero le_rfl] using hasDerivAt_smoothstep_zero
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hpoly : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3)
          (6 * t * (1 - t)) t := by
        have h := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
        convert h using 1
        norm_num
        ring
      have hev : smoothstep =ᶠ[𝓝 t] fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3 :=
        Filter.Eventually.mono (Ioo_mem_nhds ht0 ht1) fun x hx => by
          unfold smoothstep
          rw [clamp01_eq_self hx.1.le hx.2.le]
      rw [clamp01_eq_self ht0.le ht1.le]
      exact hpoly.congr_of_eventuallyEq hev
    · simpa [clamp01_eq_one le_rfl] using hasDerivAt_smoothstep_one
    · have hev : smoothstep =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.Eventually.mono (Ioi_mem_nhds ht1) fun x hx => smoothstep_eq_one (le_of_lt hx)
      have h := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
      simpa [clamp01_eq_one ht1.le] using h

private lemma contDiff_smoothstep : ContDiff ℝ 1 smoothstep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smoothstep t).differentiableAt, ?_⟩
  have hd : deriv smoothstep = fun t => 6 * clamp01 t * (1 - clamp01 t) :=
    funext fun t => (hasDerivAt_smoothstep t).deriv
  rw [hd]
  have hc : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
  exact (continuous_const.mul hc).mul (continuous_const.sub hc)

private lemma abs_deriv_smoothstep_le (t : ℝ) : |deriv smoothstep t| ≤ 3 / 2 := by
  rw [(hasDerivAt_smoothstep t).deriv]
  have h0 : 0 ≤ clamp01 t := clamp01_nonneg t
  have h1 : clamp01 t ≤ 1 := clamp01_le_one t
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith [sq_nonneg (clamp01 t - 1 / 2)]

private def bump1D (a a' b' b : ℝ) (x : ℝ) : ℝ :=
  smoothstep ((x - a) / (a' - a)) * smoothstep ((b - x) / (b - b'))

private lemma bump1D_nonneg (a a' b' b x : ℝ) : 0 ≤ bump1D a a' b' b x :=
  mul_nonneg (smoothstep_nonneg _) (smoothstep_nonneg _)

private lemma bump1D_le_one (a a' b' b x : ℝ) : bump1D a a' b' b x ≤ 1 := by
  unfold bump1D
  nlinarith [smoothstep_nonneg ((x - a) / (a' - a)), smoothstep_le_one ((x - a) / (a' - a)),
    smoothstep_nonneg ((b - x) / (b - b')), smoothstep_le_one ((b - x) / (b - b'))]

private lemma bump1D_eq_one {a a' b' b x : ℝ} (ha : a < a') (hb : b' < b)
    (h1 : a' ≤ x) (h2 : x ≤ b') : bump1D a a' b' b x = 1 := by
  unfold bump1D
  have hL : 1 ≤ (x - a) / (a' - a) := by
    rw [one_le_div (by linarith)]
    linarith
  have hR : 1 ≤ (b - x) / (b - b') := by
    rw [one_le_div (by linarith)]
    linarith
  rw [smoothstep_eq_one hL, smoothstep_eq_one hR, mul_one]

private lemma bump1D_eq_zero_of_le {a a' b' b x : ℝ} (ha : a < a') (hx : x ≤ a) :
    bump1D a a' b' b x = 0 := by
  unfold bump1D
  have hL : (x - a) / (a' - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [smoothstep_eq_zero hL, zero_mul]

private lemma bump1D_eq_zero_of_ge {a a' b' b x : ℝ} (hb : b' < b) (hx : b ≤ x) :
    bump1D a a' b' b x = 0 := by
  unfold bump1D
  have hR : (b - x) / (b - b') ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [smoothstep_eq_zero hR, mul_zero]

private lemma contDiff_bump1D (a a' b' b : ℝ) : ContDiff ℝ 1 (bump1D a a' b' b) := by
  unfold bump1D
  have h1 : ContDiff ℝ 1 (fun x : ℝ => (x - a) / (a' - a)) := by
    have : (fun x : ℝ => (x - a) / (a' - a)) = fun x : ℝ => (x - a) * (a' - a)⁻¹ :=
      funext fun x => div_eq_mul_inv _ _
    rw [this]
    exact (contDiff_id.sub contDiff_const).mul contDiff_const
  have h2 : ContDiff ℝ 1 (fun x : ℝ => (b - x) / (b - b')) := by
    have : (fun x : ℝ => (b - x) / (b - b')) = fun x : ℝ => (b - x) * (b - b')⁻¹ :=
      funext fun x => div_eq_mul_inv _ _
    rw [this]
    exact (contDiff_const.sub contDiff_id).mul contDiff_const
  exact (contDiff_smoothstep.comp h1).mul (contDiff_smoothstep.comp h2)

private lemma hasDerivAt_bump1D (a a' b' b x : ℝ) :
    HasDerivAt (bump1D a a' b' b)
      (deriv smoothstep ((x - a) / (a' - a)) * (a' - a)⁻¹ * smoothstep ((b - x) / (b - b')) +
        smoothstep ((x - a) / (a' - a)) *
          (deriv smoothstep ((b - x) / (b - b')) * -(b - b')⁻¹)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t - a) / (a' - a)) (a' - a)⁻¹ x := by
    have : (fun t : ℝ => (t - a) / (a' - a)) = fun t : ℝ => (t - a) * (a' - a)⁻¹ :=
      funext fun t => div_eq_mul_inv _ _
    rw [this]
    simpa using ((hasDerivAt_id x).sub_const a).mul_const (a' - a)⁻¹
  have h2 : HasDerivAt (fun t : ℝ => (b - t) / (b - b')) (-(b - b')⁻¹) x := by
    have : (fun t : ℝ => (b - t) / (b - b')) = fun t : ℝ => (b - t) * (b - b')⁻¹ :=
      funext fun t => div_eq_mul_inv _ _
    rw [this]
    simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).mul_const (b - b')⁻¹
  have hs1 : HasDerivAt smoothstep (deriv smoothstep ((x - a) / (a' - a))) ((x - a) / (a' - a)) :=
    (hasDerivAt_smoothstep _).differentiableAt.hasDerivAt
  have hs2 : HasDerivAt smoothstep (deriv smoothstep ((b - x) / (b - b'))) ((b - x) / (b - b')) :=
    (hasDerivAt_smoothstep _).differentiableAt.hasDerivAt
  have hc1 : HasDerivAt (fun t => smoothstep ((t - a) / (a' - a)))
      (deriv smoothstep ((x - a) / (a' - a)) * (a' - a)⁻¹) x := by
    have h := HasDerivAt.comp x hs1 h1
    simpa [Function.comp_def] using h
  have hc2 : HasDerivAt (fun t => smoothstep ((b - t) / (b - b')))
      (deriv smoothstep ((b - x) / (b - b')) * -(b - b')⁻¹) x := by
    have h := HasDerivAt.comp x hs2 h2
    simpa [Function.comp_def] using h
  exact hc1.mul hc2

private lemma abs_deriv_bump1D_le {a a' b' b : ℝ} (ha : a < a') (hb : b' < b) (x : ℝ) :
    |deriv (bump1D a a' b' b) x| ≤ (3 / 2) * (a' - a)⁻¹ + (3 / 2) * (b - b')⁻¹ := by
  rw [(hasDerivAt_bump1D a a' b' b x).deriv]
  have ha0 : 0 < a' - a := by linarith
  have hb0 : 0 < b - b' := by linarith
  have hia : 0 ≤ (a' - a)⁻¹ := (inv_pos.2 ha0).le
  have hib : 0 ≤ (b - b')⁻¹ := (inv_pos.2 hb0).le
  have h1 : |deriv smoothstep ((x - a) / (a' - a))| ≤ 3 / 2 := abs_deriv_smoothstep_le _
  have h2 : |deriv smoothstep ((b - x) / (b - b'))| ≤ 3 / 2 := abs_deriv_smoothstep_le _
  have hs1 : |smoothstep ((x - a) / (a' - a))| ≤ 1 := by
    rw [abs_of_nonneg (smoothstep_nonneg _)]
    exact smoothstep_le_one _
  have hs2 : |smoothstep ((b - x) / (b - b'))| ≤ 1 := by
    rw [abs_of_nonneg (smoothstep_nonneg _)]
    exact smoothstep_le_one _
  have ht1a : |deriv smoothstep ((x - a) / (a' - a))| * (a' - a)⁻¹ ≤ (3 / 2) * (a' - a)⁻¹ :=
    mul_le_mul_of_nonneg_right h1 hia
  have ht1 : |deriv smoothstep ((x - a) / (a' - a))| * (a' - a)⁻¹ *
      |smoothstep ((b - x) / (b - b'))| ≤ (3 / 2) * (a' - a)⁻¹ * 1 :=
    mul_le_mul ht1a hs2 (abs_nonneg _) (by positivity)
  have ht2a : |deriv smoothstep ((b - x) / (b - b'))| * (b - b')⁻¹ ≤ (3 / 2) * (b - b')⁻¹ :=
    mul_le_mul_of_nonneg_right h2 hib
  have ht2 : |smoothstep ((x - a) / (a' - a))| *
      (|deriv smoothstep ((b - x) / (b - b'))| * (b - b')⁻¹) ≤
      1 * ((3 / 2) * (b - b')⁻¹) :=
    mul_le_mul hs1 ht2a (by positivity) zero_le_one
  calc |deriv smoothstep ((x - a) / (a' - a)) * (a' - a)⁻¹ * smoothstep ((b - x) / (b - b')) +
          smoothstep ((x - a) / (a' - a)) *
            (deriv smoothstep ((b - x) / (b - b')) * -(b - b')⁻¹)|
      ≤ |deriv smoothstep ((x - a) / (a' - a)) * (a' - a)⁻¹ * smoothstep ((b - x) / (b - b'))| +
        |smoothstep ((x - a) / (a' - a)) *
          (deriv smoothstep ((b - x) / (b - b')) * -(b - b')⁻¹)| := abs_add_le _ _
    _ = |deriv smoothstep ((x - a) / (a' - a))| * (a' - a)⁻¹ *
          |smoothstep ((b - x) / (b - b'))| +
        |smoothstep ((x - a) / (a' - a))| *
          (|deriv smoothstep ((b - x) / (b - b'))| * (b - b')⁻¹) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos (inv_pos.2 ha0), abs_of_pos (inv_pos.2 hb0)]
    _ ≤ (3 / 2) * (a' - a)⁻¹ * 1 + 1 * ((3 / 2) * (b - b')⁻¹) := by linarith
    _ = (3 / 2) * (a' - a)⁻¹ + (3 / 2) * (b - b')⁻¹ := by ring

/-! ### Calculus, compactness, and integration helpers on `E3` -/

private def projE3 (i : Fin 3) : E3 →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma hasFDerivAt_congr_fun {f g : E3 → ℝ} {L : E3 →L[ℝ] ℝ} {y : E3}
    (h : HasFDerivAt f L y) (hfg : ∀ x, g x = f x) : HasFDerivAt g L y :=
  h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)

private lemma hasFDerivAt_comp_coord1 {f : ℝ → ℝ} {f' : ℝ} (i : Fin 3) (y : E3)
    (hf : HasDerivAt f f' (y i)) :
    HasFDerivAt (fun x : E3 => f (x i))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f').comp (projE3 i)) y :=
  hf.hasFDerivAt.comp y (projE3 i).hasFDerivAt

private lemma hasFDerivAt_comp_coord {f : ℝ → ℝ} {f' : ℝ} (c : ℝ) (i : Fin 3) (y : E3)
    (hf : HasDerivAt f f' (c * y i)) :
    HasFDerivAt (fun x : E3 => f (c * x i))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f').comp (c • projE3 i)) y := by
  have hlin : HasFDerivAt (fun x : E3 => c * x i) (c • projE3 i) y :=
    hasFDerivAt_congr_fun (c • projE3 i).hasFDerivAt fun x => by simp [projE3, smul_eq_mul]
  exact hf.hasFDerivAt.comp y hlin

private lemma dot_self_nonneg (x : E3) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma abs_coords_of_norm_vec2_le {y : E3} {r : ℝ}
    (h : ‖(![y 0, y 1] : Fin 2 → ℝ)‖ ≤ r) : |y 0| ≤ r ∧ |y 1| ≤ r := by
  constructor
  · calc |y 0| = ‖(![y 0, y 1] : Fin 2 → ℝ) 0‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖(![y 0, y 1] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 0
      _ ≤ r := h
  · calc |y 1| = ‖(![y 0, y 1] : Fin 2 → ℝ) 1‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖(![y 0, y 1] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 1
      _ ≤ r := h

private lemma isCompact_box3 (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) :
    IsCompact {y : E3 | a₀ ≤ y 0 ∧ y 0 ≤ b₀ ∧ a₁ ≤ y 1 ∧ y 1 ≤ b₁ ∧ a₂ ≤ y 2 ∧ y 2 ≤ b₂} := by
  have heq : {y : E3 | a₀ ≤ y 0 ∧ y 0 ≤ b₀ ∧ a₁ ≤ y 1 ∧ y 1 ≤ b₁ ∧ a₂ ≤ y 2 ∧ y 2 ≤ b₂} =
      Set.univ.pi (fun i : Fin 3 =>
        match i with
        | 0 => Icc a₀ b₀
        | 1 => Icc a₁ b₁
        | 2 => Icc a₂ b₂) := by
    ext y
    simp only [mem_setOf_eq, mem_univ_pi]
    constructor
    · intro ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ i
      fin_cases i
      · exact ⟨h0l, h0u⟩
      · exact ⟨h1l, h1u⟩
      · exact ⟨h2l, h2u⟩
    · intro h
      have h0 : y 0 ∈ Icc a₀ b₀ := h 0
      have h1 : y 1 ∈ Icc a₁ b₁ := h 1
      have h2 : y 2 ∈ Icc a₂ b₂ := h 2
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  rw [heq]
  refine isCompact_univ_pi fun i => ?_
  fin_cases i <;> exact isCompact_Icc

private lemma setIntegral_eq_of_zero_outside {s t : Set E3} {f : E3 → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf0 : ∀ y, y ∉ s → f y = 0) :
    ∫ y in t, f y = ∫ y in s, f y := by
  rw [← integral_indicator ht, ← integral_indicator hs]
  congr 1
  ext y
  by_cases hy : y ∈ s
  · simp [Set.indicator, hy, hst hy]
  · by_cases hyt : y ∈ t <;> simp [Set.indicator, hy, hyt, hf0 y hy]

private lemma integrableOn_of_zero_outside {s t : Set E3} {f : E3 → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf0 : ∀ y, y ∉ s → f y = 0) (hfs : IntegrableOn f s) :
    IntegrableOn f t := by
  rw [← integrable_indicator_iff ht]
  have heq : t.indicator f = s.indicator f := by
    ext y
    by_cases hy : y ∈ s
    · simp [Set.indicator, hy, hst hy]
    · by_cases hyt : y ∈ t <;> simp [Set.indicator, hy, hyt, hf0 y hy]
  rw [heq, integrable_indicator_iff hs]
  exact hfs

private lemma setIntegral_le_of_subset_nonneg {s t : Set E3} {f : E3 → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf0 : ∀ y, 0 ≤ f y) (hft : IntegrableOn f t) :
    ∫ y in s, f y ≤ ∫ y in t, f y := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  refine integral_mono
    ((integrable_indicator_iff hs).2 (hft.mono_set hst))
    ((integrable_indicator_iff ht).2 hft) fun y => ?_
  by_cases hy : y ∈ s
  · simp [Set.indicator, hy, hst hy]
  · by_cases hyt : y ∈ t <;> simp [Set.indicator, hy, hyt, hf0 y]

/-! ### The thin-layer regions and cutoff function -/

private def phi (ρ₁ : ℝ) (x : ℝ) : ℝ :=
  bump1D (-((1 + 3 * ρ₁) / 4)) (-ρ₁) ρ₁ ((1 + 3 * ρ₁) / 4) x

private def psi (t : ℝ) : ℝ :=
  bump1D (1 / 2) 1 2 (5 / 2) t

private def ballB (ρ₁ : ℝ) : Set (Fin 2 → ℝ) :=
  {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁}

private def boxK (ρ₁ δ₁ : ℝ) : Set E3 :=
  {y : E3 | |y 0| ≤ (1 + 3 * ρ₁) / 4 ∧ |y 1| ≤ (1 + 3 * ρ₁) / 4 ∧
    (1 / 2) * δ₁ ≤ y 2 ∧ y 2 ≤ (5 / 2) * δ₁}

private def layerQ (ρ₁ δ₁ : ℝ) : Set E3 :=
  {y : E3 | |y 0| ≤ (1 + ρ₁) / 2 ∧ |y 1| ≤ (1 + ρ₁) / 2 ∧ 0 < y 2 ∧ y 2 ≤ 3 * δ₁}

private def layerQbar (ρ₁ δ₁ : ℝ) : Set E3 :=
  {y : E3 | |y 0| ≤ (1 + ρ₁) / 2 ∧ |y 1| ≤ (1 + ρ₁) / 2 ∧ 0 ≤ y 2 ∧ y 2 ≤ 3 * δ₁}

private def slabP (ρ₁ δ₁ : ℝ) : Set E3 :=
  {y : E3 | ![y 0, y 1] ∈ ballB ρ₁ ∧ δ₁ < y 2 ∧ y 2 < 2 * δ₁}

private def layerCutoff (ρ₁ δ₁ : ℝ) (y : E3) : ℝ :=
  phi ρ₁ (y 0) * phi ρ₁ (y 1) * psi (δ₁⁻¹ * y 2)

private lemma phi_nonneg (ρ₁ x : ℝ) : 0 ≤ phi ρ₁ x :=
  bump1D_nonneg _ _ _ _ _

private lemma phi_le_one (ρ₁ x : ℝ) : phi ρ₁ x ≤ 1 :=
  bump1D_le_one _ _ _ _ _

private lemma phi_eq_one {ρ₁ x : ℝ} (hρ1 : ρ₁ < 1) (hx : |x| ≤ ρ₁) : phi ρ₁ x = 1 :=
  bump1D_eq_one (by linarith) (by linarith) (abs_le.1 hx).1 (abs_le.1 hx).2

private lemma phi_eq_zero {ρ₁ x : ℝ} (hρ1 : ρ₁ < 1) (hx : (1 + 3 * ρ₁) / 4 ≤ |x|) :
    phi ρ₁ x = 0 := by
  unfold phi
  rcases le_abs.1 hx with hp | hn
  · exact bump1D_eq_zero_of_ge (by linarith) hp
  · exact bump1D_eq_zero_of_le (by linarith) (by linarith)

private lemma contDiff_phi (ρ₁ : ℝ) : ContDiff ℝ 1 (phi ρ₁) :=
  contDiff_bump1D _ _ _ _

private lemma abs_deriv_phi_le {ρ₁ : ℝ} (hρ1 : ρ₁ < 1) (x : ℝ) :
    |deriv (phi ρ₁) x| ≤ 12 * (1 - ρ₁)⁻¹ := by
  have h := abs_deriv_bump1D_le (a := -((1 + 3 * ρ₁) / 4)) (a' := -ρ₁) (b' := ρ₁)
    (b := (1 + 3 * ρ₁) / 4) (by linarith) (by linarith) x
  have h1 : -ρ₁ - -((1 + 3 * ρ₁) / 4) = (1 - ρ₁) / 4 := by ring
  have h2 : (1 + 3 * ρ₁) / 4 - ρ₁ = (1 - ρ₁) / 4 := by ring
  have heq : (3 / 2 : ℝ) * (-ρ₁ - -((1 + 3 * ρ₁) / 4))⁻¹ +
      (3 / 2) * ((1 + 3 * ρ₁) / 4 - ρ₁)⁻¹ = 12 * (1 - ρ₁)⁻¹ := by
    rw [h1, h2, inv_div]
    have hdiv : (4 : ℝ) / (1 - ρ₁) = 4 * (1 - ρ₁)⁻¹ := div_eq_mul_inv _ _
    rw [hdiv]
    ring
  change |deriv (bump1D (-((1 + 3 * ρ₁) / 4)) (-ρ₁) ρ₁ ((1 + 3 * ρ₁) / 4)) x| ≤ _
  linarith

private lemma psi_nonneg (t : ℝ) : 0 ≤ psi t :=
  bump1D_nonneg _ _ _ _ _

private lemma psi_le_one (t : ℝ) : psi t ≤ 1 :=
  bump1D_le_one _ _ _ _ _

private lemma psi_eq_one {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) : psi t = 1 :=
  bump1D_eq_one (by norm_num) (by norm_num) h1 h2

private lemma psi_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) : psi t = 0 :=
  bump1D_eq_zero_of_le (by norm_num) ht

private lemma psi_eq_zero_of_ge {t : ℝ} (ht : 5 / 2 ≤ t) : psi t = 0 :=
  bump1D_eq_zero_of_ge (by norm_num) ht

private lemma contDiff_psi : ContDiff ℝ 1 psi :=
  contDiff_bump1D _ _ _ _

private lemma abs_deriv_psi_le (t : ℝ) : |deriv psi t| ≤ 6 := by
  have h := abs_deriv_bump1D_le (a := 1 / 2) (a' := 1) (b' := 2) (b := 5 / 2)
    (by norm_num) (by norm_num) t
  norm_num at h
  exact h

private lemma isCompact_ballB (ρ₁ : ℝ) : IsCompact (ballB ρ₁) := by
  have heq : ballB ρ₁ = Metric.closedBall (0 : Fin 2 → ℝ) ρ₁ := by
    ext z
    simp [ballB, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact isCompact_closedBall (0 : Fin 2 → ℝ) ρ₁

private lemma isCompact_boxK (ρ₁ δ₁ : ℝ) : IsCompact (boxK ρ₁ δ₁) := by
  have heq : boxK ρ₁ δ₁ = {y : E3 | -((1 + 3 * ρ₁) / 4) ≤ y 0 ∧ y 0 ≤ (1 + 3 * ρ₁) / 4 ∧
      -((1 + 3 * ρ₁) / 4) ≤ y 1 ∧ y 1 ≤ (1 + 3 * ρ₁) / 4 ∧
      (1 / 2) * δ₁ ≤ y 2 ∧ y 2 ≤ (5 / 2) * δ₁} := by
    ext y
    simp only [boxK, mem_setOf_eq, abs_le, and_assoc]
  rw [heq]
  exact isCompact_box3 _ _ _ _ _ _

private lemma isCompact_layerQbar (ρ₁ δ₁ : ℝ) : IsCompact (layerQbar ρ₁ δ₁) := by
  have heq : layerQbar ρ₁ δ₁ = {y : E3 | -((1 + ρ₁) / 2) ≤ y 0 ∧ y 0 ≤ (1 + ρ₁) / 2 ∧
      -((1 + ρ₁) / 2) ≤ y 1 ∧ y 1 ≤ (1 + ρ₁) / 2 ∧
      0 ≤ y 2 ∧ y 2 ≤ 3 * δ₁} := by
    ext y
    simp only [layerQbar, mem_setOf_eq, abs_le, and_assoc]
  rw [heq]
  exact isCompact_box3 _ _ _ _ _ _

private lemma measurableSet_side0 : MeasurableSet (side 0) :=
  (isOpen_lt continuous_const (continuous_apply 2)).measurableSet

private lemma measurableSet_layerQ (ρ₁ δ₁ : ℝ) : MeasurableSet (layerQ ρ₁ δ₁) :=
  ((isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).measurableSet.inter
    ((isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const (continuous_apply 2)).measurableSet.inter
        (isClosed_le (continuous_apply 2) continuous_const).measurableSet)))

private lemma measurableSet_slabP (ρ₁ δ₁ : ℝ) : MeasurableSet (slabP ρ₁ δ₁) := by
  have hxy : Continuous (fun y : E3 => (![y 0, y 1] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa using (continuous_apply (0 : Fin 3) : Continuous (fun y : E3 => y 0))
    · simpa using (continuous_apply (1 : Fin 3) : Continuous (fun y : E3 => y 1))
  have hB_closed : IsClosed (ballB ρ₁) := isClosed_le continuous_norm continuous_const
  exact (hB_closed.preimage hxy).measurableSet.inter
    ((isOpen_lt continuous_const (continuous_apply 2)).measurableSet.inter
      (isOpen_lt (continuous_apply 2) continuous_const).measurableSet)

private lemma boxK_subset_layerQ {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁ : 0 < δ₁) :
    boxK ρ₁ δ₁ ⊆ layerQ ρ₁ δ₁ := fun _ hy =>
  ⟨by linarith [hy.1], by linarith [hy.2.1], by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩

private lemma layerQ_subset_layerQbar (ρ₁ δ₁ : ℝ) : layerQ ρ₁ δ₁ ⊆ layerQbar ρ₁ δ₁ :=
  fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.1.le, hy.2.2.2⟩

private lemma layerQ_subset_side0 (ρ₁ δ₁ : ℝ) : layerQ ρ₁ δ₁ ⊆ side 0 :=
  fun _ hy => hy.2.2.1

private lemma layerQbar_subset_liftU {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁4 : δ₁ ≤ 1 / 4) :
    layerQbar ρ₁ δ₁ ⊆ liftU 1 ∩ {y : E3 | 0 ≤ y 2} := fun y hy => by
  refine ⟨⟨by linarith [hy.1], ?_⟩, hy.2.2.1⟩
  rw [abs_of_nonneg hy.2.2.1]
  linarith [hy.2.2.2]

private lemma slabP_subset_layerQ {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁ : 0 < δ₁) :
    slabP ρ₁ δ₁ ⊆ layerQ ρ₁ δ₁ := fun _ hy => by
  have ⟨h0, h1⟩ := abs_coords_of_norm_vec2_le hy.1
  exact ⟨by linarith, by linarith, by linarith [hy.2.1], by linarith [hy.2.2]⟩

private lemma layerCutoff_nonneg (ρ₁ δ₁ : ℝ) (y : E3) : 0 ≤ layerCutoff ρ₁ δ₁ y :=
  mul_nonneg (mul_nonneg (phi_nonneg _ _) (phi_nonneg _ _)) (psi_nonneg _)

private lemma layerCutoff_le_one (ρ₁ δ₁ : ℝ) (y : E3) : layerCutoff ρ₁ δ₁ y ≤ 1 := by
  unfold layerCutoff
  have h0a : 0 ≤ phi ρ₁ (y 0) := phi_nonneg _ _
  have h0b : phi ρ₁ (y 0) ≤ 1 := phi_le_one _ _
  have h1a : 0 ≤ phi ρ₁ (y 1) := phi_nonneg _ _
  have h1b : phi ρ₁ (y 1) ≤ 1 := phi_le_one _ _
  have h2a : 0 ≤ psi (δ₁⁻¹ * y 2) := psi_nonneg _
  have h2b : psi (δ₁⁻¹ * y 2) ≤ 1 := psi_le_one _
  have h01 : phi ρ₁ (y 0) * phi ρ₁ (y 1) ≤ 1 := by nlinarith
  have h01' : 0 ≤ phi ρ₁ (y 0) * phi ρ₁ (y 1) := mul_nonneg h0a h1a
  nlinarith

private lemma layerCutoff_zero_outside {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁ : 0 < δ₁)
    {y : E3} (hy : y ∉ boxK ρ₁ δ₁) : layerCutoff ρ₁ δ₁ y = 0 := by
  unfold layerCutoff
  by_cases h0 : |y 0| ≤ (1 + 3 * ρ₁) / 4
  · by_cases h1 : |y 1| ≤ (1 + 3 * ρ₁) / 4
    · by_cases h2l : (1 / 2) * δ₁ ≤ y 2
      · have h2u : (5 / 2) * δ₁ < y 2 := by
          by_contra hle
          push_neg at hle
          exact hy ⟨h0, h1, h2l, hle⟩
        have harg : (5 / 2 : ℝ) ≤ δ₁⁻¹ * y 2 := by
          have := mul_inv_cancel₀ hδ₁.ne'
          nlinarith [inv_pos.2 hδ₁]
        rw [psi_eq_zero_of_ge harg, mul_zero]
      · push_neg at h2l
        have harg : δ₁⁻¹ * y 2 ≤ 1 / 2 := by
          have := mul_inv_cancel₀ hδ₁.ne'
          nlinarith [inv_pos.2 hδ₁]
        rw [psi_eq_zero_of_le harg, mul_zero]
    · push_neg at h1
      rw [phi_eq_zero hρ1 h1.le, mul_zero, zero_mul]
  · push_neg at h0
    rw [phi_eq_zero hρ1 h0.le, zero_mul, zero_mul]

private lemma layerCutoff_one_on_slabP {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁ : 0 < δ₁)
    {y : E3} (hy : y ∈ slabP ρ₁ δ₁) : layerCutoff ρ₁ δ₁ y = 1 := by
  have ⟨h0, h1⟩ := abs_coords_of_norm_vec2_le hy.1
  have hinv : 0 < δ₁⁻¹ := inv_pos.2 hδ₁
  have hψ2 : psi (δ₁⁻¹ * y 2) = 1 := by
    refine psi_eq_one ?_ ?_
    · nlinarith [hy.2.1, mul_inv_cancel₀ hδ₁.ne']
    · nlinarith [hy.2.2, mul_inv_cancel₀ hδ₁.ne']
  unfold layerCutoff
  rw [phi_eq_one hρ1 h0, phi_eq_one hρ1 h1, hψ2, mul_one, mul_one]

private lemma contDiff_layerCutoff (ρ₁ δ₁ : ℝ) : ContDiff ℝ 1 (layerCutoff ρ₁ δ₁) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 (fun y : E3 => y i) := fun i => (projE3 i).contDiff
  exact (((contDiff_phi ρ₁).comp (hcoord 0)).mul ((contDiff_phi ρ₁).comp (hcoord 1))).mul
    (contDiff_psi.comp (contDiff_const.mul (hcoord 2)))

private lemma tsupport_layerCutoff_subset {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁ : 0 < δ₁) :
    tsupport (layerCutoff ρ₁ δ₁) ⊆ boxK ρ₁ δ₁ :=
  closure_minimal (fun y hy => by_contra fun hyK => hy (layerCutoff_zero_outside hρ1 hδ₁ hyK))
    (isCompact_boxK ρ₁ δ₁).isClosed

private lemma hasCompactSupport_layerCutoff {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁ : 0 < δ₁) :
    HasCompactSupport (layerCutoff ρ₁ δ₁) :=
  (isCompact_boxK ρ₁ δ₁).of_isClosed_subset isClosed_closure
    (tsupport_layerCutoff_subset hρ1 hδ₁)

private lemma layerCutoff_onPlane_zero {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁ : 0 < δ₁)
    (z : Fin 2 → ℝ) : layerCutoff ρ₁ δ₁ (onPlane 0 z) = 0 := by
  apply layerCutoff_zero_outside hρ1 hδ₁
  intro hK
  have h2 : (1 / 2) * δ₁ ≤ onPlane 0 z 2 := hK.2.2.1
  have h20 : onPlane 0 z 2 = 0 := by simp [onPlane]
  linarith

private lemma fderiv_layerCutoff_single (ρ₁ δ₁ : ℝ) (y : E3) :
    fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single 0 1) =
      deriv (phi ρ₁) (y 0) * phi ρ₁ (y 1) * psi (δ₁⁻¹ * y 2) ∧
    fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single 1 1) =
      phi ρ₁ (y 0) * deriv (phi ρ₁) (y 1) * psi (δ₁⁻¹ * y 2) ∧
    fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single 2 1) =
      phi ρ₁ (y 0) * phi ρ₁ (y 1) * (δ₁⁻¹ * deriv psi (δ₁⁻¹ * y 2)) := by
  have hφ_c1 : ContDiff ℝ 1 (phi ρ₁) := contDiff_phi ρ₁
  have hψ_c1 : ContDiff ℝ 1 psi := contDiff_psi
  have hf0 := hasFDerivAt_comp_coord1 0 y ((contDiff_one_iff_deriv.1 hφ_c1).1 (y 0)).hasDerivAt
  have hf1 := hasFDerivAt_comp_coord1 1 y ((contDiff_one_iff_deriv.1 hφ_c1).1 (y 1)).hasDerivAt
  have hf2 := hasFDerivAt_comp_coord δ₁⁻¹ 2 y
    ((contDiff_one_iff_deriv.1 hψ_c1).1 (δ₁⁻¹ * y 2)).hasDerivAt
  have h01 := hasFDerivAt_congr_fun (g := fun x : E3 => phi ρ₁ (x 0) * phi ρ₁ (x 1))
    (hf0.mul hf1) (fun x => by simp)
  have h012 := hasFDerivAt_congr_fun (g := layerCutoff ρ₁ δ₁) (h01.mul hf2)
    (fun x => by simp [layerCutoff])
  have hfd := h012.fderiv
  refine ⟨?_, ?_, ?_⟩
  · rw [hfd]
    simp [projE3, smul_eq_mul, Pi.single_apply]
    ring
  · rw [hfd]
    simp [projE3, smul_eq_mul, Pi.single_apply]
    ring
  · rw [hfd]
    simp [projE3, smul_eq_mul, Pi.single_apply]

private lemma fderiv_layerCutoff_zero_outside {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁ : 0 < δ₁)
    {y : E3} (hy : y ∉ boxK ρ₁ δ₁) : fderiv ℝ (layerCutoff ρ₁ δ₁) y = 0 := by
  have hev : layerCutoff ρ₁ δ₁ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
    Filter.Eventually.mono ((isCompact_boxK ρ₁ δ₁).isClosed.isOpen_compl.mem_nhds hy)
      (fun x hx => layerCutoff_zero_outside hρ1 hδ₁ hx)
  exact ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev).fderiv

private lemma continuous_fderiv_layerCutoff_single (ρ₁ δ₁ : ℝ) (i : Fin 3) :
    Continuous (fun y : E3 => fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single i 1)) := by
  have hφ_c1 : ContDiff ℝ 1 (phi ρ₁) := contDiff_phi ρ₁
  have hψ_c1 : ContDiff ℝ 1 psi := contDiff_psi
  have hφ_cont : Continuous (phi ρ₁) := hφ_c1.continuous
  have hψ_cont : Continuous psi := hψ_c1.continuous
  have hφ_dcont : Continuous (deriv (phi ρ₁)) := (contDiff_one_iff_deriv.1 hφ_c1).2
  have hψ_dcont : Continuous (deriv psi) := (contDiff_one_iff_deriv.1 hψ_c1).2
  have hc0 : Continuous (fun y : E3 => y 0) := continuous_apply 0
  have hc1 : Continuous (fun y : E3 => y 1) := continuous_apply 1
  have hc2 : Continuous (fun y : E3 => y 2) := continuous_apply 2
  fin_cases i
  · change Continuous (fun y : E3 => fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single 0 1))
    have heq : (fun y : E3 => fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single 0 1)) =
        fun y : E3 => deriv (phi ρ₁) (y 0) * phi ρ₁ (y 1) * psi (δ₁⁻¹ * y 2) :=
      funext fun y => (fderiv_layerCutoff_single ρ₁ δ₁ y).1
    rw [heq]
    exact ((hφ_dcont.comp hc0).mul (hφ_cont.comp hc1)).mul
      (hψ_cont.comp (continuous_const.mul hc2))
  · change Continuous (fun y : E3 => fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single 1 1))
    have heq : (fun y : E3 => fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single 1 1)) =
        fun y : E3 => phi ρ₁ (y 0) * deriv (phi ρ₁) (y 1) * psi (δ₁⁻¹ * y 2) :=
      funext fun y => (fderiv_layerCutoff_single ρ₁ δ₁ y).2.1
    rw [heq]
    exact ((hφ_cont.comp hc0).mul (hφ_dcont.comp hc1)).mul
      (hψ_cont.comp (continuous_const.mul hc2))
  · change Continuous (fun y : E3 => fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single 2 1))
    have heq : (fun y : E3 => fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single 2 1)) =
        fun y : E3 => phi ρ₁ (y 0) * phi ρ₁ (y 1) * (δ₁⁻¹ * deriv psi (δ₁⁻¹ * y 2)) :=
      funext fun y => (fderiv_layerCutoff_single ρ₁ δ₁ y).2.2
    rw [heq]
    exact ((hφ_cont.comp hc0).mul (hφ_cont.comp hc1)).mul
      (continuous_const.mul (hψ_dcont.comp (continuous_const.mul hc2)))

private lemma layerCutoff_grad_bound {ρ₁ δ₁ : ℝ} (hρ1 : ρ₁ < 1) (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1)
    (y : E3) :
    layerCutoff ρ₁ δ₁ y ^ 2 +
      ∑ i : Fin 3, fderiv ℝ (layerCutoff ρ₁ δ₁) y (Pi.single i 1) ^ 2 ≤
      (1 + 2 * (12 * (1 - ρ₁)⁻¹) ^ 2 + 36) * (δ₁⁻¹) ^ 2 := by
  set Mφ : ℝ := 12 * (1 - ρ₁)⁻¹
  have hMφ_pos : 0 < Mφ := by
    have : 0 < 1 - ρ₁ := by linarith
    positivity
  have hinv_pos : 0 < δ₁⁻¹ := inv_pos.2 hδ₁
  have hinv1 : 1 ≤ δ₁⁻¹ := by nlinarith [mul_inv_cancel₀ hδ₁.ne']
  have hinv2 : 1 ≤ (δ₁⁻¹) ^ 2 := by nlinarith
  have hfd := fderiv_layerCutoff_single ρ₁ δ₁ y
  rw [Fin.sum_univ_three, hfd.1, hfd.2.1, hfd.2.2]
  have hφ0_abs : |phi ρ₁ (y 0)| ≤ 1 := by
    rw [abs_of_nonneg (phi_nonneg ρ₁ (y 0))]
    exact phi_le_one ρ₁ (y 0)
  have hφ1_abs : |phi ρ₁ (y 1)| ≤ 1 := by
    rw [abs_of_nonneg (phi_nonneg ρ₁ (y 1))]
    exact phi_le_one ρ₁ (y 1)
  have hψ2_abs : |psi (δ₁⁻¹ * y 2)| ≤ 1 := by
    rw [abs_of_nonneg (psi_nonneg (δ₁⁻¹ * y 2))]
    exact psi_le_one (δ₁⁻¹ * y 2)
  have hd0_abs : |deriv (phi ρ₁) (y 0) * phi ρ₁ (y 1) * psi (δ₁⁻¹ * y 2)| ≤ Mφ := by
    rw [abs_mul, abs_mul]
    have h01 : |deriv (phi ρ₁) (y 0)| * |phi ρ₁ (y 1)| ≤ Mφ * 1 :=
      mul_le_mul (abs_deriv_phi_le hρ1 (y 0)) hφ1_abs (abs_nonneg _) hMφ_pos.le
    have h012 : |deriv (phi ρ₁) (y 0)| * |phi ρ₁ (y 1)| * |psi (δ₁⁻¹ * y 2)| ≤ (Mφ * 1) * 1 :=
      mul_le_mul h01 hψ2_abs (abs_nonneg _) (by positivity)
    linarith
  have hd1_abs : |phi ρ₁ (y 0) * deriv (phi ρ₁) (y 1) * psi (δ₁⁻¹ * y 2)| ≤ Mφ := by
    rw [abs_mul, abs_mul]
    have h01 : |phi ρ₁ (y 0)| * |deriv (phi ρ₁) (y 1)| ≤ 1 * Mφ :=
      mul_le_mul hφ0_abs (abs_deriv_phi_le hρ1 (y 1)) (abs_nonneg _) zero_le_one
    have h012 : |phi ρ₁ (y 0)| * |deriv (phi ρ₁) (y 1)| * |psi (δ₁⁻¹ * y 2)| ≤ (1 * Mφ) * 1 :=
      mul_le_mul h01 hψ2_abs (abs_nonneg _) (by positivity)
    linarith
  have hd2_abs : |phi ρ₁ (y 0) * phi ρ₁ (y 1) * (δ₁⁻¹ * deriv psi (δ₁⁻¹ * y 2))| ≤ 6 * δ₁⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hinv_pos]
    have h01 : |phi ρ₁ (y 0)| * |phi ρ₁ (y 1)| ≤ 1 * 1 :=
      mul_le_mul hφ0_abs hφ1_abs (abs_nonneg _) zero_le_one
    have h2b : δ₁⁻¹ * |deriv psi (δ₁⁻¹ * y 2)| ≤ δ₁⁻¹ * 6 :=
      mul_le_mul_of_nonneg_left (abs_deriv_psi_le _) hinv_pos.le
    have h012 : |phi ρ₁ (y 0)| * |phi ρ₁ (y 1)| * (δ₁⁻¹ * |deriv psi (δ₁⁻¹ * y 2)|) ≤
        (1 * 1) * (δ₁⁻¹ * 6) :=
      mul_le_mul h01 h2b (by positivity) (by positivity)
    linarith
  have hζ_sq : layerCutoff ρ₁ δ₁ y ^ 2 ≤ 1 := by
    nlinarith [layerCutoff_nonneg ρ₁ δ₁ y, layerCutoff_le_one ρ₁ δ₁ y]
  have hd0_sq : (deriv (phi ρ₁) (y 0) * phi ρ₁ (y 1) * psi (δ₁⁻¹ * y 2)) ^ 2 ≤ Mφ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (deriv (phi ρ₁) (y 0) * phi ρ₁ (y 1) * psi (δ₁⁻¹ * y 2))]
  have hd1_sq : (phi ρ₁ (y 0) * deriv (phi ρ₁) (y 1) * psi (δ₁⁻¹ * y 2)) ^ 2 ≤ Mφ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (phi ρ₁ (y 0) * deriv (phi ρ₁) (y 1) * psi (δ₁⁻¹ * y 2))]
  have hd2_sq : (phi ρ₁ (y 0) * phi ρ₁ (y 1) * (δ₁⁻¹ * deriv psi (δ₁⁻¹ * y 2))) ^ 2 ≤
      36 * (δ₁⁻¹) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (phi ρ₁ (y 0) * phi ρ₁ (y 1) * (δ₁⁻¹ * deriv psi (δ₁⁻¹ * y 2)))]
  nlinarith [sq_nonneg Mφ, mul_nonneg (sq_nonneg Mφ) (sub_nonneg.2 hinv2)]

/-- In the layer `δ₁ < s < 2δ₁` there is a level on which `v² + |∇v|²` is controlled by the integral
of `v²` over the layer `0 < s ≤ 3δ₁`. -/
theorem layer_cauchy_data (hlam : 0 < lam) (hLam : lam ≤ Lam) (ρ₁ : ℝ) (hρ : 0 < ρ₁) (hρ1 : ρ₁ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : HalfModel 1 lam Lam 1) (δ₁ : ℝ), 0 < δ₁ → δ₁ ≤ 1 / 4 →
      ∃ δ, δ₁ < δ ∧ δ < 2 * δ₁ ∧
        (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
          (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z))) ≤
          C * (δ₁⁻¹) ^ 3 * ∫ y in {y : E3 | |y 0| ≤ (1 + ρ₁) / 2 ∧ |y 1| ≤ (1 + ρ₁) / 2 ∧
            0 < y 2 ∧ y 2 ≤ 3 * δ₁}, m.vv y ^ 2 := by
  obtain ⟨Cc, hCc_pos, hcacc⟩ := caccioppoli hlam hLam (by norm_num : (0 : ℝ) < 4 * 1)
  let C₃ : ℝ := 1 + 2 * (12 * (1 - ρ₁)⁻¹) ^ 2 + 36
  have hC₃_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  refine ⟨1 + Cc * C₃, by nlinarith, ?_⟩
  intro m δ₁ hδ₁ hδ₁4
  have hinv_pos : 0 < δ₁⁻¹ := inv_pos.2 hδ₁
  have hinv1 : 1 ≤ δ₁⁻¹ := by nlinarith [mul_inv_cancel₀ hδ₁.ne']
  have hinv2 : 1 ≤ (δ₁⁻¹) ^ 2 := by nlinarith
  let S : OneSided 0 (liftU 1) lam Lam (4 * 1) := m.lift 0 le_rfl
  let ζ : E3 → ℝ := layerCutoff ρ₁ δ₁
  have hζ_c1 : ContDiff ℝ 1 ζ := contDiff_layerCutoff ρ₁ δ₁
  have hζ_supp : HasCompactSupport ζ := hasCompactSupport_layerCutoff hρ1 hδ₁
  have hζ_tsupp_U : tsupport ζ ∩ {y : E3 | 0 ≤ y 2} ⊆ liftU 1 := fun y hy =>
    (layerQbar_subset_liftU hρ1 hδ₁4
      (layerQ_subset_layerQbar ρ₁ δ₁
        (boxK_subset_layerQ hρ1 hδ₁ (tsupport_layerCutoff_subset hρ1 hδ₁ hy.1)))).1
  have hζ_bdry : ∀ z, 0 ≤ ζ (onPlane 0 z) ^ 2 * (S.v (onPlane 0 z) * S.P (onPlane 0 z) 2) := by
    intro z
    rw [show ζ (onPlane 0 z) = 0 from layerCutoff_onPlane_zero hρ1 hδ₁ z]
    norm_num
  have hQbar_compact : IsCompact (layerQbar ρ₁ δ₁) := isCompact_layerQbar ρ₁ δ₁
  have hQ_sub_Qbar : layerQ ρ₁ δ₁ ⊆ layerQbar ρ₁ δ₁ := layerQ_subset_layerQbar ρ₁ δ₁
  have hQ_sub_side0 : layerQ ρ₁ δ₁ ⊆ side 0 := layerQ_subset_side0 ρ₁ δ₁
  have hP_sub_Q : slabP ρ₁ δ₁ ⊆ layerQ ρ₁ δ₁ := slabP_subset_layerQ hρ1 hδ₁
  have hP_sub_side0 : slabP ρ₁ δ₁ ⊆ side 0 := Subset.trans hP_sub_Q hQ_sub_side0
  have hQ_meas : MeasurableSet (layerQ ρ₁ δ₁) := measurableSet_layerQ ρ₁ δ₁
  have hP_meas : MeasurableSet (slabP ρ₁ δ₁) := measurableSet_slabP ρ₁ δ₁
  have hv_cont : ContinuousOn m.vv (layerQbar ρ₁ δ₁) :=
    S.contv.mono (layerQbar_subset_liftU hρ1 hδ₁4)
  have hg_cont : ContinuousOn m.gg (layerQbar ρ₁ δ₁) :=
    S.contg.mono (layerQbar_subset_liftU hρ1 hδ₁4)
  have hgg_cont : ContinuousOn (fun y => m.gg y ⬝ᵥ m.gg y) (layerQbar ρ₁ δ₁) := by
    have heq : (fun y => m.gg y ⬝ᵥ m.gg y) = fun y => ∑ i : Fin 3, m.gg y i * m.gg y i := by
      funext y; rfl
    rw [heq]
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hg_cont).mul
        ((continuous_apply i).comp_continuousOn hg_cont)
  have hvv_int_Qbar : IntegrableOn (fun y => m.vv y ^ 2) (layerQbar ρ₁ δ₁) :=
    (hv_cont.pow 2).integrableOn_compact hQbar_compact
  have hvv_int_Q : IntegrableOn (fun y => m.vv y ^ 2) (layerQ ρ₁ δ₁) :=
    hvv_int_Qbar.mono_set hQ_sub_Qbar
  have hgg_int_Qbar : IntegrableOn (fun y => m.gg y ⬝ᵥ m.gg y) (layerQbar ρ₁ δ₁) :=
    hgg_cont.integrableOn_compact hQbar_compact
  have hζgg_int_Q : IntegrableOn (fun y => ζ y ^ 2 * (m.gg y ⬝ᵥ m.gg y)) (layerQ ρ₁ δ₁) :=
    (((hζ_c1.continuous.pow 2).continuousOn.mul hgg_cont).integrableOn_compact
      hQbar_compact).mono_set hQ_sub_Qbar
  have hζgg_int_side : IntegrableOn (fun y => ζ y ^ 2 * (m.gg y ⬝ᵥ m.gg y)) (side 0) :=
    integrableOn_of_zero_outside hQ_meas measurableSet_side0 hQ_sub_side0
      (fun y hyQ => by
        rw [show ζ y = 0 from
          layerCutoff_zero_outside hρ1 hδ₁ (fun hyK => hyQ (boxK_subset_layerQ hρ1 hδ₁ hyK))]
        simp)
      hζgg_int_Q
  let Frhs : E3 → ℝ := fun y =>
    (ζ y ^ 2 + ∑ i : Fin 3, fderiv ℝ ζ y (Pi.single i 1) ^ 2) * m.vv y ^ 2
  have hsum_cont : Continuous (fun y : E3 => ∑ i : Fin 3, fderiv ℝ ζ y (Pi.single i 1) ^ 2) :=
    continuous_finset_sum _ fun i _ => (continuous_fderiv_layerCutoff_single ρ₁ δ₁ i).pow 2
  have hFrhs_cont : ContinuousOn Frhs (layerQbar ρ₁ δ₁) :=
    ((hζ_c1.continuous.pow 2).add hsum_cont).continuousOn.mul (hv_cont.pow 2)
  have hFrhs_int_Q : IntegrableOn Frhs (layerQ ρ₁ δ₁) :=
    (hFrhs_cont.integrableOn_compact hQbar_compact).mono_set hQ_sub_Qbar
  have hFrhs_zero : ∀ y, y ∉ layerQ ρ₁ δ₁ → Frhs y = 0 := fun y hyQ => by
    have hyK : y ∉ boxK ρ₁ δ₁ := fun hyK => hyQ (boxK_subset_layerQ hρ1 hδ₁ hyK)
    dsimp only [Frhs, ζ]
    rw [layerCutoff_zero_outside hρ1 hδ₁ hyK, fderiv_layerCutoff_zero_outside hρ1 hδ₁ hyK]
    simp
  have hcacc_m : ∫ y in side 0, ζ y ^ 2 * (m.gg y ⬝ᵥ m.gg y) ≤ Cc * ∫ y in side 0, Frhs y :=
    hcacc 0 (liftU 1) S ζ hζ_c1 hζ_supp hζ_tsupp_U hζ_bdry
  have h_gg_P : ∫ y in slabP ρ₁ δ₁, m.gg y ⬝ᵥ m.gg y ≤
      Cc * (C₃ * (δ₁⁻¹) ^ 2 * ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2) := by
    have h1 : ∫ y in slabP ρ₁ δ₁, m.gg y ⬝ᵥ m.gg y =
        ∫ y in slabP ρ₁ δ₁, ζ y ^ 2 * (m.gg y ⬝ᵥ m.gg y) := by
      refine setIntegral_congr_fun hP_meas fun y hy => ?_
      rw [show ζ y = 1 from layerCutoff_one_on_slabP hρ1 hδ₁ hy]
      ring
    have h2 : ∫ y in slabP ρ₁ δ₁, ζ y ^ 2 * (m.gg y ⬝ᵥ m.gg y) ≤
        ∫ y in side 0, ζ y ^ 2 * (m.gg y ⬝ᵥ m.gg y) :=
      setIntegral_le_of_subset_nonneg hP_meas measurableSet_side0 hP_sub_side0
        (fun y => mul_nonneg (sq_nonneg _) (dot_self_nonneg _)) hζgg_int_side
    have h3 : ∫ y in side 0, Frhs y = ∫ y in layerQ ρ₁ δ₁, Frhs y :=
      setIntegral_eq_of_zero_outside hQ_meas measurableSet_side0 hQ_sub_side0 hFrhs_zero
    have h4 : ∫ y in layerQ ρ₁ δ₁, Frhs y ≤
        C₃ * (δ₁⁻¹) ^ 2 * ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono hFrhs_int_Q (hvv_int_Q.const_mul (C₃ * (δ₁⁻¹) ^ 2)) fun y =>
        mul_le_mul_of_nonneg_right (layerCutoff_grad_bound hρ1 hδ₁ (by linarith) y)
          (sq_nonneg (m.vv y))
    calc ∫ y in slabP ρ₁ δ₁, m.gg y ⬝ᵥ m.gg y
        = ∫ y in slabP ρ₁ δ₁, ζ y ^ 2 * (m.gg y ⬝ᵥ m.gg y) := h1
      _ ≤ ∫ y in side 0, ζ y ^ 2 * (m.gg y ⬝ᵥ m.gg y) := h2
      _ ≤ Cc * ∫ y in side 0, Frhs y := hcacc_m
      _ = Cc * ∫ y in layerQ ρ₁ δ₁, Frhs y := by rw [h3]
      _ ≤ Cc * (C₃ * (δ₁⁻¹) ^ 2 * ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2) :=
          mul_le_mul_of_nonneg_left h4 hCc_pos.le
  have h_vv_P : ∫ y in slabP ρ₁ δ₁, m.vv y ^ 2 ≤ ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2 :=
    setIntegral_le_of_subset_nonneg hP_meas hQ_meas hP_sub_Q (fun y => sq_nonneg _) hvv_int_Q
  have h_slab_sub : {y : E3 | ![y 0, y 1] ∈ ballB ρ₁ ∧ δ₁ ≤ y 2 ∧ y 2 ≤ 2 * δ₁} ⊆
      layerQbar ρ₁ δ₁ := by
    intro y hy
    have ⟨h0, h1⟩ := abs_coords_of_norm_vec2_le hy.1
    exact ⟨by linarith, by linarith, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hf_slab_cont : ContinuousOn (fun y : E3 => m.vv y ^ 2 + m.gg y ⬝ᵥ m.gg y)
      {y : E3 | ![y 0, y 1] ∈ ballB ρ₁ ∧ δ₁ ≤ y 2 ∧ y 2 ≤ 2 * δ₁} :=
    ((hv_cont.pow 2).add hgg_cont).mono h_slab_sub
  obtain ⟨δ, hδ_lo, hδ_hi, hδ_int⟩ := good_level
    (fun y : E3 => m.vv y ^ 2 + m.gg y ⬝ᵥ m.gg y)
    (ballB ρ₁) (isCompact_ballB ρ₁) δ₁ (2 * δ₁) (by linarith)
    (fun y => add_nonneg (sq_nonneg _) (dot_self_nonneg _))
    hf_slab_cont
  refine ⟨δ, hδ_lo, hδ_hi, ?_⟩
  have hdiff : 2 * δ₁ - δ₁ = δ₁ := by ring
  rw [hdiff] at hδ_int
  have h_sum_P : ∫ y in slabP ρ₁ δ₁, (m.vv y ^ 2 + m.gg y ⬝ᵥ m.gg y) =
      (∫ y in slabP ρ₁ δ₁, m.vv y ^ 2) + ∫ y in slabP ρ₁ δ₁, m.gg y ⬝ᵥ m.gg y :=
    integral_add (hvv_int_Q.mono_set hP_sub_Q)
      (hgg_int_Qbar.mono_set (Subset.trans hP_sub_Q hQ_sub_Qbar))
  have hIQ_nonneg : 0 ≤ ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2 :=
    integral_nonneg fun y => sq_nonneg (m.vv y)
  have h_total_P : ∫ y in slabP ρ₁ δ₁, (m.vv y ^ 2 + m.gg y ⬝ᵥ m.gg y) ≤
      (1 + Cc * C₃) * (δ₁⁻¹) ^ 2 * ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2 := by
    rw [h_sum_P]
    have hcoeff : 1 + Cc * C₃ * (δ₁⁻¹) ^ 2 ≤ (1 + Cc * C₃) * (δ₁⁻¹) ^ 2 := by
      have : 0 ≤ Cc * C₃ := mul_nonneg hCc_pos.le hC₃_pos.le
      nlinarith
    calc (∫ y in slabP ρ₁ δ₁, m.vv y ^ 2) + ∫ y in slabP ρ₁ δ₁, m.gg y ⬝ᵥ m.gg y
        ≤ (∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2) +
            Cc * (C₃ * (δ₁⁻¹) ^ 2 * ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2) :=
          add_le_add h_vv_P h_gg_P
      _ = (1 + Cc * C₃ * (δ₁⁻¹) ^ 2) * ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2 := by ring
      _ ≤ (1 + Cc * C₃) * (δ₁⁻¹) ^ 2 * ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hIQ_nonneg
  calc ∫ z in ballB ρ₁, (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z))
      ≤ δ₁⁻¹ * ∫ y in slabP ρ₁ δ₁, (m.vv y ^ 2 + m.gg y ⬝ᵥ m.gg y) := hδ_int
    _ ≤ δ₁⁻¹ * ((1 + Cc * C₃) * (δ₁⁻¹) ^ 2 * ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2) :=
        mul_le_mul_of_nonneg_left h_total_P hinv_pos.le
    _ = (1 + Cc * C₃) * (δ₁⁻¹) ^ 3 * ∫ y in layerQ ρ₁ δ₁, m.vv y ^ 2 := by ring

end YauNodal.Boundary.HalfModel
