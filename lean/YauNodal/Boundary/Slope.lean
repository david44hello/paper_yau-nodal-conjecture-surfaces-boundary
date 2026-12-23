-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.EngineDefs

/-!
# From frequency identities to doubling and three-ball inequalities (one real variable)
-/

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace YauNodal.Boundary

/-- `log h` has, up to a factor `K`, increasing slopes in the variable `log r` on `(a, R]`. This one
inequality contains the doubling bound and the three-ball inequality. -/
def SlopeBound (K a R : ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ r, a < r → r ≤ R → 0 < h r) ∧
  ∀ r r' s t, a < r → r < r' → r' ≤ s → s < t → t ≤ R →
    (Real.log (h r') - Real.log (h r)) / Real.log (r' / r) ≤
      K * (K + (Real.log (h t) - Real.log (h s)) / Real.log (t / s))

private lemma freq_deriv_exp_G_nonneg {C r e : ℝ} {H E F Q H' F' : ℝ → ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hr1 : r ≤ 1) (he : 0 ≤ e)
    (hH0 : 0 ≤ H r) (hF0 : 0 ≤ F r) (hQ0 : 0 ≤ Q r)
    (hE2 : E r ^ 2 ≤ 36 * H r * Q r)
    (heC : e ≤ C * r * (H r + e))
    (hEF : |E r - F r| ≤ C * r * (H r + e))
    (hHd : HasDerivAt H (H' r) r)
    (hH'b : |r * H' r - 7 * H r - E r / 3| ≤ C * r * (H r + e))
    (hFd : HasDerivAt F (F' r) r)
    (hF'b : 7 * F r + 12 * Q r - C * r * (F r + H r + e) ≤ r * F' r)
    (hh : 0 < H r + e) :
    ∃ d : ℝ, 0 ≤ d ∧
      HasDerivAt (fun s => Real.exp ((11 * C + C ^ 2) * s) * ((F s + (H s + e)) / (H s + e))) d r := by
  set C' : ℝ := 11 * C + C ^ 2
  set h : ℝ := H r + e
  set Fh : ℝ := F r + h
  have hFh : 0 < Fh := by linarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hFh0 : Fh ≠ 0 := ne_of_gt hFh
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hhd : HasDerivAt (fun s => H s + e) (H' r) r := hHd.add_const e
  have hFhd : HasDerivAt (fun s => F s + (H s + e)) (F' r + H' r) r := hFd.add hhd
  have hGd : HasDerivAt (fun s => (F s + (H s + e)) / (H s + e))
      (((F' r + H' r) * h - Fh * H' r) / h ^ 2) r := hFhd.div hhd hh0
  have hExp : HasDerivAt (fun s => Real.exp (C' * s)) (Real.exp (C' * r) * C') r := by
    simpa [mul_one] using ((hasDerivAt_id r).const_mul C').exp
  refine ⟨Real.exp (C' * r) * C' * (Fh / h) +
    Real.exp (C' * r) * (((F' r + H' r) * h - Fh * H' r) / h ^ 2), ?_, hExp.mul hGd⟩
  have hQ : E r ^ 2 / (3 * h) ≤ 12 * Q r := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hEF1 : -(C * r * h) ≤ E r - F r := (abs_le.mp hEF).1
  have hEF2 : E r - F r ≤ C * r * h := (abs_le.mp hEF).2
  have hCrh_le : C * r * h ≤ C * h :=
    mul_le_mul_of_nonneg_right (by nlinarith) hh.le
  have hCh_le : C * h ≤ C * Fh :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have hEabs : |E r| ≤ (1 + C) * Fh := by
    rw [abs_le]
    have hFh_eq : Fh = F r + h := rfl
    have h1CFh : (1 + C) * Fh = Fh + C * Fh := by ring
    constructor <;> linarith
  have hHlo : 7 * H r + E r / 3 - C * r * h ≤ r * H' r := by
    linarith [(abs_le.mp hH'b).1]
  have hHhi : r * H' r ≤ 7 * H r + E r / 3 + C * r * h := by
    linarith [(abs_le.mp hH'b).2]
  have hFHlo : 7 * Fh - 7 * e + E r ^ 2 / (3 * h) + E r / 3 - 2 * C * r * Fh ≤
      r * (F' r + H' r) := by
    have hCrh : C * r * h ≤ C * r * Fh := by nlinarith
    linarith
  have h1 : 7 - 7 * e / Fh + (E r ^ 2 / (3 * h) + E r / 3) / Fh - 2 * C * r ≤
      r * (F' r + H' r) / Fh := by
    rw [le_div_iff₀ hFh]
    have heq : (7 - 7 * e / Fh + (E r ^ 2 / (3 * h) + E r / 3) / Fh - 2 * C * r) * Fh =
        7 * Fh - 7 * e + E r ^ 2 / (3 * h) + E r / 3 - 2 * C * r * Fh := by
      field_simp
      ring
    linarith
  have h2 : r * H' r / h ≤ 7 + E r / (3 * h) + C * r := by
    rw [div_le_iff₀ hh]
    have heq : (7 + E r / (3 * h) + C * r) * h = 7 * h + E r / 3 + C * r * h := by
      field_simp
    linarith
  have hmid : (E r ^ 2 / (3 * h) + E r / 3) / Fh - E r / (3 * h) =
      E r * (E r - F r) / (3 * h * Fh) := by
    field_simp
    ring
  have he_div : e / Fh ≤ C * r := by
    rw [div_le_iff₀ hFh]
    nlinarith
  have hmid_lo : -(C * (1 + C) * r) ≤ E r * (E r - F r) / (3 * h * Fh) := by
    rw [le_div_iff₀ (by positivity)]
    have habs : |E r * (E r - F r)| ≤ (1 + C) * Fh * (C * r * h) := by
      rw [abs_mul]
      exact mul_le_mul hEabs hEF (abs_nonneg _) (by positivity)
    have hneg : -(E r * (E r - F r)) ≤ |E r * (E r - F r)| := neg_le_abs _
    have hprod1 : (1 + C) * Fh * (C * r * h) = C * (1 + C) * r * h * Fh := by ring
    have hprod2 : -(C * (1 + C) * r) * (3 * h * Fh) = -3 * (C * (1 + C) * r * h * Fh) := by ring
    have hprod3 : 0 ≤ C * (1 + C) * r * h * Fh := by positivity
    linarith
  have hcomb : 0 ≤ r * (F' r + H' r) / Fh - r * H' r / h + C' * r := by
    have he7 : 7 * e / Fh ≤ 7 * (C * r) := by
      rw [mul_div_assoc]
      linarith
    have h2Cr : 2 * C * r = 2 * (C * r) := by ring
    have hC' : C' * r = 7 * (C * r) + C * (1 + C) * r + 3 * (C * r) := by
      simp only [C']
      ring
    linarith
  have hident : Real.exp (C' * r) * C' * (Fh / h) +
      Real.exp (C' * r) * (((F' r + H' r) * h - Fh * H' r) / h ^ 2) =
      Real.exp (C' * r) * (Fh / (r * h)) *
        (r * (F' r + H' r) / Fh - r * H' r / h + C' * r) := by
    field_simp
    ring
  rw [hident]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) hcomb

private lemma freq_G_mono {C a R e : ℝ} {H E F Q H' F' : ℝ → ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hR : R ≤ 1) (he : 0 ≤ e)
    (hHyp : ∀ r, a < r → r < R →
      0 ≤ H r ∧ 0 ≤ F r ∧ 0 ≤ Q r ∧ E r ^ 2 ≤ 36 * H r * Q r ∧
      e ≤ C * r * (H r + e) ∧ |E r - F r| ≤ C * r * (H r + e) ∧
      HasDerivAt H (H' r) r ∧ |r * H' r - 7 * H r - E r / 3| ≤ C * r * (H r + e) ∧
      HasDerivAt F (F' r) r ∧
      7 * F r + 12 * Q r - C * r * (F r + H r + e) ≤ r * F' r)
    {x y : ℝ} (hax : a < x) (hxy : x ≤ y) (hyR : y < R)
    (hpos : ∀ z ∈ Icc x y, 0 < H z + e) :
    (F x + (H x + e)) / (H x + e) ≤
      Real.exp (11 * C + C ^ 2) * ((F y + (H y + e)) / (H y + e)) := by
  set C' : ℝ := 11 * C + C ^ 2
  have hC' : 0 ≤ C' := by positivity
  set φ : ℝ → ℝ := fun s => Real.exp (C' * s) * ((F s + (H s + e)) / (H s + e))
  have hφ_le : φ x ≤ φ y := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hderiv : ∀ z ∈ Icc x y, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt φ d z := by
        intro z hz
        have hza : a < z := lt_of_lt_of_le hax hz.1
        have hzR : z < R := lt_of_le_of_lt hz.2 hyR
        rcases hHyp z hza hzR with ⟨hH0, hF0, hQ0, hE2, heC, hEF, hHd, hH'b, hFd, hF'b⟩
        exact freq_deriv_exp_G_nonneg hC (by linarith) (by linarith) he
          hH0 hF0 hQ0 hE2 heC hEF hHd hH'b hFd hF'b (hpos z hz)
      have hcont : ContinuousOn φ (Icc x y) := fun z hz => by
        rcases hderiv z hz with ⟨_, _, hd⟩
        exact hd.continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Ioo x y, HasDerivAt φ (deriv φ z) z := fun z hz => by
        rcases hderiv z (Ioo_subset_Icc_self hz) with ⟨d, _, hd⟩
        rwa [hd.deriv]
      rcases exists_hasDerivAt_eq_slope φ (deriv φ) hlt hcont hdiff with ⟨c, hc, hslope⟩
      rcases hderiv c (Ioo_subset_Icc_self hc) with ⟨d, hd0, hd⟩
      rw [hd.deriv] at hslope
      have hsub : 0 ≤ (φ y - φ x) / (y - x) := by linarith
      have hnum : 0 ≤ φ y - φ x := (div_nonneg_iff.mp hsub).elim
        (fun h => h.1) (fun h => by linarith)
      linarith
  have hGy : 0 ≤ (F y + (H y + e)) / (H y + e) := by
    have hya : a < y := lt_of_lt_of_le hax hxy
    rcases hHyp y hya hyR with ⟨_, hF0, _⟩
    exact div_nonneg (by linarith [hpos y ⟨hxy, le_rfl⟩]) (hpos y ⟨hxy, le_rfl⟩).le
  have hexp_pos : 0 < Real.exp (C' * x) := Real.exp_pos _
  have h1 : Real.exp (C' * x) * ((F x + (H x + e)) / (H x + e)) ≤
      Real.exp (C' * x) * (Real.exp C' * ((F y + (H y + e)) / (H y + e))) := by
    have hle : Real.exp (C' * y) ≤ Real.exp (C' * x + C') := by
      apply Real.exp_le_exp.mpr
      have : y - x ≤ 1 := by linarith
      nlinarith
    have h2 : Real.exp (C' * y) * ((F y + (H y + e)) / (H y + e)) ≤
        Real.exp (C' * x + C') * ((F y + (H y + e)) / (H y + e)) :=
      mul_le_mul_of_nonneg_right hle hGy
    rw [Real.exp_add, mul_assoc] at h2
    exact le_trans hφ_le h2
  exact le_of_mul_le_mul_left h1 hexp_pos

private lemma freq_slope_bounds {C r e : ℝ} {H E F H' : ℝ → ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hr1 : r ≤ 1) (he : 0 ≤ e)
    (hH0 : 0 ≤ H r) (hEF : |E r - F r| ≤ C * r * (H r + e))
    (hH'b : |r * H' r - 7 * H r - E r / 3| ≤ C * r * (H r + e))
    (hh : 0 < H r + e) :
    ((F r + (H r + e)) / (H r + e)) / 3 - 1 / 3 - 2 * C ≤ r * H' r / (H r + e) ∧
      r * H' r / (H r + e) ≤ 7 + 2 * C + ((F r + (H r + e)) / (H r + e)) / 3 := by
  set h : ℝ := H r + e
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hEF1 : -(C * r * h) ≤ E r - F r := (abs_le.mp hEF).1
  have hEF2 : E r - F r ≤ C * r * h := (abs_le.mp hEF).2
  have hHlo : 7 * H r + E r / 3 - C * r * h ≤ r * H' r := by linarith [(abs_le.mp hH'b).1]
  have hHhi : r * H' r ≤ 7 * H r + E r / 3 + C * r * h := by linarith [(abs_le.mp hH'b).2]
  have hGsub : (F r + h) / h = F r / h + 1 := by
    field_simp
  rw [hGsub]
  constructor
  · rw [le_div_iff₀ hh]
    have heq : ((F r / h + 1) / 3 - 1 / 3 - 2 * C) * h = F r / 3 - 2 * C * h := by
      field_simp
      ring
    rw [heq]
    nlinarith
  · rw [div_le_iff₀ hh]
    have heq : (7 + 2 * C + (F r / h + 1) / 3) * h = 7 * h + 2 * C * h + F r / 3 + h / 3 := by
      field_simp
      ring
    rw [heq]
    nlinarith

private lemma freq_log_slope_mvt {a R e : ℝ} {H H' : ℝ → ℝ}
    (ha : 0 ≤ a)
    (hHd : ∀ r, a < r → r < R → HasDerivAt H (H' r) r)
    {x y : ℝ} (hax : a < x) (hxy : x < y) (hyR : y < R)
    (hpos : ∀ z ∈ Icc x y, 0 < H z + e) :
    ∃ c ∈ Ioo x y,
      (Real.log (H y + e) - Real.log (H x + e)) / Real.log (y / x) =
        c * H' c / (H c + e) := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  set u : ℝ := Real.log x
  set v : ℝ := Real.log y
  have huv : u < v := Real.log_lt_log hx hxy
  set ψ : ℝ → ℝ := fun t => Real.log (H (Real.exp t) + e)
  set ψ' : ℝ → ℝ := fun t => Real.exp t * H' (Real.exp t) / (H (Real.exp t) + e)
  have hderiv : ∀ t ∈ Icc u v, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hexp_mem : Real.exp t ∈ Icc x y := by
      constructor
      · simpa [u, Real.exp_log hx] using Real.exp_le_exp.mpr ht.1
      · simpa [v, Real.exp_log hy] using Real.exp_le_exp.mpr ht.2
    have hae : a < Real.exp t := lt_of_lt_of_le hax hexp_mem.1
    have heR : Real.exp t < R := lt_of_le_of_lt hexp_mem.2 hyR
    have h1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s => H s + e) (H' (Real.exp t)) (Real.exp t) :=
      (hHd (Real.exp t) hae heR).add_const e
    have h3 : HasDerivAt Real.log (H (Real.exp t) + e)⁻¹ (H (Real.exp t) + e) :=
      Real.hasDerivAt_log (ne_of_gt (hpos (Real.exp t) hexp_mem))
    have hc := HasDerivAt.comp t h3 (h2.comp t h1)
    have heq : (H (Real.exp t) + e)⁻¹ * (H' (Real.exp t) * Real.exp t) = ψ' t := by
      dsimp only [ψ']
      ring
    rw [heq] at hc
    exact hc
  have hcont : ContinuousOn ψ (Icc u v) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope ψ ψ' huv hcont (fun t ht => hderiv t (Ioo_subset_Icc_self ht)) with
    ⟨t, ht, hslope⟩
  refine ⟨Real.exp t, ⟨?_, ?_⟩, ?_⟩
  · simpa [u, Real.exp_log hx] using Real.exp_lt_exp.mpr ht.1
  · simpa [v, Real.exp_log hy] using Real.exp_lt_exp.mpr ht.2
  · have hvu : v - u = Real.log (y / x) := (Real.log_div (ne_of_gt hy) (ne_of_gt hx)).symm
    have hψu : ψ u = Real.log (H x + e) := by simp [ψ, u, Real.exp_log hx]
    have hψv : ψ v = Real.log (H y + e) := by simp [ψ, v, Real.exp_log hy]
    rw [← hψv, ← hψu, ← hvu, ← hslope]

private lemma freq_pos_all {C a R e : ℝ} {H E F Q H' F' : ℝ → ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hR : R ≤ 1) (he : 0 ≤ e)
    (hHyp : ∀ r, a < r → r < R →
      0 ≤ H r ∧ 0 ≤ F r ∧ 0 ≤ Q r ∧ E r ^ 2 ≤ 36 * H r * Q r ∧
      e ≤ C * r * (H r + e) ∧ |E r - F r| ≤ C * r * (H r + e) ∧
      HasDerivAt H (H' r) r ∧ |r * H' r - 7 * H r - E r / 3| ≤ C * r * (H r + e) ∧
      HasDerivAt F (F' r) r ∧
      7 * F r + 12 * Q r - C * r * (F r + H r + e) ≤ r * F' r)
    {r₁ : ℝ} (hr₁a : a < r₁) (hr₁R : r₁ < R) (hh₁ : 0 < H r₁ + e) :
    ∀ r, a < r → r ≤ r₁ → 0 < H r + e := by
  set C' : ℝ := 11 * C + C ^ 2
  have hHd : ∀ r, a < r → r < R → HasDerivAt H (H' r) r := fun r hra hrR =>
    (hHyp r hra hrR).2.2.2.2.2.2.1
  intro r hra hrr₁
  by_contra hnot
  push_neg at hnot
  have hrR : r < R := lt_of_le_of_lt hrr₁ hr₁R
  have hH0 : 0 ≤ H r := (hHyp r hra hrR).1
  have hhr0 : H r + e = 0 := by linarith
  set S : Set ℝ := {z | a < z ∧ z ≤ r₁ ∧ H z + e = 0}
  have hSne : S.Nonempty := ⟨r, hra, hrr₁, hhr0⟩
  have hSbdd : BddAbove S := ⟨r₁, fun _ hz => hz.2.1⟩
  set rStar : ℝ := sSup S
  have hr_le : r ≤ rStar := le_csSup hSbdd ⟨hra, hrr₁, hhr0⟩
  have hrStar_le : rStar ≤ r₁ := csSup_le hSne (fun _ hz => hz.2.1)
  have hrStar_a : a < rStar := lt_of_lt_of_le hra hr_le
  have hrStar_R : rStar < R := lt_of_le_of_lt hrStar_le hr₁R
  have hcontStar : ContinuousAt (fun z => H z + e) rStar :=
    ((hHd rStar hrStar_a hrStar_R).add_const e).continuousAt
  have hStar0 : H rStar + e = 0 := by
    have hge0 : 0 ≤ H rStar + e := by linarith [(hHyp rStar hrStar_a hrStar_R).1]
    by_contra hne
    have hposStar : 0 < H rStar + e := lt_of_le_of_ne hge0 (Ne.symm hne)
    rcases (Metric.continuousAt_iff.mp hcontStar) (H rStar + e) hposStar with ⟨ε, hε, hball⟩
    rcases exists_lt_of_lt_csSup hSne (sub_lt_self rStar hε) with ⟨z, hzS, hzgt⟩
    have hz_le : z ≤ rStar := le_csSup hSbdd hzS
    have hdist : dist z rStar < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hval := hball hdist
    rw [Real.dist_eq, hzS.2.2, zero_sub, abs_neg, abs_of_pos hposStar] at hval
    exact lt_irrefl _ hval
  have hrStar_lt : rStar < r₁ := lt_of_le_of_ne hrStar_le (fun heq => by rw [heq] at hStar0; linarith)
  have hpos_right : ∀ z, rStar < z → z ≤ r₁ → 0 < H z + e := by
    intro z hz1 hz2
    have hza : a < z := lt_trans hrStar_a hz1
    have hzR : z < R := lt_of_le_of_lt hz2 hr₁R
    have hge : 0 ≤ H z + e := by linarith [(hHyp z hza hzR).1]
    by_contra hnp
    have hz0 : H z + e = 0 := by linarith
    have hle : z ≤ rStar := le_csSup hSbdd ⟨hza, hz2, hz0⟩
    linarith
  set A' : ℝ := 7 + 2 * C + Real.exp C' * ((F r₁ + (H r₁ + e)) / (H r₁ + e)) / 3
  have hGr₁_nonneg : 0 ≤ (F r₁ + (H r₁ + e)) / (H r₁ + e) :=
    div_nonneg (by linarith [(hHyp r₁ hr₁a hr₁R).2.1]) hh₁.le
  have hA'_nonneg : 0 ≤ A' := by positivity
  set δ₀ : ℝ := Real.exp (Real.log (H r₁ + e) - A' * Real.log (r₁ / rStar))
  have hδ₀_pos : 0 < δ₀ := Real.exp_pos _
  have hlower : ∀ z, rStar < z → z < r₁ → δ₀ ≤ H z + e := by
    intro z hz1 hz2
    have hza : a < z := lt_trans hrStar_a hz1
    have hposIcc : ∀ w ∈ Icc z r₁, 0 < H w + e := fun w hw =>
      hpos_right w (lt_of_lt_of_le hz1 hw.1) hw.2
    rcases freq_log_slope_mvt ha hHd hza hz2 hr₁R hposIcc with ⟨c, hc, hslope⟩
    have hca : a < c := lt_trans hza hc.1
    have hcR : c < R := lt_trans hc.2 hr₁R
    have hpos_cr₁ : ∀ w ∈ Icc c r₁, 0 < H w + e := fun w hw =>
      hpos_right w (lt_trans hz1 (lt_of_lt_of_le hc.1 hw.1)) hw.2
    have hGc : (F c + (H c + e)) / (H c + e) ≤
        Real.exp C' * ((F r₁ + (H r₁ + e)) / (H r₁ + e)) :=
      freq_G_mono hC ha hR he hHyp hca hc.2.le hr₁R hpos_cr₁
    rcases hHyp c hca hcR with ⟨hHc0, _, _, _, _, hEFc, _, hH'bc, _, _⟩
    have hcb := (freq_slope_bounds hC (by linarith) (by linarith) he hHc0 hEFc hH'bc
      (hposIcc c (Ioo_subset_Icc_self hc))).2
    have hslope_le : (Real.log (H r₁ + e) - Real.log (H z + e)) / Real.log (r₁ / z) ≤ A' := by
      rw [hslope]
      dsimp only [A']
      linarith
    have hz_pos : 0 < z := by linarith
    have hrStar_pos : 0 < rStar := by linarith
    have hr₁_pos : 0 < r₁ := by linarith
    have hlog_pos : 0 < Real.log (r₁ / z) := Real.log_pos ((one_lt_div hz_pos).mpr hz2)
    have hlog_diff : Real.log (H r₁ + e) - Real.log (H z + e) ≤ A' * Real.log (r₁ / z) :=
      (div_le_iff₀ hlog_pos).mp hslope_le
    have hlog_mono : Real.log (r₁ / z) ≤ Real.log (r₁ / rStar) := by
      apply Real.log_le_log (div_pos hr₁_pos hz_pos)
      rw [div_le_div_iff₀ hz_pos hrStar_pos]
      exact mul_le_mul_of_nonneg_left hz1.le hr₁_pos.le
    have hAlog : A' * Real.log (r₁ / z) ≤ A' * Real.log (r₁ / rStar) :=
      mul_le_mul_of_nonneg_left hlog_mono hA'_nonneg
    have hlog_lb : Real.log (H r₁ + e) - A' * Real.log (r₁ / rStar) ≤ Real.log (H z + e) := by
      linarith
    have hexp_lb := Real.exp_le_exp.mpr hlog_lb
    rw [Real.exp_log (hpos_right z hz1 hz2.le)] at hexp_lb
    exact hexp_lb
  rcases (Metric.continuousAt_iff.mp hcontStar) δ₀ hδ₀_pos with ⟨ε, hε, hball⟩
  set z : ℝ := rStar + min (ε / 2) ((r₁ - rStar) / 2)
  have hz1 : rStar < z := by
    have : 0 < min (ε / 2) ((r₁ - rStar) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hz2 : z < r₁ := by
    have : min (ε / 2) ((r₁ - rStar) / 2) ≤ (r₁ - rStar) / 2 := min_le_right _ _
    linarith
  have hdist : dist z rStar < ε := by
    have h1 : min (ε / 2) ((r₁ - rStar) / 2) ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hval := hball hdist
  rw [Real.dist_eq, hStar0, sub_zero, abs_of_pos (hpos_right z hz1 hz2.le)] at hval
  linarith [hlower z hz1 hz2]

/-- The frequency argument. `e` is a constant error, `F` is the energy. -/
theorem slope_of_frequency (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (a R e : ℝ) (H E F Q H' F' : ℝ → ℝ), 0 ≤ a → R ≤ 1 → 0 ≤ e →
      (∀ r, a < r → r < R →
        0 ≤ H r ∧ 0 ≤ F r ∧ 0 ≤ Q r ∧ E r ^ 2 ≤ 36 * H r * Q r ∧
        e ≤ C * r * (H r + e) ∧ |E r - F r| ≤ C * r * (H r + e) ∧
        HasDerivAt H (H' r) r ∧ |r * H' r - 7 * H r - E r / 3| ≤ C * r * (H r + e) ∧
        HasDerivAt F (F' r) r ∧
        7 * F r + 12 * Q r - C * r * (F r + H r + e) ≤ r * F' r) →
      ∀ r₁, a < r₁ → r₁ < R → 0 < H r₁ + e → SlopeBound K a r₁ (fun r => H r + e) := by
  set C' : ℝ := 11 * C + C ^ 2
  set A : ℝ := 7 + 2 * C
  set B : ℝ := Real.exp (2 * C')
  set D : ℝ := 1 / 3 + 2 * C
  set K : ℝ := max B (D + A + 1)
  have hC' : 0 ≤ C' := by positivity
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  have hK1 : 1 ≤ K := le_trans hB1 (le_max_left _ _)
  refine ⟨K, hK1, ?_⟩
  intro a R e H E F Q H' F' ha hR he hHyp r₁ hr₁a hr₁R hh₁
  have hHd : ∀ r, a < r → r < R → HasDerivAt H (H' r) r := fun r hra hrR =>
    (hHyp r hra hrR).2.2.2.2.2.2.1
  have hpos_all : ∀ r, a < r → r ≤ r₁ → 0 < H r + e :=
    freq_pos_all hC ha hR he hHyp hr₁a hr₁R hh₁
  refine ⟨hpos_all, ?_⟩
  intro r r' s t har hrr' hr's hst htr₁
  have hr'R : r' < R := lt_of_le_of_lt (le_trans hr's (le_trans hst.le htr₁)) hr₁R
  have htR : t < R := lt_of_le_of_lt htr₁ hr₁R
  have has : a < s := lt_of_lt_of_le (lt_trans har hrr') hr's
  have hpos_rr' : ∀ z ∈ Icc r r', 0 < H z + e := fun z hz =>
    hpos_all z (lt_of_lt_of_le har hz.1) (le_trans hz.2 (le_trans hr's (le_trans hst.le htr₁)))
  have hpos_st : ∀ z ∈ Icc s t, 0 < H z + e := fun z hz =>
    hpos_all z (lt_of_lt_of_le has hz.1) (le_trans hz.2 htr₁)
  rcases freq_log_slope_mvt ha hHd har hrr' hr'R hpos_rr' with ⟨c₁, hc₁, hL⟩
  rcases freq_log_slope_mvt ha hHd has hst htR hpos_st with ⟨c₂, hc₂, hR_eq⟩
  have hc₁a : a < c₁ := lt_trans har hc₁.1
  have hc₁R : c₁ < R := lt_trans hc₁.2 hr'R
  have hc₂a : a < c₂ := lt_trans has hc₂.1
  have hc₂R : c₂ < R := lt_trans hc₂.2 htR
  have hsR : s < R := lt_trans hst htR
  have hc₁s : c₁ ≤ s := le_trans hc₁.2.le hr's
  have hG1 : (F c₁ + (H c₁ + e)) / (H c₁ + e) ≤
      Real.exp C' * ((F s + (H s + e)) / (H s + e)) :=
    freq_G_mono hC ha hR he hHyp hc₁a hc₁s hsR (fun z hz =>
      hpos_all z (lt_of_lt_of_le hc₁a hz.1) (le_trans hz.2 (le_trans hst.le htr₁)))
  have hG2 : (F s + (H s + e)) / (H s + e) ≤
      Real.exp C' * ((F c₂ + (H c₂ + e)) / (H c₂ + e)) :=
    freq_G_mono hC ha hR he hHyp has hc₂.1.le hc₂R (fun z hz =>
      hpos_all z (lt_of_lt_of_le has hz.1) (le_trans hz.2 (le_trans hc₂.2.le htr₁)))
  have hG12 : (F c₁ + (H c₁ + e)) / (H c₁ + e) ≤
      B * ((F c₂ + (H c₂ + e)) / (H c₂ + e)) := by
    have hB_eq : B = Real.exp C' * Real.exp C' := by
      simp only [B, two_mul, Real.exp_add]
    rw [hB_eq, mul_assoc]
    exact le_trans hG1 (mul_le_mul_of_nonneg_left hG2 (Real.exp_pos _).le)
  rcases hHyp c₁ hc₁a hc₁R with ⟨hHc₁0, _, _, _, _, hEFc₁, _, hH'bc₁, _, _⟩
  rcases hHyp c₂ hc₂a hc₂R with ⟨hHc₂0, hFc₂0, _, _, _, hEFc₂, _, hH'bc₂, _, _⟩
  have hL_ub := (freq_slope_bounds hC (by linarith) (by linarith) he hHc₁0 hEFc₁ hH'bc₁
    (hpos_rr' c₁ (Ioo_subset_Icc_self hc₁))).2
  have hR_lb := (freq_slope_bounds hC (by linarith) (by linarith) he hHc₂0 hEFc₂ hH'bc₂
    (hpos_st c₂ (Ioo_subset_Icc_self hc₂))).1
  set L := (Real.log (H r' + e) - Real.log (H r + e)) / Real.log (r' / r)
  set R_s := (Real.log (H t + e) - Real.log (H s + e)) / Real.log (t / s)
  have hGc₂_nonneg : 0 ≤ (F c₂ + (H c₂ + e)) / (H c₂ + e) :=
    div_nonneg (by linarith [hpos_st c₂ (Ioo_subset_Icc_self hc₂)])
      (hpos_st c₂ (Ioo_subset_Icc_self hc₂)).le
  have hRD_nonneg : 0 ≤ R_s + D := by
    have : (F c₂ + (H c₂ + e)) / (H c₂ + e) / 3 ≤ R_s + D := by
      simp only [R_s, D]
      linarith
    linarith
  have hL_le : L ≤ A + B * (R_s + D) := by
    have h1 : (F c₂ + (H c₂ + e)) / (H c₂ + e) / 3 ≤ R_s + D := by
      simp only [R_s, D]
      linarith
    have h2 : (F c₁ + (H c₁ + e)) / (H c₁ + e) / 3 ≤ B * (R_s + D) := by
      have : (F c₁ + (H c₁ + e)) / (H c₁ + e) / 3 ≤
          B * ((F c₂ + (H c₂ + e)) / (H c₂ + e) / 3) := by
        have hmul : (F c₁ + (H c₁ + e)) / (H c₁ + e) / 3 =
            (1 / 3) * ((F c₁ + (H c₁ + e)) / (H c₁ + e)) := by ring
        have hmul2 : B * ((F c₂ + (H c₂ + e)) / (H c₂ + e) / 3) =
            (1 / 3) * (B * ((F c₂ + (H c₂ + e)) / (H c₂ + e))) := by ring
        rw [hmul, hmul2]
        exact mul_le_mul_of_nonneg_left hG12 (by positivity)
      exact le_trans this (mul_le_mul_of_nonneg_left h1 (by positivity))
    simp only [L, A]
    linarith
  have hKB : B ≤ K := le_max_left _ _
  have hKDA : D + A + 1 ≤ K := le_max_right _ _
  have hA0 : 0 ≤ A := by positivity
  have hK_quad : A ≤ K * (K - D) := by
    have h1 : A ≤ K - D := by linarith
    calc
      A = 1 * A := (one_mul A).symm
      _ ≤ K * (K - D) := mul_le_mul hK1 h1 hA0 (by linarith)
  have hBK : B * (R_s + D) ≤ K * (R_s + D) := mul_le_mul_of_nonneg_right hKB hRD_nonneg
  calc
    L ≤ A + B * (R_s + D) := hL_le
    _ ≤ K * (K - D) + K * (R_s + D) := add_le_add hK_quad hBK
    _ = K * (K + R_s) := by ring

/-! ### Auxiliary lemmas for `plane_ibp` -/

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private def hermite (t : ℝ) : ℝ := 1 - 3 * clamp01 t ^ 2 + 2 * clamp01 t ^ 3

private def hermiteDeriv (t : ℝ) : ℝ := -6 * clamp01 t + 6 * clamp01 t ^ 2

private lemma clamp01_of_le_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  simp [clamp01, min_eq_right (le_trans ht zero_le_one), max_eq_left ht]

private lemma clamp01_of_one_le {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  simp [clamp01, min_eq_left ht]

private lemma clamp01_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right ht1, max_eq_right ht0]

private lemma hermite_of_le_zero {t : ℝ} (ht : t ≤ 0) : hermite t = 1 := by
  simp only [hermite, clamp01_of_le_zero ht]
  norm_num

private lemma hermite_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermite t = 0 := by
  simp only [hermite, clamp01_of_one_le ht]
  norm_num

private lemma hermite_mem_Icc (t : ℝ) : 0 ≤ hermite t ∧ hermite t ≤ 1 := by
  set c := clamp01 t
  have hc0 : 0 ≤ c := le_max_left 0 _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left 1 t)
  simp only [hermite]
  constructor
  · nlinarith [sq_nonneg (1 - c)]
  · nlinarith [sq_nonneg c]

private lemma hasDerivAt_hermite (t : ℝ) : HasDerivAt hermite (hermiteDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have h_ev : hermite =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs => hermite_of_le_zero (le_of_lt hs)
    have hd : hermiteDeriv t = 0 := by simp [hermiteDeriv, clamp01_of_le_zero ht0.le]
    rw [hd]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h_ev
  · have hd : hermiteDeriv 0 = 0 := by simp [hermiteDeriv, clamp01_of_le_zero le_rfl]
    rw [hd, hasDerivAt_iff_tendsto]
    refine squeeze_zero' (g := fun x : ℝ => 3 * ‖x‖)
      (Eventually.of_forall fun x => by positivity) ?_ ?_
    · refine Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one) ?_
      intro x hx
      simp only [sub_zero, smul_zero, Real.norm_eq_abs]
      rw [hermite_of_le_zero le_rfl]
      rcases le_or_gt x 0 with hxle | hxpos
      · rw [hermite_of_le_zero hxle, sub_self, abs_zero, mul_zero]
        positivity
      · have h1 : hermite x = 1 - 3 * x ^ 2 + 2 * x ^ 3 := by
          simp [hermite, clamp01_of_mem_Icc hxpos.le hx.2.le]
        rw [h1, abs_of_pos hxpos]
        have hsub : 1 - 3 * x ^ 2 + 2 * x ^ 3 - 1 = -(x ^ 2 * (3 - 2 * x)) := by ring
        rw [hsub, abs_neg, abs_of_nonneg (by nlinarith [sq_nonneg x, hx.2])]
        have hsimp : x⁻¹ * (x ^ 2 * (3 - 2 * x)) = x * (3 - 2 * x) := by
          field_simp [ne_of_gt hxpos]
        rw [hsimp]
        nlinarith [sq_nonneg x]
    · simpa only [norm_zero, mul_zero] using (continuous_norm.tendsto (0 : ℝ)).const_mul (3 : ℝ)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have h_ev : hermite =ᶠ[𝓝 t] fun s : ℝ => 1 - 3 * s ^ 2 + 2 * s ^ 3 :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht0 ht1) fun s hs => by
          simp [hermite, clamp01_of_mem_Icc hs.1.le hs.2.le]
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
      have hpoly : HasDerivAt (fun s : ℝ => 1 - 3 * s ^ 2 + 2 * s ^ 3) (hermiteDeriv t) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub (h2.const_mul 3)).add (h3.const_mul 2) using 1
        simp only [hermiteDeriv, clamp01_of_mem_Icc ht0.le ht1.le]
        ring
      exact hpoly.congr_of_eventuallyEq h_ev
    · have hd : hermiteDeriv 1 = 0 := by
        simp only [hermiteDeriv, clamp01_of_one_le le_rfl]
        norm_num
      rw [hd, hasDerivAt_iff_tendsto]
      refine squeeze_zero' (g := fun x : ℝ => 3 * ‖x - 1‖)
        (Eventually.of_forall fun x => by positivity) ?_ ?_
      · refine Filter.eventually_of_mem (Ioo_mem_nhds zero_lt_one (by norm_num : (1 : ℝ) < 2)) ?_
        intro x hx
        simp only [smul_zero, sub_zero, Real.norm_eq_abs]
        rw [hermite_of_one_le le_rfl, sub_zero]
        rcases le_or_gt 1 x with hxge | hxlt
        · rw [hermite_of_one_le hxge, abs_zero, mul_zero]
          positivity
        · have hxval : hermite x = (1 - x) ^ 2 * (1 + 2 * x) := by
            simp only [hermite, clamp01_of_mem_Icc hx.1.le hxlt.le]
            ring
          have habs : |x - 1| = 1 - x := by
            rw [abs_of_neg (by linarith)]
            ring
          have hpos_val : 0 ≤ (1 - x) ^ 2 * (1 + 2 * x) :=
            mul_nonneg (sq_nonneg _) (by linarith [hx.1])
          rw [habs, hxval, abs_of_nonneg hpos_val]
          have hsimp : (1 - x)⁻¹ * ((1 - x) ^ 2 * (1 + 2 * x)) = (1 - x) * (1 + 2 * x) := by
            field_simp [show 1 - x ≠ 0 by linarith]
          rw [hsimp]
          nlinarith [hx.1, hxlt]
      · simpa using ((continuous_id.tendsto (1 : ℝ)).sub_const (1 : ℝ)).norm.const_mul (3 : ℝ)
    · have h_ev : hermite =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs => hermite_of_one_le hs.le
      have hd : hermiteDeriv t = 0 := by
        simp only [hermiteDeriv, clamp01_of_one_le ht1.le]
        norm_num
      rw [hd]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev

private lemma contDiff_hermite : ContDiff ℝ 1 hermite := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_hermite t).differentiableAt, ?_⟩
  have heq : deriv hermite = hermiteDeriv := funext fun t => (hasDerivAt_hermite t).deriv
  rw [heq]
  have hc : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
  exact (continuous_const.mul hc).add (continuous_const.mul (hc.pow 2))

private def bump1 (x : ℝ) : ℝ := hermite ((4 * x ^ 2 - 1) * (1 / 3))

private lemma contDiff_bump1 : ContDiff ℝ 1 bump1 :=
  contDiff_hermite.comp (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).mul
    contDiff_const)

private lemma bump1_mem_Icc (x : ℝ) : 0 ≤ bump1 x ∧ bump1 x ≤ 1 :=
  hermite_mem_Icc _

private lemma bump1_eq_one {x : ℝ} (hx : |x| ≤ 1 / 2) : bump1 x = 1 := by
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    have h1 := (abs_le.mp hx).1
    have h2 := (abs_le.mp hx).2
    nlinarith
  exact hermite_of_le_zero (by linarith)

private lemma bump1_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : bump1 x = 0 := by
  have hx2 : 1 ≤ x ^ 2 := by
    rcases le_abs.mp hx with h | h <;> nlinarith
  exact hermite_of_one_le (by linarith)

private def boxBump (c : Fin 2 → ℝ) (r : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  bump1 ((z 0 - c 0) * r⁻¹) * bump1 ((z 1 - c 1) * r⁻¹)

private lemma contDiff_boxBump (c : Fin 2 → ℝ) (r : ℝ) : ContDiff ℝ 1 (boxBump c r) := by
  have hcoord : ∀ i : Fin 2, ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff
  exact (contDiff_bump1.comp (((hcoord 0).sub contDiff_const).mul contDiff_const)).mul
    (contDiff_bump1.comp (((hcoord 1).sub contDiff_const).mul contDiff_const))

private lemma boxBump_mem_Icc (c : Fin 2 → ℝ) (r : ℝ) (z : Fin 2 → ℝ) :
    0 ≤ boxBump c r z ∧ boxBump c r z ≤ 1 := by
  have h0 := bump1_mem_Icc ((z 0 - c 0) * r⁻¹)
  have h1 := bump1_mem_Icc ((z 1 - c 1) * r⁻¹)
  unfold boxBump
  exact ⟨mul_nonneg h0.1 h1.1, by nlinarith⟩

private lemma boxBump_eq_one {c : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) {z : Fin 2 → ℝ}
    (hz : z ∈ Metric.ball c (r / 2)) : boxBump c r z = 1 := by
  have hdist : ‖z - c‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hcoord : ∀ i : Fin 2, |(z i - c i) * r⁻¹| ≤ 1 / 2 := by
    intro i
    have hi : |z i - c i| ≤ ‖z - c‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - c) i
    rw [abs_mul, abs_inv, abs_of_pos hr]
    rw [← div_eq_mul_inv, div_le_iff₀ hr]
    linarith
  simp [boxBump, bump1_eq_one (hcoord 0), bump1_eq_one (hcoord 1)]

private lemma boxBump_eq_zero {c : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) {z : Fin 2 → ℝ}
    (hz : z ∉ Metric.closedBall c r) : boxBump c r z = 0 := by
  have hnot : ¬ ‖z - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  rw [pi_norm_le_iff_of_nonneg hr.le] at hnot
  push_neg at hnot
  rcases hnot with ⟨i, hi⟩
  have habs : 1 ≤ |(z i - c i) * r⁻¹| := by
    rw [abs_mul, abs_inv, abs_of_pos hr, ← div_eq_mul_inv, le_div_iff₀ hr]
    simpa [Real.norm_eq_abs] using hi.le
  have hi01 : i = 0 ∨ i = 1 := by
    cases i with
    | mk v hv =>
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · left; rfl
      · right; rfl
  rcases hi01 with rfl | rfl
  · simp [boxBump, bump1_eq_zero habs]
  · simp [boxBump, bump1_eq_zero habs]

private lemma exists_smooth_cutoff {O K : Set (Fin 2 → ℝ)} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) :
    ∃ χ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧ ∀ z ∈ U, χ z = 1 := by
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x : Fin 2 → ℝ) r ⊆ O := by
    intro x
    rcases Metric.isOpen_iff.mp hO x (hKO x.2) with ⟨r, hr, hball⟩
    exact ⟨r / 2, half_pos hr, Subset.trans (Metric.closedBall_subset_ball (half_lt_self hr)) hball⟩
  choose rad hrad_pos hrad_sub using hrad
  have hcov : K ⊆ ⋃ x : K, Metric.ball (x : Fin 2 → ℝ) (rad x / 2) := by
    intro y hy
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    simp [Metric.mem_ball, half_pos (hrad_pos ⟨y, hy⟩)]
  rcases hK.elim_finite_subcover (fun x : K => Metric.ball (x : Fin 2 → ℝ) (rad x / 2))
      (fun _ => Metric.isOpen_ball) hcov with ⟨s, hs⟩
  let χ : (Fin 2 → ℝ) → ℝ := fun z => 1 - ∏ x ∈ s, (1 - boxBump (x : Fin 2 → ℝ) (rad x) z)
  have hprod_cd_all : ∀ t : Finset K,
      ContDiff ℝ 1 (fun z => ∏ x ∈ t, (1 - boxBump (x : Fin 2 → ℝ) (rad x) z)) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (1 : ℝ)))
    | insert a t hat ih =>
      have heq : (fun z => ∏ x ∈ insert a t, (1 - boxBump (x : Fin 2 → ℝ) (rad x) z)) =
          fun z => (1 - boxBump (a : Fin 2 → ℝ) (rad a) z) *
            ∏ x ∈ t, (1 - boxBump (x : Fin 2 → ℝ) (rad x) z) := by
        funext z
        exact Finset.prod_insert hat
      rw [heq]
      exact (contDiff_const.sub (contDiff_boxBump _ _)).mul ih
  have hχ_cd : ContDiff ℝ 1 χ := contDiff_const.sub (hprod_cd_all s)
  have hprod_b_all : ∀ (t : Finset K) (z : Fin 2 → ℝ),
      0 ≤ ∏ x ∈ t, (1 - boxBump (x : Fin 2 → ℝ) (rad x) z) ∧
        ∏ x ∈ t, (1 - boxBump (x : Fin 2 → ℝ) (rad x) z) ≤ 1 := by
    intro t z
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat]
      have ha := boxBump_mem_Icc (a : Fin 2 → ℝ) (rad a) z
      exact ⟨mul_nonneg (by linarith) ih.1, by nlinarith⟩
  have hχ_bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := by
    intro z
    have hpb := hprod_b_all s z
    exact ⟨by dsimp only [χ]; linarith, by dsimp only [χ]; linarith⟩
  let Kcov : Set (Fin 2 → ℝ) := ⋃ x ∈ s, Metric.closedBall (x : Fin 2 → ℝ) (rad x)
  have hKcov_compact : IsCompact Kcov :=
    s.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hKcov_sub : Kcov ⊆ O :=
    iUnion₂_subset fun x _ => hrad_sub x
  have hsupp : Function.support χ ⊆ Kcov := by
    intro z hz
    by_contra hnot
    have hprod1 : ∏ x ∈ s, (1 - boxBump (x : Fin 2 → ℝ) (rad x) z) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      have hxz : z ∉ Metric.closedBall (x : Fin 2 → ℝ) (rad x) := fun hmem =>
        hnot (mem_biUnion hx hmem)
      rw [boxBump_eq_zero (hrad_pos x) hxz, sub_zero]
    have hχ0 : χ z = 0 := by simp [χ, hprod1]
    exact hz hχ0
  have htsupp : tsupport χ ⊆ Kcov := closure_minimal hsupp hKcov_compact.isClosed
  have hχc : HasCompactSupport χ :=
    hKcov_compact.of_isClosed_subset (isClosed_tsupport χ) htsupp
  let U : Set (Fin 2 → ℝ) := ⋃ x ∈ s, Metric.ball (x : Fin 2 → ℝ) (rad x / 2)
  have hU_open : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hU_sub : U ⊆ O := iUnion₂_subset fun x _ =>
    Subset.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [hrad_pos x]))) (hrad_sub x)
  have hχU : ∀ z ∈ U, χ z = 1 := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨x, hxs, hzx⟩
    have hprod0 : ∏ y ∈ s, (1 - boxBump (y : Fin 2 → ℝ) (rad y) z) = 0 :=
      Finset.prod_eq_zero hxs (by rw [boxBump_eq_one (hrad_pos x) hzx, sub_self])
    simp [χ, hprod0]
  exact ⟨χ, hχ_cd, hχc, Subset.trans htsupp hKcov_sub, hχ_bounds, U, hU_open, hs, hU_sub, hχU⟩

private lemma fderiv_eq_zero_of_notMem_tsupport {φ : (Fin 2 → ℝ) → ℝ} {z : Fin 2 → ℝ}
    (hz : z ∉ tsupport φ) : fderiv ℝ φ z = 0 := by
  have hev : φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz) fun w hw => by
      by_contra hne
      exact hw (subset_tsupport φ hne)
  rw [hev.fderiv_eq]
  simp

private lemma hasDerivAt_line {φ : (Fin 2 → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (z v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (z + s • v)) (fderiv ℝ φ (z + t • v) v) t := by
  have h1 : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
  exact HasFDerivAt.comp_hasDerivAt t (hφ (z + t • v)).hasFDerivAt h1

private lemma tendsto_line_diff_quot {φ : (Fin 2 → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (z v : Fin 2 → ℝ) {u : ℕ → ℝ} (hu0 : Tendsto u atTop (𝓝 0)) (hune : ∀ n, u n ≠ 0) :
    Tendsto (fun n => (φ (z + u n • v) - φ z) / u n) atTop (𝓝 (fderiv ℝ φ z v)) := by
  have hd : HasDerivAt (fun s : ℝ => φ (z + s • v)) (fderiv ℝ φ z v) 0 := by
    simpa using hasDerivAt_line hφ z v 0
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hu' : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu0 (Eventually.of_forall hune)
  refine (hsl.comp hu').congr fun n => ?_
  simp [Function.comp, smul_eq_mul, div_eq_inv_mul]

private lemma fderiv_eq_zero_of_nonneg_of_eq_zero {m : (Fin 2 → ℝ) → ℝ}
    (hm : Differentiable ℝ m) (hm0 : ∀ z, 0 ≤ m z) {z : Fin 2 → ℝ} (hmz : m z = 0)
    (v : Fin 2 → ℝ) : fderiv ℝ m z v = 0 := by
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hupos : ∀ n, 0 < u n := fun n => by positivity
  have hpos := tendsto_line_diff_quot hm z v hu0 (fun n => ne_of_gt (hupos n))
  have hneg := tendsto_line_diff_quot hm z v (by simpa using hu0.neg)
    (fun n => neg_ne_zero.mpr (ne_of_gt (hupos n)))
  have hge : 0 ≤ fderiv ℝ m z v := ge_of_tendsto hpos (Eventually.of_forall fun n => by
    rw [hmz, sub_zero]
    exact div_nonneg (hm0 _) (hupos n).le)
  have hle : fderiv ℝ m z v ≤ 0 := le_of_tendsto hneg (Eventually.of_forall fun n => by
    rw [hmz, sub_zero, div_neg]
    exact neg_nonpos.mpr (div_nonneg (hm0 _) (hupos n).le))
  linarith

private lemma contDiff_one_lipschitz_and_bound {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ z, ‖fderiv ℝ φ z‖ ≤ L) ∧ ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖ := by
  rcases (contDiff_one_iff_fderiv (𝕜 := ℝ)).mp hφ with ⟨hdiff, hcont⟩
  rcases hφc.exists_bound_of_continuousOn hcont.continuousOn with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ tsupport φ
    · exact le_trans (hC z hz) (le_max_left _ _)
    · rw [fderiv_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact le_max_right _ _
  · intro x y
    let γ : ℝ → ℝ := fun s => φ (x + s • (y - x))
    have hγ : ∀ s : ℝ, HasDerivAt γ (fderiv ℝ φ (x + s • (y - x)) (y - x)) s := fun s =>
      hasDerivAt_line hdiff x (y - x) s
    have hcontγ : ContinuousOn γ (Icc 0 1) := fun s _ => (hγ s).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope γ (fun s => fderiv ℝ φ (x + s • (y - x)) (y - x))
        zero_lt_one hcontγ (fun s _ => hγ s) with ⟨c, _, hc⟩
    have hγ1 : γ 1 = φ y := by simp [γ]
    have hγ0 : γ 0 = φ x := by simp [γ]
    rw [hγ1, hγ0, sub_zero, div_one] at hc
    have hbound : ‖fderiv ℝ φ (x + c • (y - x))‖ ≤ max C 0 := by
      by_cases hmem : x + c • (y - x) ∈ tsupport φ
      · exact le_trans (hC _ hmem) (le_max_left _ _)
      · rw [fderiv_eq_zero_of_notMem_tsupport hmem, norm_zero]
        exact le_max_right _ _
    calc
      |φ x - φ y| = |φ y - φ x| := abs_sub_comm _ _
      _ = ‖fderiv ℝ φ (x + c • (y - x)) (y - x)‖ := by rw [← hc, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ φ (x + c • (y - x))‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max C 0 * ‖y - x‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
      _ = max C 0 * ‖x - y‖ := by rw [norm_sub_rev]

private lemma plane_ibp_coord (O : Set (Fin 2 → ℝ)) (hO : IsOpen O) (f m b : (Fin 2 → ℝ) → ℝ)
    (Y : (Fin 2 → ℝ) → Fin 2 → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hf0 : ∀ z ∈ O, 0 ≤ f z) (hf : ContDiffOn ℝ 1 f O)
    (hm0 : ∀ z, 0 ≤ m z) (hm : ContDiff ℝ 1 m) (hmc : HasCompactSupport m) (hmO : tsupport m ⊆ O)
    (hb : ContinuousOn b O)
    (hY : ∀ z ∈ O, ∀ᶠ z' in nhds z, ∀ i, |Y z' i - Y z i - b z * (z' i - z i)| ≤ κ * ‖z' - z‖)
    (hYlip : ∃ L', LipschitzOnWith L' Y (tsupport m))
    (i : Fin 2) :
    Integrable (fun z => m z * Y z i * fderiv ℝ f z (Pi.single i 1)) ∧
    Integrable (fun z => f z * (b z * m z + Y z i * fderiv ℝ m z (Pi.single i 1))) ∧
    |(∫ z, m z * Y z i * fderiv ℝ f z (Pi.single i 1)) +
      ∫ z, f z * (b z * m z + Y z i * fderiv ℝ m z (Pi.single i 1))| ≤
      κ * ∫ z, f z * m z := by
  classical
  let e : Fin 2 → ℝ := Pi.single i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  -- Smooth cutoff χ = 1 on open neighborhood U of tsupport m, supported inside O
  rcases exists_smooth_cutoff hO hmc hmO with
    ⟨χ, hχ_cd, hχc, hχO, hχ_b, U, hU_open, hmU, hUO, hχU⟩
  let ft : (Fin 2 → ℝ) → ℝ := fun z => if z ∈ O then χ z * f z else 0
  have hft_cd : ContDiff ℝ 1 ft := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ O
    · have hev : ft =ᶠ[𝓝 z] fun w => χ w * f w :=
        Filter.eventually_of_mem (hO.mem_nhds hz) fun w hw => by simp [ft, hw]
      exact (hχ_cd.contDiffAt.mul ((hf z hz).contDiffAt (hO.mem_nhds hz))).congr_of_eventuallyEq hev
    · have hz' : z ∉ tsupport χ := fun h => hz (hχO h)
      have hev : ft =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz') fun w hw => by
          have hχ0 : χ w = 0 := by
            by_contra hne
            exact hw (subset_tsupport χ hne)
          by_cases hwO : w ∈ O <;> simp [ft, hwO, hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hft_supp : tsupport ft ⊆ tsupport χ := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport χ)
    by_contra hnot
    have hχ0 : χ z = 0 := by
      by_contra hne
      exact hnot (subset_tsupport χ hne)
    have hft0 : ft z = 0 := by
      by_cases hzO : z ∈ O <;> simp [ft, hzO, hχ0]
    exact hz hft0
  have hftc : HasCompactSupport ft := hχc.of_isClosed_subset (isClosed_tsupport ft) hft_supp
  have hft0 : ∀ z, 0 ≤ ft z := by
    intro z
    by_cases hzO : z ∈ O
    · simp only [ft, if_pos hzO]
      exact mul_nonneg (hχ_b z).1 (hf0 z hzO)
    · simp [ft, hzO]
  have hft_eq_U : ∀ z ∈ U, ft z = f z := fun z hz => by
    simp [ft, hUO hz, hχU z hz]
  have hft_fderiv_m : ∀ z ∈ tsupport m, fderiv ℝ ft z = fderiv ℝ f z := by
    intro z hz
    have hev : ft =ᶠ[𝓝 z] f :=
      Filter.eventually_of_mem (hU_open.mem_nhds (hmU hz)) hft_eq_U
    exact hev.fderiv_eq
  -- Derivatives and Lipschitz constants for ft and m
  rcases (contDiff_one_iff_fderiv (𝕜 := ℝ)).mp hft_cd with ⟨hft_diff, hft_fderiv_cont⟩
  rcases (contDiff_one_iff_fderiv (𝕜 := ℝ)).mp hm with ⟨hm_diff, hm_fderiv_cont⟩
  rcases contDiff_one_lipschitz_and_bound hft_cd hftc with ⟨Lft, hLft0, _, hft_lip⟩
  rcases contDiff_one_lipschitz_and_bound hm hmc with ⟨Lm, hLm0, hm_fderiv_b, hm_lip⟩
  -- Bounds on m, Y, b on tsupport m
  rcases hmc.exists_bound_of_continuousOn hm.continuous.continuousOn with ⟨M0, hM0⟩
  set M : ℝ := max M0 0
  have hM0' : 0 ≤ M := le_max_right _ _
  have hm_bound : ∀ z, |m z| ≤ M := by
    intro z
    by_cases hz : z ∈ tsupport m
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM0 z hz) (le_max_left _ _)
    · have hm_zero : m z = 0 := by
        by_contra hne
        exact hz (subset_tsupport m hne)
      simp [hm_zero, hM0']
  rcases hYlip with ⟨LY', hLY'⟩
  rcases hmc.exists_bound_of_continuousOn hLY'.continuousOn with ⟨B0, hB0⟩
  set B : ℝ := max B0 0
  have hB0' : 0 ≤ B := le_max_right _ _
  have hY_bound : ∀ z ∈ tsupport m, |Y z i| ≤ B := fun z hz => by
    have h1 : |Y z i| ≤ ‖Y z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Y z) i
    exact le_trans h1 (le_trans (hB0 z hz) (le_max_left _ _))
  have hY_lip : ∀ x ∈ tsupport m, ∀ y ∈ tsupport m, |Y x i - Y y i| ≤ (LY' : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hed : edist (Y x) (Y y) ≤ LY' * edist x y := hLY' hx hy
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg LY')] at hed
    have hd : dist (Y x) (Y y) ≤ (LY' : ℝ) * dist x y :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg LY') dist_nonneg)).mp hed
    rw [dist_eq_norm, dist_eq_norm] at hd
    have h1 : |Y x i - Y y i| ≤ ‖Y x - Y y‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (Y x - Y y) i
    exact le_trans h1 hd
  rcases hmc.exists_bound_of_continuousOn (hb.mono hmO) with ⟨Cb0, hCb0⟩
  set Cb : ℝ := max Cb0 0
  have hCb0' : 0 ≤ Cb := le_max_right _ _
  have hb_bound : ∀ z ∈ tsupport m, |b z| ≤ Cb := fun z hz =>
    le_trans (by simpa [Real.norm_eq_abs] using hCb0 z hz) (le_max_left _ _)
  -- Properties of g z = m z * Y z i
  let g : (Fin 2 → ℝ) → ℝ := fun z => m z * Y z i
  set Lg : ℝ := Lm * B + M * (LY' : ℝ)
  have hLg0 : 0 ≤ Lg := by positivity
  have hg_lip : ∀ x y, |g x - g y| ≤ Lg * ‖x - y‖ := by
    intro x y
    by_cases hx : x ∈ tsupport m <;> by_cases hy : y ∈ tsupport m
    · have hsplit : g x - g y = (m x - m y) * Y x i + m y * (Y x i - Y y i) := by
        simp only [g]; ring
      calc
        |g x - g y| ≤ |(m x - m y) * Y x i| + |m y * (Y x i - Y y i)| := by
          rw [hsplit]; exact abs_add_le _ _
        _ = |m x - m y| * |Y x i| + |m y| * |Y x i - Y y i| := by rw [abs_mul, abs_mul]
        _ ≤ (Lm * ‖x - y‖) * B + M * ((LY' : ℝ) * ‖x - y‖) :=
          add_le_add (mul_le_mul (hm_lip x y) (hY_bound x hx) (abs_nonneg _) (by positivity))
            (mul_le_mul (hm_bound y) (hY_lip x hx y hy) (abs_nonneg _) hM0')
        _ = Lg * ‖x - y‖ := by simp only [Lg]; ring
    · have hmy : m y = 0 := by by_contra hne; exact hy (subset_tsupport m hne)
      have hgy : g y = 0 := by simp [g, hmy]
      calc
        |g x - g y| = |m x - m y| * |Y x i| := by simp [g, hmy, hgy, abs_mul]
        _ ≤ (Lm * ‖x - y‖) * B :=
          mul_le_mul (hm_lip x y) (hY_bound x hx) (abs_nonneg _) (by positivity)
        _ ≤ Lg * ‖x - y‖ := by
          have h1 : 0 ≤ M * (LY' : ℝ) * ‖x - y‖ := by positivity
          have h2 : Lg * ‖x - y‖ = (Lm * ‖x - y‖) * B + M * (LY' : ℝ) * ‖x - y‖ := by
            simp only [Lg]; ring
          linarith
    · have hmx : m x = 0 := by by_contra hne; exact hx (subset_tsupport m hne)
      have hgx : g x = 0 := by simp [g, hmx]
      calc
        |g x - g y| = |m x - m y| * |Y y i| := by simp [g, hmx, hgx, abs_mul]
        _ ≤ (Lm * ‖x - y‖) * B :=
          mul_le_mul (hm_lip x y) (hY_bound y hy) (abs_nonneg _) (by positivity)
        _ ≤ Lg * ‖x - y‖ := by
          have h1 : 0 ≤ M * (LY' : ℝ) * ‖x - y‖ := by positivity
          have h2 : Lg * ‖x - y‖ = (Lm * ‖x - y‖) * B + M * (LY' : ℝ) * ‖x - y‖ := by
            simp only [Lg]; ring
          linarith
    · have hmx : m x = 0 := by by_contra hne; exact hx (subset_tsupport m hne)
      have hmy : m y = 0 := by by_contra hne; exact hy (subset_tsupport m hne)
      simp only [g, hmx, hmy, zero_mul, sub_self, abs_zero]
      positivity
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (Lg + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hy
    calc
      |g y - g x| ≤ Lg * ‖y - x‖ := hg_lip y x
      _ ≤ Lg * (ε / (Lg + 1)) := mul_le_mul_of_nonneg_left hy.le hLg0
      _ < (Lg + 1) * (ε / (Lg + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hg_supp : tsupport g ⊆ tsupport m := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport m)
    by_contra hnot
    have hm_zero : m z = 0 := by by_contra hne; exact hnot (subset_tsupport m hne)
    exact hz (by simp [g, hm_zero])
  have hgc : HasCompactSupport g := hmc.of_isClosed_subset (isClosed_tsupport g) hg_supp
  -- Continuity of b * m and Y_i * ∂_i m
  have hbm_cont : Continuous (fun z => b z * m z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ O
    · exact ((hb z hz).continuousAt (hO.mem_nhds hz)).mul hm.continuous.continuousAt
    · have hzm : z ∉ tsupport m := fun h => hz (hmO h)
      have hev : (fun w => b w * m w) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport m).isOpen_compl.mem_nhds hzm) fun w hw => by
          have hmw : m w = 0 := by by_contra hne; exact hw (subset_tsupport m hne)
          simp [hmw]
      exact (continuousAt_congr hev).mpr continuousAt_const
  have hdm_cont : Continuous (fun z => fderiv ℝ m z e) :=
    hm_fderiv_cont.clm_apply continuous_const
  have hYdm_cont : Continuous (fun z => Y z i * fderiv ℝ m z e) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hzm : z ∈ tsupport m
    · by_cases hmz : m z = 0
      · have hdz : fderiv ℝ m z e = 0 := fderiv_eq_zero_of_nonneg_of_eq_zero hm_diff hm0 hmz e
        change Tendsto (fun w => Y w i * fderiv ℝ m w e) (𝓝 z) (𝓝 (Y z i * fderiv ℝ m z e))
        rw [hdz, mul_zero]
        refine squeeze_zero_norm (a := fun w => B * |fderiv ℝ m w e|) (fun w => ?_) ?_
        · rw [Real.norm_eq_abs, abs_mul]
          by_cases hwm : w ∈ tsupport m
          · exact mul_le_mul_of_nonneg_right (hY_bound w hwm) (abs_nonneg _)
          · rw [fderiv_eq_zero_of_notMem_tsupport hwm, ContinuousLinearMap.zero_apply, abs_zero,
              mul_zero, mul_zero]
        · simpa [hdz] using (hdm_cont.tendsto z).abs.const_mul B
      · have hmpos : 0 < m z := lt_of_le_of_ne (hm0 z) (Ne.symm hmz)
        have hV : IsOpen {w | 0 < m w} := isOpen_lt continuous_const hm.continuous
        have hmem_nhds : tsupport m ∈ 𝓝 z :=
          Filter.mem_of_superset (hV.mem_nhds hmpos) fun w hw => subset_tsupport m (ne_of_gt hw)
        have hY_at : ContinuousAt (fun w => Y w i) z :=
          (continuous_apply i).continuousAt.comp (hLY'.continuousOn.continuousAt hmem_nhds)
        exact hY_at.mul hdm_cont.continuousAt
    · have hev : (fun w => Y w i * fderiv ℝ m w e) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport m).isOpen_compl.mem_nhds hzm) fun w hw => by
          dsimp only
          rw [fderiv_eq_zero_of_notMem_tsupport hw, ContinuousLinearMap.zero_apply, mul_zero]
      exact (continuousAt_congr hev).mpr continuousAt_const
  -- Compact-support helper for products with ft or g
  have hcs_of_ft : ∀ {h : (Fin 2 → ℝ) → ℝ},
      HasCompactSupport (fun z => ft z * h z) := fun {h} =>
    hftc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => by
      by_contra hnot
      have hftz : ft z = 0 := by by_contra hne; exact hnot (subset_tsupport ft hne)
      exact hz (by simp [hftz])) (isClosed_tsupport ft))
  have hcs_of_g : ∀ {h : (Fin 2 → ℝ) → ℝ},
      HasCompactSupport (fun z => h z * g z) := fun {h} =>
    hgc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => by
      by_contra hnot
      have hgz : g z = 0 := by by_contra hne; exact hnot (subset_tsupport g hne)
      exact hz (by simp [hgz])) (isClosed_tsupport g))
  -- Pointwise equalities replacing f with ft
  have heq_f1 : (fun z => m z * Y z i * fderiv ℝ f z (Pi.single i 1)) =
      (fun z => fderiv ℝ ft z e * g z) := by
    funext z
    by_cases hz : z ∈ tsupport m
    · rw [hft_fderiv_m z hz]; simp only [e, g]; ring
    · have hmz : m z = 0 := by by_contra hne; exact hz (subset_tsupport m hne)
      simp [g, hmz]
  have heq_f2 : (fun z => f z * (b z * m z + Y z i * fderiv ℝ m z (Pi.single i 1))) =
      (fun z => ft z * (b z * m z + Y z i * fderiv ℝ m z e)) := by
    funext z
    by_cases hz : z ∈ tsupport m
    · rw [hft_eq_U z (hmU hz)]
    · have hmz : m z = 0 := by by_contra hne; exact hz (subset_tsupport m hne)
      rw [hmz, fderiv_eq_zero_of_notMem_tsupport hz, ContinuousLinearMap.zero_apply]
      ring
  have heq_fm : (fun z => f z * m z) = (fun z => ft z * m z) := by
    funext z
    by_cases hz : z ∈ tsupport m
    · rw [hft_eq_U z (hmU hz)]
    · have hmz : m z = 0 := by by_contra hne; exact hz (subset_tsupport m hne)
      simp [hmz]
  -- Integrability of the two main terms and ft * m
  have hint1_ft : Integrable (fun z => fderiv ℝ ft z e * g z) :=
    ((hft_fderiv_cont.clm_apply continuous_const).mul hg_cont).integrable_of_hasCompactSupport
      hcs_of_g
  have hint2_ft : Integrable (fun z => ft z * (b z * m z + Y z i * fderiv ℝ m z e)) :=
    (hft_cd.continuous.mul (hbm_cont.add hYdm_cont)).integrable_of_hasCompactSupport hcs_of_ft
  have hint_fm : Integrable (fun z => ft z * m z) :=
    (hft_cd.continuous.mul hm.continuous).integrable_of_hasCompactSupport hcs_of_ft
  refine ⟨by rwa [heq_f1], by rwa [heq_f2], ?_⟩
  rw [heq_f1, heq_f2, heq_fm]
  -- Difference-quotient approximation with t n = 1 / (n + 1)
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n, 0 < t n := fun n => by positivity
  have ht_tend : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- Step 1: Discrete integration by parts via translation invariance
  let φL : ℕ → (Fin 2 → ℝ) → ℝ := fun n z => ((ft z - ft (z - t n • e)) / t n) * g z
  let Δ : ℕ → (Fin 2 → ℝ) → ℝ := fun n z =>
    (g (z + t n • e) - g z) / t n - (b z * m z + Y z i * fderiv ℝ m z e)
  have hdisc_ibp : ∀ n, ∫ z, ft z * Δ n z =
      -(∫ z, φL n z) - ∫ z, ft z * (b z * m z + Y z i * fderiv ℝ m z e) := by
    intro n
    have hint_fg : Integrable (fun z => ft z * g z) :=
      (hft_cd.continuous.mul hg_cont).integrable_of_hasCompactSupport hcs_of_ft
    have hint_fshift_g : Integrable (fun z => ft (z - t n • e) * g z) :=
      ((hft_cd.continuous.comp (continuous_id.sub continuous_const)).mul hg_cont).integrable_of_hasCompactSupport
        hcs_of_g
    have hint_f_gshift : Integrable (fun z => ft z * g (z + t n • e)) :=
      (hft_cd.continuous.mul (hg_cont.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
        hcs_of_ft
    have hshift : ∫ z, ft (z - t n • e) * g z = ∫ z, ft z * g (z + t n • e) := by
      have h : ∫ z, ft (z + t n • e - t n • e) * g (z + t n • e) =
          ∫ z, ft (z - t n • e) * g z :=
        integral_add_right_eq_self (fun z => ft (z - t n • e) * g z) (t n • e)
      simpa [add_sub_cancel_right] using h.symm
    have hL_eq : ∫ z, φL n z =
        (t n)⁻¹ * ((∫ z, ft z * g z) - ∫ z, ft z * g (z + t n • e)) := by
      have hrew : (fun z => φL n z) =
          fun z => (t n)⁻¹ * (ft z * g z - ft (z - t n • e) * g z) := by
        funext z; simp only [φL, div_eq_mul_inv]; ring
      rw [hrew, integral_const_mul, integral_sub hint_fg hint_fshift_g, hshift]
    have hR_eq : ∫ z, ft z * ((g (z + t n • e) - g z) / t n) =
        (t n)⁻¹ * ((∫ z, ft z * g (z + t n • e)) - ∫ z, ft z * g z) := by
      have hrew : (fun z => ft z * ((g (z + t n • e) - g z) / t n)) =
          fun z => (t n)⁻¹ * (ft z * g (z + t n • e) - ft z * g z) := by
        funext z; simp only [div_eq_mul_inv]; ring
      rw [hrew, integral_const_mul, integral_sub hint_f_gshift hint_fg]
    have hint_quot : Integrable (fun z => ft z * ((g (z + t n • e) - g z) / t n)) := by
      have hcont : Continuous (fun z => ft z * ((g (z + t n • e) - g z) / t n)) :=
        hft_cd.continuous.mul
          (((hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont).div_const _)
      exact hcont.integrable_of_hasCompactSupport hcs_of_ft
    have hΔ_eq : (fun z => ft z * Δ n z) =
        fun z => ft z * ((g (z + t n • e) - g z) / t n) -
          ft z * (b z * m z + Y z i * fderiv ℝ m z e) := by
      funext z; simp only [Δ]; ring
    rw [hΔ_eq, integral_sub hint_quot hint2_ft, hR_eq, hL_eq]
    ring
  -- Step 2: Convergence of ∫ φL n z → ∫ fderiv ft z e * g z by DCT
  have hL_tend : Tendsto (fun n => ∫ z, φL n z) atTop (𝓝 (∫ z, fderiv ℝ ft z e * g z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => Lft * |g z|) ?_ ?_ ?_ ?_
    · intro n
      exact (((hft_cd.continuous.sub
        (hft_cd.continuous.comp (continuous_id.sub continuous_const))).div_const _).mul
        hg_cont).aestronglyMeasurable
    · exact (continuous_const.mul hg_cont.abs).integrable_of_hasCompactSupport
        (hgc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => by
          by_contra hnot
          have hgz : g z = 0 := by by_contra hne; exact hnot (subset_tsupport g hne)
          exact hz (by simp [hgz])) (isClosed_tsupport g)))
    · intro n
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs]
      simp only [φL, abs_mul, abs_div, abs_of_pos (ht_pos n)]
      have hlip : |ft z - ft (z - t n • e)| ≤ Lft * t n := by
        have h1 := hft_lip z (z - t n • e)
        have h2 : ‖z - (z - t n • e)‖ = t n := by
          rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos n), he_norm, mul_one]
        rwa [h2] at h1
      have hdiv : |ft z - ft (z - t n • e)| / t n ≤ Lft :=
        (div_le_iff₀ (ht_pos n)).mpr hlip
      exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
    · refine Eventually.of_forall fun z => ?_
      have hq := tendsto_line_diff_quot hft_diff z e (by simpa using ht_tend.neg)
        (fun n => neg_ne_zero.mpr (ne_of_gt (ht_pos n)))
      have hq' : Tendsto (fun n => (ft z - ft (z - t n • e)) / t n) atTop
          (𝓝 (fderiv ℝ ft z e)) := by
        refine hq.congr fun n => ?_
        rw [neg_smul, ← sub_eq_add_neg, div_neg, ← neg_div, neg_sub]
      exact hq'.mul_const (g z)
  -- Step 3: Excess function E n z = max (|Δ n z| - κ * m z) 0 tends to 0 in L¹
  let E : ℕ → (Fin 2 → ℝ) → ℝ := fun n z => max (|Δ n z| - κ * m z) 0
  have hE_cont : ∀ n, Continuous (E n) := by
    intro n
    have hΔ_cont : Continuous (Δ n) :=
      (((hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont).div_const _).sub
        (hbm_cont.add hYdm_cont)
    exact ((hΔ_cont.abs.sub (continuous_const.mul hm.continuous)).max continuous_const)
  have hE_tend_int : Tendsto (fun n => ∫ z, ft z * E n z) atTop (𝓝 0) := by
    set Cdom : ℝ := Lg + Cb * M + B * Lm
    have hCdom0 : 0 ≤ Cdom := by positivity
    have h0_int : (∫ _ : Fin 2 → ℝ, (0 : ℝ)) = 0 := by simp
    rw [← h0_int]
    refine tendsto_integral_of_dominated_convergence (fun z => Cdom * ft z) ?_ ?_ ?_ ?_
    · intro n
      exact (hft_cd.continuous.mul (hE_cont n)).aestronglyMeasurable
    · exact (continuous_const.mul hft_cd.continuous).integrable_of_hasCompactSupport
        (hftc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => by
          by_contra hnot
          have hftz : ft z = 0 := by by_contra hne; exact hnot (subset_tsupport ft hne)
          exact hz (by simp [hftz])) (isClosed_tsupport ft)))
    · intro n
      refine Eventually.of_forall fun z => ?_
      have hE_nonneg : 0 ≤ E n z := le_max_right _ _
      have hE_le_Δ : E n z ≤ |Δ n z| := by
        have hkm : 0 ≤ κ * m z := mul_nonneg hκ (hm0 z)
        exact max_le (by linarith) (abs_nonneg _)
      have hΔ_b : |Δ n z| ≤ Cdom := by
        have h1 : |(g (z + t n • e) - g z) / t n| ≤ Lg := by
          rw [abs_div, abs_of_pos (ht_pos n), div_le_iff₀ (ht_pos n)]
          have h := hg_lip (z + t n • e) z
          have hn : ‖z + t n • e - z‖ = t n := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos n),
              he_norm, mul_one]
          rwa [hn] at h
        have h2 : |b z * m z| ≤ Cb * M := by
          by_cases hz : z ∈ tsupport m
          · rw [abs_mul]
            exact mul_le_mul (hb_bound z hz) (hm_bound z) (abs_nonneg _) hCb0'
          · have hmz : m z = 0 := by by_contra hne; exact hz (subset_tsupport m hne)
            simp [hmz]; positivity
        have h3 : |Y z i * fderiv ℝ m z e| ≤ B * Lm := by
          by_cases hz : z ∈ tsupport m
          · rw [abs_mul]
            have hdm : |fderiv ℝ m z e| ≤ Lm := by
              calc
                |fderiv ℝ m z e| = ‖fderiv ℝ m z e‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖fderiv ℝ m z‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ Lm * 1 := by rw [he_norm]; exact mul_le_mul_of_nonneg_right (hm_fderiv_b z) zero_le_one
                _ = Lm := mul_one _
            exact mul_le_mul (hY_bound z hz) hdm (abs_nonneg _) hB0'
          · rw [fderiv_eq_zero_of_notMem_tsupport hz, ContinuousLinearMap.zero_apply, mul_zero,
              abs_zero]
            positivity
        calc
          |Δ n z| ≤ |(g (z + t n • e) - g z) / t n| + |b z * m z + Y z i * fderiv ℝ m z e| :=
            abs_sub _ _
          _ ≤ |(g (z + t n • e) - g z) / t n| + (|b z * m z| + |Y z i * fderiv ℝ m z e|) :=
            add_le_add le_rfl (abs_add_le _ _)
          _ ≤ Lg + (Cb * M + B * Lm) := add_le_add h1 (add_le_add h2 h3)
          _ = Cdom := by simp only [Cdom]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hft0 z) hE_nonneg)]
      calc
        ft z * E n z ≤ ft z * Cdom := mul_le_mul_of_nonneg_left (le_trans hE_le_Δ hΔ_b) (hft0 z)
        _ = Cdom * ft z := mul_comm _ _
    · refine Eventually.of_forall fun z => ?_
      have hshift_tend : Tendsto (fun n => z + t n • e) atTop (𝓝 z) := by
        simpa using tendsto_const_nhds.add (ht_tend.smul_const e)
      suffices hEz : Tendsto (fun n => E n z) atTop (𝓝 0) by
        simpa [mul_zero] using tendsto_const_nhds.mul hEz
      by_cases hzm : z ∈ tsupport m
      · by_cases hmz : m z = 0
        · have hdz : fderiv ℝ m z e = 0 := fderiv_eq_zero_of_nonneg_of_eq_zero hm_diff hm0 hmz e
          have hm_q := tendsto_line_diff_quot hm_diff z e ht_tend (fun n => ne_of_gt (ht_pos n))
          rw [hdz] at hm_q
          refine squeeze_zero (g := fun n => B * |(m (z + t n • e) - m z) / t n|)
            (fun n => le_max_right _ _) (fun n => ?_)
            (by simpa using hm_q.abs.const_mul B)
          have hE_le : E n z ≤ |Δ n z| := max_le (by simp [hmz]) (abs_nonneg _)
          have hΔ_eq : Δ n z = (m (z + t n • e) / t n) * Y (z + t n • e) i := by
            simp only [Δ, g, hmz, hdz, mul_zero, add_zero, sub_zero, zero_mul, div_eq_mul_inv]
            ring
          calc
            E n z ≤ |(m (z + t n • e) / t n) * Y (z + t n • e) i| := by rwa [← hΔ_eq]
            _ ≤ B * |(m (z + t n • e) - m z) / t n| := by
              rw [hmz, sub_zero, abs_mul]
              by_cases hmem : z + t n • e ∈ tsupport m
              · rw [mul_comm]
                exact mul_le_mul_of_nonneg_right (hY_bound _ hmem) (abs_nonneg _)
              · have hm0' : m (z + t n • e) = 0 := by
                  by_contra hne; exact hmem (subset_tsupport m hne)
                simp [hm0']
        · have hY_ev : ∀ᶠ n in atTop,
              |Y (z + t n • e) i - Y z i - b z * t n| ≤ κ * t n := by
            filter_upwards [hshift_tend.eventually (hY z (hmO hzm))] with n hn
            have hni := hn i
            have hcoord : (z + t n • e) i - z i = t n := by
              simp [e, Pi.single_eq_same]
            have hnorm : ‖z + t n • e - z‖ = t n := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos n),
                he_norm, mul_one]
            rwa [hcoord, hnorm] at hni
          let u : ℕ → ℝ := fun n =>
            |((m (z + t n • e) - m z) / t n - fderiv ℝ m z e) * Y z i| +
              |(m (z + t n • e) - m z) * b z| + κ * |m (z + t n • e) - m z|
          have hu_tend : Tendsto u atTop (𝓝 0) := by
            have h1 : Tendsto (fun n => (m (z + t n • e) - m z) / t n - fderiv ℝ m z e)
                atTop (𝓝 0) := by
              simpa [sub_self] using
                (tendsto_line_diff_quot hm_diff z e ht_tend (fun n => ne_of_gt (ht_pos n))).sub_const
                  (fderiv ℝ m z e)
            have h2' : Tendsto (fun n => m (z + t n • e)) atTop (𝓝 (m z)) :=
              (hm.continuous.tendsto z).comp hshift_tend
            have h2 : Tendsto (fun n => m (z + t n • e) - m z) atTop (𝓝 0) := by
              simpa [sub_self] using h2'.sub_const (m z)
            have ht1 : Tendsto (fun n => |((m (z + t n • e) - m z) / t n - fderiv ℝ m z e) * Y z i|)
                atTop (𝓝 0) := by
              simpa using (h1.mul_const (Y z i)).abs
            have ht2 : Tendsto (fun n => |(m (z + t n • e) - m z) * b z|) atTop (𝓝 0) := by
              simpa using (h2.mul_const (b z)).abs
            have ht3 : Tendsto (fun n => κ * |m (z + t n • e) - m z|) atTop (𝓝 0) := by
              simpa using h2.abs.const_mul κ
            simpa only [add_zero] using (ht1.add ht2).add ht3
          refine squeeze_zero' (g := u) (Eventually.of_forall fun n => le_max_right _ _) ?_ hu_tend
          filter_upwards [hY_ev] with n hYn
          have hident : Δ n z =
              ((m (z + t n • e) - m z) / t n - fderiv ℝ m z e) * Y z i +
                (m (z + t n • e) - m z) * b z +
                m (z + t n • e) * ((Y (z + t n • e) i - Y z i - b z * t n) / t n) := by
            simp only [Δ, g]
            field_simp [ne_of_gt (ht_pos n)]
            ring
          have hterm3 : |m (z + t n • e) * ((Y (z + t n • e) i - Y z i - b z * t n) / t n)| ≤
              κ * m (z + t n • e) := by
            rw [abs_mul, abs_of_nonneg (hm0 (z + t n • e)), abs_div, abs_of_pos (ht_pos n)]
            have hdiv : |Y (z + t n • e) i - Y z i - b z * t n| / t n ≤ κ :=
              (div_le_iff₀ (ht_pos n)).mpr hYn
            calc
              m (z + t n • e) * (|Y (z + t n • e) i - Y z i - b z * t n| / t n)
                  ≤ m (z + t n • e) * κ := mul_le_mul_of_nonneg_left hdiv (hm0 _)
              _ = κ * m (z + t n • e) := mul_comm _ _
          have hΔ_le : |Δ n z| ≤
              |((m (z + t n • e) - m z) / t n - fderiv ℝ m z e) * Y z i| +
                |(m (z + t n • e) - m z) * b z| + κ * m (z + t n • e) := by
            rw [hident]
            have htri1 := abs_add_le
              (((m (z + t n • e) - m z) / t n - fderiv ℝ m z e) * Y z i +
                (m (z + t n • e) - m z) * b z)
              (m (z + t n • e) * ((Y (z + t n • e) i - Y z i - b z * t n) / t n))
            have htri2 := abs_add_le
              (((m (z + t n • e) - m z) / t n - fderiv ℝ m z e) * Y z i)
              ((m (z + t n • e) - m z) * b z)
            linarith
          have hdiff : κ * m (z + t n • e) - κ * m z ≤ κ * |m (z + t n • e) - m z| := by
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) hκ
          exact max_le (by dsimp only [u]; linarith) (by dsimp only [u]; positivity)
      · have hev : ∀ᶠ n in atTop, E n z = 0 := by
          filter_upwards [hshift_tend.eventually
            ((isClosed_tsupport m).isOpen_compl.mem_nhds hzm)] with n hn
          have hmz : m z = 0 := by by_contra hne; exact hzm (subset_tsupport m hne)
          have hmz' : m (z + t n • e) = 0 := by by_contra hne; exact hn (subset_tsupport m hne)
          have hdz : fderiv ℝ m z e = 0 := by
            rw [fderiv_eq_zero_of_notMem_tsupport hzm, ContinuousLinearMap.zero_apply]
          simp [E, Δ, g, hmz, hmz', hdz]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  -- Step 4: Pass to the limit n → ∞
  have hLHS_tend : Tendsto (fun n => |∫ z, ft z * Δ n z|) atTop
      (𝓝 |(∫ z, fderiv ℝ ft z e * g z) +
        ∫ z, ft z * (b z * m z + Y z i * fderiv ℝ m z e)|) := by
    have h1 : Tendsto (fun n => -(∫ z, φL n z) -
        ∫ z, ft z * (b z * m z + Y z i * fderiv ℝ m z e)) atTop
        (𝓝 (-(∫ z, fderiv ℝ ft z e * g z) -
          ∫ z, ft z * (b z * m z + Y z i * fderiv ℝ m z e))) :=
      hL_tend.neg.sub_const _
    have h2 : Tendsto (fun n => |∫ z, ft z * Δ n z|) atTop
        (𝓝 |-(∫ z, fderiv ℝ ft z e * g z) -
          ∫ z, ft z * (b z * m z + Y z i * fderiv ℝ m z e)|) :=
      h1.abs.congr (fun n => by rw [hdisc_ibp n])
    have habs_eq : |-(∫ z, fderiv ℝ ft z e * g z) -
        ∫ z, ft z * (b z * m z + Y z i * fderiv ℝ m z e)| =
        |(∫ z, fderiv ℝ ft z e * g z) +
        ∫ z, ft z * (b z * m z + Y z i * fderiv ℝ m z e)| := by
      rw [← abs_neg]
      congr 1
      ring
    rwa [habs_eq] at h2
  have hRHS_tend : Tendsto (fun n => κ * (∫ z, ft z * m z) + ∫ z, ft z * E n z) atTop
      (𝓝 (κ * ∫ z, ft z * m z)) := by
    simpa [add_zero] using tendsto_const_nhds.add hE_tend_int
  refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (Eventually.of_forall fun n => ?_)
  have hΔ_cont : Continuous (Δ n) :=
    (((hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont).div_const _).sub
      (hbm_cont.add hYdm_cont)
  have hint_abs : Integrable (fun z => ft z * |Δ n z|) :=
    (hft_cd.continuous.mul hΔ_cont.abs).integrable_of_hasCompactSupport hcs_of_ft
  have hint_E : Integrable (fun z => ft z * E n z) :=
    (hft_cd.continuous.mul (hE_cont n)).integrable_of_hasCompactSupport hcs_of_ft
  calc
    |∫ z, ft z * Δ n z| ≤ ∫ z, |ft z * Δ n z| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => ft z * Δ n z)
    _ = ∫ z, ft z * |Δ n z| := by
      congr 1; funext z; rw [abs_mul, abs_of_nonneg (hft0 z)]
    _ ≤ ∫ z, (κ * (ft z * m z) + ft z * E n z) := by
      refine integral_mono hint_abs ((hint_fm.const_mul κ).add hint_E) fun z => ?_
      have hle : |Δ n z| ≤ κ * m z + E n z := by
        have : |Δ n z| - κ * m z ≤ E n z := le_max_left _ _
        linarith
      calc
        ft z * |Δ n z| ≤ ft z * (κ * m z + E n z) := mul_le_mul_of_nonneg_left hle (hft0 z)
        _ = κ * (ft z * m z) + ft z * E n z := by ring
    _ = κ * (∫ z, ft z * m z) + ∫ z, ft z * E n z := by
      rw [integral_add (hint_fm.const_mul κ) hint_E, integral_const_mul]

/-- Integration by parts in the plane for a field `Y` that is only Lipschitz, with
`DY = b · id + O(κ)`. -/
theorem plane_ibp (O : Set (Fin 2 → ℝ)) (hO : IsOpen O) (f m b : (Fin 2 → ℝ) → ℝ)
    (Y : (Fin 2 → ℝ) → Fin 2 → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hf0 : ∀ z ∈ O, 0 ≤ f z) (hf : ContDiffOn ℝ 1 f O)
    (hm0 : ∀ z, 0 ≤ m z) (hm : ContDiff ℝ 1 m) (hmc : HasCompactSupport m) (hmO : tsupport m ⊆ O)
    (hb : ContinuousOn b O)
    (hY : ∀ z ∈ O, ∀ᶠ z' in nhds z, ∀ i, |Y z' i - Y z i - b z * (z' i - z i)| ≤ κ * ‖z' - z‖)
    (hYlip : ∃ L', LipschitzOnWith L' Y (tsupport m)) :
    |(∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1)) +
      ∫ z, f z * (2 * b z * m z + ∑ i, Y z i * fderiv ℝ m z (Pi.single i 1))| ≤
      2 * κ * ∫ z, f z * m z := by
  rcases plane_ibp_coord O hO f m b Y κ hκ hf0 hf hm0 hm hmc hmO hb hY hYlip 0 with
    ⟨hI0a, hI0b, h0⟩
  rcases plane_ibp_coord O hO f m b Y κ hκ hf0 hf hm0 hm hmc hmO hb hY hYlip 1 with
    ⟨hI1a, hI1b, h1⟩
  have hsum1 : (∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1)) =
      (∫ z, m z * Y z 0 * fderiv ℝ f z (Pi.single 0 1)) +
        ∫ z, m z * Y z 1 * fderiv ℝ f z (Pi.single 1 1) := by
    rw [← integral_add hI0a hI1a]
    congr 1; funext z
    rw [Fin.sum_univ_two]
    ring
  have hsum2 : (∫ z, f z * (2 * b z * m z + ∑ i, Y z i * fderiv ℝ m z (Pi.single i 1))) =
      (∫ z, f z * (b z * m z + Y z 0 * fderiv ℝ m z (Pi.single 0 1))) +
        ∫ z, f z * (b z * m z + Y z 1 * fderiv ℝ m z (Pi.single 1 1)) := by
    rw [← integral_add hI0b hI1b]
    congr 1; funext z
    rw [Fin.sum_univ_two]
    ring
  rw [hsum1, hsum2]
  set A0 := (∫ z, m z * Y z 0 * fderiv ℝ f z (Pi.single 0 1)) +
    ∫ z, f z * (b z * m z + Y z 0 * fderiv ℝ m z (Pi.single 0 1))
  set A1 := (∫ z, m z * Y z 1 * fderiv ℝ f z (Pi.single 1 1)) +
    ∫ z, f z * (b z * m z + Y z 1 * fderiv ℝ m z (Pi.single 1 1))
  have hrew : ((∫ z, m z * Y z 0 * fderiv ℝ f z (Pi.single 0 1)) +
      ∫ z, m z * Y z 1 * fderiv ℝ f z (Pi.single 1 1)) +
      ((∫ z, f z * (b z * m z + Y z 0 * fderiv ℝ m z (Pi.single 0 1))) +
      ∫ z, f z * (b z * m z + Y z 1 * fderiv ℝ m z (Pi.single 1 1))) = A0 + A1 := by
    simp only [A0, A1]; ring
  rw [hrew]
  calc
    |A0 + A1| ≤ |A0| + |A1| := abs_add_le A0 A1
    _ ≤ κ * (∫ z, f z * m z) + κ * (∫ z, f z * m z) := add_le_add h0 h1
    _ = 2 * κ * ∫ z, f z * m z := by ring

end YauNodal.Boundary
