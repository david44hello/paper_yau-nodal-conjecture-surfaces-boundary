-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Defs

/-!
# Corollary 3.4 from Theorem 3.3

The Schrödinger equation `Δu + p (λ - V) u = 0` is (3.1) with `k = k_{λ,V}` and
`q = p (λ - V) / k²`, and `q ∈ 𝒫(Ω; p₊, Λ_p + p₊)`. The proof takes the conclusion of
Theorem 3.3 as a hypothesis `H33`.
-/

public section

noncomputable section

namespace YauNodal

open MeasureTheory Metric Laplacian
open scoped ContDiff

/-- The conclusion of Theorem 3.3 for the class `𝒫(Ω; Λ₀, Λ₁)`. -/
abbrev Thm33Conclusion (Λ₀ Λ₁ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
      Setting31 Λ₀ Λ₁ Ω q k u → RootSquare Ω c ℓ₀ →
      μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
        ENNReal.ofReal (C * ℓ₀ ^ 2 * k + C * ℓ₀ * (1 + growth u c ℓ₀))

theorem center_mem_of_rootSquare {Ω : Set Plane} {c : Plane} {ℓ₀ : ℝ}
    (h : RootSquare Ω c ℓ₀) : c ∈ Ω := by
  obtain ⟨hℓ, -, hball⟩ := h
  apply hball
  simp only [mem_ball, dist_self]
  have : (0 : ℝ) < diskRatio := by norm_num [diskRatio]
  positivity

/-- The coefficient bounds of Corollary 3.4: `q = p (λ - V) / k²` lies in `𝒫(Ω; p₊, Λ_p + p₊)`. -/
theorem reduced_coeff_mem (Ω : Set Plane) (hΩ : IsOpen Ω) (p V : Plane → ℝ)
    (pMinus pPlus Λp V₀ V₁ lam : ℝ) (hp : ContDiffOn ℝ ∞ p Ω) (hpm : 0 < pMinus)
    (hpb : ∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) (hdp : ∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp)
    (hV : ContDiffOn ℝ ∞ V Ω) (hV₀ : ∀ x ∈ Ω, |V x| ≤ V₀) (hV₁ : ∀ x ∈ Ω, ‖fderiv ℝ V x‖ ≤ V₁) :
    InCoeffClass Ω pPlus (Λp + pPlus)
      (fun x => (|lam| + 1 + V₀ + V₁)⁻¹ * (p x * (lam - V x))) := by
  set K := |lam| + 1 + V₀ + V₁ with hKdef
  refine ⟨contDiffOn_const.mul (hp.mul (contDiffOn_const.sub hV)), ?_, ?_⟩
  · intro x hx
    have hV0 : 0 ≤ V₀ := (abs_nonneg _).trans (hV₀ x hx)
    have hV1 : 0 ≤ V₁ := (norm_nonneg _).trans (hV₁ x hx)
    have hK : 0 < K := by positivity
    have hpx := hpb x hx
    have hp0 : 0 < p x := hpm.trans_le hpx.1
    have hlv : |lam - V x| ≤ K := by
      calc |lam - V x| ≤ |lam| + |V x| := abs_sub _ _
        _ ≤ K := by linarith [hV₀ x hx]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hK), abs_of_pos hp0]
    calc K⁻¹ * (p x * |lam - V x|) ≤ K⁻¹ * (pPlus * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpx.2 hlv (abs_nonneg _) (by linarith))
            (inv_nonneg.2 hK.le)
      _ = pPlus := by field_simp
  · intro x hx
    have hV0 : 0 ≤ V₀ := (abs_nonneg _).trans (hV₀ x hx)
    have hV1 : 0 ≤ V₁ := (norm_nonneg _).trans (hV₁ x hx)
    have hK : 0 < K := by positivity
    have hpx := hpb x hx
    have hp0 : 0 < p x := hpm.trans_le hpx.1
    have hlv : |lam - V x| ≤ K := by
      calc |lam - V x| ≤ |lam| + |V x| := abs_sub _ _
        _ ≤ K := by linarith [hV₀ x hx]
    have hnx : Ω ∈ nhds x := hΩ.mem_nhds hx
    have hdpx : DifferentiableAt ℝ p x :=
      (hp.contDiffAt hnx).differentiableAt (by simp)
    have hdVx : DifferentiableAt ℝ V x :=
      (hV.contDiffAt hnx).differentiableAt (by simp)
    have hder : HasFDerivAt (fun y => K⁻¹ * (p y * (lam - V y)))
        (K⁻¹ • (p x • (0 - fderiv ℝ V x) + (lam - V x) • fderiv ℝ p x)) x :=
      (hdpx.hasFDerivAt.mul ((hasFDerivAt_const lam x).sub hdVx.hasFDerivAt)).const_mul K⁻¹
    rw [hder.fderiv]
    refine le_trans (b := K⁻¹ * (p x * ‖fderiv ℝ V x‖ + |lam - V x| * ‖fderiv ℝ p x‖)) ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK.le)]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, zero_sub, norm_neg, Real.norm_of_nonneg hp0.le,
        Real.norm_eq_abs]
    calc K⁻¹ * (p x * ‖fderiv ℝ V x‖ + |lam - V x| * ‖fderiv ℝ p x‖)
        ≤ K⁻¹ * (pPlus * K + K * Λp) := by
          have hV1K : ‖fderiv ℝ V x‖ ≤ K := (hV₁ x hx).trans (by linarith [abs_nonneg lam])
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hpx.2 hV1K (norm_nonneg _) (by linarith))
              (mul_le_mul hlv (hdp x hx) (norm_nonneg _) hK.le)) (inv_nonneg.2 hK.le)
      _ = Λp + pPlus := by field_simp; ring

/-- Theorem 1.2(a) and Corollary 3.4 from the conclusion of Theorem 3.3, with one constant
`C = C(p₊, Λ_p)` for both clauses. -/
theorem thm_1_2_a_of (H33 : ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → 0 < Λ₁ → Thm33Conclusion Λ₀ Λ₁)
    (pPlus Λp : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus : ℝ) (V : Plane → ℝ) (V₀ V₁ lam : ℝ)
          (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        ContDiffOn ℝ ∞ V Ω → (∀ x ∈ Ω, |V x| ≤ V₀) → (∀ x ∈ Ω, ‖fderiv ℝ V x‖ ≤ V₁) →
        ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * (lam - V x) * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt (|lam| + 1 + V₀ + V₁) +
            C * ℓ₀ * (1 + growth u c ℓ₀))) ∧
      (∀ (Ω : Set Plane) (p : Plane → ℝ) (pMinus lam : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ p Ω → 0 < pMinus →
        (∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) → (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ Λp) →
        0 < lam → ContDiffOn ℝ ∞ u Ω → (∀ x ∈ Ω, Δ u x + p x * lam * u x = 0) →
        (∃ x ∈ Ω, u x ≠ 0) → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt lam + C * ℓ₀ * (1 + growth u c ℓ₀))) := by
  by_cases hpos : 0 < pPlus ∧ 0 ≤ Λp
  · obtain ⟨C, hC, hb⟩ := H33 pPlus (Λp + pPlus) hpos.1 (by linarith [hpos.1, hpos.2])
    refine ⟨C, hC, ?_, ?_⟩
    · intro Ω p pMinus V V₀ V₁ lam u c ℓ₀ hΩo hΩc hp hpm hpb hdp hV hV₀ hV₁ hu heq hne hroot
      have hcΩ := center_mem_of_rootSquare hroot
      have hV0 : 0 ≤ V₀ := (abs_nonneg _).trans (hV₀ c hcΩ)
      have hV1 : 0 ≤ V₁ := (norm_nonneg _).trans (hV₁ c hcΩ)
      have hKpos : 0 < |lam| + 1 + V₀ + V₁ := by positivity
      have hsq : Real.sqrt (|lam| + 1 + V₀ + V₁) ^ 2 = |lam| + 1 + V₀ + V₁ :=
        Real.sq_sqrt hKpos.le
      refine hb Ω (fun x => (|lam| + 1 + V₀ + V₁)⁻¹ * (p x * (lam - V x)))
        (Real.sqrt (|lam| + 1 + V₀ + V₁)) u c ℓ₀ ⟨hΩo, hΩc,
          reduced_coeff_mem Ω hΩo p V pMinus pPlus Λp V₀ V₁ lam hp hpm hpb hdp hV hV₀ hV₁,
          Real.sqrt_pos.2 hKpos, hu, ?_, hne⟩ hroot
      intro x hx
      have hcancel : (|lam| + 1 + V₀ + V₁) * ((|lam| + 1 + V₀ + V₁)⁻¹ * (p x * (lam - V x))) =
          p x * (lam - V x) := by field_simp
      rw [hsq, hcancel]
      exact heq x hx
    · intro Ω p pMinus lam u c ℓ₀ hΩo hΩc hp hpm hpb hdp hlam hu heq hne hroot
      refine hb Ω p (Real.sqrt lam) u c ℓ₀ ⟨hΩo, hΩc, ⟨hp, ?_, ?_⟩, Real.sqrt_pos.2 hlam, hu,
        ?_, hne⟩ hroot
      · intro x hx
        rw [abs_of_pos (hpm.trans_le (hpb x hx).1)]
        exact (hpb x hx).2
      · intro x hx
        linarith [hdp x hx, hpos.1]
      · intro x hx
        rw [Real.sq_sqrt hlam.le, show lam * p x * u x = p x * lam * u x by ring]
        exact heq x hx
  · refine ⟨1, one_pos, ?_, ?_⟩
    · intro Ω p pMinus V V₀ V₁ lam u c ℓ₀ _ _ _ hpm hpb hdp _ _ _ _ _ _ hroot
      exfalso
      have hcΩ := center_mem_of_rootSquare hroot
      exact hpos ⟨hpm.trans_le ((hpb c hcΩ).1.trans (hpb c hcΩ).2),
        (norm_nonneg _).trans (hdp c hcΩ)⟩
    · intro Ω p pMinus lam u c ℓ₀ _ _ _ hpm hpb hdp _ _ _ _ hroot
      exfalso
      have hcΩ := center_mem_of_rootSquare hroot
      exact hpos ⟨hpm.trans_le ((hpb c hcΩ).1.trans (hpb c hcΩ).2),
        (norm_nonneg _).trans (hdp c hcΩ)⟩

end YauNodal
