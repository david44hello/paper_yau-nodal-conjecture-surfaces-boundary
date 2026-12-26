-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Defs
public import YauNodal.Proofs.Growth
public import YauNodal.Proofs.PlaneBound

/-!
# The theorems of the paper in the plane

Lemma 3.1, Theorem 3.3, Theorem 1.2(a) and Corollary 3.4, without any hypothesis from the literature.
The theorems on surfaces are in `YauNodal/Surface/Statements.lean`.

The proof of Theorem 3.3 uses the uniform estimates of the library https://github.com/openai/math (`OAI/`), which are proved
there. It is not the printed proof, so Proposition 3.2 itself is not among the statements.
-/

@[expose] public section

noncomputable section

namespace YauNodal

open MeasureTheory Metric Laplacian
open scoped ContDiff

/-- Lemma 3.1, the tilt inequality (3.3): `N(Q) ≤ m(Q, b) + (R + 1)|b|` for `k > 0`, for a square of side `s`
with `D_{Rs}(c)` compactly inside `Ω` and `u` smooth on `Ω`. The first part of Lemma 3.1 (local
nonvanishing, by unique continuation) is not stated as a theorem of its own; here the quotients of
(3.2) are Lean's total ones (`x / 0 = 0`, `log 0 = 0`), so no positivity hypothesis on the inner
norm is needed. -/
theorem lemma_3_1_eq_3_3 (Ω : Set Plane) (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ) (b : Plane)
    (hk : 0 < k) (hs : 0 < s) (hΩ : closedBall c (diskRatio * s) ⊆ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) :
    freq k u c s ≤ normTilted k u c s b + (diskRatio + 1) * ‖b‖ :=
  lemma_3_1_eq_3_3_proved Ω k u c s b hk hs hΩ hu

/-- Lemma 3.1, nonnegativity: `E(Q, b) ≥ 0`, for a square of side `s` with `D_{Rs}(c)` compactly
inside `Ω` and `u` smooth on `Ω` (Lean's total quotients, as for (3.3)). -/
theorem lemma_3_1_nonneg (Ω : Set Plane) (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ) (b : Plane)
    (hs : 0 < s) (hΩ : closedBall c (diskRatio * s) ⊆ Ω) (hu : ContDiffOn ℝ ∞ u Ω) :
    0 ≤ tiltedGrowth k u c s b :=
  lemma_3_1_nonneg_proved Ω k u c s b hs hΩ hu

/-- Theorem 3.3 (universal planar multiscale nodal-growth inequality), eq. (3.10). -/
theorem thm_3_3 (Λ₀ Λ₁ : ℝ) (hΛ₀ : 0 < Λ₀) (hΛ₁ : 0 < Λ₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        Setting31 Λ₀ Λ₁ Ω q k u → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * k + C * ℓ₀ * (1 + growth u c ℓ₀)) :=
  plane_bound Λ₀ Λ₁ hΛ₀ hΛ₁

/-- Theorem 1.2(a), eq. (1.6). `V₀` and `V₁` are any bounds for `|V|` and `|∇V|` on `Ω`, so that
`‖V‖_{W^{1,∞}(Ω)} ≤ V₀ + V₁` (with equality for the two suprema). The second conjunct is the case
`V ≡ 0`, `λ > 0`, with `k_{λ,V}` replaced by `√λ`, with the same constant. -/
theorem thm_1_2_a (pPlus Λp : ℝ) :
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
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt lam + C * ℓ₀ * (1 + growth u c ℓ₀))) :=
  thm_1_2_a_proved pPlus Λp

/-- Corollary 3.4 is Theorem 1.2(a). -/
theorem cor_3_4 (pPlus Λp : ℝ) :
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
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt lam + C * ℓ₀ * (1 + growth u c ℓ₀))) :=
  thm_1_2_a pPlus Λp

end YauNodal
