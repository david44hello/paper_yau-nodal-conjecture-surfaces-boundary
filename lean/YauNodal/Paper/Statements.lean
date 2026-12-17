-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Defs
public import YauNodal.Inputs
public import YauNodal.Proofs.Reduction
public import YauNodal.Proofs.Growth
public import YauNodal.Proofs.Cells
public import YauNodal.Proofs.Multiscale
public import YauNodal.Proofs.Packing

/-!
# Statements of the paper

One theorem per formalized claim, named by the paper's numbering.

Theorems 1.1, 1.2(b), 1.3, 1.4, Lemmas 2.1–2.2, Section 4, Lemma 5.1 and Proposition 5.2 concern
Laplace–Beltrami eigenfunctions on Riemannian surfaces with boundary; they are not formalized
(see the claim map). Proposition 3.2 is not formalized; it enters as the explicit hypothesis
`Prop32`. The cited [Ope26, Lemma 5.4] is proved here (`ope26_lemma_5_4`).
-/

@[expose] public section

noncomputable section

namespace YauNodal

open MeasureTheory Metric Laplacian
open scoped ContDiff

/-- Lemma 3.1, the tilt inequality (3.3): `N(Q) ≤ m(Q, b) + (R + 1)|b|`, for a square of side `s`
with `D_{Rs}(c)` compactly inside `Ω` and `u` smooth on `Ω`. The first part of Lemma 3.1 (local
nonvanishing, by unique continuation) is not formalized; here the quotients of (3.2) are Lean's
total ones (`x / 0 = 0`, `log 0 = 0`), so no positivity hypothesis on the inner norm is needed. -/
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

/-- §3.1 (after Lemma 3.1): when `D_{2R s(Q₀)}(x_{Q₀}) ⊆ Ω` and `s(Q₀) ≤ 1`, every square `Q` of
the `A`-adic subdivision tree of `Q₀` is admissible: `s(Q) ≤ 1` and `D_{R s(Q)}(x_Q) ⋐ Ω`. -/
theorem sec3_1_tree_admissible (Ω : Set Plane) (c : Plane) (ℓ₀ : ℝ) (A : ℕ) (hA : 2 ≤ A)
    (hroot : RootSquare Ω c ℓ₀) (j : ℕ) (i : Idx) (hi : i ∈ levelIdx A j) :
    cellSide A ℓ₀ j ≤ 1 ∧
      closedBall (cellCenter A c ℓ₀ j i) (diskRatio * cellSide A ℓ₀ j) ⊆ Ω :=
  sec3_1_tree_admissible_proved Ω c ℓ₀ A hA hroot j i hi

/-- [Ope26, Lemma 5.4] (packing from nearby witnesses), used in the proof of Theorem 3.3 for
(3.12). Proved, by a different geometric argument from the source's. -/
theorem ope26_lemma_5_4 : Ope26Lemma54 :=
  ope26_lemma_5_4_proved

/-- Theorem 3.3 (universal planar multiscale nodal-growth inequality), eq. (3.10), given
Proposition 3.2. -/
theorem thm_3_3 (Λ₀ Λ₁ : ℝ) (hΛ₀ : 0 < Λ₀) (hΛ₁ : 0 < Λ₁) (h32 : Prop32 Λ₀ Λ₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ),
        Setting31 Λ₀ Λ₁ Ω q k u → RootSquare Ω c ℓ₀ →
        μH[1] (square c ℓ₀ ∩ nodalSet Ω u) ≤
          ENNReal.ofReal (C * ℓ₀ ^ 2 * k + C * ℓ₀ * (1 + growth u c ℓ₀)) :=
  thm_3_3_proved Λ₀ Λ₁ hΛ₀ hΛ₁ h32 ope26_lemma_5_4

/-- Theorem 1.2(a), eq. (1.6), and Corollary 3.4, eq. (3.19), given Proposition 3.2. `V₀` and `V₁` are any bounds for `|V|` and `|∇V|` on `Ω`, so that
`‖V‖_{W^{1,∞}(Ω)} ≤ V₀ + V₁` (with equality for the two suprema). The second conjunct is the case
`V ≡ 0`, `λ > 0`, with `k_{λ,V}` replaced by `√λ`, with the same constant. -/
theorem thm_1_2_a (h32 : ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → 0 < Λ₁ → Prop32 Λ₀ Λ₁)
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
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt lam + C * ℓ₀ * (1 + growth u c ℓ₀))) :=
  thm_1_2_a_of (fun Λ₀ Λ₁ h₀ h₁ => thm_3_3 Λ₀ Λ₁ h₀ h₁ (h32 Λ₀ Λ₁ h₀ h₁)) pPlus Λp

/-- Corollary 3.4 is Theorem 1.2(a). -/
theorem cor_3_4 (h32 : ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → 0 < Λ₁ → Prop32 Λ₀ Λ₁)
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
          ENNReal.ofReal (C * ℓ₀ ^ 2 * Real.sqrt lam + C * ℓ₀ * (1 + growth u c ℓ₀))) :=
  thm_1_2_a h32 pPlus Λp

end YauNodal
