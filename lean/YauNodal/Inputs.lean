-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Defs

/-!
# The analytic inputs, stated as named hypotheses

These are propositions (definitions of type `Prop`). A theorem that uses one takes it as an
explicit hypothesis.

* `Prop32 Λ₀ Λ₁` is Proposition 3.2 of the paper (constants uniform over `𝒫(Ω; Λ₀, Λ₁)` and over
  all root sides `ℓ₀ ∈ (0, 1]`), in the form that the proof of Theorem 3.3 uses: item (1),
  eq. (3.4); item (3), the stopped descent (3.7) for the stopping time of Theorem 3.3, with the
  tilts of item (2) taken as existing; item (3), the entry bound (3.8) and the witnesses (3.9).
  The paper proves it from [Ope26, §§2–6] and [RF15a, Thm 2.1.1]: Carleman estimates, subharmonic
  logarithmic profiles and planar elliptic estimates, which Lean's library does not have.
* `Ope26Lemma54` is [Ope26, Lemma 5.4] (packing from nearby witnesses), a cited result. It is
  proved in this library (`ope26_lemma_5_4`).
-/

@[expose] public section

noncomputable section

namespace YauNodal

open MeasureTheory Metric

/-- Proposition 3.2 of the paper, items (1) and (3), as used in the proof of Theorem 3.3. -/
def Prop32 (Λ₀ Λ₁ : ℝ) : Prop :=
  ∃ (ε CRF : ℝ) (A : ℕ) (Cst L H Nentry δ : ℝ) (J : ℕ),
    0 < ε ∧ ε ≤ 1 ∧ 0 < CRF ∧ 10 * diskRatio < A ∧ 0 < Cst ∧ 0 < L ∧ L < H ∧ 0 < δ ∧
    -- Item (1), eq. (3.4): the local nodal bound at the wavelength scale.
    (∀ (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (s : ℝ),
      Setting31 Λ₀ Λ₁ Ω q k u → 0 < s → s ≤ 1 → closedBall c (diskRatio * s) ⊆ Ω →
      k * s ≤ ε →
      μH[1] (square c s ∩ nodalSet Ω u) ≤ ENNReal.ofReal (CRF * s * (1 + growth u c s))) ∧
    -- Item (3), eq. (3.7): the stopped descent from any subtree root `(j₀, i₀)` with tilt `0`,
    -- stopped at the first square with `N ≤ L` (else at the terminal depth `d`). The expectation
    -- over the uniform random descending path is the average over the terminal squares below
    -- `(j₀, i₀)`.
    (∀ (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ) (d : ℕ),
      Setting31 Λ₀ Λ₁ Ω q k u → RootSquare Ω c ℓ₀ → ε / A ≤ k * cellSide A ℓ₀ d →
      ∀ j₀ ≤ d, ∀ i₀ ∈ levelIdx A j₀, ∃ b : ℕ → Idx → Plane, b j₀ i₀ = 0 ∧
        (∑ i ∈ (levelIdx A d).filter (fun i => ancFrom A d j₀ i = i₀),
            pathCost A k u c ℓ₀ L j₀ d b i) / ((A : ℝ) ^ 2) ^ (d - j₀) ≤
          Cst * (nodeFreq A k u c ℓ₀ (j₀, i₀) + 1)) ∧
    -- Item (3), eqs. (3.8) and (3.9): entry bound and nearby witnesses, with `D_* = 20 A`.
    (∀ (Ω : Set Plane) (q : Plane → ℝ) (k : ℝ) (u : Plane → ℝ) (c : Plane) (ℓ₀ : ℝ) (d : ℕ)
      (F : Finset Node),
      Setting31 Λ₀ Λ₁ Ω q k u → RootSquare Ω c ℓ₀ → ε / A ≤ k * cellSide A ℓ₀ d →
      EntryFamily A k u c ℓ₀ L H d F →
      ∀ Q ∈ F, nodeFreq A k u c ℓ₀ Q ≤ Nentry ∧ HasWitness A c ℓ₀ (20 * A) δ J F Q)

/-- [Ope26, Lemma 5.4] (packing from nearby witnesses): for a finite family `F` of squares of the
`A`-adic subdivision tree of a square `Q₀` whose members have witnesses `Y_Q ⊆ D Q` as in (3.9),
`Σ_{Q ∈ F} |Q| ≤ C(A, D, δ, J) |Q₀|`. -/
def Ope26Lemma54 : Prop :=
  ∀ (A : ℕ) (D δ : ℝ) (J : ℕ), 2 ≤ A → 1 ≤ D → 0 < δ → ∃ Cpack : ℝ,
    ∀ (c : Plane) (ℓ₀ : ℝ) (F : Finset Node), 0 < ℓ₀ → (∀ Q ∈ F, Q.2 ∈ levelIdx A Q.1) →
      (∀ Q ∈ F, HasWitness A c ℓ₀ D δ J F Q) →
      ∑ Q ∈ F, cellSide A ℓ₀ Q.1 ^ 2 ≤ Cpack * ℓ₀ ^ 2

end YauNodal
