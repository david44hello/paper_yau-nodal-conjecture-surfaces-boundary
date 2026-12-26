-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Defs
public import YauNodal.Surface.GrowthBound
public import YauNodal.Surface.MainBound
public import YauNodal.Surface.LowerBound

/-!
# The main theorems for surfaces: Theorems 1.1, 1.2(b), 1.3 and 1.4
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

/-- The common theorem behind 1.3 and 1.4: a smooth potential `V`, a positive Lipschitz weight `σ`
and a Lipschitz function `τ` of any sign on the boundary, one constant for all `λ` and all
`α ∈ [0, ∞]` that are constant on each boundary component. -/
theorem thm_main (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) :=
  main_bound M hM V hV σ τ hσ hσ0 hτ

/-- Theorem 1.4(a). -/
theorem thm_1_4_a (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M V α σ 0 lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) :=
  thm_main M hM V hV σ 0 hσ hσ0 ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩

/-- Theorem 1.4(b), for every Lipschitz `τ` and every `C^{1,1}` boundary, so in particular for
`τ ∈ C^{1,1}` and `C^{2,1}` boundaries. `ΓD` is a union of boundary components. -/
theorem thm_1_4_b (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (τ : S → ℝ)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ΓD : Set S,
      (∀ x ∈ frontier M, ∀ y ∈ connectedComponentIn (frontier M) x, y ∈ ΓD ↔ x ∈ ΓD) →
      ∀ (lam : ℝ) (u : S → ℝ), IsEigenfunction M V (ΓD.indicator fun _ => ⊤) 1 τ lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * (1 + Real.sqrt (max lam 0))) := by
  classical
  obtain ⟨C, hC, h⟩ := thm_main M hM V hV 1 τ ⟨0, (LipschitzWith.const (1 : ℝ)).lipschitzOnWith⟩
    (fun x _ => one_pos) hτ
  refine ⟨C, hC, fun ΓD hΓ lam u hu => h lam _ u ?_ hu⟩
  intro x hx y hy
  have hxy := hΓ x hx y hy
  by_cases hD : x ∈ ΓD
  · rw [Set.indicator_of_mem hD, Set.indicator_of_mem (hxy.2 hD)]
  · rw [Set.indicator_of_notMem hD, Set.indicator_of_notMem fun hh => hD (hxy.1 hh)]

/-- Theorem 1.3. -/
theorem thm_1_3 (M : Set S) (hM : IsC11Domain M) (σ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam → ∀ (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M 0 α σ 0 lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * Real.sqrt lam) :=
  main_bound_pos M hM σ hσ hσ0

/-- Theorem 1.1. -/
theorem thm_1_1 (M : Set S) (hM : IsC11Domain M) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam → ∀ (μ : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M μ → IsEigenfunction M 0 μ 1 0 lam u →
        nodalLength M u ≤ ENNReal.ofReal (C * Real.sqrt lam) :=
  thm_1_3 M hM 1 ⟨0, (LipschitzWith.const (1 : ℝ)).lipschitzOnWith⟩ fun _ _ => one_pos

/-- Corollary 1.5: both bounds for large eigenvalues. The paper takes the lower bound from a theorem of
Logunov. The library proves it, by an argument for two dimensions. -/
theorem cor_1_5 (M : Set S) (hM : IsC11Domain M) :
    ∃ c C lam₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∀ (μ : S → ENNReal) (u : S → ℝ), ConstOnBoundaryComponents M μ →
        IsEigenfunction M 0 μ 1 0 lam u →
          ENNReal.ofReal (c * Real.sqrt lam) ≤ nodalLength M u ∧
            nodalLength M u ≤ ENNReal.ofReal (C * Real.sqrt lam) := by
  obtain ⟨c, lam₀, hc, h₀, hlow⟩ := lower_bound M hM
  obtain ⟨C, hC, hup⟩ := thm_1_1 M hM
  exact ⟨c, C, lam₀, hc, hC, h₀, fun lam hlam μ u hμ hu =>
    ⟨hlow lam hlam μ 1 0 u hu, hup lam (h₀.trans_le hlam) μ u hμ hu⟩⟩

/-- Theorem 1.2(b). `S` is the interior of the surface, and `V₀`, `V₁` are any bounds for `|V|`
and `|∇V|` on `U`. The distance is measured inside `S`. On balls that stay inside the surface it is
the distance of the surface. For every nonzero smooth solution `u` on `U`, the denominator `L²`
norms on `K` are positive, the set of logarithmic growths on `K` is bounded above, and the nodal
length on `K` is bounded using its supremum. -/
theorem thm_1_2_b (K U : Set S) (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U)
    (hU : IsOpen U) (hUc : IsConnected U) (hUcl : IsCompact (closure U)) :
    ∃ Λ ℓs : ℝ, 1 ≤ Λ ∧ 0 < ℓs ∧ ℓs ≤ 1 ∧ ∀ ℓ₀ : ℝ, 0 < ℓ₀ → ℓ₀ ≤ ℓs →
      (∀ x ∈ K, IsCompact (closure (Metric.ball x (Λ * 1000 * ℓ₀))) ∧
        closure (Metric.ball x (Λ * 1000 * ℓ₀)) ⊆ U) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (V : S → ℝ) (V₀ V₁ : ℝ) (u : S → ℝ),
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V U → (∀ x ∈ U, |V x| ≤ V₀) →
        (∀ x ∈ U, ∀ w : TangentSpace 𝓘(ℝ, Plane) x,
          |directional U V x w| ≤ V₁ * ‖w‖) →
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ u U →
        (∀ x ∈ U, -laplaceBeltrami u x + V x * u x = lam * u x) → (∃ x ∈ U, u x ≠ 0) →
        (∀ x ∈ K, 0 < areaL2 u (Metric.ball x (ℓ₀ / Λ))) ∧
        BddAbove ((fun x => Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ₀)) /
          areaL2 u (Metric.ball x (ℓ₀ / Λ)))) '' K) ∧
        letI : MeasurableSpace S := borel S
        letI : BorelSpace S := ⟨rfl⟩
        μH[1] {x | x ∈ K ∧ u x = 0} ≤
          ENNReal.ofReal (C * (Real.sqrt (|lam| + 1 + V₀ + V₁) +
            sSup ((fun x => Real.log (areaL2 u (Metric.ball x (Λ * 1000 * ℓ₀)) /
              areaL2 u (Metric.ball x (ℓ₀ / Λ)))) '' K))) :=
  growth_bound K U hK hKne hKU hU hUc hUcl

end YauNodal.Surface
