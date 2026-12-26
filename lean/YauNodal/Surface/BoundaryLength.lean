-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.RootIndex
public import YauNodal.Surface.LayerLength
public import YauNodal.Boundary.IndexAlternative

/-!
# The length of the nodal set near a boundary point
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)
open YauNodal.Boundary (E2 dvg2 box HalfModel child)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

private lemma boundary_child_extent (x ℓ : ℝ) (J i : ℕ)
    (hℓ : 0 ≤ ℓ) (hJ : 2 ≤ J) (hi : i < J) :
    |child x ℓ J i| + ℓ / J / 2 ≤ |x| + ℓ / 2 := by
  have hJpos : 0 < J := by omega
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hiR : (i : ℝ) + 1 ≤ (J : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hi)
  have hδ : 0 ≤ ℓ / (J : ℝ) := div_nonneg hℓ (Nat.cast_nonneg J)
  have hprod0 : 0 ≤ (i : ℝ) * (ℓ / (J : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg i) hδ
  have hprod1 := mul_le_mul_of_nonneg_right hiR hδ
  have hmul : (J : ℝ) * (ℓ / (J : ℝ)) = ℓ := by
    field_simp [ne_of_gt hJR] <;> ring
  have hdisp : |child x ℓ J i - x| ≤ ℓ / 2 - ℓ / J / 2 := by
    rw [abs_le]
    dsimp only [child]
    constructor <;> nlinarith
  have htri := abs_add_le (child x ℓ J i - x) x
  rw [sub_add_cancel] at htri
  linarith

private lemma boundary_tree_absorb {A r ℓ κ : ℝ}
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hκ : 1 ≤ κ) :
    A * (ℓ ^ 2 * κ + ℓ * (1 + r * κ)) ≤ (A * (2 + r)) * κ := by
  have hκ0 : 0 ≤ κ := by linarith
  have hℓsq : ℓ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hℓ (sub_nonneg.mpr hℓ1)]
  have hfirst : ℓ ^ 2 * κ ≤ κ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hℓsq hκ0
  have hsecond : ℓ * (1 + r * κ) ≤ 1 + r * κ :=
    mul_le_of_le_one_left (by positivity) hℓ1
  have hinner : ℓ ^ 2 * κ + ℓ * (1 + r * κ) ≤ (2 + r) * κ := by
    nlinarith
  calc
    A * (ℓ ^ 2 * κ + ℓ * (1 + r * κ)) ≤ A * ((2 + r) * κ) :=
      mul_le_mul_of_nonneg_left hinner hA
    _ = (A * (2 + r)) * κ := by ring

private lemma boundary_nodal_subset
    {M : Set S} {V σ τ : S → ℝ} (B : BdryChart M V σ τ)
    (x₀ : S) (ℓ ε' : ℝ) (hε' : 0 < ε') (hℓ : 0 < ℓ)
    (hR : ℓ / 2 ≤ B.R)
    (hcover : Metric.ball x₀ ε' ∩ M ⊆ B.Φ '' halfBox (ℓ / 2))
    (u : S → ℝ) :
    {x : S | x ∈ interior (M ∩ Metric.closedBall x₀ (ε' / 2)) ∧ u x = 0} ⊆
      B.Φ '' ({z : E2 | u (B.Φ z) = 0} ∩
        {z : E2 | |z 0| ≤ ℓ / 2 ∧ 0 < z 1 ∧ z 1 ≤ ℓ}) := by
  intro x hx
  have hxint : x ∈ interior M :=
    (interior_mono
      (inter_subset_left : M ∩ Metric.closedBall x₀ (ε' / 2) ⊆ M)) hx.1
  have hxMb : x ∈ M ∩ Metric.closedBall x₀ (ε' / 2) := interior_subset hx.1
  have hxball : x ∈ Metric.ball x₀ ε' := by
    change dist x x₀ < ε'
    have hdist : dist x x₀ ≤ ε' / 2 := hxMb.2
    linarith
  obtain ⟨z, hz, rfl⟩ := hcover ⟨hxball, hxMb.1⟩
  have hzR : z ∈ halfBox B.R :=
    ⟨⟨lt_of_lt_of_le hz.1.1 hR, lt_of_lt_of_le hz.1.2 hR⟩, hz.2⟩
  have hzpos : 0 < z 1 := by
    by_contra hnot
    have hzero : z 1 = 0 := le_antisymm (le_of_not_gt hnot) hz.2
    exact (B.onBoundary z hzR hzero).2 hxint
  refine ⟨z, ⟨hx.2, hz.1.1.le, hzpos, ?_⟩, rfl⟩
  have hztop : z 1 < ℓ / 2 :=
    lt_of_le_of_lt (le_abs_self (z 1)) hz.1.2
  linarith

/-- The length of the nodal set near a boundary point. -/
theorem boundary_length (M : Set S) (hM : IsC11Domain M) (V : S → ℝ)
    (hV : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ V M) (σ τ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    (hτ : ∃ L, LipschitzOnWith L τ (frontier M)) (x₀ : S) (hx₀ : x₀ ∈ frontier M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M V α σ τ ev u →
        nodalLength (S := S) (M ∩ Metric.closedBall x₀ ε) u ≤
          ENNReal.ofReal (C * (1 + Real.sqrt (max ev 0))) := by
  classical
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  obtain ⟨B, hΦ, hB⟩ :=
    exists_bdryChart M hM V hV σ τ hσ hσ0 hτ x₀ hx₀
  have hB' :
      ∀ ρ, 0 < ρ → ρ ≤ B.R →
        ∃ ε > 0, Metric.ball (B.Φ 0) ε ∩ M ⊆ B.Φ '' halfBox ρ := by
    simpa only [hΦ] using hB
  obtain ⟨Λ₀, hΛ₀, hLower⟩ :=
    eigenvalue_lower M hM V hV σ τ hσ hσ0 hτ
  let C₁ : ℝ := B.C₀ + Λ₀ * B.Lam
  have hLam0 : 0 ≤ B.Lam := B.lam_pos.le.trans B.lam_le
  have hC₁ : 0 < C₁ := by
    dsimp only [C₁]
    exact add_pos_of_pos_of_nonneg B.C₀_pos (mul_nonneg hΛ₀ hLam0)
  obtain ⟨r₁, C_r, hr₁, hC_r, hRoot⟩ :=
    root_index M hM V hV σ τ hσ hσ0 hτ B hB' C₁ hC₁
  obtain ⟨ℓa, N₀, J, hℓa, hN₀, hJ, hAlternative⟩ :=
    YauNodal.Boundary.HalfModel.index_alternative B.lam_pos B.lam_le
      (C₀ := C₁) (R := B.R) hC₁ B.R_pos
  obtain ⟨ℓb, A, hℓb, hA, hLayer⟩ :=
    layer_length M hM V hV σ τ hσ hσ0 hτ B hB' C₁ hC₁ J hJ
  obtain ⟨A', hA', hTree⟩ :=
    YauNodal.Boundary.tree_sum J hJ N₀ hN₀ A hA
  let ℓm : ℝ :=
    min ℓa (min (ℓb / 2) (min (r₁ / 4) (min (B.R / 4) 1)))
  have hBR : 0 < B.R := B.R_pos
  have hℓm : 0 < ℓm := by
    dsimp only [ℓm]
    positivity
  have hbounds :
      ℓm ≤ ℓa ∧ ℓm ≤ ℓb / 2 ∧ ℓm ≤ r₁ / 4 ∧ ℓm ≤ B.R / 4 ∧ ℓm ≤ 1 := by
    have hself :
        ℓm ≤ min ℓa (min (ℓb / 2) (min (r₁ / 4) (min (B.R / 4) 1))) :=
      le_rfl
    simpa only [le_min_iff] using hself
  rcases hbounds with ⟨hℓma, hℓmb, hℓmr, hℓmR, hℓm1⟩
  have hℓmR2 : ℓm / 2 ≤ B.R := by linarith
  obtain ⟨ε', hε', hcover⟩ := hB (ℓm / 2) (by positivity) hℓmR2
  let C : ℝ := A' * (2 + C_r)
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, ε' / 2, hC, by positivity, ?_⟩
  intro ev α u hα hu
  let κ : ℝ := 1 + Real.sqrt (max ev 0)
  have hκ : 1 ≤ κ := by
    dsimp only [κ]
    linarith [Real.sqrt_nonneg (max ev 0)]
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨m, hmk, hmW⟩ :=
    exists_halfModel B Λ₀ hΛ₀ ev α u hα hu (hLower ev α u hα hu)
  obtain ⟨hHeight, hGrowth⟩ := hRoot ev α u hα hu m hmk hmW
  let ν : OuterMeasure E2 :=
    OuterMeasure.comap B.Φ (μH[1] : Measure S).toOuterMeasure
  let Z : Set E2 := {z | u (B.Φ z) = 0}
  have hmono :
      ∀ x₁ ℓ N N', m.IndexLE x₁ ℓ N → N ≤ N' → m.IndexLE x₁ ℓ N' := by
    intro x₁ ℓ N N' hidx hNN' x s r hx hs hsℓ hr hrℓ
    exact (hidx x s r hx hs hsℓ hr hrℓ).trans hNN'
  have hheights :
      ∀ x₁ ℓ, |x₁| + ℓ / 2 ≤ ℓm → 0 < ℓ → ℓ ≤ ℓm →
        ∀ x s r, |x - x₁| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ →
          0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r := by
    intro x₁ ℓ hgood hℓ hℓ_le x s r hx hs hsℓ hr hrℓ
    have htri : |x| ≤ |x - x₁| + |x₁| := by
      simpa only [sub_add_cancel] using abs_add_le (x - x₁) x₁
    exact hHeight x s r (by linarith) hs (by linarith) hr (by linarith)
  have hstep :
      ∀ x₁ ℓ N, |x₁| + ℓ / 2 ≤ ℓm → 0 < ℓ → ℓ ≤ ℓm → 0 ≤ N →
        m.IndexLE x₁ ℓ N →
        (∀ i < J,
          (|child x₁ ℓ J i| + ℓ / J / 2 ≤ ℓm) ∧
            m.IndexLE (child x₁ ℓ J i) (ℓ / J) N) ∧
        ν (Z ∩ {z | |z 0 - x₁| ≤ ℓ / 2 ∧ ℓ / J ≤ z 1 ∧ z 1 ≤ ℓ}) ≤
          ENNReal.ofReal (A * (ℓ ^ 2 * κ + ℓ * (1 + N))) ∧
        ((N₀ < N ∧ ∃ i < J,
            m.IndexLE (child x₁ ℓ J i) (ℓ / J) (N / 2)) ∨
          ∃ i < J,
            Z ∩ {z | |z 0 - child x₁ ℓ J i| ≤ ℓ / J / 2 ∧
              0 < z 1 ∧ z 1 ≤ ℓ / J} = ∅) := by
    intro x₁ ℓ N hgood hℓ hℓ_le hN hIdx
    have hh := hheights x₁ ℓ hgood hℓ hℓ_le
    have hx₁R : |x₁| ≤ B.R / 2 := by linarith
    have hℓa' : ℓ ≤ ℓa := hℓ_le.trans hℓma
    obtain ⟨hparts, halt⟩ :=
      hAlternative m x₁ ℓ N hℓ hℓa' hx₁R hN hh hIdx
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact ⟨(boundary_child_extent x₁ ℓ J i hℓ.le hJ hi).trans hgood,
        hparts i hi⟩
    · have hx₁b : |x₁| ≤ ℓb := by linarith
      have hℓb' : ℓ ≤ ℓb := by linarith
      change μH[1] (B.Φ '' {z : E2 |
        u (B.Φ z) = 0 ∧ |z 0 - x₁| ≤ ℓ / 2 ∧ ℓ / J ≤ z 1 ∧ z 1 ≤ ℓ}) ≤
          ENNReal.ofReal (A * (ℓ ^ 2 * κ + ℓ * (1 + N)))
      exact hLayer ev α u hα hu m hmk hmW x₁ ℓ N hx₁b hℓ hℓb' hN hh hIdx
    · rcases halt with hdrop | ⟨i, hi, hno⟩
      · exact Or.inl hdrop
      · refine Or.inr ⟨i, hi, ?_⟩
        ext z
        constructor
        · intro hz
          have hz0 : u (B.Φ z) = 0 := hz.1
          have hw : m.W z = 0 := by
            calc
              m.W z = B.θ z * u (B.Φ z) := congrFun hmW z
              _ = 0 := by rw [hz0, mul_zero]
          exact (hno z hz.2.1 hz.2.2.1 hz.2.2.2 hw).elim
        · intro hz
          exact False.elim hz
  have hrootIdx : m.IndexLE 0 ℓm (C_r * κ) := by
    intro x s r hx hs hsℓ hr hrℓ
    have hx' : |x| ≤ ℓm / 2 := by
      simpa only [sub_zero] using hx
    apply hGrowth x s r ?_ hs ?_ hr ?_
    · linarith
    · linarith
    · linarith
  have hsum :=
    hTree ν Z κ ℓm (fun x ℓ N => m.IndexLE x ℓ N)
      (fun x ℓ => |x| + ℓ / 2 ≤ ℓm) hκ0 hmono hstep
      0 ℓm (C_r * κ)
      (by
        simp only [abs_zero, zero_add]
        linarith)
      hℓm le_rfl (mul_nonneg hC_r.le hκ0) hrootIdx
  change μH[1] (B.Φ '' (Z ∩
      {z : E2 | |z 0 - 0| ≤ ℓm / 2 ∧ 0 < z 1 ∧ z 1 ≤ ℓm})) ≤
    ENNReal.ofReal (A' * (ℓm ^ 2 * κ + ℓm * (1 + C_r * κ))) at hsum
  simp only [sub_zero] at hsum
  have hchart :
      μH[1] (B.Φ '' (Z ∩
        {z : E2 | |z 0| ≤ ℓm / 2 ∧ 0 < z 1 ∧ z 1 ≤ ℓm})) ≤
        ENNReal.ofReal (C * κ) := by
    exact hsum.trans (ENNReal.ofReal_le_ofReal
      (boundary_tree_absorb hA'.le hC_r.le hℓm.le hℓm1 hκ))
  change μH[1] {x : S |
      x ∈ interior (M ∩ Metric.closedBall x₀ (ε' / 2)) ∧ u x = 0} ≤
    ENNReal.ofReal (C * κ)
  exact (measure_mono
    (boundary_nodal_subset B x₀ ℓm ε' hε' hℓm hℓmR2 hcover u)).trans hchart

end YauNodal.Surface
