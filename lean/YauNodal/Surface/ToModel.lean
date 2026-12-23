-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.ChartDefs

/-!
# An eigenfunction in straightened coordinates is a planar model
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]
open YauNodal.Boundary (HalfModel)

/-- The planar model of an eigenfunction in the coordinates `B`, when `ev ≥ -Λ₀`. -/
theorem exists_halfModel {M : Set S} {V σ τ : S → ℝ} (B : BdryChart M V σ τ) (Λ₀ : ℝ) (hΛ : 0 ≤ Λ₀)
    (ev : ℝ) (α : S → ENNReal) (u : S → ℝ) (hα : ConstOnBoundaryComponents M α)
    (hu : IsEigenfunction M V α σ τ ev u) (hev : -Λ₀ ≤ ev) :
    ∃ m : HalfModel B.R B.lam B.Lam (B.C₀ + Λ₀ * B.Lam),
      m.k = Real.sqrt (max ev 0) ∧ m.W = fun z => B.θ z * u (B.Φ z) := by
  obtain ⟨G, hcontW, hcontG, hgradW, hgradWb, hdiffG, heqn, hbc⟩ := B.model ev α u hα hu
  let k : ℝ := Real.sqrt (max ev 0)
  have hk_sq : k ^ 2 = max ev 0 := Real.sq_sqrt (le_max_right ev 0)
  have hLam_nonneg : 0 ≤ B.Lam := le_trans (le_of_lt B.lam_pos) B.lam_le
  have hC₀_le : B.C₀ ≤ B.C₀ + Λ₀ * B.Lam := le_add_of_nonneg_right (mul_nonneg hΛ hLam_nonneg)
  have hbox : box B.R ∩ {z | 0 ≤ z 1} = halfBox B.R := by
    ext z
    rfl
  have h_ev_sub : |ev - k ^ 2| ≤ Λ₀ := by
    rw [hk_sq, abs_le]
    constructor
    · have hmax : max ev 0 ≤ ev + Λ₀ := max_le (by linarith) (by linarith)
      linarith
    · have hle : ev ≤ max ev 0 := le_max_left ev 0
      linarith
  have hbc' : ∃ (dir : Prop) (α' : ℝ), 0 ≤ α' ∧
      (dir → ∀ x, |x| < B.R → B.θ ![x, 0] * u (B.Φ ![x, 0]) = 0) ∧
      (¬dir → ∀ x, |x| < B.R → ((B.a ![x, 0]).mulVec (G ![x, 0])) 1 =
        α' * B.b x * (B.θ ![x, 0] * u (B.Φ ![x, 0]))) := by
    rcases hbc with hdir | ⟨A, hA0, hrob⟩
    · refine ⟨True, 0, le_rfl, fun _ x hx => ?_, fun h => (h trivial).elim⟩
      rw [hdir x hx, mul_zero]
    · exact ⟨False, A, hA0, fun h => h.elim, fun _ => hrob⟩
  obtain ⟨dir, α', hα', hdir', hrob'⟩ := hbc'
  exact ⟨{
    a := B.a
    d := B.d
    c := fun z => B.q z - (ev - k ^ 2) * B.d z
    b := B.b
    W := fun z => B.θ z * u (B.Φ z)
    G := G
    k := k
    α := α'
    dir := dir
    symm := fun z hz hz1 => B.symm z ⟨hz, hz1⟩
    lower := fun z hz hz1 ξ => B.lower z ⟨hz, hz1⟩ ξ
    upper := fun z hz hz1 ξ => B.upper z ⟨hz, hz1⟩ ξ
    d_lower := fun z hz hz1 => B.d_lower z ⟨hz, hz1⟩
    d_upper := fun z hz hz1 => B.d_upper z ⟨hz, hz1⟩
    block := fun z hz hz1 => B.block z ⟨hz, le_of_eq hz1.symm⟩ hz1
    cont_a := fun i j => by rw [hbox]; exact B.cont_a i j
    cont_d := by rw [hbox]; exact B.cont_d
    diff_a := fun z hz hz1 i j => B.diff_a z ⟨hz, le_of_lt hz1⟩ hz1 i j
    diff_d := fun z hz hz1 => B.diff_d z ⟨hz, le_of_lt hz1⟩ hz1
    bound_da := fun z hz hz1 i j l =>
      le_trans (B.bound_da z ⟨hz, le_of_lt hz1⟩ hz1 i j l) hC₀_le
    bound_dd := fun z hz hz1 l =>
      le_trans (B.bound_dd z ⟨hz, le_of_lt hz1⟩ hz1 l) hC₀_le
    cont_W := by rw [hbox]; exact hcontW
    cont_G := by rw [hbox]; exact hcontG
    grad_W := fun z hz hz1 => hgradW z ⟨hz, le_of_lt hz1⟩ hz1
    grad_W_boundary := hgradWb
    diff_G := fun z hz hz1 => hdiffG z ⟨hz, le_of_lt hz1⟩ hz1
    eqn := fun z hz hz1 => by
      have h := heqn z ⟨hz, le_of_lt hz1⟩ hz1
      have h' : dvg2 (fun z => (B.a z).mulVec (G z)) z =
          B.q z * (B.θ z * u (B.Φ z)) - ev * B.d z * (B.θ z * u (B.Φ z)) := by linarith
      rw [h']
      ring
    bound_c := fun z hz hz1 => by
      have hz_half : z ∈ halfBox B.R := ⟨hz, le_of_lt hz1⟩
      have hq : |B.q z| ≤ B.C₀ := B.bound_q z hz_half
      have hd_abs : |B.d z| ≤ B.Lam := by
        rw [abs_of_nonneg (le_trans (le_of_lt B.lam_pos) (B.d_lower z hz_half))]
        exact B.d_upper z hz_half
      have hmul : |(ev - k ^ 2) * B.d z| ≤ Λ₀ * B.Lam := by
        rw [abs_mul]
        exact mul_le_mul h_ev_sub hd_abs (abs_nonneg _) hΛ
      calc
        |B.q z - (ev - k ^ 2) * B.d z|
            ≤ |B.q z| + |(ev - k ^ 2) * B.d z| := abs_sub _ _
        _ ≤ B.C₀ + Λ₀ * B.Lam := add_le_add hq hmul
    k_nonneg := Real.sqrt_nonneg _
    α_nonneg := hα'
    b_lower := B.b_lower
    b_upper := B.b_upper
    b_lip := fun x x' hx hx' =>
      le_trans (B.b_lip x x' hx hx') (mul_le_mul_of_nonneg_right hC₀_le (abs_nonneg _))
    dirichlet := hdir'
    robin := hrob'
  }, rfl, rfl⟩

end YauNodal.Surface
