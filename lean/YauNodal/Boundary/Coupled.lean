-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.OneCenter
public import YauNodal.Boundary.Slope

/-!
# The two uses of the identities: a boundary condition on the plane, and small Cauchy data
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary

/-- Reflection of a point in the plane `s = 0`. -/
def mir (p : E3) : E3 := ![p 0, p 1, -p 2]

/-- Conjugation of a matrix with the reflection in the plane `s = 0`. -/
def mirM (B : Mat3) : Mat3 :=
  Matrix.diagonal ![1, 1, -1] * B * Matrix.diagonal ![1, 1, -1]

/-- The boundary condition on the plane `s = 0`: Dirichlet, or `(A ∇v)₃ = α b v` with `α ≥ 0` and
a positive Lipschitz weight `b`. The matrix is block diagonal on the plane. -/
structure BoundaryCondition {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀)
    (α : ℝ) (b : (Fin 2 → ℝ) → ℝ) (dir : Prop) : Prop where
  block : ∀ z, onPlane 0 z ∈ U → ∀ j : Fin 2,
    S.A (onPlane 0 z) 2 (Fin.castSucc j) = 0 ∧ S.A (onPlane 0 z) (Fin.castSucc j) 2 = 0
  tangential : ∀ z, onPlane 0 z ∈ U → HasFDerivAt (fun z => S.v (onPlane 0 z))
    (∑ j : Fin 2, S.g (onPlane 0 z) (Fin.castSucc j) •
      (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ)) z
  alpha_nonneg : 0 ≤ α
  weight_lower : ∀ z, onPlane 0 z ∈ U → lam ≤ b z
  weight_upper : ∀ z, onPlane 0 z ∈ U → b z ≤ Lam
  weight_lip : ∀ z z', onPlane 0 z ∈ U → onPlane 0 z' ∈ U → |b z - b z'| ≤ C₀ * ‖z - z'‖
  dirichlet : dir → ∀ z, onPlane 0 z ∈ U → S.v (onPlane 0 z) = 0
  robin : ¬dir → ∀ z, onPlane 0 z ∈ U → S.P (onPlane 0 z) 2 = α * b z * S.v (onPlane 0 z)

/-- The height for a center `p` with `p₃ ≥ 0`: the sum over `p` and its mirror image. -/
def OneSided.hh {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀) (Ap : Mat3) (p : E3)
    (r : ℝ) : ℝ :=
  S.H Ap p r + S.H (mirM Ap) (mir p) r

/-! ### Part 1: Reflection matrix and symmetries on the plane -/

private abbrev J : Mat3 := Matrix.diagonal ![1, 1, -1]

private lemma J_mul_J : J * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_three]

private lemma J_mulVec_zero (u : E3) : (J *ᵥ u) 0 = u 0 := by
  simp [J, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_three]

private lemma J_mulVec_one (u : E3) : (J *ᵥ u) 1 = u 1 := by
  simp [J, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_three]

private lemma J_mulVec_two (u : E3) : (J *ᵥ u) 2 = -u 2 := by
  simp [J, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_three]

private lemma mir_eq_mulVec (p : E3) : mir p = J *ᵥ p := by
  ext i
  fin_cases i
  · simp [mir, J_mulVec_zero]
  · simp [mir, J_mulVec_one]
  · simp [mir, J_mulVec_two]

private lemma J_mulVec_onPlane (z : Fin 2 → ℝ) : J *ᵥ onPlane 0 z = onPlane 0 z := by
  ext i
  fin_cases i
  · simp [onPlane, J_mulVec_zero]
  · simp [onPlane, J_mulVec_one]
  · simp [onPlane, J_mulVec_two]

private lemma dotProduct_J_mulVec (u v : E3) : (J *ᵥ u) ⬝ᵥ (J *ᵥ v) = u ⬝ᵥ v := by
  simp [dotProduct, J_mulVec_zero, J_mulVec_one, J_mulVec_two, Fin.sum_univ_three]

private lemma mirM_inv (Ap : Mat3) (hAp : Ap * Ap⁻¹ = 1) : (mirM Ap)⁻¹ = mirM Ap⁻¹ := by
  apply Matrix.inv_eq_right_inv
  calc
    mirM Ap * mirM Ap⁻¹ = J * Ap * (J * J) * Ap⁻¹ * J := by
      simp only [mirM, Matrix.mul_assoc]
    _ = J * (Ap * Ap⁻¹) * J := by
      rw [J_mul_J, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hAp, Matrix.mul_one, J_mul_J]

private lemma onPlane_symmetries {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀)
    {α : ℝ} {b : (Fin 2 → ℝ) → ℝ} {dir : Prop} (hbc : BoundaryCondition S α b dir)
    (p : E3) (Ap : Mat3) (hAp : Ap * Ap⁻¹ = 1) (r r₁ : ℝ) (hr : 0 < r) (hr₁ : r < r₁)
    (hU : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U) :
    (∀ z, zz (mirM Ap)⁻¹ (mir p) (onPlane 0 z) = J *ᵥ zz Ap⁻¹ p (onPlane 0 z)) ∧
    (∀ z, rho (mirM Ap)⁻¹ (mir p) (onPlane 0 z) = rho Ap⁻¹ p (onPlane 0 z)) ∧
    (∀ z, wt (mirM Ap)⁻¹ (mir p) r (onPlane 0 z) = wt Ap⁻¹ p r (onPlane 0 z)) ∧
    (∀ z, onPlane 0 z ∈ U →
      S.A (onPlane 0 z) *ᵥ zz (mirM Ap)⁻¹ (mir p) (onPlane 0 z) =
        J *ᵥ (S.A (onPlane 0 z) *ᵥ zz Ap⁻¹ p (onPlane 0 z)) ∧
      S.gam (mirM Ap) (mir p) (onPlane 0 z) = S.gam Ap p (onPlane 0 z) ∧
      S.X (mirM Ap) (mir p) (onPlane 0 z) = J *ᵥ S.X Ap p (onPlane 0 z)) ∧
    (∀ z, onPlane 0 z ∉ U → wt Ap⁻¹ p r (onPlane 0 z) = 0) := by
  have hsub : ∀ z, onPlane 0 z - mir p = J *ᵥ (onPlane 0 z - p) := fun z => by
    rw [Matrix.mulVec_sub, J_mulVec_onPlane, mir_eq_mulVec]
  have hzz : ∀ z, zz (mirM Ap)⁻¹ (mir p) (onPlane 0 z) = J *ᵥ zz Ap⁻¹ p (onPlane 0 z) := fun z => by
    rw [zz, zz, mirM_inv Ap hAp, hsub]
    dsimp only [mirM]
    calc
      (J * Ap⁻¹ * J) *ᵥ (J *ᵥ (onPlane 0 z - p))
          = (J * Ap⁻¹ * (J * J)) *ᵥ (onPlane 0 z - p) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (J * Ap⁻¹) *ᵥ (onPlane 0 z - p) := by rw [J_mul_J, Matrix.mul_one]
      _ = J *ᵥ (Ap⁻¹ *ᵥ (onPlane 0 z - p)) := by rw [Matrix.mulVec_mulVec]
  have hrho : ∀ z, rho (mirM Ap)⁻¹ (mir p) (onPlane 0 z) = rho Ap⁻¹ p (onPlane 0 z) := fun z => by
    change (onPlane 0 z - mir p) ⬝ᵥ zz (mirM Ap)⁻¹ (mir p) (onPlane 0 z) =
      (onPlane 0 z - p) ⬝ᵥ zz Ap⁻¹ p (onPlane 0 z)
    rw [hsub, hzz, dotProduct_J_mulVec]
  have hwt : ∀ z, wt (mirM Ap)⁻¹ (mir p) r (onPlane 0 z) = wt Ap⁻¹ p r (onPlane 0 z) := fun z => by
    simp only [wt, hrho]
  have hAJ : ∀ z, onPlane 0 z ∈ U → ∀ v : E3,
      S.A (onPlane 0 z) *ᵥ (J *ᵥ v) = J *ᵥ (S.A (onPlane 0 z) *ᵥ v) := fun z hz v => by
    have h20 : S.A (onPlane 0 z) 2 0 = 0 := (hbc.block z hz 0).1
    have h02 : S.A (onPlane 0 z) 0 2 = 0 := (hbc.block z hz 0).2
    have h21 : S.A (onPlane 0 z) 2 1 = 0 := (hbc.block z hz 1).1
    have h12 : S.A (onPlane 0 z) 1 2 = 0 := (hbc.block z hz 1).2
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, J_mulVec_zero, J_mulVec_one, J_mulVec_two,
        Fin.sum_univ_three, h20, h02, h21, h12]
  have hU_sym : ∀ z, onPlane 0 z ∈ U →
      S.A (onPlane 0 z) *ᵥ zz (mirM Ap)⁻¹ (mir p) (onPlane 0 z) =
        J *ᵥ (S.A (onPlane 0 z) *ᵥ zz Ap⁻¹ p (onPlane 0 z)) ∧
      S.gam (mirM Ap) (mir p) (onPlane 0 z) = S.gam Ap p (onPlane 0 z) ∧
      S.X (mirM Ap) (mir p) (onPlane 0 z) = J *ᵥ S.X Ap p (onPlane 0 z) := fun z hz => by
    have hAZ : S.A (onPlane 0 z) *ᵥ zz (mirM Ap)⁻¹ (mir p) (onPlane 0 z) =
        J *ᵥ (S.A (onPlane 0 z) *ᵥ zz Ap⁻¹ p (onPlane 0 z)) := by
      rw [hzz, hAJ z hz]
    have hgam : S.gam (mirM Ap) (mir p) (onPlane 0 z) = S.gam Ap p (onPlane 0 z) := by
      rw [OneSided.gam, OneSided.gam, hAZ, hzz, hrho, dotProduct_J_mulVec]
    have hX : S.X (mirM Ap) (mir p) (onPlane 0 z) = J *ᵥ S.X Ap p (onPlane 0 z) := by
      rw [OneSided.X, OneSided.X, hgam, hAZ, Matrix.mulVec_smul]
    exact ⟨hAZ, hgam, hX⟩
  have hwt0 : ∀ z, onPlane 0 z ∉ U → wt Ap⁻¹ p r (onPlane 0 z) = 0 := fun z hz => by
    apply max_eq_right
    by_contra hpos
    push_neg at hpos
    have hle : rho Ap⁻¹ p (onPlane 0 z) ≤ r₁ ^ 2 := by nlinarith
    exact hz (hU (onPlane 0 z) hle (by simp [onPlane]))
  exact ⟨hzz, hrho, hwt, hU_sym, hwt0⟩

/-! ### Part 2: `bH` cancellation and `bE` doubling -/

private lemma bH_bE_sum {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀)
    {α : ℝ} {b : (Fin 2 → ℝ) → ℝ} {dir : Prop} (hbc : BoundaryCondition S α b dir)
    (p : E3) (Ap : Mat3) (hAp : Ap * Ap⁻¹ = 1) (r r₁ : ℝ) (hr : 0 < r) (hr₁ : r < r₁)
    (hU : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U) :
    S.bH Ap p r + S.bH (mirM Ap) (mir p) r = 0 ∧
    S.bE Ap p r + S.bE (mirM Ap) (mir p) r = 2 * S.bE Ap p r := by
  obtain ⟨_, _, hwt, hUsym, hwt0⟩ := onPlane_symmetries S hbc p Ap hAp r r₁ hr hr₁ hU
  have hbH : S.bH (mirM Ap) (mir p) r = -S.bH Ap p r := by
    simp only [OneSided.bH, ← integral_neg]
    congr 1
    ext z
    rw [hwt z]
    by_cases hz : onPlane 0 z ∈ U
    · rw [(hUsym z hz).1, J_mulVec_two]
      ring
    · rw [hwt0 z hz]
      ring
  have hbE : S.bE (mirM Ap) (mir p) r = S.bE Ap p r := by
    simp only [OneSided.bE]
    congr 1
    ext z
    rw [hwt z]
  exact ⟨by linarith, by linarith⟩

/-! ### Helper for `Xi 2 + Xi* 2` on the plane -/

private lemma Xi_add_mir_two {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀)
    {α : ℝ} {b : (Fin 2 → ℝ) → ℝ} {dir : Prop} (hbc : BoundaryCondition S α b dir)
    (p : E3) (Ap : Mat3) (hAp : Ap * Ap⁻¹ = 1) (r r₁ : ℝ) (hr : 0 < r) (hr₁ : r < r₁)
    (hU : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U)
    (z : Fin 2 → ℝ) (hz : onPlane 0 z ∈ U) :
    S.Xi Ap p (onPlane 0 z) 2 + S.Xi (mirM Ap) (mir p) (onPlane 0 z) 2 =
      -4 * S.P (onPlane 0 z) 2 *
        (S.X Ap p (onPlane 0 z) 0 * S.g (onPlane 0 z) 0 +
         S.X Ap p (onPlane 0 z) 1 * S.g (onPlane 0 z) 1) := by
  obtain ⟨_, _, _, hUsym, _⟩ := onPlane_symmetries S hbc p Ap hAp r r₁ hr hr₁ hU
  have hX := (hUsym z hz).2.2
  simp only [OneSided.Xi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hX,
    J_mulVec_two, dotProduct, Fin.sum_univ_three, J_mulVec_zero, J_mulVec_one]
  ring

/-! ### Part 3: Dirichlet case -/

private lemma continuous_onPlane (s : ℝ) : Continuous (onPlane s) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const

private lemma dirichlet_case {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀)
    {α : ℝ} {b : (Fin 2 → ℝ) → ℝ} {dir : Prop} (hbc : BoundaryCondition S α b dir)
    (hdir : dir) (p : E3) (Ap : Mat3) (hAp : Ap * Ap⁻¹ = 1) (r r₁ : ℝ)
    (hr : 0 < r) (hr₁ : r < r₁) (hU : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U) :
    S.bE Ap p r + S.bE (mirM Ap) (mir p) r = 0 ∧
    S.bD Ap p r + S.bD (mirM Ap) (mir p) r = 0 := by
  obtain ⟨_, _, hwt, _, hwt0⟩ := onPlane_symmetries S hbc p Ap hAp r r₁ hr hr₁ hU
  have hbE0 : S.bE Ap p r = 0 := by
    simp only [OneSided.bE]
    have hzero : (fun z : Fin 2 → ℝ =>
        wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * S.v (onPlane 0 z) * S.P (onPlane 0 z) 2) =
        fun _ => 0 := by
      ext z
      by_cases hz : onPlane 0 z ∈ U
      · simp [hbc.dirichlet hdir z hz]
      · simp [hwt0 z hz]
    rw [hzero, integral_zero]
  have hbEsum : S.bE Ap p r + S.bE (mirM Ap) (mir p) r = 0 := by
    rw [(bH_bE_sum S hbc p Ap hAp r r₁ hr hr₁ hU).2, hbE0, mul_zero]
  have hO : IsOpen {z : Fin 2 → ℝ | onPlane 0 z ∈ U} :=
    S.isOpen.preimage (continuous_onPlane 0)
  have hg0 : ∀ z, onPlane 0 z ∈ U → ∀ j : Fin 2, S.g (onPlane 0 z) (Fin.castSucc j) = 0 := by
    intro z hz j
    have hev : (fun z' => S.v (onPlane 0 z')) =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
      filter_upwards [hO.mem_nhds hz] with z' hz'
      exact hbc.dirichlet hdir z' hz'
    have hconst : HasFDerivAt (fun _ : Fin 2 → ℝ => (0 : ℝ)) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) z :=
      hasFDerivAt_const (0 : ℝ) z
    have h0 : HasFDerivAt (fun z' => S.v (onPlane 0 z')) 0 z :=
      hconst.congr_of_eventuallyEq hev
    have huniq := (hbc.tangential z hz).unique h0
    have heval := congr_arg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ))) huniq
    fin_cases j <;> simp [Fin.sum_univ_two] at heval <;> exact heval
  have hbD : S.bD (mirM Ap) (mir p) r = -S.bD Ap p r := by
    simp only [OneSided.bD, ← integral_neg]
    congr 1
    ext z
    rw [hwt z]
    by_cases hz : onPlane 0 z ∈ U
    · have hsum := Xi_add_mir_two S hbc p Ap hAp r r₁ hr hr₁ hU z hz
      have h0 : S.g (onPlane 0 z) 0 = 0 := hg0 z hz 0
      have h1 : S.g (onPlane 0 z) 1 = 0 := hg0 z hz 1
      rw [h0, h1] at hsum
      have hXi : S.Xi (mirM Ap) (mir p) (onPlane 0 z) 2 = -S.Xi Ap p (onPlane 0 z) 2 := by
        linarith
      rw [hXi]
      ring
    · rw [hwt0 z hz]
      ring
  exact ⟨hbEsum, by linarith⟩

/-! ### Analytic, topological, and calculus helpers for Parts 4 and 5 -/

private lemma dotProduct_mulVec_comm {M : Mat3} (hM : Mᵀ = M) (u v : E3) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  have h : ∀ i j, M i j = M j i := fun i j => by
    have := congr_fun (congr_fun hM j) i
    simpa [Matrix.transpose_apply] using this
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [h 0 1, h 0 2, h 1 2]
  ring

private lemma continuous_zz (M : Mat3) (p : E3) : Continuous (zz M p) := by
  refine continuous_pi fun i => ?_
  simp only [zz, Matrix.mulVec, dotProduct, Pi.sub_apply, Fin.sum_univ_three]
  exact ((continuous_const.mul ((continuous_apply 0).sub continuous_const)).add
    (continuous_const.mul ((continuous_apply 1).sub continuous_const))).add
    (continuous_const.mul ((continuous_apply 2).sub continuous_const))

private lemma continuous_rho (M : Mat3) (p : E3) : Continuous (rho M p) := by
  change Continuous fun y => (y - p) ⬝ᵥ zz M p y
  simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three]
  have hzz := continuous_zz M p
  exact ((((continuous_apply 0).sub continuous_const).mul ((continuous_apply 0).comp hzz)).add
    (((continuous_apply 1).sub continuous_const).mul ((continuous_apply 1).comp hzz))).add
    (((continuous_apply 2).sub continuous_const).mul ((continuous_apply 2).comp hzz))

private lemma isCompact_rho_le (M : Mat3) (p : E3) (K R : ℝ) (hK : 0 < K)
    (hrho : ∀ y, ‖y - p‖ ^ 2 ≤ K * rho M p y) :
    IsCompact {z : Fin 2 → ℝ | rho M p (onPlane 0 z) ≤ R} := by
  let B : ℝ := max 0 (K * R) + 1
  have hB0 : 0 < B := by positivity
  have hclosed : IsClosed {z : Fin 2 → ℝ | rho M p (onPlane 0 z) ≤ R} :=
    isClosed_le ((continuous_rho M p).comp (continuous_onPlane 0)) continuous_const
  have hsub : {z : Fin 2 → ℝ | rho M p (onPlane 0 z) ≤ R} ⊆ Metric.closedBall 0 (B + ‖p‖) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖onPlane 0 z - p‖ ^ 2 ≤ K * R :=
      (hrho (onPlane 0 z)).trans (mul_le_mul_of_nonneg_left hz hK.le)
    have h2 : K * R ≤ B ^ 2 := by
      have hm : K * R ≤ max 0 (K * R) := le_max_right _ _
      have hm0 : 0 ≤ max 0 (K * R) := le_max_left _ _
      dsimp only [B]
      nlinarith
    have h3 : ‖onPlane 0 z - p‖ ≤ B := by nlinarith [norm_nonneg (onPlane 0 z - p)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hj1 : ‖(onPlane 0 z - p) (Fin.castSucc j)‖ ≤ B :=
      (norm_le_pi_norm (onPlane 0 z - p) (Fin.castSucc j)).trans h3
    have hj2 : ‖p (Fin.castSucc j)‖ ≤ ‖p‖ := norm_le_pi_norm p (Fin.castSucc j)
    have hcoord : onPlane 0 z (Fin.castSucc j) = z j := by fin_cases j <;> rfl
    rw [Pi.sub_apply, hcoord, Real.norm_eq_abs] at hj1
    rw [Real.norm_eq_abs] at hj2 ⊢
    linarith [abs_sub_abs_le_abs_sub (z j) (p (Fin.castSucc j))]
  exact (isCompact_closedBall (0 : Fin 2 → ℝ) (B + ‖p‖)).of_isClosed_subset hclosed hsub

private lemma continuous_wt_pow_mul {U : Set E3} (hU_open : IsOpen U)
    (M : Mat3) (p : E3) (r r₁ : ℝ) (hr : 0 < r) (hr₁ : r < r₁)
    (hU : ∀ y, rho M p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U)
    (k : ℕ) (f : (Fin 2 → ℝ) → ℝ) (hf : ContinuousOn f {z | onPlane 0 z ∈ U}) :
    Continuous (fun z : Fin 2 → ℝ => wt M p r (onPlane 0 z) ^ (k + 1) * f z) := by
  have hO : IsOpen {z : Fin 2 → ℝ | onPlane 0 z ∈ U} := hU_open.preimage (continuous_onPlane 0)
  have hrho_c : Continuous (fun z : Fin 2 → ℝ => rho M p (onPlane 0 z)) :=
    (continuous_rho M p).comp (continuous_onPlane 0)
  have hwt_c : Continuous (fun z : Fin 2 → ℝ => wt M p r (onPlane 0 z)) :=
    (continuous_const.sub hrho_c).max continuous_const
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hlt : rho M p (onPlane 0 z) < r₁ ^ 2
  · have hzU : onPlane 0 z ∈ U := hU (onPlane 0 z) hlt.le (by simp [onPlane])
    have hf_at : ContinuousAt f z := (hf z hzU).continuousAt (hO.mem_nhds hzU)
    exact (hwt_c.pow (k + 1)).continuousAt.mul hf_at
  · push_neg at hlt
    have hgt : r ^ 2 < rho M p (onPlane 0 z) := by nlinarith
    have hopen : IsOpen {z' : Fin 2 → ℝ | r ^ 2 < rho M p (onPlane 0 z')} :=
      isOpen_lt continuous_const hrho_c
    have hev : (fun _ : Fin 2 → ℝ => (0 : ℝ)) =ᶠ[nhds z]
        (fun z' => wt M p r (onPlane 0 z') ^ (k + 1) * f z') := by
      filter_upwards [hopen.mem_nhds hgt] with z' hz'
      have hw0 : wt M p r (onPlane 0 z') = 0 := max_eq_right (by linarith)
      simp [hw0]
    exact (continuousAt_const : ContinuousAt (fun _ : Fin 2 → ℝ => (0 : ℝ)) z).congr hev

private lemma integrable_wt_pow_mul {U : Set E3} (hU_open : IsOpen U)
    (M : Mat3) (p : E3) (K r r₁ : ℝ) (hK : 0 < K) (hr : 0 < r) (hr₁ : r < r₁)
    (hrho : ∀ y, ‖y - p‖ ^ 2 ≤ K * rho M p y)
    (hU : ∀ y, rho M p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U)
    (k : ℕ) (f : (Fin 2 → ℝ) → ℝ) (hf : ContinuousOn f {z | onPlane 0 z ∈ U}) :
    Integrable (fun z : Fin 2 → ℝ => wt M p r (onPlane 0 z) ^ (k + 1) * f z) := by
  have hc := continuous_wt_pow_mul hU_open M p r r₁ hr hr₁ hU k f hf
  have hKcomp : IsCompact {z : Fin 2 → ℝ | rho M p (onPlane 0 z) ≤ r ^ 2} :=
    isCompact_rho_le M p K (r ^ 2) hK hrho
  have hsupp : Function.support (fun z : Fin 2 → ℝ => wt M p r (onPlane 0 z) ^ (k + 1) * f z) ⊆
      {z : Fin 2 → ℝ | rho M p (onPlane 0 z) ≤ r ^ 2} := by
    intro z hz
    simp only [Function.mem_support, ne_eq] at hz
    change rho M p (onPlane 0 z) ≤ r ^ 2
    by_contra hgt
    push_neg at hgt
    have hw0 : wt M p r (onPlane 0 z) = 0 := max_eq_right (by linarith)
    exact hz (by simp [hw0])
  have hcs : HasCompactSupport (fun z : Fin 2 → ℝ => wt M p r (onPlane 0 z) ^ (k + 1) * f z) :=
    hKcomp.of_isClosed_subset isClosed_closure (closure_minimal hsupp hKcomp.isClosed)
  exact hc.integrable_of_hasCompactSupport hcs

private lemma continuousOn_A_mulVec {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀)
    {f : E3 → E3} (hf : ContinuousOn f (U ∩ {y | 0 ≤ y 2})) :
    ContinuousOn (fun y => S.A y *ᵥ f y) (U ∩ {y | 0 ≤ y 2}) := by
  refine continuousOn_pi.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact (((S.contA i 0).mul ((continuous_apply 0).comp_continuousOn hf)).add
    ((S.contA i 1).mul ((continuous_apply 1).comp_continuousOn hf))).add
    ((S.contA i 2).mul ((continuous_apply 2).comp_continuousOn hf))

private lemma continuousOn_X {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀)
    (p : E3) (Ap : Mat3) (K : ℝ) (hK : 1 ≤ K)
    (hrho : ∀ y, ‖y - p‖ ^ 2 ≤ K * rho Ap⁻¹ p y)
    (hgamX : ∀ y ∈ U, 0 ≤ y 2 → y ≠ p →
      K⁻¹ ≤ S.gam Ap p y ∧ ‖S.X Ap p y‖ ≤ K * ‖y - p‖) :
    ContinuousOn (S.X Ap p) (U ∩ {y | 0 ≤ y 2}) := by
  set D : Set E3 := U ∩ {y | 0 ≤ y 2}
  have hzz_c : ContinuousOn (zz Ap⁻¹ p) D := (continuous_zz Ap⁻¹ p).continuousOn
  have hAZ_c : ContinuousOn (fun y => S.A y *ᵥ zz Ap⁻¹ p y) D := continuousOn_A_mulVec S hzz_c
  have hrho_c : ContinuousOn (rho Ap⁻¹ p) D := (continuous_rho Ap⁻¹ p).continuousOn
  have hnum_c : ContinuousOn (fun y => zz Ap⁻¹ p y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y)) D := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((((continuous_apply 0).comp_continuousOn hzz_c).mul
      ((continuous_apply 0).comp_continuousOn hAZ_c)).add
      (((continuous_apply 1).comp_continuousOn hzz_c).mul
      ((continuous_apply 1).comp_continuousOn hAZ_c))).add
      (((continuous_apply 2).comp_continuousOn hzz_c).mul
      ((continuous_apply 2).comp_continuousOn hAZ_c))
  intro y hy
  by_cases hyp : y = p
  · subst y
    have hXp : S.X Ap p p = 0 := by
      simp [OneSided.X, zz]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / K, div_pos hε (by linarith), fun y' hy' hdist => ?_⟩
    rw [dist_eq_norm, hXp, sub_zero]
    rw [dist_eq_norm] at hdist
    have hXbd : ‖S.X Ap p y'‖ ≤ K * ‖y' - p‖ := by
      by_cases h' : y' = p
      · rw [h']; simp [hXp]
      · exact (hgamX y' hy'.1 hy'.2 h').2
    calc
      ‖S.X Ap p y'‖ ≤ K * ‖y' - p‖ := hXbd
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · have hrho_ne : rho Ap⁻¹ p y ≠ 0 := by
      have hpos : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hyp))
      have h1 := hrho y
      intro h0
      rw [h0, mul_zero] at h1
      linarith
    have hgam_c : ContinuousWithinAt (S.gam Ap p) D y :=
      (hnum_c y hy).div (hrho_c y hy) hrho_ne
    have hgam_ne : S.gam Ap p y ≠ 0 := by
      have hlo := (hgamX y hy.1 hy.2 hyp).1
      have hKinv : 0 < K⁻¹ := inv_pos.2 (by linarith)
      linarith
    exact (hgam_c.inv₀ hgam_ne).smul (hAZ_c y hy)

private lemma continuousOn_Xi {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀)
    (p : E3) (Ap : Mat3) (hX : ContinuousOn (S.X Ap p) (U ∩ {y | 0 ≤ y 2})) :
    ContinuousOn (S.Xi Ap p) (U ∩ {y | 0 ≤ y 2}) := by
  set D : Set E3 := U ∩ {y | 0 ≤ y 2}
  have hP : ContinuousOn S.P D := continuousOn_A_mulVec S S.contg
  have hen : ContinuousOn S.en D := by
    change ContinuousOn (fun y => S.g y ⬝ᵥ S.P y) D
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((((continuous_apply 0).comp_continuousOn S.contg).mul
      ((continuous_apply 0).comp_continuousOn hP)).add
      (((continuous_apply 1).comp_continuousOn S.contg).mul
      ((continuous_apply 1).comp_continuousOn hP))).add
      (((continuous_apply 2).comp_continuousOn S.contg).mul
      ((continuous_apply 2).comp_continuousOn hP))
  have hXg : ContinuousOn (fun y => S.X Ap p y ⬝ᵥ S.g y) D := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((((continuous_apply 0).comp_continuousOn hX).mul
      ((continuous_apply 0).comp_continuousOn S.contg)).add
      (((continuous_apply 1).comp_continuousOn hX).mul
      ((continuous_apply 1).comp_continuousOn S.contg))).add
      (((continuous_apply 2).comp_continuousOn hX).mul
      ((continuous_apply 2).comp_continuousOn S.contg))
  exact (hen.smul hX).sub ((continuousOn_const.mul hXg).smul hP)

private lemma rho_convex {M : Mat3} (hMsym : Mᵀ = M) (p : E3) (K : ℝ) (hK : 0 < K)
    (hrho : ∀ y, ‖y - p‖ ^ 2 ≤ K * rho M p y)
    (z z' : Fin 2 → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rho M p (onPlane 0 ((1 - t) • z + t • z')) ≤
      (1 - t) * rho M p (onPlane 0 z) + t * rho M p (onPlane 0 z') := by
  let u : E3 := onPlane 0 z - p
  let v : E3 := onPlane 0 z' - p
  have hlin : onPlane 0 ((1 - t) • z + t • z') - p = (1 - t) • u + t • v := by
    ext i
    simp only [u, v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [onPlane] <;> ring
  have hpos : 0 ≤ (u - v) ⬝ᵥ (M *ᵥ (u - v)) := by
    have h1 := hrho (p + (u - v))
    have h2 : p + (u - v) - p = u - v := by abel
    rw [rho, h2] at h1
    nlinarith [sq_nonneg ‖u - v‖]
  have hcomm : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := dotProduct_mulVec_comm hMsym u v
  have hdiff : (1 - t) * rho M p (onPlane 0 z) + t * rho M p (onPlane 0 z') -
      rho M p (onPlane 0 ((1 - t) • z + t • z')) =
      t * (1 - t) * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) := by
    simp only [rho, hlin]
    change (1 - t) * (u ⬝ᵥ (M *ᵥ u)) + t * (v ⬝ᵥ (M *ᵥ v)) -
      ((1 - t) • u + t • v) ⬝ᵥ (M *ᵥ ((1 - t) • u + t • v)) =
      t * (1 - t) * ((u - v) ⬝ᵥ (M *ᵥ (u - v)))
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm]
    ring
  have hprod : 0 ≤ t * (1 - t) * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) hpos
  linarith

private lemma hasDerivAt_max_cube (t : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ 3) (3 * max t 0 ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun x : ℝ => max x 0 ^ 3) =ᶠ[nhds t] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds ht] with x hx
      rw [max_eq_right hx.le]
      norm_num
    rw [max_eq_right ht.le]
    simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hasDerivAt_iff_tendsto]
    have hle : ∀ x' : ℝ,
        ‖x' - 0‖⁻¹ * ‖max x' 0 ^ 3 - max 0 0 ^ 3 - (x' - 0) • (0 : ℝ)‖ ≤ x' ^ 2 := by
      intro x'
      simp only [sub_zero, max_self, smul_zero, Real.norm_eq_abs,
        zero_pow (by norm_num : (3 : ℕ) ≠ 0)]
      have h1 : 0 ≤ max x' 0 := le_max_right _ _
      have h2 : max x' 0 ≤ |x'| := max_le (le_abs_self x') (abs_nonneg x')
      rw [abs_of_nonneg (pow_nonneg h1 3)]
      by_cases hx : x' = 0
      · rw [hx]; simp
      · have hpos : 0 < |x'| := abs_pos.2 hx
        have h3 : max x' 0 ^ 3 ≤ |x'| ^ 3 := pow_le_pow_left₀ h1 h2 3
        calc
          |x'|⁻¹ * max x' 0 ^ 3 ≤ |x'|⁻¹ * |x'| ^ 3 :=
            mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hpos.le)
          _ = |x'| ^ 2 := by field_simp <;> ring
          _ = x' ^ 2 := sq_abs x'
    refine squeeze_zero
      (fun x' => mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _)) hle ?_
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  · have hev : (fun x : ℝ => max x 0 ^ 3) =ᶠ[nhds t] (fun x : ℝ => x ^ 3) := by
      filter_upwards [lt_mem_nhds ht] with x hx
      rw [max_eq_left hx.le]
    rw [max_eq_left ht.le]
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    exact h1.congr_of_eventuallyEq hev

private lemma contDiff_max_cube : ContDiff ℝ 1 (fun t : ℝ => max t 0 ^ 3) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_max_cube t).differentiableAt, ?_⟩
  have h : deriv (fun t : ℝ => max t 0 ^ 3) = fun t => 3 * max t 0 ^ 2 := by
    ext t
    exact (hasDerivAt_max_cube t).deriv
  rw [h]
  exact continuous_const.mul ((continuous_id.max continuous_const).pow 2)

private lemma hasDerivAt_wt_cube (c r : ℝ) :
    HasDerivAt (fun x : ℝ => max (x ^ 2 - c) 0 ^ 3) (6 * r * max (r ^ 2 - c) 0 ^ 2) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - c) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const c
  have h2 := (hasDerivAt_max_cube (r ^ 2 - c)).comp r h1
  have heq : 3 * max (r ^ 2 - c) 0 ^ 2 * (2 * r) = 6 * r * max (r ^ 2 - c) 0 ^ 2 := by ring
  rw [heq] at h2
  exact h2

private def coordCLM : Fin 3 → ((Fin 2 → ℝ) →L[ℝ] ℝ)
  | 0 => ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  | 1 => ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  | 2 => 0

private lemma coordCLM_apply (i : Fin 3) (z : Fin 2 → ℝ) : coordCLM i z = onPlane 0 z i := by
  fin_cases i <;> simp [coordCLM, onPlane]

private lemma contDiff_and_fderiv_wt_cube {M : Mat3} (hMsym : Mᵀ = M) (p : E3) (r : ℝ) :
    ContDiff ℝ 1 (fun z : Fin 2 → ℝ => wt M p r (onPlane 0 z) ^ 3) ∧
    ∀ z : Fin 2 → ℝ, ∀ k : Fin 2,
      fderiv ℝ (fun z : Fin 2 → ℝ => wt M p r (onPlane 0 z) ^ 3) z (Pi.single k 1) =
        -6 * wt M p r (onPlane 0 z) ^ 2 * zz M p (onPlane 0 z) (Fin.castSucc k) := by
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    have := congr_fun (congr_fun hMsym j) i
    simpa [Matrix.transpose_apply] using this
  let term : Fin 3 → Fin 3 → (Fin 2 → ℝ) → ℝ := fun i j z =>
    M i j * ((coordCLM i z - p i) * (coordCLM j z - p j))
  have hrho_eq : (fun z : Fin 2 → ℝ => rho M p (onPlane 0 z)) =
      fun z => ((term 0 0 z + term 0 1 z + term 0 2 z) +
        (term 1 0 z + term 1 1 z + term 1 2 z)) +
        (term 2 0 z + term 2 1 z + term 2 2 z) := by
    ext z
    simp only [term, coordCLM_apply, rho, dotProduct, Matrix.mulVec, Pi.sub_apply,
      Fin.sum_univ_three]
    ring
  have hterm_cd : ∀ i j, ContDiff ℝ 1 (term i j) := fun i j =>
    contDiff_const.mul
      (((coordCLM i).contDiff.sub contDiff_const).mul ((coordCLM j).contDiff.sub contDiff_const))
  have hrho_cd : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => rho M p (onPlane 0 z)) := by
    rw [hrho_eq]
    exact (((hterm_cd 0 0).add (hterm_cd 0 1)).add (hterm_cd 0 2)).add
      (((hterm_cd 1 0).add (hterm_cd 1 1)).add (hterm_cd 1 2)) |>.add
      (((hterm_cd 2 0).add (hterm_cd 2 1)).add (hterm_cd 2 2))
  have hm_cd : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => wt M p r (onPlane 0 z) ^ 3) :=
    contDiff_max_cube.comp (contDiff_const.sub hrho_cd)
  refine ⟨hm_cd, fun z k => ?_⟩
  have hterm_d : ∀ i j, HasFDerivAt (term i j)
      (M i j • ((coordCLM i z - p i) • coordCLM j + (coordCLM j z - p j) • coordCLM i)) z :=
    fun i j =>
      (((coordCLM i).hasFDerivAt.sub_const (p i)).mul
        ((coordCLM j).hasFDerivAt.sub_const (p j))).const_mul (M i j)
  let dterm : Fin 3 → Fin 3 → ((Fin 2 → ℝ) →L[ℝ] ℝ) := fun i j =>
    M i j • ((coordCLM i z - p i) • coordCLM j + (coordCLM j z - p j) • coordCLM i)
  let Lrho : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ((dterm 0 0 + dterm 0 1 + dterm 0 2) + (dterm 1 0 + dterm 1 1 + dterm 1 2)) +
      (dterm 2 0 + dterm 2 1 + dterm 2 2)
  have hrho_d : HasFDerivAt (fun w : Fin 2 → ℝ => rho M p (onPlane 0 w)) Lrho z := by
    rw [hrho_eq]
    exact (((hterm_d 0 0).add (hterm_d 0 1)).add (hterm_d 0 2)).add
      (((hterm_d 1 0).add (hterm_d 1 1)).add (hterm_d 1 2)) |>.add
      (((hterm_d 2 0).add (hterm_d 2 1)).add (hterm_d 2 2))
  have hq_d : HasFDerivAt (fun w : Fin 2 → ℝ => r ^ 2 - rho M p (onPlane 0 w)) (-Lrho) z := by
    have h1 := (hrho_d.const_mul (-1 : ℝ)).sub_const (-(r ^ 2))
    have hfun : (fun w : Fin 2 → ℝ => (-1 : ℝ) * rho M p (onPlane 0 w) - -(r ^ 2)) =
        (fun w : Fin 2 → ℝ => r ^ 2 - rho M p (onPlane 0 w)) := by ext w; ring
    rw [hfun, neg_one_smul] at h1
    exact h1
  have hm_d := (hasDerivAt_max_cube (r ^ 2 - rho M p (onPlane 0 z))).hasFDerivAt.comp z hq_d
  have hm_eq : ((fun x : ℝ => max x 0 ^ 3) ∘ fun w : Fin 2 → ℝ => r ^ 2 - rho M p (onPlane 0 w)) =
      (fun w : Fin 2 → ℝ => wt M p r (onPlane 0 w) ^ 3) := rfl
  rw [hm_eq] at hm_d
  rw [hm_d.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.neg_apply, smul_eq_mul]
  have hLrho_eval : Lrho (Pi.single k 1) = 2 * zz M p (onPlane 0 z) (Fin.castSucc k) := by
    have hzz_eq : ∀ a : Fin 3, zz M p (onPlane 0 z) a =
        M a 0 * (z 0 - p 0) + M a 1 * (z 1 - p 1) + M a 2 * (0 - p 2) := fun a => by
      simp only [zz, Matrix.mulVec, dotProduct, Pi.sub_apply, Fin.sum_univ_three]
      simp [onPlane]
    rw [hzz_eq]
    fin_cases k
    · change Lrho (Pi.single (0 : Fin 2) 1) =
        2 * (M 0 0 * (z 0 - p 0) + M 0 1 * (z 1 - p 1) + M 0 2 * (0 - p 2))
      simp [Lrho, dterm, coordCLM]
      rw [hsym 1 0, hsym 2 0]
      ring
    · change Lrho (Pi.single (1 : Fin 2) 1) =
        2 * (M 1 0 * (z 0 - p 0) + M 1 1 * (z 1 - p 1) + M 1 2 * (0 - p 2))
      simp [Lrho, dterm, coordCLM]
      rw [hsym 0 1, hsym 2 1]
      ring
  rw [hLrho_eval]
  change -(2 * zz M p (onPlane 0 z) (Fin.castSucc k)) * (3 * wt M p r (onPlane 0 z) ^ 2) =
    -6 * wt M p r (onPlane 0 z) ^ 2 * zz M p (onPlane 0 z) (Fin.castSucc k)
  ring

/-! ### Part 5: `hY` and `hYlip` hypotheses for `plane_ibp` -/

private lemma X_segment_bound {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided 0 U lam Lam C₀)
    (p : E3) (Ap : Mat3) (K r r₁ : ℝ) (hK : 1 ≤ K) (hr : 0 < r) (hr₁ : r < r₁)
    (hr₁K : K * r₁ ^ 2 ≤ 1)
    (hMsym : (Ap⁻¹)ᵀ = Ap⁻¹)
    (hMbd : ∀ i j, |Ap⁻¹ i j| ≤ K)
    (hrho : ∀ y, ‖y - p‖ ^ 2 ≤ K * rho Ap⁻¹ p y)
    (hzzbd : ∀ y, ‖zz Ap⁻¹ p y‖ ≤ K * ‖y - p‖)
    (hXcont : ContinuousOn (S.X Ap p) (U ∩ {y | 0 ≤ y 2}))
    (hDX : ∀ y ∈ U, 0 < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
      DifferentiableAt ℝ (S.X Ap p) y ∧
      ∀ a k, |fderiv ℝ (S.X Ap p) y (Pi.single k 1) a - (if a = k then 1 else 0)| ≤ K * ‖y - p‖)
    (hU : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U)
    (z z' : Fin 2 → ℝ)
    (hz : rho Ap⁻¹ p (onPlane 0 z) < min (r₁ ^ 2) ((2 * r) ^ 2))
    (hz' : rho Ap⁻¹ p (onPlane 0 z') < min (r₁ ^ 2) ((2 * r) ^ 2))
    (i : Fin 2) :
    |S.X Ap p (onPlane 0 z') (Fin.castSucc i) - S.X Ap p (onPlane 0 z) (Fin.castSucc i) -
      (z' i - z i)| ≤ 4 * K ^ 2 * r * ‖z' - z‖ := by
  let μ : ℝ := min (r₁ ^ 2) ((2 * r) ^ 2)
  let ρmax : ℝ := max (rho Ap⁻¹ p (onPlane 0 z)) (rho Ap⁻¹ p (onPlane 0 z'))
  have hρmax_lt : ρmax < μ := max_lt hz hz'
  let gap : ℝ := μ - ρmax
  have hgap : 0 < gap := sub_pos.2 hρmax_lt
  let s₁ : ℝ := min 1 (gap / (6 * K))
  have hs₁ : 0 < s₁ := lt_min zero_lt_one (div_pos hgap (by linarith))
  let s_bound : ℝ := if 0 < p 2 then min s₁ (p 2) else s₁
  have hs_bound : 0 < s_bound := by
    dsimp only [s_bound]
    split_ifs with hp
    · exact lt_min hs₁ hp
    · exact hs₁
  let sseq : ℕ → ℝ := fun n => s_bound * ((n : ℝ) + 2)⁻¹
  have hs_pos : ∀ n, 0 < sseq n := fun n =>
    mul_pos hs_bound (inv_pos.2 (by positivity))
  have hs_lt : ∀ n, sseq n < s_bound := fun n => by
    dsimp only [sseq]
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
    nlinarith
  have hs_le1 : ∀ n, sseq n ≤ 1 := fun n => by
    have h1 : s_bound ≤ s₁ := by
      dsimp only [s_bound]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    exact (hs_lt n).le.trans (h1.trans (min_le_left _ _))
  have hs_gap : ∀ n, 3 * K * sseq n < gap := fun n => by
    have h1 : s_bound ≤ s₁ := by
      dsimp only [s_bound]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have h2 : sseq n < gap / (6 * K) := (hs_lt n).trans_le (h1.trans (min_le_right _ _))
    have h3 : sseq n * (6 * K) < gap := (lt_div_iff₀ (by linarith)).1 h2
    have h4 : 0 < K * sseq n := mul_pos (by linarith) (hs_pos n)
    linarith
  have hs_ne_p2 : ∀ n, sseq n ≠ p 2 := fun n => by
    by_cases hp : 0 < p 2
    · have hlt : sseq n < p 2 := by
        have h1 : s_bound ≤ p 2 := by simp [s_bound, hp]
        exact (hs_lt n).trans_le h1
      exact hlt.ne
    · push_neg at hp
      exact (lt_of_le_of_lt hp (hs_pos n)).ne'
  have hrho_shift : ∀ (w : Fin 2 → ℝ) (s : ℝ),
      rho Ap⁻¹ p (onPlane s w) =
        rho Ap⁻¹ p (onPlane 0 w) + 2 * s * zz Ap⁻¹ p (onPlane 0 w) 2 + s ^ 2 * Ap⁻¹ 2 2 := by
    intro w s
    let u : E3 := onPlane 0 w - p
    let e : E3 := s • Pi.single (2 : Fin 3) (1 : ℝ)
    have hadd : onPlane s w - p = u + e := by
      ext j
      simp only [u, e, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> simp [onPlane] <;> ring
    have hcomm := dotProduct_mulVec_comm hMsym u e
    have heu : e ⬝ᵥ (Ap⁻¹ *ᵥ u) = s * zz Ap⁻¹ p (onPlane 0 w) 2 := by
      change e ⬝ᵥ zz Ap⁻¹ p (onPlane 0 w) = s * zz Ap⁻¹ p (onPlane 0 w) 2
      simp [e, dotProduct, Fin.sum_univ_three]
    have hee : e ⬝ᵥ (Ap⁻¹ *ᵥ e) = s ^ 2 * Ap⁻¹ 2 2 := by
      simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    simp only [rho, hadd, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    change u ⬝ᵥ (Ap⁻¹ *ᵥ u) + e ⬝ᵥ (Ap⁻¹ *ᵥ u) + (u ⬝ᵥ (Ap⁻¹ *ᵥ e) + e ⬝ᵥ (Ap⁻¹ *ᵥ e)) =
      u ⬝ᵥ (Ap⁻¹ *ᵥ u) + 2 * s * zz Ap⁻¹ p (onPlane 0 w) 2 + s ^ 2 * Ap⁻¹ 2 2
    rw [hcomm, heu, hee]
    ring
  have hseg_bound : ∀ n : ℕ,
      |S.X Ap p (onPlane (sseq n) z') (Fin.castSucc i) -
        S.X Ap p (onPlane (sseq n) z) (Fin.castSucc i) - (z' i - z i)| ≤
        4 * K ^ 2 * r * ‖z' - z‖ := by
    intro n
    let s : ℝ := sseq n
    let γ : ℝ → E3 := fun t => onPlane s ((1 - t) • z + t • z')
    let h : ℝ → ℝ := fun t => S.X Ap p (γ t) (Fin.castSucc i) - ((1 - t) * z i + t * z' i)
    let h' : ℝ → ℝ := fun t =>
      fderiv ℝ (S.X Ap p) (γ t) (onPlane 0 (z' - z)) (Fin.castSucc i) - (z' i - z i)
    have hγ_props : ∀ t ∈ Icc (0 : ℝ) 1,
        γ t ∈ U ∧ 0 < γ t 2 ∧ γ t ≠ p ∧ ‖γ t - p‖ ≤ 1 ∧ ‖γ t - p‖ ≤ 2 * K * r := by
      intro t ht
      let w : Fin 2 → ℝ := (1 - t) • z + t • z'
      have hw_rho : rho Ap⁻¹ p (onPlane 0 w) ≤ ρmax := by
        have hconv := rho_convex hMsym p K (by linarith) hrho z z' t ht.1 ht.2
        have h1 : rho Ap⁻¹ p (onPlane 0 z) ≤ ρmax := le_max_left _ _
        have h2 : rho Ap⁻¹ p (onPlane 0 z') ≤ ρmax := le_max_right _ _
        nlinarith [ht.1, ht.2]
      have hw_rho_r1 : rho Ap⁻¹ p (onPlane 0 w) ≤ r₁ ^ 2 :=
        hw_rho.trans (hρmax_lt.le.trans (min_le_left _ _))
      have hw_norm1 : ‖onPlane 0 w - p‖ ≤ 1 := by
        have hsq : ‖onPlane 0 w - p‖ ^ 2 ≤ 1 :=
          (hrho (onPlane 0 w)).trans ((mul_le_mul_of_nonneg_left hw_rho_r1 (by linarith)).trans hr₁K)
        nlinarith [norm_nonneg (onPlane 0 w - p)]
      have hzz2 : |zz Ap⁻¹ p (onPlane 0 w) 2| ≤ K := by
        calc
          |zz Ap⁻¹ p (onPlane 0 w) 2| = ‖zz Ap⁻¹ p (onPlane 0 w) 2‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖zz Ap⁻¹ p (onPlane 0 w)‖ := norm_le_pi_norm _ 2
          _ ≤ K * ‖onPlane 0 w - p‖ := hzzbd _
          _ ≤ K * 1 := mul_le_mul_of_nonneg_left hw_norm1 (by linarith)
          _ = K := mul_one K
      have hM22 : |Ap⁻¹ 2 2| ≤ K := hMbd 2 2
      have hγ_rho : rho Ap⁻¹ p (γ t) < μ := by
        change rho Ap⁻¹ p (onPlane s w) < μ
        rw [hrho_shift w s]
        have hs0 : 0 ≤ s := (hs_pos n).le
        have hs1 : s ^ 2 ≤ s := by nlinarith [hs_pos n, hs_le1 n]
        have h1 : 2 * s * zz Ap⁻¹ p (onPlane 0 w) 2 ≤ 2 * s * K := by
          have := (abs_le.1 hzz2).2
          nlinarith
        have h2 : s ^ 2 * Ap⁻¹ 2 2 ≤ s * K := by
          have := (abs_le.1 hM22).2
          nlinarith
        have h3 := hs_gap n
        dsimp only [gap] at h3
        linarith
      have hγ_r1 : rho Ap⁻¹ p (γ t) ≤ r₁ ^ 2 := hγ_rho.le.trans (min_le_left _ _)
      have hγ_2r : rho Ap⁻¹ p (γ t) ≤ (2 * r) ^ 2 := hγ_rho.le.trans (min_le_right _ _)
      have hγ2 : γ t 2 = s := by simp [γ, onPlane]
      have hγU : γ t ∈ U := hU (γ t) hγ_r1 (by rw [hγ2]; exact (hs_pos n).le)
      have hγpos : 0 < γ t 2 := by rw [hγ2]; exact hs_pos n
      have hγne : γ t ≠ p := fun heq => hs_ne_p2 n (hγ2.symm.trans (congr_fun heq 2))
      have hγn1 : ‖γ t - p‖ ≤ 1 := by
        have hsq : ‖γ t - p‖ ^ 2 ≤ 1 :=
          (hrho (γ t)).trans ((mul_le_mul_of_nonneg_left hγ_r1 (by linarith)).trans hr₁K)
        nlinarith [norm_nonneg (γ t - p)]
      have hγn2r : ‖γ t - p‖ ≤ 2 * K * r := by
        have hKK : K ≤ K ^ 2 := by nlinarith
        have hsq : ‖γ t - p‖ ^ 2 ≤ (2 * K * r) ^ 2 := by
          calc
            ‖γ t - p‖ ^ 2 ≤ K * rho Ap⁻¹ p (γ t) := hrho (γ t)
            _ ≤ K * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left hγ_2r (by linarith)
            _ ≤ K ^ 2 * (2 * r) ^ 2 := mul_le_mul_of_nonneg_right hKK (sq_nonneg _)
            _ = (2 * K * r) ^ 2 := by ring
        have h2Kr : 0 ≤ 2 * K * r := by positivity
        nlinarith [norm_nonneg (γ t - p)]
      exact ⟨hγU, hγpos, hγne, hγn1, hγn2r⟩
    have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
      intro t ht
      obtain ⟨hγU, hγpos, hγne, hγn1, _⟩ := hγ_props t ht
      have hX_diff : DifferentiableAt ℝ (S.X Ap p) (γ t) :=
        (hDX (γ t) hγU hγpos hγne hγn1).1
      have hγ_d : HasDerivAt γ (onPlane 0 (z' - z)) t := by
        rw [hasDerivAt_pi]
        intro j
        fin_cases j
        · have hd : HasDerivAt (fun τ : ℝ => (1 - τ) * z 0 + τ * z' 0)
              ((0 - 1) * z 0 + 1 * z' 0) t :=
            (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (z 0)).add
              ((hasDerivAt_id t).mul_const (z' 0))
          have hfun : (fun τ : ℝ => (1 - τ) * z 0 + τ * z' 0) = (fun τ => γ τ 0) := by
            ext τ; simp [γ, onPlane]
          have hder : (0 - 1) * z 0 + 1 * z' 0 = onPlane 0 (z' - z) 0 := by
            simp [onPlane]; ring
          rw [hfun, hder] at hd
          exact hd
        · have hd : HasDerivAt (fun τ : ℝ => (1 - τ) * z 1 + τ * z' 1)
              ((0 - 1) * z 1 + 1 * z' 1) t :=
            (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (z 1)).add
              ((hasDerivAt_id t).mul_const (z' 1))
          have hfun : (fun τ : ℝ => (1 - τ) * z 1 + τ * z' 1) = (fun τ => γ τ 1) := by
            ext τ; simp [γ, onPlane]
          have hder : (0 - 1) * z 1 + 1 * z' 1 = onPlane 0 (z' - z) 1 := by
            simp [onPlane]; ring
          rw [hfun, hder] at hd
          exact hd
        · have hd : HasDerivAt (fun _ : ℝ => s) 0 t := hasDerivAt_const t s
          have hfun : (fun _ : ℝ => s) = (fun τ => γ τ 2) := by
            ext τ; simp [γ, onPlane]
          have hder : (0 : ℝ) = onPlane 0 (z' - z) 2 := by simp [onPlane]
          rw [hfun, hder] at hd
          exact hd
      have hXγ := hX_diff.hasFDerivAt.comp_hasDerivAt t hγ_d
      have hXi : HasDerivAt (fun τ => S.X Ap p (γ τ) (Fin.castSucc i))
          (fderiv ℝ (S.X Ap p) (γ t) (onPlane 0 (z' - z)) (Fin.castSucc i)) t :=
        hasDerivAt_pi.mp hXγ (Fin.castSucc i)
      have hlin : HasDerivAt (fun τ : ℝ => (1 - τ) * z i + τ * z' i) (z' i - z i) t := by
        have hd : HasDerivAt (fun τ : ℝ => (1 - τ) * z i + τ * z' i)
            ((0 - 1) * z i + 1 * z' i) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (z i)).add
            ((hasDerivAt_id t).mul_const (z' i))
        have hder : (0 - 1) * z i + 1 * z' i = z' i - z i := by ring
        rwa [hder] at hd
      exact hXi.sub hlin
    have hh_cont : ContinuousOn h (Icc 0 1) :=
      fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one hh_cont
      (fun t ht => hh_deriv t (Ioo_subset_Icc_self ht))
    have hdiff_eq : h 1 - h 0 = h' c := by
      simp only [sub_zero, div_one] at hslope
      exact hslope.symm
    have h10 : h 1 - h 0 =
        S.X Ap p (onPlane s z') (Fin.castSucc i) -
          S.X Ap p (onPlane s z) (Fin.castSucc i) - (z' i - z i) := by
      have hγ1 : γ 1 = onPlane s z' := by
        ext j; fin_cases j <;> simp [γ, onPlane]
      have hγ0 : γ 0 = onPlane s z := by
        ext j; fin_cases j <;> simp [γ, onPlane]
      simp only [h, hγ1, hγ0]
      ring
    rw [← h10, hdiff_eq]
    obtain ⟨hγU, hγpos, hγne, hγn1, hγn2r⟩ := hγ_props c (Ioo_subset_Icc_self hc)
    have hDXc := (hDX (γ c) hγU hγpos hγne hγn1).2
    have hdecomp : onPlane 0 (z' - z) =
        (z' 0 - z 0) • Pi.single (0 : Fin 3) (1 : ℝ) +
        (z' 1 - z 1) • Pi.single (1 : Fin 3) (1 : ℝ) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> simp [onPlane]
    have hdz0 : |z' 0 - z 0| ≤ ‖z' - z‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (z' - z) 0
    have hdz1 : |z' 1 - z 1| ≤ ‖z' - z‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (z' - z) 1
    have hKγ : K * ‖γ c - p‖ ≤ K * (2 * K * r) :=
      mul_le_mul_of_nonneg_left hγn2r (by linarith)
    dsimp only [h']
    rw [hdecomp, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    fin_cases i
    · have hb0 : |fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 0 - 1| ≤ K * ‖γ c - p‖ := by
        simpa using hDXc 0 0
      have hb1 : |fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 0| ≤ K * ‖γ c - p‖ := by
        simpa using hDXc 0 1
      have hrew : (z' 0 - z 0) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 0 +
          (z' 1 - z 1) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 0 - (z' 0 - z 0) =
          (z' 0 - z 0) * (fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 0 - 1) +
          (z' 1 - z 1) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 0 := by ring
      change |(z' 0 - z 0) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 0 +
          (z' 1 - z 1) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 0 - (z' 0 - z 0)| ≤ _
      rw [hrew]
      calc
        |(z' 0 - z 0) * (fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 0 - 1) +
            (z' 1 - z 1) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 0|
            ≤ |(z' 0 - z 0) * (fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 0 - 1)| +
              |(z' 1 - z 1) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 0| := abs_add_le _ _
        _ = |z' 0 - z 0| * |fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 0 - 1| +
              |z' 1 - z 1| * |fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 0| := by
            rw [abs_mul, abs_mul]
        _ ≤ ‖z' - z‖ * (K * ‖γ c - p‖) + ‖z' - z‖ * (K * ‖γ c - p‖) :=
            add_le_add
              (mul_le_mul hdz0 hb0 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hdz1 hb1 (abs_nonneg _) (norm_nonneg _))
        _ ≤ ‖z' - z‖ * (K * (2 * K * r)) + ‖z' - z‖ * (K * (2 * K * r)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hKγ (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hKγ (norm_nonneg _))
        _ = 4 * K ^ 2 * r * ‖z' - z‖ := by ring
    · have hb0 : |fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 1| ≤ K * ‖γ c - p‖ := by
        simpa using hDXc 1 0
      have hb1 : |fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 1 - 1| ≤ K * ‖γ c - p‖ := by
        simpa using hDXc 1 1
      have hrew : (z' 0 - z 0) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 1 +
          (z' 1 - z 1) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 1 - (z' 1 - z 1) =
          (z' 0 - z 0) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 1 +
          (z' 1 - z 1) * (fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 1 - 1) := by ring
      change |(z' 0 - z 0) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 1 +
          (z' 1 - z 1) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 1 - (z' 1 - z 1)| ≤ _
      rw [hrew]
      calc
        |(z' 0 - z 0) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 1 +
            (z' 1 - z 1) * (fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 1 - 1)|
            ≤ |(z' 0 - z 0) * fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 1| +
              |(z' 1 - z 1) * (fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 1 - 1)| := abs_add_le _ _
        _ = |z' 0 - z 0| * |fderiv ℝ (S.X Ap p) (γ c) (Pi.single 0 1) 1| +
              |z' 1 - z 1| * |fderiv ℝ (S.X Ap p) (γ c) (Pi.single 1 1) 1 - 1| := by
            rw [abs_mul, abs_mul]
        _ ≤ ‖z' - z‖ * (K * ‖γ c - p‖) + ‖z' - z‖ * (K * ‖γ c - p‖) :=
            add_le_add
              (mul_le_mul hdz0 hb0 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hdz1 hb1 (abs_nonneg _) (norm_nonneg _))
        _ ≤ ‖z' - z‖ * (K * (2 * K * r)) + ‖z' - z‖ * (K * (2 * K * r)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hKγ (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hKγ (norm_nonneg _))
        _ = 4 * K ^ 2 * r * ‖z' - z‖ := by ring
  -- Pass to the limit as `n → ∞` (`sseq n → 0⁺`)
  have hs_tend : Filter.Tendsto sseq Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (s_bound / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos n)]
    dsimp only [sseq]
    have h1 : s_bound / ε < (n : ℝ) + 2 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      linarith
    have h2 : s_bound < ((n : ℝ) + 2) * ε := (div_lt_iff₀ hε).1 h1
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [mul_comm, ← div_eq_inv_mul]
    exact (div_lt_iff₀ hpos).2 (by linarith)
  have hX_tend : ∀ w : Fin 2 → ℝ, rho Ap⁻¹ p (onPlane 0 w) < μ →
      Filter.Tendsto (fun n => S.X Ap p (onPlane (sseq n) w) (Fin.castSucc i))
        Filter.atTop (nhds (S.X Ap p (onPlane 0 w) (Fin.castSucc i))) := by
    intro w hw
    have hwU : onPlane 0 w ∈ U ∩ {y | 0 ≤ y 2} :=
      ⟨hU (onPlane 0 w) (hw.le.trans (min_le_left _ _)) (by simp [onPlane]), by simp [onPlane]⟩
    have hcont_w : Continuous (fun s : ℝ => onPlane s w) := by
      refine continuous_pi fun j => ?_
      fin_cases j
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id
    have ht1 : Filter.Tendsto (fun n => onPlane (sseq n) w) Filter.atTop (nhds (onPlane 0 w)) :=
      (hcont_w.tendsto 0).comp hs_tend
    have hev_mem : ∀ᶠ n in Filter.atTop, onPlane (sseq n) w ∈ U ∩ {y | 0 ≤ y 2} := by
      filter_upwards [ht1.eventually (S.isOpen.mem_nhds hwU.1)] with n hn
      exact ⟨hn, by simp [onPlane, (hs_pos n).le]⟩
    have ht2 := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1 hev_mem
    exact ((continuous_apply (Fin.castSucc i)).tendsto _).comp ((hXcont _ hwU).tendsto.comp ht2)
  have hlim : Filter.Tendsto
      (fun n => |S.X Ap p (onPlane (sseq n) z') (Fin.castSucc i) -
        S.X Ap p (onPlane (sseq n) z) (Fin.castSucc i) - (z' i - z i)|)
      Filter.atTop
      (nhds |S.X Ap p (onPlane 0 z') (Fin.castSucc i) -
        S.X Ap p (onPlane 0 z) (Fin.castSucc i) - (z' i - z i)|) :=
    continuous_abs.continuousAt.tendsto.comp
      (((hX_tend z' hz').sub (hX_tend z hz)).sub tendsto_const_nhds)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hseg_bound)

private lemma Y_ibp_hypotheses {U : Set E3} {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hC₀ : 0 < C₀) (S : OneSided 0 U lam Lam C₀)
    {α : ℝ} {b : (Fin 2 → ℝ) → ℝ} {dir : Prop} (hbc : BoundaryCondition S α b dir)
    (p : E3) (Ap : Mat3) (K r r₁ : ℝ) (hK : 1 ≤ K) (hr : 0 < r) (hr₁ : r < r₁)
    (hr₁K : K * r₁ ^ 2 ≤ 1)
    (hMsym : (Ap⁻¹)ᵀ = Ap⁻¹)
    (hMbd : ∀ i j, |Ap⁻¹ i j| ≤ K)
    (hrho : ∀ y, ‖y - p‖ ^ 2 ≤ K * rho Ap⁻¹ p y)
    (hzzbd : ∀ y, ‖zz Ap⁻¹ p y‖ ≤ K * ‖y - p‖)
    (hXbd : ∀ y ∈ U, 0 ≤ y 2 → y ≠ p → ‖S.X Ap p y‖ ≤ K * ‖y - p‖)
    (hXcont : ContinuousOn (S.X Ap p) (U ∩ {y | 0 ≤ y 2}))
    (hDX : ∀ y ∈ U, 0 < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
      DifferentiableAt ℝ (S.X Ap p) y ∧
      ∀ a k, |fderiv ℝ (S.X Ap p) y (Pi.single k 1) a - (if a = k then 1 else 0)| ≤ K * ‖y - p‖)
    (hU : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U) :
    let O' : Set (Fin 2 → ℝ) := {z | rho Ap⁻¹ p (onPlane 0 z) < min (r₁ ^ 2) ((2 * r) ^ 2)}
    let Y : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z j => b z * S.X Ap p (onPlane 0 z) (Fin.castSucc j)
    let κ : ℝ := (2 * C₀ + 4 * Lam) * K ^ 2 * r
    (∀ z ∈ O', ∀ z' ∈ O', ∀ i : Fin 2, |Y z' i - Y z i - b z * (z' i - z i)| ≤ κ * ‖z' - z‖) ∧
    (∃ L', LipschitzOnWith L' Y O') := by
  intro O' Y κ
  have hmain : ∀ z ∈ O', ∀ z' ∈ O', ∀ i : Fin 2,
      |Y z' i - Y z i - b z * (z' i - z i)| ≤ κ * ‖z' - z‖ := by
    intro z hz z' hz' i
    have hzU : onPlane 0 z ∈ U := hU (onPlane 0 z) (hz.le.trans (min_le_left _ _)) (by simp [onPlane])
    have hz'U : onPlane 0 z' ∈ U :=
      hU (onPlane 0 z') (hz'.le.trans (min_le_left _ _)) (by simp [onPlane])
    have hrew : Y z' i - Y z i - b z * (z' i - z i) =
        (b z' - b z) * S.X Ap p (onPlane 0 z') (Fin.castSucc i) +
        b z * (S.X Ap p (onPlane 0 z') (Fin.castSucc i) -
          S.X Ap p (onPlane 0 z) (Fin.castSucc i) - (z' i - z i)) := by
      dsimp only [Y]; ring
    rw [hrew]
    have hnorm_z' : ‖onPlane 0 z' - p‖ ≤ 2 * K * r := by
      have h1 : rho Ap⁻¹ p (onPlane 0 z') ≤ (2 * r) ^ 2 := hz'.le.trans (min_le_right _ _)
      have hKK : K ≤ K ^ 2 := by nlinarith
      have hsq : ‖onPlane 0 z' - p‖ ^ 2 ≤ (2 * K * r) ^ 2 := by
        calc
          ‖onPlane 0 z' - p‖ ^ 2 ≤ K * rho Ap⁻¹ p (onPlane 0 z') := hrho (onPlane 0 z')
          _ ≤ K * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ ≤ K ^ 2 * (2 * r) ^ 2 := mul_le_mul_of_nonneg_right hKK (sq_nonneg _)
          _ = (2 * K * r) ^ 2 := by ring
      have h2Kr : 0 ≤ 2 * K * r := by positivity
      nlinarith [norm_nonneg (onPlane 0 z' - p)]
    have hXz' : |S.X Ap p (onPlane 0 z') (Fin.castSucc i)| ≤ 2 * K ^ 2 * r := by
      have hXnorm : ‖S.X Ap p (onPlane 0 z')‖ ≤ K * ‖onPlane 0 z' - p‖ := by
        by_cases h' : onPlane 0 z' = p
        · rw [h']; simp [OneSided.X, zz]
        · exact hXbd (onPlane 0 z') hz'U (by simp [onPlane]) h'
      calc
        |S.X Ap p (onPlane 0 z') (Fin.castSucc i)|
            = ‖S.X Ap p (onPlane 0 z') (Fin.castSucc i)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖S.X Ap p (onPlane 0 z')‖ := norm_le_pi_norm _ _
        _ ≤ K * ‖onPlane 0 z' - p‖ := hXnorm
        _ ≤ K * (2 * K * r) := mul_le_mul_of_nonneg_left hnorm_z' (by linarith)
        _ = 2 * K ^ 2 * r := by ring
    have hblip : |b z' - b z| ≤ C₀ * ‖z' - z‖ := hbc.weight_lip z' z hz'U hzU
    have hbz : |b z| ≤ Lam := by
      rw [abs_of_nonneg (le_trans hlam.le (hbc.weight_lower z hzU))]
      exact hbc.weight_upper z hzU
    have hXseg := X_segment_bound S p Ap K r r₁ hK hr hr₁ hr₁K hMsym hMbd hrho hzzbd
      hXcont hDX hU z z' hz hz' i
    calc
      |(b z' - b z) * S.X Ap p (onPlane 0 z') (Fin.castSucc i) +
          b z * (S.X Ap p (onPlane 0 z') (Fin.castSucc i) -
            S.X Ap p (onPlane 0 z) (Fin.castSucc i) - (z' i - z i))|
          ≤ |(b z' - b z) * S.X Ap p (onPlane 0 z') (Fin.castSucc i)| +
            |b z * (S.X Ap p (onPlane 0 z') (Fin.castSucc i) -
              S.X Ap p (onPlane 0 z) (Fin.castSucc i) - (z' i - z i))| := abs_add_le _ _
      _ = |b z' - b z| * |S.X Ap p (onPlane 0 z') (Fin.castSucc i)| +
            |b z| * |S.X Ap p (onPlane 0 z') (Fin.castSucc i) -
              S.X Ap p (onPlane 0 z) (Fin.castSucc i) - (z' i - z i)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (C₀ * ‖z' - z‖) * (2 * K ^ 2 * r) + Lam * (4 * K ^ 2 * r * ‖z' - z‖) :=
          add_le_add
            (mul_le_mul hblip hXz' (abs_nonneg _) (mul_nonneg hC₀.le (norm_nonneg _)))
            (mul_le_mul hbz hXseg (abs_nonneg _) (by linarith))
      _ = κ * ‖z' - z‖ := by dsimp only [κ]; ring
  have hκ0 : 0 ≤ κ := by
    dsimp only [κ]
    have hLam0 : 0 < Lam := lt_of_lt_of_le hlam hLam
    positivity
  have hL0 : 0 ≤ Lam + κ := by linarith [hlam, hLam, hκ0]
  let L' : NNReal := ⟨Lam + κ, hL0⟩
  refine ⟨hmain, ⟨L', ?_⟩⟩
  intro z hz z' hz'
  have hzU : onPlane 0 z ∈ U := hU (onPlane 0 z) (hz.le.trans (min_le_left _ _)) (by simp [onPlane])
  have hbz : |b z| ≤ Lam := by
    rw [abs_of_nonneg (le_trans hlam.le (hbc.weight_lower z hzU))]
    exact hbc.weight_upper z hzU
  have hnorm_edist : ENNReal.ofReal ‖z - z'‖ ≤ edist z z' := by
    have hmax : ‖z - z'‖ ≤ |z 0 - z' 0| ∨ ‖z - z'‖ ≤ |z 1 - z' 1| := by
      rcases le_total |z 0 - z' 0| |z 1 - z' 1| with h01 | h10
      · right
        refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => ?_
        fin_cases k
        · simpa [Pi.sub_apply, Real.norm_eq_abs] using h01
        · simp [Pi.sub_apply, Real.norm_eq_abs]
      · left
        refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => ?_
        fin_cases k
        · simp [Pi.sub_apply, Real.norm_eq_abs]
        · simpa [Pi.sub_apply, Real.norm_eq_abs] using h10
    rcases hmax with h0 | h1
    · calc
        ENNReal.ofReal ‖z - z'‖ ≤ ENNReal.ofReal |z 0 - z' 0| := ENNReal.ofReal_le_ofReal h0
        _ = edist (z 0) (z' 0) := by rw [edist_dist, Real.dist_eq]
        _ ≤ edist z z' := edist_le_pi_edist z z' 0
    · calc
        ENNReal.ofReal ‖z - z'‖ ≤ ENNReal.ofReal |z 1 - z' 1| := ENNReal.ofReal_le_ofReal h1
        _ = edist (z 1) (z' 1) := by rw [edist_dist, Real.dist_eq]
        _ ≤ edist z z' := edist_le_pi_edist z z' 1
  have hLcoe : ENNReal.ofReal (Lam + κ) = (L' : ENNReal) := by
    change ENNReal.ofReal (L' : ℝ) = (L' : ENNReal)
    exact ENNReal.ofReal_coe_nnreal
  refine edist_pi_le_iff.2 fun i => ?_
  have h1 := hmain z hz z' hz' i
  have h2 : |z' i - z i| ≤ ‖z' - z‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (z' - z) i
  have h3 : |Y z' i - Y z i| ≤ |Y z' i - Y z i - b z * (z' i - z i)| + |b z * (z' i - z i)| := by
    simpa using abs_add_le (Y z' i - Y z i - b z * (z' i - z i)) (b z * (z' i - z i))
  have hreal : |Y z i - Y z' i| ≤ (Lam + κ) * ‖z - z'‖ := by
    rw [abs_sub_comm]
    calc
      |Y z' i - Y z i| ≤ κ * ‖z' - z‖ + |b z| * |z' i - z i| := by rw [abs_mul] at h3; linarith
      _ ≤ κ * ‖z' - z‖ + Lam * ‖z' - z‖ :=
          add_le_add le_rfl (mul_le_mul hbz h2 (abs_nonneg _) (by linarith [hlam, hLam]))
      _ = (Lam + κ) * ‖z - z'‖ := by rw [norm_sub_rev]; ring
  calc
    edist (Y z i) (Y z' i) = ENNReal.ofReal |Y z i - Y z' i| := by rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal ((Lam + κ) * ‖z - z'‖) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (Lam + κ) * ENNReal.ofReal ‖z - z'‖ := ENNReal.ofReal_mul hL0
    _ = (L' : ENNReal) * ENNReal.ofReal ‖z - z'‖ := by rw [hLcoe]
    _ ≤ (L' : ENNReal) * edist z z' := by gcongr

/-! ### Part 4: Robin derivative and `bD + r T'` inequality -/

private lemma continuousOn_b {U : Set E3} {lam Lam C₀ : ℝ} (hC₀ : 0 < C₀)
    (S : OneSided 0 U lam Lam C₀) {α : ℝ} {b : (Fin 2 → ℝ) → ℝ} {dir : Prop}
    (hbc : BoundaryCondition S α b dir) :
    ContinuousOn b {z : Fin 2 → ℝ | onPlane 0 z ∈ U} := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  refine ⟨ε / C₀, div_pos hε hC₀, fun z' hz' hdist => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  calc
    |b z' - b z| ≤ C₀ * ‖z' - z‖ := hbc.weight_lip z' z hz' hz
    _ < C₀ * (ε / C₀) := mul_lt_mul_of_pos_left hdist hC₀
    _ = ε := mul_div_cancel₀ ε hC₀.ne'

private lemma robin_deriv {U : Set E3} {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hC₀ : 0 < C₀) (S : OneSided 0 U lam Lam C₀)
    {α : ℝ} {b : (Fin 2 → ℝ) → ℝ} {dir : Prop} (hbc : BoundaryCondition S α b dir)
    (p : E3) (Ap : Mat3) (K r r₁ : ℝ) (hK : 1 ≤ K) (hr : 0 < r) (hr₁ : r < r₁)
    (hrho : ∀ y, ‖y - p‖ ^ 2 ≤ K * rho Ap⁻¹ p y)
    (hU : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U) :
    HasDerivAt
      (fun x => 2 * α * ∫ z : Fin 2 → ℝ,
        wt Ap⁻¹ p x (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2)
      (12 * α * r * ∫ z : Fin 2 → ℝ,
        wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2) r := by
  have hr₁0 : 0 < r₁ := lt_trans hr hr₁
  let O : Set (Fin 2 → ℝ) := {z | onPlane 0 z ∈ U}
  have hcont_v : ContinuousOn (fun z : Fin 2 → ℝ => S.v (onPlane 0 z)) O :=
    S.contv.comp (continuous_onPlane 0).continuousOn (fun z hz => ⟨hz, by simp [onPlane]⟩)
  have hcont_bv2 : ContinuousOn (fun z : Fin 2 → ℝ => b z * S.v (onPlane 0 z) ^ 2) O :=
    (continuousOn_b hC₀ S hbc).mul (hcont_v.pow 2)
  let F : ℝ → (Fin 2 → ℝ) → ℝ := fun x z =>
    wt Ap⁻¹ p x (onPlane 0 z) ^ 3 * (b z * S.v (onPlane 0 z) ^ 2)
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun x z =>
    6 * x * wt Ap⁻¹ p x (onPlane 0 z) ^ 2 * (b z * S.v (onPlane 0 z) ^ 2)
  let ε : ℝ := min r (r₁ - r) / 2
  have hε : 0 < ε := div_pos (lt_min hr (sub_pos.2 hr₁)) two_pos
  have hball : ∀ x ∈ Metric.ball r ε, 0 < x ∧ x < r₁ := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have h1 : ε ≤ r / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h2 : ε ≤ (r₁ - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith, by linarith⟩
  let Kset : Set (Fin 2 → ℝ) := {z | rho Ap⁻¹ p (onPlane 0 z) ≤ r₁ ^ 2}
  have hKcomp : IsCompact Kset := isCompact_rho_le Ap⁻¹ p K (r₁ ^ 2) (by linarith) hrho
  have hKO : Kset ⊆ O := fun z hz => hU (onPlane 0 z) hz (by simp [onPlane])
  have ⟨Mv, hMv0, hMv⟩ : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ z ∈ Kset, S.v (onPlane 0 z) ^ 2 ≤ Mv := by
    by_cases hne : Kset.Nonempty
    · obtain ⟨z₀, _, hz₀⟩ := hKcomp.exists_isMaxOn hne ((hcont_v.pow 2).mono hKO)
      exact ⟨S.v (onPlane 0 z₀) ^ 2, sq_nonneg _, fun z hz => hz₀ hz⟩
    · exact ⟨0, le_rfl, fun z hz => (hne ⟨z, hz⟩).elim⟩
  let bound : (Fin 2 → ℝ) → ℝ := Kset.indicator fun _ => 6 * r₁ ^ 5 * Lam * Mv
  have hF_meas : ∀ᶠ x in nhds r, AEStronglyMeasurable (F x) volume := by
    filter_upwards [Metric.ball_mem_nhds r hε] with x hx
    exact (continuous_wt_pow_mul S.isOpen Ap⁻¹ p x r₁ (hball x hx).1 (hball x hx).2 hU 2 _
      hcont_bv2).aestronglyMeasurable
  have hF_int : Integrable (F r) volume :=
    integrable_wt_pow_mul S.isOpen Ap⁻¹ p K r r₁ (by linarith) hr hr₁ hrho hU 2 _ hcont_bv2
  have hF'_meas : AEStronglyMeasurable (F' r) volume := by
    have hc := (continuous_wt_pow_mul S.isOpen Ap⁻¹ p r r₁ hr hr₁ hU 1 _ hcont_bv2).const_mul (6 * r)
    have heq : F' r = fun z => (6 * r) * (wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * (b z * S.v (onPlane 0 z) ^ 2)) := by
      ext z; dsimp only [F']; ring
    rw [heq]
    exact hc.aestronglyMeasurable
  have hbound_le : ∀ᵐ z ∂volume, ∀ x ∈ Metric.ball r ε, ‖F' x z‖ ≤ bound z := by
    refine Filter.Eventually.of_forall fun z x hx => ?_
    obtain ⟨hx0, hxr1⟩ := hball x hx
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ Kset
    · simp only [bound, Set.indicator_apply, if_pos hz]
      have hzU : onPlane 0 z ∈ U := hKO hz
      have hbz0 : 0 ≤ b z := le_trans hlam.le (hbc.weight_lower z hzU)
      have hbz : b z ≤ Lam := hbc.weight_upper z hzU
      have hv2 : S.v (onPlane 0 z) ^ 2 ≤ Mv := hMv z hz
      have hrho0 : 0 ≤ rho Ap⁻¹ p (onPlane 0 z) := by
        have h1 := hrho (onPlane 0 z)
        nlinarith [sq_nonneg ‖onPlane 0 z - p‖]
      have hwt0 : 0 ≤ wt Ap⁻¹ p x (onPlane 0 z) := le_max_right _ _
      have hwt_le : wt Ap⁻¹ p x (onPlane 0 z) ≤ r₁ ^ 2 :=
        max_le (by nlinarith) (sq_nonneg r₁)
      have hF'0 : 0 ≤ F' x z := by
        dsimp only [F']
        positivity
      rw [abs_of_nonneg hF'0]
      dsimp only [F']
      have hwt2 : wt Ap⁻¹ p x (onPlane 0 z) ^ 2 ≤ r₁ ^ 4 := by
        calc
          wt Ap⁻¹ p x (onPlane 0 z) ^ 2 ≤ (r₁ ^ 2) ^ 2 := pow_le_pow_left₀ hwt0 hwt_le 2
          _ = r₁ ^ 4 := by ring
      have hbv : b z * S.v (onPlane 0 z) ^ 2 ≤ Lam * Mv :=
        mul_le_mul hbz hv2 (sq_nonneg _) (le_trans hlam.le hLam)
      have h1 : 6 * x * wt Ap⁻¹ p x (onPlane 0 z) ^ 2 ≤ 6 * r₁ ^ 5 := by
        have hxwt : x * wt Ap⁻¹ p x (onPlane 0 z) ^ 2 ≤ r₁ * r₁ ^ 4 :=
          mul_le_mul hxr1.le hwt2 (sq_nonneg _) (by linarith)
        calc
          6 * x * wt Ap⁻¹ p x (onPlane 0 z) ^ 2 = 6 * (x * wt Ap⁻¹ p x (onPlane 0 z) ^ 2) := by ring
          _ ≤ 6 * (r₁ * r₁ ^ 4) := by linarith
          _ = 6 * r₁ ^ 5 := by ring
      calc
        6 * x * wt Ap⁻¹ p x (onPlane 0 z) ^ 2 * (b z * S.v (onPlane 0 z) ^ 2)
            ≤ 6 * r₁ ^ 5 * (Lam * Mv) :=
          mul_le_mul h1 hbv (mul_nonneg hbz0 (sq_nonneg _)) (by positivity)
        _ = 6 * r₁ ^ 5 * Lam * Mv := by ring
    · simp only [bound, Set.indicator_apply, if_neg hz]
      have hgt : r₁ ^ 2 < rho Ap⁻¹ p (onPlane 0 z) :=
        not_le.1 (show ¬ rho Ap⁻¹ p (onPlane 0 z) ≤ r₁ ^ 2 from hz)
      have hw0 : wt Ap⁻¹ p x (onPlane 0 z) = 0 := max_eq_right (by nlinarith)
      simp [F', hw0]
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff hKcomp.isClosed.measurableSet).2
      (continuousOn_const.integrableOn_compact hKcomp)
  have hdiff : ∀ᵐ z ∂volume, ∀ x ∈ Metric.ball r ε, HasDerivAt (fun x => F x z) (F' x z) x :=
    Filter.Eventually.of_forall fun z x _ =>
      (hasDerivAt_wt_cube (rho Ap⁻¹ p (onPlane 0 z)) x).mul_const (b z * S.v (onPlane 0 z) ^ 2)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r hε) hF_meas hF_int hF'_meas hbound_le hbound_int hdiff).2
  have hscaled := hmain.const_mul (2 * α)
  have hfun_eq : (fun x => 2 * α * ∫ z : Fin 2 → ℝ, F x z) =
      (fun x => 2 * α * ∫ z : Fin 2 → ℝ,
        wt Ap⁻¹ p x (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2) := by
    ext x; congr 1; congr 1; ext z; dsimp only [F]; ring
  have hder_eq : 2 * α * ∫ z : Fin 2 → ℝ, F' r z =
      12 * α * r * ∫ z : Fin 2 → ℝ,
        wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2 := by
    have hpull : ∫ z : Fin 2 → ℝ, F' r z =
        (6 * r) * ∫ z : Fin 2 → ℝ,
          wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2 := by
      rw [← integral_const_mul]
      congr 1; ext z; dsimp only [F']; ring
    rw [hpull]
    ring
  rw [hfun_eq, hder_eq] at hscaled
  exact hscaled

private lemma robin_bD_ineq {U : Set E3} {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hC₀ : 0 < C₀) (S : OneSided 0 U lam Lam C₀)
    {α : ℝ} {b : (Fin 2 → ℝ) → ℝ} {dir : Prop} (hbc : BoundaryCondition S α b dir)
    (hndir : ¬dir) (p : E3) (Ap : Mat3) (K r r₁ : ℝ) (hK : 1 ≤ K) (hr : 0 < r) (hr₁ : r < r₁)
    (hr₁K : K * r₁ ^ 2 ≤ 1)
    (hMsym : (Ap⁻¹)ᵀ = Ap⁻¹)
    (hAp : Ap * Ap⁻¹ = 1)
    (hMbd : ∀ i j, |Ap⁻¹ i j| ≤ K)
    (hrho : ∀ y, ‖y - p‖ ^ 2 ≤ K * rho Ap⁻¹ p y)
    (hzzbd : ∀ y, ‖zz Ap⁻¹ p y‖ ≤ K * ‖y - p‖)
    (hgamX : ∀ y ∈ U, 0 ≤ y 2 → y ≠ p →
      K⁻¹ ≤ S.gam Ap p y ∧ ‖S.X Ap p y‖ ≤ K * ‖y - p‖ ∧
        zz Ap⁻¹ p y ⬝ᵥ S.X Ap p y = rho Ap⁻¹ p y)
    (hXcont : ContinuousOn (S.X Ap p) (U ∩ {y | 0 ≤ y 2}))
    (hXcont_mir : ContinuousOn (S.X (mirM Ap) (mir p)) (U ∩ {y | 0 ≤ y 2}))
    (hDX : ∀ y ∈ U, 0 < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
      DifferentiableAt ℝ (S.X Ap p) y ∧
      ∀ a k, |fderiv ℝ (S.X Ap p) y (Pi.single k 1) a - (if a = k then 1 else 0)| ≤ K * ‖y - p‖)
    (hU : ∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U) :
    let T := 2 * α * ∫ z : Fin 2 → ℝ,
      wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2
    let T' := 12 * α * r * ∫ z : Fin 2 → ℝ,
      wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2
    let C := 2 * ((2 * C₀ + 4 * Lam) * K ^ 2) / lam
    7 * T - C * r * T ≤ S.bD Ap p r + S.bD (mirM Ap) (mir p) r + r * T' := by
  intro T T' C
  let O : Set (Fin 2 → ℝ) := {z | onPlane 0 z ∈ U}
  let O' : Set (Fin 2 → ℝ) := {z | rho Ap⁻¹ p (onPlane 0 z) < min (r₁ ^ 2) ((2 * r) ^ 2)}
  have hO'_open : IsOpen O' :=
    isOpen_lt ((continuous_rho Ap⁻¹ p).comp (continuous_onPlane 0)) continuous_const
  have hO'_sub : O' ⊆ O := fun z hz => hU (onPlane 0 z) (hz.le.trans (min_le_left _ _)) (by simp [onPlane])
  let f : (Fin 2 → ℝ) → ℝ := fun z => S.v (onPlane 0 z) ^ 2
  let m : (Fin 2 → ℝ) → ℝ := fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 3
  let Y : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z j => b z * S.X Ap p (onPlane 0 z) (Fin.castSucc j)
  let κ : ℝ := (2 * C₀ + 4 * Lam) * K ^ 2 * r
  have hK0 : 0 < K := by linarith
  have hκ0 : 0 ≤ κ := by
    have hLam0 : 0 < Lam := lt_of_lt_of_le hlam hLam
    dsimp only [κ]; positivity
  -- Continuity helpers on `O`
  have hcont_v : ContinuousOn (fun z => S.v (onPlane 0 z)) O :=
    S.contv.comp (continuous_onPlane 0).continuousOn (fun z hz => ⟨hz, by simp [onPlane]⟩)
  have hcont_g : ContinuousOn (fun z => S.g (onPlane 0 z)) O :=
    S.contg.comp (continuous_onPlane 0).continuousOn (fun z hz => ⟨hz, by simp [onPlane]⟩)
  have hcont_b : ContinuousOn b O := continuousOn_b hC₀ S hbc
  have hcont_X : ContinuousOn (fun z => S.X Ap p (onPlane 0 z)) O :=
    hXcont.comp (continuous_onPlane 0).continuousOn (fun z hz => ⟨hz, by simp [onPlane]⟩)
  -- `f` is `C¹` on `O'` with derivative `2 v g_j`
  let L_v : (Fin 2 → ℝ) → ((Fin 2 → ℝ) →L[ℝ] ℝ) := fun z =>
    ∑ j : Fin 2, S.g (onPlane 0 z) (Fin.castSucc j) •
      (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ)
  let L_f : (Fin 2 → ℝ) → ((Fin 2 → ℝ) →L[ℝ] ℝ) := fun z =>
    S.v (onPlane 0 z) • L_v z + S.v (onPlane 0 z) • L_v z
  have hf_deriv : ∀ z ∈ O', HasFDerivAt f (L_f z) z := fun z hz => by
    have hsq : f = fun w => S.v (onPlane 0 w) * S.v (onPlane 0 w) := by ext w; dsimp only [f]; ring
    rw [hsq]
    exact (hbc.tangential z (hO'_sub hz)).mul (hbc.tangential z (hO'_sub hz))
  have hLv_cont : ContinuousOn L_v O' := by
    have h0 : ContinuousOn (fun z => S.g (onPlane 0 z) 0 •
        (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) O' :=
      ((continuous_apply 0).comp_continuousOn (hcont_g.mono hO'_sub)).smul continuousOn_const
    have h1 : ContinuousOn (fun z => S.g (onPlane 0 z) 1 •
        (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) O' :=
      ((continuous_apply 1).comp_continuousOn (hcont_g.mono hO'_sub)).smul continuousOn_const
    have heq : L_v = fun z =>
        S.g (onPlane 0 z) 0 • (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
        S.g (onPlane 0 z) 1 • (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) := by
      ext z v; simp [L_v, Fin.sum_univ_two]
    rw [heq]
    exact h0.add h1
  have hLf_cont : ContinuousOn L_f O' :=
    ((hcont_v.mono hO'_sub).smul hLv_cont).add ((hcont_v.mono hO'_sub).smul hLv_cont)
  have hf_c1 : ContDiffOn ℝ 1 f O' := by
    have hdiff : DifferentiableOn ℝ f O' :=
      fun z hz => (hf_deriv z hz).differentiableAt.differentiableWithinAt
    have hfw_eq : ∀ z ∈ O', fderivWithin ℝ f O' z = L_f z :=
      fun z hz => (hf_deriv z hz).hasFDerivWithinAt.fderivWithin (hO'_open.uniqueDiffWithinAt hz)
    have hcd0 : ContDiffOn ℝ 0 (fderivWithin ℝ f O') O' :=
      contDiffOn_zero.2 (hLf_cont.congr hfw_eq)
    have h := (contDiffOn_succ_iff_fderivWithin (n := 0) hO'_open.uniqueDiffOn).2
      ⟨hdiff, by simp, hcd0⟩
    simpa using h
  have hf_fderiv_eval : ∀ z ∈ O', ∀ i : Fin 2,
      fderiv ℝ f z (Pi.single i 1) = 2 * S.v (onPlane 0 z) * S.g (onPlane 0 z) (Fin.castSucc i) := by
    intro z hz i
    rw [(hf_deriv z hz).fderiv]
    fin_cases i <;> simp [L_f, L_v, Fin.sum_univ_two] <;> ring
  -- `m` properties
  obtain ⟨hm_c1, hm_fderiv⟩ := contDiff_and_fderiv_wt_cube hMsym p r
  have hm0 : ∀ z, 0 ≤ m z := fun z => pow_nonneg (le_max_right _ _) 3
  have hSr_comp : IsCompact {z : Fin 2 → ℝ | rho Ap⁻¹ p (onPlane 0 z) ≤ r ^ 2} :=
    isCompact_rho_le Ap⁻¹ p K (r ^ 2) (by linarith) hrho
  have hsupp_m : Function.support m ⊆ {z : Fin 2 → ℝ | rho Ap⁻¹ p (onPlane 0 z) ≤ r ^ 2} := by
    intro z hz
    simp only [Function.mem_support, ne_eq] at hz
    change rho Ap⁻¹ p (onPlane 0 z) ≤ r ^ 2
    by_contra hgt
    push_neg at hgt
    exact hz (by simp [m, wt, max_eq_right (by linarith : r ^ 2 - rho Ap⁻¹ p (onPlane 0 z) ≤ 0)])
  have htsupp_sub_Sr : tsupport m ⊆ {z : Fin 2 → ℝ | rho Ap⁻¹ p (onPlane 0 z) ≤ r ^ 2} :=
    closure_minimal hsupp_m hSr_comp.isClosed
  have hmc : HasCompactSupport m := hSr_comp.of_isClosed_subset isClosed_closure htsupp_sub_Sr
  have hmO' : tsupport m ⊆ O' := fun z hz => by
    have hle : rho Ap⁻¹ p (onPlane 0 z) ≤ r ^ 2 := htsupp_sub_Sr hz
    have h1 : rho Ap⁻¹ p (onPlane 0 z) < r₁ ^ 2 :=
      lt_of_le_of_lt hle (pow_lt_pow_left₀ hr₁ hr.le (by norm_num))
    have h2 : rho Ap⁻¹ p (onPlane 0 z) < (2 * r) ^ 2 :=
      lt_of_le_of_lt hle (pow_lt_pow_left₀ (by linarith) hr.le (by norm_num))
    exact lt_min h1 h2
  -- `Y` properties from Part 5
  obtain ⟨hY_all, ⟨L', hYlip_O'⟩⟩ := Y_ibp_hypotheses hlam hLam hC₀ S hbc p Ap K r r₁ hK hr hr₁
    hr₁K hMsym hMbd hrho hzzbd (fun y hy hy0 hyp => (hgamX y hy hy0 hyp).2.1) hXcont hDX hU
  have hY : ∀ z ∈ O', ∀ᶠ z' in nhds z, ∀ i, |Y z' i - Y z i - b z * (z' i - z i)| ≤ κ * ‖z' - z‖ :=
    fun z hz => Filter.eventually_of_mem (hO'_open.mem_nhds hz) (fun z' hz' => hY_all z hz z' hz')
  have hYlip : ∃ L', LipschitzOnWith L' Y (tsupport m) := ⟨L', hYlip_O'.mono hmO'⟩
  -- Apply `plane_ibp`
  have hibp := plane_ibp O' hO'_open f m b Y κ hκ0 (fun z _ => sq_nonneg _) hf_c1
    hm0 hm_c1 hmc hmO' (hcont_b.mono hO'_sub) hY hYlip
  -- Relate `bD sum` to the first integral of `plane_ibp`
  obtain ⟨_, _, hwt_mir, _, hwt0⟩ := onPlane_symmetries S hbc p Ap hAp r r₁ hr hr₁ hU
  have hXi_int : Integrable (fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * S.Xi Ap p (onPlane 0 z) 2) :=
    integrable_wt_pow_mul S.isOpen Ap⁻¹ p K r r₁ (by linarith) hr hr₁ hrho hU 2 _
      ((continuous_apply (2 : Fin 3)).comp_continuousOn
        ((continuousOn_Xi S p Ap hXcont).comp (continuous_onPlane 0).continuousOn
          (fun z hz => ⟨hz, by simp [onPlane]⟩)))
  have hXi_mir_int : Integrable (fun z =>
      wt (mirM Ap)⁻¹ (mir p) r (onPlane 0 z) ^ 3 * S.Xi (mirM Ap) (mir p) (onPlane 0 z) 2) := by
    have heq : (fun z =>
        wt (mirM Ap)⁻¹ (mir p) r (onPlane 0 z) ^ 3 * S.Xi (mirM Ap) (mir p) (onPlane 0 z) 2) =
        fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * S.Xi (mirM Ap) (mir p) (onPlane 0 z) 2 := by
      ext z; rw [hwt_mir z]
    rw [heq]
    exact integrable_wt_pow_mul S.isOpen Ap⁻¹ p K r r₁ (by linarith) hr hr₁ hrho hU 2 _
      ((continuous_apply (2 : Fin 3)).comp_continuousOn
        ((continuousOn_Xi S (mir p) (mirM Ap) hXcont_mir).comp (continuous_onPlane 0).continuousOn
          (fun z hz => ⟨hz, by simp [onPlane]⟩)))
  have hbD_eq : S.bD Ap p r + S.bD (mirM Ap) (mir p) r =
      (-2 * α) * ∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1) := by
    simp only [OneSided.bD]
    rw [← integral_add hXi_int hXi_mir_int, ← integral_const_mul]
    congr 1
    ext z
    rw [hwt_mir z]
    by_cases hz : z ∈ O'
    · have hzU : onPlane 0 z ∈ U := hO'_sub hz
      have hXisum := Xi_add_mir_two S hbc p Ap hAp r r₁ hr hr₁ hU z hzU
      have hP2 := hbc.robin hndir z hzU
      have hf0 := hf_fderiv_eval z hz 0
      have hf1 := hf_fderiv_eval z hz 1
      have hsum_eq : ∑ i : Fin 2, Y z i * fderiv ℝ f z (Pi.single i 1) =
          Y z 0 * fderiv ℝ f z (Pi.single 0 1) + Y z 1 * fderiv ℝ f z (Pi.single 1 1) :=
        Fin.sum_univ_two _
      rw [hsum_eq, hf0, hf1]
      dsimp only [m, Y]
      have hcs0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
      have hcs1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
      rw [hcs0, hcs1]
      calc
        wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * S.Xi Ap p (onPlane 0 z) 2 +
            wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * S.Xi (mirM Ap) (mir p) (onPlane 0 z) 2
            = wt Ap⁻¹ p r (onPlane 0 z) ^ 3 *
                (S.Xi Ap p (onPlane 0 z) 2 + S.Xi (mirM Ap) (mir p) (onPlane 0 z) 2) := by ring
        _ = wt Ap⁻¹ p r (onPlane 0 z) ^ 3 *
              (-4 * (α * b z * S.v (onPlane 0 z)) *
                (S.X Ap p (onPlane 0 z) 0 * S.g (onPlane 0 z) 0 +
                 S.X Ap p (onPlane 0 z) 1 * S.g (onPlane 0 z) 1)) := by rw [hXisum, hP2]
        _ = -2 * α * (wt Ap⁻¹ p r (onPlane 0 z) ^ 3 *
              (b z * S.X Ap p (onPlane 0 z) 0 * (2 * S.v (onPlane 0 z) * S.g (onPlane 0 z) 0) +
               b z * S.X Ap p (onPlane 0 z) 1 * (2 * S.v (onPlane 0 z) * S.g (onPlane 0 z) 1))) := by
            ring
    · have hge : min (r₁ ^ 2) ((2 * r) ^ 2) ≤ rho Ap⁻¹ p (onPlane 0 z) :=
        not_lt.1 (show ¬ rho Ap⁻¹ p (onPlane 0 z) < min (r₁ ^ 2) ((2 * r) ^ 2) from hz)
      have hr_le_min : r ^ 2 ≤ min (r₁ ^ 2) ((2 * r) ^ 2) :=
        le_min (pow_le_pow_left₀ hr.le hr₁.le 2) (pow_le_pow_left₀ hr.le (by linarith) 2)
      have hw0 : wt Ap⁻¹ p r (onPlane 0 z) = 0 := max_eq_right (by linarith)
      simp [m, hw0]
  -- Bound the error term by `C * r * T`
  have hfm_int : Integrable (fun z => f z * m z) := by
    have heq : (fun z => f z * m z) = fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * S.v (onPlane 0 z) ^ 2 := by
      ext z; dsimp only [f, m]; ring
    rw [heq]
    exact integrable_wt_pow_mul S.isOpen Ap⁻¹ p K r r₁ (by linarith) hr hr₁ hrho hU 2 _ (hcont_v.pow 2)
  have hwbv2_int : Integrable (fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2) := by
    have heq : (fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2) =
        fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * (b z * S.v (onPlane 0 z) ^ 2) := by
      ext z; ring
    rw [heq]
    exact integrable_wt_pow_mul S.isOpen Ap⁻¹ p K r r₁ (by linarith) hr hr₁ hrho hU 2 _
      (hcont_b.mul (hcont_v.pow 2))
  have herr_le : 4 * α * κ * ∫ z, f z * m z ≤ C * r * T := by
    have hmono : ∫ z, lam * (f z * m z) ≤
        ∫ z, wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2 := by
      refine integral_mono (hfm_int.const_mul lam) hwbv2_int fun z => ?_
      by_cases hz : onPlane 0 z ∈ U
      · have hbl := hbc.weight_lower z hz
        have hnon : 0 ≤ f z * m z := mul_nonneg (sq_nonneg _) (hm0 z)
        have hle := mul_le_mul_of_nonneg_right hbl hnon
        dsimp only [f, m] at hle ⊢
        calc
          lam * (S.v (onPlane 0 z) ^ 2 * wt Ap⁻¹ p r (onPlane 0 z) ^ 3)
              ≤ b z * (S.v (onPlane 0 z) ^ 2 * wt Ap⁻¹ p r (onPlane 0 z) ^ 3) := hle
          _ = wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2 := by ring
      · simp [f, m, hwt0 z hz]
    rw [integral_const_mul] at hmono
    have hcoeff : 0 ≤ 2 * α * (2 * ((2 * C₀ + 4 * Lam) * K ^ 2) / lam) * r := by
      have hα := hbc.alpha_nonneg
      have hLam0 : 0 < Lam := lt_of_lt_of_le hlam hLam
      positivity
    have hstep : 2 * α * (2 * ((2 * C₀ + 4 * Lam) * K ^ 2) / lam) * r * (lam * ∫ z, f z * m z) ≤
        2 * α * (2 * ((2 * C₀ + 4 * Lam) * K ^ 2) / lam) * r *
          ∫ z, wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2 :=
      mul_le_mul_of_nonneg_left hmono hcoeff
    have hlhs : 2 * α * (2 * ((2 * C₀ + 4 * Lam) * K ^ 2) / lam) * r * (lam * ∫ z, f z * m z) =
        4 * α * κ * ∫ z, f z * m z := by
      dsimp only [κ]
      calc
        2 * α * (2 * ((2 * C₀ + 4 * Lam) * K ^ 2) / lam) * r * (lam * ∫ z, f z * m z)
            = 2 * α * (2 * ((2 * C₀ + 4 * Lam) * K ^ 2) / lam * lam) * r * ∫ z, f z * m z := by ring
        _ = 2 * α * (2 * ((2 * C₀ + 4 * Lam) * K ^ 2)) * r * ∫ z, f z * m z := by
            rw [div_mul_cancel₀ _ hlam.ne']
        _ = 4 * α * ((2 * C₀ + 4 * Lam) * K ^ 2 * r) * ∫ z, f z * m z := by ring
    have hrhs : 2 * α * (2 * ((2 * C₀ + 4 * Lam) * K ^ 2) / lam) * r *
          ∫ z, wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2 = C * r * T := by
      dsimp only [C, T]; ring
    linarith
  -- Compute `2 α I₂ + r T' ≥ 8 T`
  let g₂ : (Fin 2 → ℝ) → ℝ := fun z =>
    f z * (2 * b z * m z + ∑ i, Y z i * fderiv ℝ m z (Pi.single i 1))
  have hg₂_eq : ∀ z, g₂ z =
      wt Ap⁻¹ p r (onPlane 0 z) ^ 2 *
        (S.v (onPlane 0 z) ^ 2 * b z *
          (2 * wt Ap⁻¹ p r (onPlane 0 z) -
            6 * (S.X Ap p (onPlane 0 z) 0 * zz Ap⁻¹ p (onPlane 0 z) 0 +
                 S.X Ap p (onPlane 0 z) 1 * zz Ap⁻¹ p (onPlane 0 z) 1))) := by
    intro z
    dsimp only [g₂, f, m, Y]
    rw [Fin.sum_univ_two, hm_fderiv z 0, hm_fderiv z 1]
    have hcs0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    have hcs1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    rw [hcs0, hcs1]
    ring
  have hg₂_int : Integrable g₂ := by
    have hcont_inner : ContinuousOn (fun z : Fin 2 → ℝ =>
        S.v (onPlane 0 z) ^ 2 * b z *
          (2 * wt Ap⁻¹ p r (onPlane 0 z) -
            6 * (S.X Ap p (onPlane 0 z) 0 * zz Ap⁻¹ p (onPlane 0 z) 0 +
                 S.X Ap p (onPlane 0 z) 1 * zz Ap⁻¹ p (onPlane 0 z) 1))) O := by
      have hwt_c : ContinuousOn (fun z => wt Ap⁻¹ p r (onPlane 0 z)) O :=
        ((continuous_const.sub ((continuous_rho Ap⁻¹ p).comp (continuous_onPlane 0))).max
          continuous_const).continuousOn
      have hzz_c : ContinuousOn (fun z => zz Ap⁻¹ p (onPlane 0 z)) O :=
        ((continuous_zz Ap⁻¹ p).comp (continuous_onPlane 0)).continuousOn
      exact ((hcont_v.pow 2).mul hcont_b).mul
        ((continuousOn_const.mul hwt_c).sub (continuousOn_const.mul
          ((((continuous_apply (0 : Fin 3)).comp_continuousOn hcont_X).mul
            ((continuous_apply (0 : Fin 3)).comp_continuousOn hzz_c)).add
           (((continuous_apply (1 : Fin 3)).comp_continuousOn hcont_X).mul
            ((continuous_apply (1 : Fin 3)).comp_continuousOn hzz_c)))))
    have heq : g₂ = fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 2 *
        (S.v (onPlane 0 z) ^ 2 * b z *
          (2 * wt Ap⁻¹ p r (onPlane 0 z) -
            6 * (S.X Ap p (onPlane 0 z) 0 * zz Ap⁻¹ p (onPlane 0 z) 0 +
                 S.X Ap p (onPlane 0 z) 1 * zz Ap⁻¹ p (onPlane 0 z) 1))) := by
      ext z; exact hg₂_eq z
    rw [heq]
    exact integrable_wt_pow_mul S.isOpen Ap⁻¹ p K r r₁ (by linarith) hr hr₁ hrho hU 1 _ hcont_inner
  have hw2bv2_int : Integrable (fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2) := by
    have heq : (fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2) =
        fun z => wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * (b z * S.v (onPlane 0 z) ^ 2) := by
      ext z; ring
    rw [heq]
    exact integrable_wt_pow_mul S.isOpen Ap⁻¹ p K r r₁ (by linarith) hr hr₁ hrho hU 1 _
      (hcont_b.mul (hcont_v.pow 2))
  have h8T_le : 8 * T ≤ 2 * α * (∫ z, g₂ z) + r * T' := by
    have hrT' : r * T' =
        ∫ z, (12 * α * r ^ 2) * (wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2) := by
      rw [integral_const_mul]
      dsimp only [T']
      ring
    have h8T_eq : 8 * T =
        ∫ z, (16 * α) * (wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2) := by
      rw [integral_const_mul]
      dsimp only [T]
      ring
    rw [hrT', h8T_eq, ← integral_const_mul, ← integral_add (hg₂_int.const_mul (2 * α))
      (hw2bv2_int.const_mul (12 * α * r ^ 2))]
    refine integral_mono (hwbv2_int.const_mul (16 * α))
      ((hg₂_int.const_mul (2 * α)).add (hw2bv2_int.const_mul (12 * α * r ^ 2))) fun z => ?_
    change 16 * α * (wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2) ≤
      2 * α * g₂ z +
        12 * α * r ^ 2 * (wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2)
    rw [hg₂_eq z]
    -- Use `r² w² = w³ + ρ w²`
    have hrw : r ^ 2 * wt Ap⁻¹ p r (onPlane 0 z) ^ 2 =
        wt Ap⁻¹ p r (onPlane 0 z) ^ 3 +
        rho Ap⁻¹ p (onPlane 0 z) * wt Ap⁻¹ p r (onPlane 0 z) ^ 2 := by
      by_cases hpos : 0 ≤ r ^ 2 - rho Ap⁻¹ p (onPlane 0 z)
      · have hw : wt Ap⁻¹ p r (onPlane 0 z) = r ^ 2 - rho Ap⁻¹ p (onPlane 0 z) := max_eq_left hpos
        rw [hw]; ring
      · push_neg at hpos
        have hw : wt Ap⁻¹ p r (onPlane 0 z) = 0 := max_eq_right hpos.le
        rw [hw]; ring
    have hdiff_id : 2 * α *
        (wt Ap⁻¹ p r (onPlane 0 z) ^ 2 *
          (S.v (onPlane 0 z) ^ 2 * b z *
            (2 * wt Ap⁻¹ p r (onPlane 0 z) -
              6 * (S.X Ap p (onPlane 0 z) 0 * zz Ap⁻¹ p (onPlane 0 z) 0 +
                   S.X Ap p (onPlane 0 z) 1 * zz Ap⁻¹ p (onPlane 0 z) 1)))) +
        12 * α * r ^ 2 * (wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2) -
        16 * α * (wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2) =
        12 * α * wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2 *
          (rho Ap⁻¹ p (onPlane 0 z) -
            (S.X Ap p (onPlane 0 z) 0 * zz Ap⁻¹ p (onPlane 0 z) 0 +
             S.X Ap p (onPlane 0 z) 1 * zz Ap⁻¹ p (onPlane 0 z) 1)) := by
      have h1 : 12 * α * r ^ 2 * (wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2) =
          12 * α * (r ^ 2 * wt Ap⁻¹ p r (onPlane 0 z) ^ 2) * b z * S.v (onPlane 0 z) ^ 2 := by ring
      rw [h1, hrw]
      ring
    suffices hnon : 0 ≤ 12 * α * wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2 *
        (rho Ap⁻¹ p (onPlane 0 z) -
          (S.X Ap p (onPlane 0 z) 0 * zz Ap⁻¹ p (onPlane 0 z) 0 +
           S.X Ap p (onPlane 0 z) 1 * zz Ap⁻¹ p (onPlane 0 z) 1)) by linarith
    by_cases hz : onPlane 0 z ∈ U
    · have hbz0 : 0 ≤ b z := le_trans hlam.le (hbc.weight_lower z hz)
      have hα0 : 0 ≤ α := hbc.alpha_nonneg
      have hrem : 0 ≤ rho Ap⁻¹ p (onPlane 0 z) -
          (S.X Ap p (onPlane 0 z) 0 * zz Ap⁻¹ p (onPlane 0 z) 0 +
           S.X Ap p (onPlane 0 z) 1 * zz Ap⁻¹ p (onPlane 0 z) 1) := by
        by_cases hp : onPlane 0 z = p
        · rw [hp]; simp [rho, OneSided.X, zz]
        · obtain ⟨hgam_lo, _, hzX⟩ := hgamX (onPlane 0 z) hz (by simp [onPlane]) hp
          have hdot : zz Ap⁻¹ p (onPlane 0 z) 0 * S.X Ap p (onPlane 0 z) 0 +
              zz Ap⁻¹ p (onPlane 0 z) 1 * S.X Ap p (onPlane 0 z) 1 +
              zz Ap⁻¹ p (onPlane 0 z) 2 * S.X Ap p (onPlane 0 z) 2 =
              rho Ap⁻¹ p (onPlane 0 z) := by
            simpa [dotProduct, Fin.sum_univ_three] using hzX
          have h20 : S.A (onPlane 0 z) 2 0 = 0 := (hbc.block z hz 0).1
          have h21 : S.A (onPlane 0 z) 2 1 = 0 := (hbc.block z hz 1).1
          have hX2 : S.X Ap p (onPlane 0 z) 2 =
              (S.gam Ap p (onPlane 0 z))⁻¹ *
                (S.A (onPlane 0 z) 2 2 * zz Ap⁻¹ p (onPlane 0 z) 2) := by
            simp [OneSided.X, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h20, h21]
          have hA22 : lam ≤ S.A (onPlane 0 z) 2 2 := by
            have hl := S.lower (onPlane 0 z) hz (by simp [onPlane]) (Pi.single (2 : Fin 3) (1 : ℝ))
            simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hl
          have hgam0 : 0 ≤ (S.gam Ap p (onPlane 0 z))⁻¹ :=
            inv_nonneg.2 (le_trans (inv_nonneg.2 (by linarith)) hgam_lo)
          have hprod : 0 ≤ zz Ap⁻¹ p (onPlane 0 z) 2 * S.X Ap p (onPlane 0 z) 2 := by
            rw [hX2]
            have hsq : zz Ap⁻¹ p (onPlane 0 z) 2 *
                ((S.gam Ap p (onPlane 0 z))⁻¹ *
                  (S.A (onPlane 0 z) 2 2 * zz Ap⁻¹ p (onPlane 0 z) 2)) =
                (S.gam Ap p (onPlane 0 z))⁻¹ * S.A (onPlane 0 z) 2 2 *
                  zz Ap⁻¹ p (onPlane 0 z) 2 ^ 2 := by ring
            rw [hsq]
            exact mul_nonneg (mul_nonneg hgam0 (le_trans hlam.le hA22)) (sq_nonneg _)
          have hdot' : rho Ap⁻¹ p (onPlane 0 z) -
              (S.X Ap p (onPlane 0 z) 0 * zz Ap⁻¹ p (onPlane 0 z) 0 +
               S.X Ap p (onPlane 0 z) 1 * zz Ap⁻¹ p (onPlane 0 z) 1) =
              zz Ap⁻¹ p (onPlane 0 z) 2 * S.X Ap p (onPlane 0 z) 2 := by
            rw [← hdot]; ring
          rw [hdot']
          exact hprod
      positivity
    · simp [hwt0 z hz]
  -- Combine `plane_ibp`, `herr_le`, `h8T_le`, and `0 ≤ T`
  have hT0 : 0 ≤ T := by
    refine mul_nonneg (by linarith [hbc.alpha_nonneg]) (integral_nonneg fun z => ?_)
    by_cases hz : onPlane 0 z ∈ U
    · have hbz0 : 0 ≤ b z := le_trans hlam.le (hbc.weight_lower z hz)
      have hw0 : 0 ≤ wt Ap⁻¹ p r (onPlane 0 z) := le_max_right _ _
      positivity
    · simp [hwt0 z hz]
  have hibp_upper : (∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1)) + ∫ z, g₂ z ≤
      2 * κ * ∫ z, f z * m z := (abs_le.1 hibp).2
  have hmul : 2 * α * ((∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1)) + ∫ z, g₂ z) ≤
      2 * α * (2 * κ * ∫ z, f z * m z) :=
    mul_le_mul_of_nonneg_left hibp_upper (by linarith [hbc.alpha_nonneg])
  have hmul' : 2 * α * (∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1)) +
      2 * α * (∫ z, g₂ z) ≤ 4 * α * κ * ∫ z, f z * m z := by
    have h1 : 2 * α * ((∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1)) + ∫ z, g₂ z) =
        2 * α * (∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1)) + 2 * α * (∫ z, g₂ z) := by
      ring
    have h2 : 2 * α * (2 * κ * ∫ z, f z * m z) = 4 * α * κ * ∫ z, f z * m z := by ring
    linarith
  have hneg : (-2 * α) * ∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1) =
      -(2 * α * ∫ z, m z * ∑ i, Y z i * fderiv ℝ f z (Pi.single i 1)) := by ring
  rw [hbD_eq, hneg]
  linarith

/-- The boundary terms of the two centers `p` and `mir p` together. `T` is the Robin energy. -/
theorem boundary_terms {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC₀ : 0 < C₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (U : Set E3) (S : OneSided 0 U lam Lam C₀) (α : ℝ) (b : (Fin 2 → ℝ) → ℝ) (dir : Prop),
      BoundaryCondition S α b dir → ∀ (p : E3) (Ap : Mat3), 0 ≤ p 2 →
      Center S p Ap → Center S (mir p) (mirM Ap) → ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r₀ →
        (∀ y, rho Ap⁻¹ p y ≤ r₁ ^ 2 → 0 ≤ y 2 → y ∈ U) →
        ∃ T T' : ℝ → ℝ, ∀ r : ℝ, 0 < r → r < r₁ →
          0 ≤ T r ∧ HasDerivAt T (T' r) r ∧
          S.bH Ap p r + S.bH (mirM Ap) (mir p) r = 0 ∧
          S.bE Ap p r + S.bE (mirM Ap) (mir p) r = T r ∧
          7 * T r - C * r * T r ≤
            S.bD Ap p r + S.bD (mirM Ap) (mir p) r + r * T' r := by
  obtain ⟨K₁, hK₁, hcb⟩ := center_bounds hlam hLam hC₀
  obtain ⟨K₂, hK₂, hcd⟩ := center_derivative hlam hLam hC₀
  let K : ℝ := max K₁ K₂
  have hK : 1 ≤ K := le_trans hK₁ (le_max_left _ _)
  have hK0 : 0 < K := by linarith
  have hK1_le : K₁ ≤ K := le_max_left _ _
  have hK2_le : K₂ ≤ K := le_max_right _ _
  let C : ℝ := 2 * ((2 * C₀ + 4 * Lam) * K ^ 2) / lam
  let r₀ : ℝ := 1 / (4 * K)
  have hLam0 : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hC : 0 < C := by dsimp only [C]; positivity
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le : r₀ ≤ 1 := by
    dsimp only [r₀]
    rw [div_le_one (by linarith)]
    linarith
  refine ⟨C, r₀, hC, hr₀, hr₀_le, ?_⟩
  intro U S α b dir hbc p Ap _hp2 hCp hCmir r₁ hr₁ hr₁_le hU
  obtain ⟨hMsym, hAp, hMbd₁, _, hrhobd₁, hzzbd₁, hgamX₁⟩ := hcb 0 U S p Ap hCp
  obtain ⟨_, _, _, _, hrhobd_mir₁, _, hgamX_mir₁⟩ := hcb 0 U S (mir p) (mirM Ap) hCmir
  have hMbd : ∀ i j, |Ap⁻¹ i j| ≤ K := fun i j => (hMbd₁ i j).trans hK1_le
  have hrho : ∀ y, ‖y - p‖ ^ 2 ≤ K * rho Ap⁻¹ p y := fun y => by
    have h1 := (hrhobd₁ y).1
    have h2 : 0 ≤ rho Ap⁻¹ p y := by nlinarith [sq_nonneg ‖y - p‖]
    exact h1.trans (mul_le_mul_of_nonneg_right hK1_le h2)
  have hzzbd : ∀ y, ‖zz Ap⁻¹ p y‖ ≤ K * ‖y - p‖ := fun y =>
    (hzzbd₁ y).trans (mul_le_mul_of_nonneg_right hK1_le (norm_nonneg _))
  have hgamX : ∀ y ∈ U, 0 ≤ y 2 → y ≠ p →
      K⁻¹ ≤ S.gam Ap p y ∧ ‖S.X Ap p y‖ ≤ K * ‖y - p‖ ∧
        zz Ap⁻¹ p y ⬝ᵥ S.X Ap p y = rho Ap⁻¹ p y := fun y hy hy0 hyp => by
    obtain ⟨hglo, _, _, hX, hzX⟩ := hgamX₁ y hy hy0 hyp
    refine ⟨le_trans (inv_anti₀ (by linarith : 0 < K₁) hK1_le) hglo,
      hX.trans (mul_le_mul_of_nonneg_right hK1_le (norm_nonneg _)), hzX⟩
  have hDX : ∀ y ∈ U, 0 < y 2 → y ≠ p → ‖y - p‖ ≤ 1 →
      DifferentiableAt ℝ (S.X Ap p) y ∧
      ∀ a k, |fderiv ℝ (S.X Ap p) y (Pi.single k 1) a - (if a = k then 1 else 0)| ≤ K * ‖y - p‖ :=
    fun y hy hy0 hyp hyn => by
      obtain ⟨hdiff, hbd⟩ := (hcd 0 U S p Ap hCp y hy hy0 hyp hyn).2
      exact ⟨hdiff, fun a k => (hbd a k).trans (mul_le_mul_of_nonneg_right hK2_le (norm_nonneg _))⟩
  have hr₁K : K * r₁ ^ 2 ≤ 1 := by
    have h4Kr1 : r₁ * (4 * K) ≤ 1 :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * K)).1 (by simpa [r₀] using hr₁_le)
    have hr1_le1 : r₁ ≤ 1 := by nlinarith
    have hKr1_le1 : K * r₁ ≤ 1 := by nlinarith
    nlinarith
  by_cases hdir : dir
  · refine ⟨fun _ => 0, fun _ => 0, fun r hr hr_lt => ?_⟩
    obtain ⟨hbH, _⟩ := bH_bE_sum S hbc p Ap hAp r r₁ hr hr_lt hU
    obtain ⟨hbE, hbD⟩ := dirichlet_case S hbc hdir p Ap hAp r r₁ hr hr_lt hU
    refine ⟨le_rfl, hasDerivAt_const r 0, hbH, hbE, ?_⟩
    rw [hbD]
    simp
  · let T : ℝ → ℝ := fun r => 2 * α * ∫ z : Fin 2 → ℝ,
      wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2
    let T' : ℝ → ℝ := fun r => 12 * α * r * ∫ z : Fin 2 → ℝ,
      wt Ap⁻¹ p r (onPlane 0 z) ^ 2 * b z * S.v (onPlane 0 z) ^ 2
    have hXcont : ContinuousOn (S.X Ap p) (U ∩ {y | 0 ≤ y 2}) :=
      continuousOn_X S p Ap K hK hrho (fun y hy hy0 hyp =>
        ⟨(hgamX y hy hy0 hyp).1, (hgamX y hy hy0 hyp).2.1⟩)
    have hXcont_mir : ContinuousOn (S.X (mirM Ap) (mir p)) (U ∩ {y | 0 ≤ y 2}) :=
      continuousOn_X S (mir p) (mirM Ap) K₁ hK₁ (fun y => (hrhobd_mir₁ y).1)
        (fun y hy hy0 hyp => ⟨(hgamX_mir₁ y hy hy0 hyp).1, (hgamX_mir₁ y hy hy0 hyp).2.2.2.1⟩)
    refine ⟨T, T', fun r hr hr_lt => ?_⟩
    obtain ⟨_, _, _, _, hwt0⟩ := onPlane_symmetries S hbc p Ap hAp r r₁ hr hr_lt hU
    obtain ⟨hbH, hbE_dbl⟩ := bH_bE_sum S hbc p Ap hAp r r₁ hr hr_lt hU
    have hT0 : 0 ≤ T r := by
      refine mul_nonneg (by linarith [hbc.alpha_nonneg]) (integral_nonneg fun z => ?_)
      by_cases hz : onPlane 0 z ∈ U
      · have hbz0 : 0 ≤ b z := le_trans hlam.le (hbc.weight_lower z hz)
        have hw0 : 0 ≤ wt Ap⁻¹ p r (onPlane 0 z) := le_max_right _ _
        positivity
      · simp [hwt0 z hz]
    have hTd : HasDerivAt T (T' r) r :=
      robin_deriv hlam hLam hC₀ S hbc p Ap K r r₁ hK hr hr_lt hrho hU
    have hbE_eq : S.bE Ap p r + S.bE (mirM Ap) (mir p) r = T r := by
      rw [hbE_dbl]
      dsimp only [T]
      simp only [OneSided.bE]
      have hEq : ∫ z : Fin 2 → ℝ,
          wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * S.v (onPlane 0 z) * S.P (onPlane 0 z) 2 =
          α * ∫ z : Fin 2 → ℝ,
            wt Ap⁻¹ p r (onPlane 0 z) ^ 3 * b z * S.v (onPlane 0 z) ^ 2 := by
        rw [← integral_const_mul]
        congr 1
        ext z
        by_cases hz : onPlane 0 z ∈ U
        · rw [hbc.robin hdir z hz]; ring
        · simp [hwt0 z hz]
      rw [hEq]
      ring
    have hbD_ineq := robin_bD_ineq hlam hLam hC₀ S hbc hdir p Ap K r r₁ hK hr hr_lt hr₁K
      hMsym hAp hMbd hrho hzzbd hgamX hXcont hXcont_mir hDX hU
    exact ⟨hT0, hTd, hbH, hbE_eq, hbD_ineq⟩

end YauNodal.Boundary
