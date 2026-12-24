-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.CauchySpread

/-!
# The spread of small Cauchy data, for a function of any size
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

private lemma differentiableAt_a_mulVec_G {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    {z : E2} (hz : z ∈ box R) (hz1 : 0 < z 1) :
    DifferentiableAt ℝ (fun y => m.a y *ᵥ m.G y) z := by
  rw [differentiableAt_pi]
  intro i
  have hEq : (fun y => (m.a y *ᵥ m.G y) i) =
      fun y => m.a y i 0 * m.G y 0 + m.a y i 1 * m.G y 1 := by
    ext y
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hEq]
  have hG := differentiableAt_pi.mp (m.diff_G z hz hz1)
  exact ((m.diff_a z hz hz1 i 0).mul (hG 0)).add ((m.diff_a z hz hz1 i 1).mul (hG 1))

private lemma dvg2_const_smul (t : ℝ) {F : E2 → E2} {z : E2} (hF : DifferentiableAt ℝ F z) :
    dvg2 (fun y => t • F y) z = t * dvg2 F z := by
  have hhf : HasFDerivAt (fun y => t • F y) (t • fderiv ℝ F z) z :=
    hF.hasFDerivAt.const_smul t
  unfold dvg2
  rw [hhf.fderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma scale_cont_W {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) :
    ContinuousOn (fun z => t * m.W z) (box R ∩ {z | 0 ≤ z 1}) :=
  continuousOn_const.mul m.cont_W

private lemma scale_cont_G {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) :
    ContinuousOn (fun z => t • m.G z) (box R ∩ {z | 0 ≤ z 1}) :=
  m.cont_G.const_smul t

private lemma scale_grad_W {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) :
    ∀ z ∈ box R, 0 < z 1 →
      DifferentiableAt ℝ (fun y => t * m.W y) z ∧
        ∀ i, fderiv ℝ (fun y => t * m.W y) z (Pi.single i 1) = (t • m.G z) i := by
  intro z hz hz1
  obtain ⟨hdiff, hgrad⟩ := m.grad_W z hz hz1
  have hhf : HasFDerivAt (fun y => t • m.W y) (t • fderiv ℝ m.W z) z :=
    hdiff.hasFDerivAt.const_smul t
  have hEq : (fun y => t * m.W y) = fun y => t • m.W y := by
    ext y
    simp [smul_eq_mul]
  rw [hEq]
  refine ⟨hhf.differentiableAt, fun i => ?_⟩
  rw [hhf.fderiv]
  simp [hgrad i]

private lemma scale_grad_W_boundary {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) :
    ∀ x, |x| < R → HasDerivAt (fun x => t * m.W ![x, 0]) ((t • m.G ![x, 0]) 0) x := by
  intro x hx
  simpa [Pi.smul_apply, smul_eq_mul] using (m.grad_W_boundary x hx).const_mul t

private lemma scale_diff_G {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) :
    ∀ z ∈ box R, 0 < z 1 → DifferentiableAt ℝ (fun y => t • m.G y) z := by
  intro z hz hz1
  exact ((m.diff_G z hz hz1).hasFDerivAt.const_smul t).differentiableAt

private lemma scale_eqn {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) :
    ∀ z ∈ box R, 0 < z 1 →
      dvg2 (fun y => m.a y *ᵥ (t • m.G y)) z + m.d z * m.k ^ 2 * (t * m.W z) =
        m.c z * (t * m.W z) := by
  intro z hz hz1
  have hdiff : DifferentiableAt ℝ (fun y => m.a y *ᵥ m.G y) z :=
    differentiableAt_a_mulVec_G m hz hz1
  have hmul : (fun y => m.a y *ᵥ (t • m.G y)) = fun y => t • (m.a y *ᵥ m.G y) := by
    ext y
    simp only [Matrix.mulVec_smul]
  rw [hmul, dvg2_const_smul t hdiff]
  calc t * dvg2 (fun y => m.a y *ᵥ m.G y) z + m.d z * m.k ^ 2 * (t * m.W z)
      = t * (dvg2 (fun y => m.a y *ᵥ m.G y) z + m.d z * m.k ^ 2 * m.W z) := by ring
    _ = t * (m.c z * m.W z) := by rw [m.eqn z hz hz1]
    _ = m.c z * (t * m.W z) := by ring

private lemma scale_dirichlet {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) :
    m.dir → ∀ x, |x| < R → t * m.W ![x, 0] = 0 := by
  intro hdir x hx
  rw [m.dirichlet hdir x hx, mul_zero]

private lemma scale_robin {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) :
    ¬m.dir → ∀ x, |x| < R →
      (m.a ![x, 0] *ᵥ (t • m.G ![x, 0])) 1 = m.α * m.b x * (t * m.W ![x, 0]) := by
  intro hndir x hx
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, m.robin hndir x hx]
  ring

private def scale {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) :
    HalfModel R lam Lam C₀ where
  a := m.a
  d := m.d
  c := m.c
  b := m.b
  W := fun z => t * m.W z
  G := fun z => t • m.G z
  k := m.k
  α := m.α
  dir := m.dir
  symm := m.symm
  lower := m.lower
  upper := m.upper
  d_lower := m.d_lower
  d_upper := m.d_upper
  block := m.block
  cont_a := m.cont_a
  cont_d := m.cont_d
  diff_a := m.diff_a
  diff_d := m.diff_d
  bound_da := m.bound_da
  bound_dd := m.bound_dd
  cont_W := scale_cont_W m t
  cont_G := scale_cont_G m t
  grad_W := scale_grad_W m t
  grad_W_boundary := scale_grad_W_boundary m t
  diff_G := scale_diff_G m t
  eqn := scale_eqn m t
  bound_c := m.bound_c
  k_nonneg := m.k_nonneg
  α_nonneg := m.α_nonneg
  b_lower := m.b_lower
  b_upper := m.b_upper
  b_lip := m.b_lip
  dirichlet := scale_dirichlet m t
  robin := scale_robin m t

private lemma scale_vv {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) (y : E3) :
    (scale m t).vv y = t * m.vv y := by
  dsimp only [vv, scale]
  ring

private lemma scale_gg {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t : ℝ) (y : E3) :
    (scale m t).gg y = t • m.gg y := by
  ext i
  simp only [gg, scale, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change Real.exp (m.k * y 1) * (t * m.G (proj y) 0) =
      t * (Real.exp (m.k * y 1) * m.G (proj y) 0)
    ring
  · change Real.exp (m.k * y 1) * (m.k * (t * m.W (proj y))) =
      t * (Real.exp (m.k * y 1) * (m.k * m.W (proj y)))
    ring
  · change Real.exp (m.k * y 1) * (t * m.G (proj y) 1) =
      t * (Real.exp (m.k * y 1) * m.G (proj y) 1)
    ring

private lemma smul_dotProduct_smul (t : ℝ) (u : E3) :
    (t • u) ⬝ᵥ (t • u) = t ^ 2 * (u ⬝ᵥ u) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma scale_mass {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀) (t δ x s₀ r : ℝ) :
    (scale m t).mass δ x s₀ r = t ^ 2 * m.mass δ x s₀ r := by
  unfold mass
  have h : (fun y => (scale m t).vv y ^ 2) = fun y => t ^ 2 * m.vv y ^ 2 := by
    ext y
    rw [scale_vv]
    ring
  rw [h, integral_const_mul]

private lemma scale_cauchy_integral {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)
    (t δ ρ₁ : ℝ) :
    (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
      ((scale m t).vv (onPlane δ z) ^ 2 +
        (scale m t).gg (onPlane δ z) ⬝ᵥ (scale m t).gg (onPlane δ z))) =
      t ^ 2 * ∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
        (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z)) := by
  have h : (fun z => (scale m t).vv (onPlane δ z) ^ 2 +
        (scale m t).gg (onPlane δ z) ⬝ᵥ (scale m t).gg (onPlane δ z)) =
      fun z => t ^ 2 * (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z)) := by
    ext z
    rw [scale_vv, scale_gg, smul_dotProduct_smul]
    ring
  rw [h, integral_const_mul]

/-- `cauchy_spread` without the normalization `mass ≤ 1`. -/
theorem cauchy_spread_hom (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ρ₁ ρ₂ δ₀ K θ : ℝ, 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < 1 ∧ 0 < δ₀ ∧ δ₀ < ρ₂ ∧ 1 ≤ K ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (m : HalfModel 1 lam Lam 1) (δ e M : ℝ), 0 ≤ δ → δ ≤ δ₀ → 0 < e → e ≤ 1 → 0 < M →
        (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
          (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z))) ≤ e * M →
        m.mass δ 0 0 ρ₁ ≤ M → m.mass δ 0 0 ρ₂ ≤ K * e ^ θ * M := by
  obtain ⟨ρ₁, ρ₂, δ₀, K, θ, hρ₂, hρ₂₁, hρ₁, hδ₀, hδ₀ρ₂, hK, hθ0, hθ1, hspread⟩ :=
    cauchy_spread hlam hLam
  refine ⟨ρ₁, ρ₂, δ₀, K, θ, hρ₂, hρ₂₁, hρ₁, hδ₀, hδ₀ρ₂, hK, hθ0, hθ1, ?_⟩
  intro m δ e M hδ0 hδ hε0 hε1 hM hcauchy hmass
  let t : ℝ := (Real.sqrt M)⁻¹
  have ht_sq : t ^ 2 = M⁻¹ := by
    simp only [t, inv_pow, Real.sq_sqrt hM.le]
  have hcauchy₁ : (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
      ((scale m t).vv (onPlane δ z) ^ 2 +
        (scale m t).gg (onPlane δ z) ⬝ᵥ (scale m t).gg (onPlane δ z))) ≤ e := by
    rw [scale_cauchy_integral, ht_sq]
    calc M⁻¹ * ∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
          (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z))
        ≤ M⁻¹ * (e * M) := mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hM.le)
      _ = e := by rw [mul_left_comm]; simp [hM.ne']
  have hmass₁ : (scale m t).mass δ 0 0 ρ₁ ≤ 1 := by
    rw [scale_mass, ht_sq]
    calc M⁻¹ * m.mass δ 0 0 ρ₁
        ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hM.le)
      _ = 1 := by simp [hM.ne']
  have hres : (scale m t).mass δ 0 0 ρ₂ ≤ K * e ^ θ :=
    hspread (scale m t) δ e hδ0 hδ hε0 hε1 hcauchy₁ hmass₁
  rw [scale_mass, ht_sq] at hres
  calc m.mass δ 0 0 ρ₂
      = (M⁻¹ * m.mass δ 0 0 ρ₂) * M := by rw [mul_comm M⁻¹, mul_assoc]; simp [hM.ne']
    _ ≤ K * e ^ θ * M := mul_le_mul_of_nonneg_right hres hM.le

end YauNodal.Boundary.HalfModel
