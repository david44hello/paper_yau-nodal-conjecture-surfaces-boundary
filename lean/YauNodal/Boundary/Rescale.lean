-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.ModelProps

/-!
# Rescaling of the planar model
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {R lam Lam C₀ : ℝ}

private def σ2 (x₀ μ : ℝ) (z : E2) : E2 := ![x₀ + μ * z 0, μ * z 1]

private lemma σ2_apply_zero (x₀ μ : ℝ) (z : E2) : σ2 x₀ μ z 0 = x₀ + μ * z 0 := by simp [σ2]

private lemma σ2_apply_one (x₀ μ : ℝ) (z : E2) : σ2 x₀ μ z 1 = μ * z 1 := by simp [σ2]

private lemma σ2_eq (x₀ μ : ℝ) (z : E2) : σ2 x₀ μ z = ![x₀, 0] + μ • z := by
  ext i; fin_cases i <;> simp [σ2]

private lemma hasFDerivAt_σ2 (x₀ μ : ℝ) (z : E2) :
    HasFDerivAt (σ2 x₀ μ) (μ • ContinuousLinearMap.id ℝ E2) z := by
  have h : σ2 x₀ μ = fun y => (![x₀, 0] : E2) + μ • y := funext (σ2_eq x₀ μ)
  rw [h]
  exact ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul μ).const_add (![x₀, 0] : E2)

private lemma continuous_σ2 (x₀ μ : ℝ) : Continuous (σ2 x₀ μ) :=
  continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_σ2 x₀ μ z).continuousAt

private lemma differentiableAt_comp_σ2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E2 → F} {x₀ μ : ℝ} {z : E2} (hf : DifferentiableAt ℝ f (σ2 x₀ μ z)) :
    DifferentiableAt ℝ (fun y => f (σ2 x₀ μ y)) z :=
  hf.comp z (hasFDerivAt_σ2 x₀ μ z).differentiableAt

private lemma fderiv_comp_σ2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E2 → F} {x₀ μ : ℝ} {z : E2} (hf : DifferentiableAt ℝ f (σ2 x₀ μ z)) (v : E2) :
    fderiv ℝ (fun y => f (σ2 x₀ μ y)) z v = μ • fderiv ℝ f (σ2 x₀ μ z) v := by
  have h := (hf.hasFDerivAt.comp z (hasFDerivAt_σ2 x₀ μ z)).fderiv
  change fderiv ℝ (f ∘ σ2 x₀ μ) z v = _
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul]

private lemma abs_affine_lt {x₀ μ x : ℝ} (hμ : 0 < μ) (hx : |x₀| + μ ≤ R) (hx1 : |x| < 1) :
    |x₀ + μ * x| < R := by
  calc |x₀ + μ * x| ≤ |x₀| + |μ * x| := abs_add_le _ _
    _ = |x₀| + μ * |x| := by rw [abs_mul, abs_of_pos hμ]
    _ < |x₀| + μ * 1 := by linarith [mul_lt_mul_of_pos_left hx1 hμ]
    _ ≤ R := by linarith

private lemma σ2_mem_box {x₀ μ : ℝ} (hμ : 0 < μ) (hx : |x₀| + μ ≤ R)
    {z : E2} (hz : z ∈ box 1) : σ2 x₀ μ z ∈ box R := by
  refine ⟨?_, ?_⟩
  · rw [σ2_apply_zero]
    exact abs_affine_lt hμ hx hz.1
  · rw [σ2_apply_one, abs_mul, abs_of_pos hμ]
    calc μ * |z 1| < μ * 1 := mul_lt_mul_of_pos_left hz.2 hμ
      _ ≤ R := by linarith [abs_nonneg x₀]

private lemma mapsTo_σ2 {x₀ μ : ℝ} (hμ : 0 < μ) (hx : |x₀| + μ ≤ R) :
    MapsTo (σ2 x₀ μ) (box 1 ∩ {z | 0 ≤ z 1}) (box R ∩ {z | 0 ≤ z 1}) := by
  rintro z ⟨hz, hz1⟩
  refine ⟨σ2_mem_box hμ hx hz, ?_⟩
  show 0 ≤ σ2 x₀ μ z 1
  rw [σ2_apply_one]
  exact mul_nonneg hμ.le hz1

/-- The functions `W(x₀ + μ x, μ s)` with the rescaled coefficients are a model on the unit box. -/
theorem exists_rescale (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) :
    ∃ m' : HalfModel 1 lam Lam 1,
      (m'.a = fun z => m.a ![x₀ + μ * z 0, μ * z 1]) ∧
      (m'.d = fun z => m.d ![x₀ + μ * z 0, μ * z 1]) ∧
      (m'.c = fun z => μ ^ 2 * m.c ![x₀ + μ * z 0, μ * z 1]) ∧
      (m'.b = fun x => m.b (x₀ + μ * x)) ∧
      (m'.W = fun z => m.W ![x₀ + μ * z 0, μ * z 1]) ∧
      (m'.G = fun z => μ • m.G ![x₀ + μ * z 0, μ * z 1]) ∧
      (m'.k = μ * m.k) ∧
      (m'.α = μ * m.α) ∧
      (m'.dir = m.dir) := by
  refine ⟨{
    a := fun z => m.a (σ2 x₀ μ z)
    d := fun z => m.d (σ2 x₀ μ z)
    c := fun z => μ ^ 2 * m.c (σ2 x₀ μ z)
    b := fun x => m.b (x₀ + μ * x)
    W := fun z => m.W (σ2 x₀ μ z)
    G := fun z => μ • m.G (σ2 x₀ μ z)
    k := μ * m.k
    α := μ * m.α
    dir := m.dir
    symm := fun z hz hz1 =>
      m.symm (σ2 x₀ μ z) (σ2_mem_box hμ hx hz) (by rw [σ2_apply_one]; exact mul_nonneg hμ.le hz1)
    lower := fun z hz hz1 =>
      m.lower (σ2 x₀ μ z) (σ2_mem_box hμ hx hz) (by rw [σ2_apply_one]; exact mul_nonneg hμ.le hz1)
    upper := fun z hz hz1 =>
      m.upper (σ2 x₀ μ z) (σ2_mem_box hμ hx hz) (by rw [σ2_apply_one]; exact mul_nonneg hμ.le hz1)
    d_lower := fun z hz hz1 =>
      m.d_lower (σ2 x₀ μ z) (σ2_mem_box hμ hx hz) (by rw [σ2_apply_one]; exact mul_nonneg hμ.le hz1)
    d_upper := fun z hz hz1 =>
      m.d_upper (σ2 x₀ μ z) (σ2_mem_box hμ hx hz) (by rw [σ2_apply_one]; exact mul_nonneg hμ.le hz1)
    block := fun z hz hz1 =>
      m.block (σ2 x₀ μ z) (σ2_mem_box hμ hx hz) (by rw [σ2_apply_one, hz1, mul_zero])
    cont_a := fun i j =>
      (m.cont_a i j).comp (continuous_σ2 x₀ μ).continuousOn (mapsTo_σ2 hμ hx)
    cont_d :=
      m.cont_d.comp (continuous_σ2 x₀ μ).continuousOn (mapsTo_σ2 hμ hx)
    diff_a := fun z hz hz1 i j =>
      differentiableAt_comp_σ2 (f := fun w => m.a w i j)
        (m.diff_a (σ2 x₀ μ z) (σ2_mem_box hμ hx hz)
          (by rw [σ2_apply_one]; exact mul_pos hμ hz1) i j)
    diff_d := fun z hz hz1 =>
      differentiableAt_comp_σ2 (f := m.d)
        (m.diff_d (σ2 x₀ μ z) (σ2_mem_box hμ hx hz) (by rw [σ2_apply_one]; exact mul_pos hμ hz1))
    bound_da := by
      intro z hz hz1 i j l
      have hz' : σ2 x₀ μ z ∈ box R := σ2_mem_box hμ hx hz
      have hz1' : 0 < σ2 x₀ μ z 1 := by rw [σ2_apply_one]; exact mul_pos hμ hz1
      rw [fderiv_comp_σ2 (f := fun w => m.a w i j) (m.diff_a _ hz' hz1' i j),
        smul_eq_mul, abs_mul, abs_of_pos hμ]
      calc μ * |fderiv ℝ (fun w => m.a w i j) (σ2 x₀ μ z) (Pi.single l 1)|
          ≤ μ * C₀ := mul_le_mul_of_nonneg_left (m.bound_da _ hz' hz1' i j l) hμ.le
        _ ≤ 1 := hμC
    bound_dd := by
      intro z hz hz1 l
      have hz' : σ2 x₀ μ z ∈ box R := σ2_mem_box hμ hx hz
      have hz1' : 0 < σ2 x₀ μ z 1 := by rw [σ2_apply_one]; exact mul_pos hμ hz1
      rw [fderiv_comp_σ2 (f := m.d) (m.diff_d _ hz' hz1'), smul_eq_mul, abs_mul, abs_of_pos hμ]
      calc μ * |fderiv ℝ m.d (σ2 x₀ μ z) (Pi.single l 1)|
          ≤ μ * C₀ := mul_le_mul_of_nonneg_left (m.bound_dd _ hz' hz1' l) hμ.le
        _ ≤ 1 := hμC
    cont_W :=
      m.cont_W.comp (continuous_σ2 x₀ μ).continuousOn (mapsTo_σ2 hμ hx)
    cont_G :=
      (m.cont_G.comp (continuous_σ2 x₀ μ).continuousOn (mapsTo_σ2 hμ hx)).const_smul μ
    grad_W := by
      intro z hz hz1
      have hz' : σ2 x₀ μ z ∈ box R := σ2_mem_box hμ hx hz
      have hz1' : 0 < σ2 x₀ μ z 1 := by rw [σ2_apply_one]; exact mul_pos hμ hz1
      have ⟨hd, hg⟩ := m.grad_W (σ2 x₀ μ z) hz' hz1'
      refine ⟨differentiableAt_comp_σ2 (f := m.W) hd, fun i => ?_⟩
      rw [fderiv_comp_σ2 (f := m.W) hd, hg i]
      rfl
    grad_W_boundary := by
      intro x hx1
      have hσ : ∀ t : ℝ, σ2 x₀ μ ![t, 0] = ![x₀ + μ * t, 0] := fun t => by
        ext i; fin_cases i <;> simp [σ2]
      have hfun : (fun t : ℝ => m.W (σ2 x₀ μ ![t, 0])) =
          (fun t : ℝ => m.W ![t, 0]) ∘ (fun t : ℝ => x₀ + μ * t) := by
        funext t
        simp only [Function.comp_apply, hσ]
      have hval : (μ • m.G (σ2 x₀ μ ![x, 0])) 0 = m.G ![x₀ + μ * x, 0] 0 * μ := by
        rw [hσ, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hfun, hval]
      have haff : HasDerivAt (fun t : ℝ => x₀ + μ * t) μ x := by
        simpa using ((hasDerivAt_id x).const_mul μ).const_add x₀
      exact (m.grad_W_boundary (x₀ + μ * x) (abs_affine_lt hμ hx hx1)).comp x haff
    diff_G := fun z hz hz1 =>
      (differentiableAt_comp_σ2 (f := m.G)
        (m.diff_G (σ2 x₀ μ z) (σ2_mem_box hμ hx hz)
          (by rw [σ2_apply_one]; exact mul_pos hμ hz1))).const_smul μ
    eqn := by
      intro z hz hz1
      have hz' : σ2 x₀ μ z ∈ box R := σ2_mem_box hμ hx hz
      have hz1' : 0 < σ2 x₀ μ z 1 := by rw [σ2_apply_one]; exact mul_pos hμ hz1
      have hF_diff : DifferentiableAt ℝ (fun y => m.a y *ᵥ m.G y) (σ2 x₀ μ z) := by
        rw [differentiableAt_pi]
        intro i
        have hG := differentiableAt_pi.mp (m.diff_G (σ2 x₀ μ z) hz' hz1')
        have heq : (fun y => (m.a y *ᵥ m.G y) i) =
            fun y => m.a y i 0 * m.G y 0 + m.a y i 1 * m.G y 1 := by
          ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [heq]
        exact ((m.diff_a (σ2 x₀ μ z) hz' hz1' i 0).mul (hG 0)).add
          ((m.diff_a (σ2 x₀ μ z) hz' hz1' i 1).mul (hG 1))
      have hdvg : dvg2 (fun y => m.a (σ2 x₀ μ y) *ᵥ (μ • m.G (σ2 x₀ μ y))) z =
          μ ^ 2 * dvg2 (fun y => m.a y *ᵥ m.G y) (σ2 x₀ μ z) := by
        have hmul : (fun y => m.a (σ2 x₀ μ y) *ᵥ (μ • m.G (σ2 x₀ μ y))) =
            fun y => μ • (m.a (σ2 x₀ μ y) *ᵥ m.G (σ2 x₀ μ y)) := by
          ext y i
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
        rw [hmul]
        have hcomp : DifferentiableAt ℝ (fun y => m.a (σ2 x₀ μ y) *ᵥ m.G (σ2 x₀ μ y)) z :=
          differentiableAt_comp_σ2 hF_diff
        have hfd : fderiv ℝ (fun y => μ • (m.a (σ2 x₀ μ y) *ᵥ m.G (σ2 x₀ μ y))) z =
            μ • fderiv ℝ (fun y => m.a (σ2 x₀ μ y) *ᵥ m.G (σ2 x₀ μ y)) z :=
          (hcomp.hasFDerivAt.const_smul μ).fderiv
        simp only [dvg2, hfd, ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          fderiv_comp_σ2 hF_diff, Fin.sum_univ_two]
        ring
      rw [hdvg]
      have heqn := m.eqn (σ2 x₀ μ z) hz' hz1'
      calc μ ^ 2 * dvg2 (fun y => m.a y *ᵥ m.G y) (σ2 x₀ μ z) +
            m.d (σ2 x₀ μ z) * (μ * m.k) ^ 2 * m.W (σ2 x₀ μ z)
          = μ ^ 2 * (dvg2 (fun y => m.a y *ᵥ m.G y) (σ2 x₀ μ z) +
              m.d (σ2 x₀ μ z) * m.k ^ 2 * m.W (σ2 x₀ μ z)) := by ring
        _ = μ ^ 2 * (m.c (σ2 x₀ μ z) * m.W (σ2 x₀ μ z)) := by rw [heqn]
        _ = μ ^ 2 * m.c (σ2 x₀ μ z) * m.W (σ2 x₀ μ z) := by ring
    bound_c := by
      intro z hz hz1
      have hz' : σ2 x₀ μ z ∈ box R := σ2_mem_box hμ hx hz
      have hz1' : 0 < σ2 x₀ μ z 1 := by rw [σ2_apply_one]; exact mul_pos hμ hz1
      rw [abs_mul, abs_pow, abs_of_pos hμ]
      calc μ ^ 2 * |m.c (σ2 x₀ μ z)|
          ≤ μ ^ 2 * C₀ := mul_le_mul_of_nonneg_left (m.bound_c _ hz' hz1') (sq_nonneg μ)
        _ = μ * (μ * C₀) := by ring
        _ ≤ 1 * 1 := mul_le_mul hμ1 hμC (mul_nonneg hμ.le hC₀) zero_le_one
        _ = 1 := one_mul 1
    k_nonneg := mul_nonneg hμ.le m.k_nonneg
    α_nonneg := mul_nonneg hμ.le m.α_nonneg
    b_lower := fun x hx1 => m.b_lower (x₀ + μ * x) (abs_affine_lt hμ hx hx1)
    b_upper := fun x hx1 => m.b_upper (x₀ + μ * x) (abs_affine_lt hμ hx hx1)
    b_lip := by
      intro x x' hx1 hx1'
      have h1 := m.b_lip (x₀ + μ * x) (x₀ + μ * x')
        (abs_affine_lt hμ hx hx1) (abs_affine_lt hμ hx hx1')
      have hsub : (x₀ + μ * x) - (x₀ + μ * x') = μ * (x - x') := by ring
      rw [hsub, abs_mul, abs_of_pos hμ] at h1
      calc |m.b (x₀ + μ * x) - m.b (x₀ + μ * x')|
          ≤ C₀ * (μ * |x - x'|) := h1
        _ = (μ * C₀) * |x - x'| := by ring
        _ ≤ 1 * |x - x'| := mul_le_mul_of_nonneg_right hμC (abs_nonneg _)
    dirichlet := by
      intro hdir x hx1
      have hσ : σ2 x₀ μ ![x, 0] = ![x₀ + μ * x, 0] := by
        ext i; fin_cases i <;> simp [σ2]
      rw [hσ]
      exact m.dirichlet hdir (x₀ + μ * x) (abs_affine_lt hμ hx hx1)
    robin := by
      intro hndir x hx1
      have hrob := m.robin hndir (x₀ + μ * x) (abs_affine_lt hμ hx hx1)
      have hσ : σ2 x₀ μ ![x, 0] = ![x₀ + μ * x, 0] := by
        ext i; fin_cases i <;> simp [σ2]
      rw [hσ]
      have hmul : (m.a ![x₀ + μ * x, 0] *ᵥ (μ • m.G ![x₀ + μ * x, 0])) 1 =
          μ * (m.a ![x₀ + μ * x, 0] *ᵥ m.G ![x₀ + μ * x, 0]) 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hmul, hrob]
      ring
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The model `W(x₀ + μ x, μ s)` on the unit box. -/
def rescale (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) : HalfModel 1 lam Lam 1 where
  a := fun z => m.a ![x₀ + μ * z 0, μ * z 1]
  d := fun z => m.d ![x₀ + μ * z 0, μ * z 1]
  c := fun z => μ ^ 2 * m.c ![x₀ + μ * z 0, μ * z 1]
  b := fun x => m.b (x₀ + μ * x)
  W := fun z => m.W ![x₀ + μ * z 0, μ * z 1]
  G := fun z => μ • m.G ![x₀ + μ * z 0, μ * z 1]
  k := μ * m.k
  α := μ * m.α
  dir := m.dir
  symm := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.symm
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  lower := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.lower
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  upper := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.upper
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  d_lower := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.d_lower
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  d_upper := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.d_upper
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  block := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.block
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  cont_a := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.cont_a
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  cont_d := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.cont_d
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  diff_a := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.diff_a
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  diff_d := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.diff_d
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  bound_da := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.bound_da
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  bound_dd := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.bound_dd
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  cont_W := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.cont_W
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  cont_G := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.cont_G
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  grad_W := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.grad_W
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  grad_W_boundary := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.grad_W_boundary
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  diff_G := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.diff_G
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  eqn := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.eqn
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  bound_c := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.bound_c
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  k_nonneg := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.k_nonneg
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  α_nonneg := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.α_nonneg
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  b_lower := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.b_lower
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  b_upper := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.b_upper
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  b_lip := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.b_lip
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  dirichlet := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.dirichlet
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h
  robin := by
    obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      m.exists_rescale x₀ μ hμ hμ1 hμC hx hC₀
    have h := m'.robin
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    exact h

private def σ3 (x₀ μ : ℝ) (y : E3) : E3 := ![x₀ + μ * y 0, μ * y 1, μ * y 2]

private lemma σ3_eq (x₀ μ : ℝ) (y : E3) : σ3 x₀ μ y = ![x₀, 0, 0] + μ • y := by
  ext i; fin_cases i <;> simp [σ3]

private lemma σ3_sub (x₀ μ : ℝ) (y p : E3) : σ3 x₀ μ y - σ3 x₀ μ p = μ • (y - p) := by
  ext i; fin_cases i <;> simp [σ3] <;> ring

private lemma σ3_pt (x₀ μ x s : ℝ) : σ3 x₀ μ (pt x s) = pt (x₀ + μ * x) (μ * s) := by
  ext i; fin_cases i <;> simp [σ3, pt]

private lemma σ3_mir (x₀ μ : ℝ) (p : E3) : σ3 x₀ μ (mir p) = mir (σ3 x₀ μ p) := by
  ext i; fin_cases i <;> simp [σ3, mir]

private lemma rescale_liftA (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) (y : E3) :
    (m.rescale x₀ μ hμ hμ1 hμC hx hC₀).liftA y = m.liftA (σ3 x₀ μ y) := by
  have h : (![x₀ + μ * proj y 0, μ * proj y 1] : E2) = proj (σ3 x₀ μ y) := by
    ext i; fin_cases i <;> simp [proj, σ3]
  simp only [liftA, rescale, h]

private lemma rescale_vv (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) (y : E3) :
    (m.rescale x₀ μ hμ hμ1 hμC hx hC₀).vv y = m.vv (σ3 x₀ μ y) := by
  have h : (![x₀ + μ * proj y 0, μ * proj y 1] : E2) = proj (σ3 x₀ μ y) := by
    ext i; fin_cases i <;> simp [proj, σ3]
  have h1 : σ3 x₀ μ y 1 = μ * y 1 := by simp [σ3]
  simp only [vv, rescale, h, h1]
  rw [show μ * m.k * y 1 = m.k * (μ * y 1) by ring]

private lemma zz_σ3 (M : Mat3) (x₀ μ : ℝ) (p y : E3) :
    zz M (σ3 x₀ μ p) (σ3 x₀ μ y) = μ • zz M p y := by
  rw [zz, zz, σ3_sub]
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Fin.sum_univ_three]
  ring

private lemma rho_σ3 (M : Mat3) (x₀ μ : ℝ) (p y : E3) :
    rho M (σ3 x₀ μ p) (σ3 x₀ μ y) = μ ^ 2 * rho M p y := by
  rw [rho, rho, σ3_sub]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Fin.sum_univ_three]
  ring

private lemma wt_σ3 (M : Mat3) (x₀ μ r : ℝ) (p y : E3) :
    wt M (σ3 x₀ μ p) (μ * r) (σ3 x₀ μ y) = μ ^ 2 * wt M p r y := by
  simp only [wt, rho_σ3]
  rw [show (μ * r) ^ 2 - μ ^ 2 * rho M p y = μ ^ 2 * (r ^ 2 - rho M p y) by ring]
  rcases le_or_gt (r ^ 2 - rho M p y) 0 with h | h
  · rw [max_eq_right h, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg μ) h)]
  · rw [max_eq_left h.le, max_eq_left (mul_nonneg (sq_nonneg μ) h.le)]

private lemma rescale_gam (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) (Ap : Mat3) (p y : E3) :
    (m.lift 0 le_rfl).gam Ap (σ3 x₀ μ p) (σ3 x₀ μ y) =
      ((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).lift 0 le_rfl).gam Ap p y := by
  have hA : (m.lift 0 le_rfl).A (σ3 x₀ μ y) =
      ((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).lift 0 le_rfl).A y :=
    (rescale_liftA m x₀ μ hμ hμ1 hμC hx hC₀ y).symm
  simp only [OneSided.gam, zz_σ3, rho_σ3, hA]
  have hnum : (μ • zz Ap⁻¹ p y) ⬝ᵥ
      (((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).lift 0 le_rfl).A y *ᵥ (μ • zz Ap⁻¹ p y)) =
      μ ^ 2 * (zz Ap⁻¹ p y ⬝ᵥ
        (((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).lift 0 le_rfl).A y *ᵥ zz Ap⁻¹ p y)) := by
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hμ.ne')]

private lemma setIntegral_comp_σ3 (x₀ μ : ℝ) (hμ : 0 < μ) {s t : Set E3}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : ∀ y, σ3 x₀ μ y ∈ t ↔ y ∈ s) (f : E3 → ℝ) :
    ∫ y in t, f y = μ ^ 3 * ∫ y in s, f (σ3 x₀ μ y) := by
  rw [← integral_indicator ht, ← integral_indicator hs]
  have hind : ∀ y, s.indicator (fun y => f (σ3 x₀ μ y)) y =
      t.indicator f (![x₀, 0, 0] + μ • y) := by
    intro y
    rw [← σ3_eq]
    simp only [Set.indicator]
    by_cases hy : y ∈ s
    · simp [hy, (hst y).mpr hy]
    · simp [hy, mt (hst y).mp hy]
  simp_rw [hind]
  let h : E3 → ℝ := fun y => t.indicator f (![x₀, 0, 0] + y)
  have hsmul : ∫ y : E3, h (μ • y) = (μ ^ 3)⁻¹ * ∫ y : E3, h y := by
    rw [Measure.integral_comp_smul] <;>
      first
      | exact hμ.ne'
      | simp [abs_pow, abs_inv, abs_of_pos hμ, inv_pow, Module.finrank_fin_fun]
  have htrans : ∫ y : E3, h y = ∫ y : E3, t.indicator f y :=
    integral_add_left_eq_self (t.indicator f) (![x₀, 0, 0] : E3)
  change ∫ y : E3, t.indicator f y = μ ^ 3 * ∫ y : E3, h (μ • y)
  rw [hsmul, htrans, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hμ.ne'), one_mul]

private lemma rescale_H (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) (Ap : Mat3) (p : E3) (r : ℝ) :
    (m.lift 0 le_rfl).H Ap (σ3 x₀ μ p) (μ * r) =
      μ ^ 7 * ((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).lift 0 le_rfl).H Ap p r := by
  have hside : MeasurableSet (side 0) :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  have hiff : ∀ y : E3, σ3 x₀ μ y ∈ side 0 ↔ y ∈ side 0 := by
    intro y
    have h2 : σ3 x₀ μ y 2 = μ * y 2 := by simp [σ3]
    simp only [side, mem_setOf_eq, h2]
    exact ⟨fun h => pos_of_mul_pos_right h hμ.le, fun h => mul_pos hμ h⟩
  unfold OneSided.H
  rw [setIntegral_comp_σ3 x₀ μ hμ hside hside hiff]
  have hfun : ∀ y : E3,
      wt Ap⁻¹ (σ3 x₀ μ p) (μ * r) (σ3 x₀ μ y) ^ 2 *
        (m.lift 0 le_rfl).gam Ap (σ3 x₀ μ p) (σ3 x₀ μ y) *
        (m.lift 0 le_rfl).v (σ3 x₀ μ y) ^ 2 =
      μ ^ 4 * (wt Ap⁻¹ p r y ^ 2 *
        ((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).lift 0 le_rfl).gam Ap p y *
        ((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).lift 0 le_rfl).v y ^ 2) := by
    intro y
    have hv : (m.lift 0 le_rfl).v (σ3 x₀ μ y) =
        ((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).lift 0 le_rfl).v y :=
      (rescale_vv m x₀ μ hμ hμ1 hμC hx hC₀ y).symm
    rw [wt_σ3, rescale_gam m x₀ μ hμ hμ1 hμC hx hC₀, hv]
    ring
  simp_rw [hfun]
  rw [integral_const_mul]
  ring

/-- Heights of the rescaled model. -/
theorem rescale_ht (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) (x s r : ℝ) (hr : 0 < r) :
    m.ht (x₀ + μ * x) (μ * s) (μ * r) = μ ^ 7 * (m.rescale x₀ μ hμ hμ1 hμC hx hC₀).ht x s r := by
  have _ := hr
  unfold ht OneSided.hh
  rw [← σ3_pt x₀ μ x s, ← rescale_liftA m x₀ μ hμ hμ1 hμC hx hC₀ (pt x s),
    ← σ3_mir x₀ μ (pt x s)]
  rw [rescale_H m x₀ μ hμ hμ1 hμC hx hC₀, rescale_H m x₀ μ hμ hμ1 hμC hx hC₀]
  ring

private lemma rescale_log_diff (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) (x s r : ℝ) (hr : 0 < r)
    (h1 : 0 < m.ht (x₀ + μ * x) (μ * s) (μ * r))
    (h2 : 0 < m.ht (x₀ + μ * x) (μ * s) (2 * (μ * r))) :
    Real.log (m.ht (x₀ + μ * x) (μ * s) (2 * (μ * r))) -
      Real.log (m.ht (x₀ + μ * x) (μ * s) (μ * r)) =
    Real.log ((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).ht x s (2 * r)) -
      Real.log ((m.rescale x₀ μ hμ hμ1 hμC hx hC₀).ht x s r) := by
  have hμ7 : 0 < μ ^ 7 := pow_pos hμ 7
  have heq1 := rescale_ht m x₀ μ hμ hμ1 hμC hx hC₀ x s r hr
  have heq2 : m.ht (x₀ + μ * x) (μ * s) (2 * (μ * r)) =
      μ ^ 7 * (m.rescale x₀ μ hμ hμ1 hμC hx hC₀).ht x s (2 * r) := by
    rw [show 2 * (μ * r) = μ * (2 * r) by ring]
    exact rescale_ht m x₀ μ hμ hμ1 hμC hx hC₀ x s (2 * r) (by linarith)
  have hp1 : 0 < (m.rescale x₀ μ hμ hμ1 hμC hx hC₀).ht x s r :=
    pos_of_mul_pos_right (by linarith [h1, heq1]) hμ7.le
  have hp2 : 0 < (m.rescale x₀ μ hμ hμ1 hμC hx hC₀).ht x s (2 * r) :=
    pos_of_mul_pos_right (by linarith [h2, heq2]) hμ7.le
  rw [heq1, heq2, Real.log_mul hμ7.ne' hp1.ne', Real.log_mul hμ7.ne' hp2.ne']
  ring

/-- The index does not change under rescaling, for pieces on which the heights are positive. -/
theorem rescale_index (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) (x₁ ℓ N : ℝ)
    (hpos : ∀ x s r, |x - (x₀ + μ * x₁)| ≤ μ * ℓ / 2 → 0 ≤ s → s ≤ μ * ℓ → 0 < r → r ≤ 2 * (μ * ℓ) →
      0 < m.ht x s r) :
    m.IndexLE (x₀ + μ * x₁) (μ * ℓ) N ↔ (m.rescale x₀ μ hμ hμ1 hμC hx hC₀).IndexLE x₁ ℓ N := by
  constructor
  · intro hm x s r hx' hs0 hsℓ hr0 hrℓ
    have hX : |(x₀ + μ * x) - (x₀ + μ * x₁)| ≤ μ * ℓ / 2 := by
      rw [show (x₀ + μ * x) - (x₀ + μ * x₁) = μ * (x - x₁) by ring, abs_mul, abs_of_pos hμ]
      calc μ * |x - x₁| ≤ μ * (ℓ / 2) := mul_le_mul_of_nonneg_left hx' hμ.le
        _ = μ * ℓ / 2 := by ring
    have hS0 : 0 ≤ μ * s := mul_nonneg hμ.le hs0
    have hSℓ : μ * s ≤ μ * ℓ := mul_le_mul_of_nonneg_left hsℓ hμ.le
    have hR0 : 0 < μ * r := mul_pos hμ hr0
    have hRℓ : μ * r ≤ μ * ℓ := mul_le_mul_of_nonneg_left hrℓ hμ.le
    have h1 := hpos (x₀ + μ * x) (μ * s) (μ * r) hX hS0 hSℓ hR0 (by linarith)
    have h2 := hpos (x₀ + μ * x) (μ * s) (2 * (μ * r)) hX hS0 hSℓ (by linarith) (by linarith)
    rw [← rescale_log_diff m x₀ μ hμ hμ1 hμC hx hC₀ x s r hr0 h1 h2]
    exact hm (x₀ + μ * x) (μ * s) (μ * r) hX hS0 hSℓ hR0 hRℓ
  · intro hm' x s r hx' hs0 hsℓ hr0 hrℓ
    let x' := (x - x₀) / μ
    let s' := s / μ
    let r' := r / μ
    have hxx' : x₀ + μ * x' = x := by
      simp only [x', mul_div_cancel₀ _ hμ.ne']; ring
    have hss' : μ * s' = s := mul_div_cancel₀ _ hμ.ne'
    have hrr' : μ * r' = r := mul_div_cancel₀ _ hμ.ne'
    have hx1 : |x' - x₁| ≤ ℓ / 2 := by
      have hsub : x' - x₁ = (x - (x₀ + μ * x₁)) / μ := by
        rw [eq_div_iff hμ.ne']
        calc (x' - x₁) * μ = μ * x' - μ * x₁ := by ring
          _ = (x - x₀) - μ * x₁ := by simp only [x', mul_div_cancel₀ _ hμ.ne']
          _ = x - (x₀ + μ * x₁) := by ring
      rw [hsub, abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
      calc |x - (x₀ + μ * x₁)| ≤ μ * ℓ / 2 := hx'
        _ = ℓ / 2 * μ := by ring
    have hs0' : 0 ≤ s' := div_nonneg hs0 hμ.le
    have hsℓ' : s' ≤ ℓ := (div_le_iff₀ hμ).mpr (by rw [mul_comm]; exact hsℓ)
    have hr0' : 0 < r' := div_pos hr0 hμ
    have hrℓ' : r' ≤ ℓ := (div_le_iff₀ hμ).mpr (by rw [mul_comm]; exact hrℓ)
    have h1 : 0 < m.ht (x₀ + μ * x') (μ * s') (μ * r') := by
      rw [hxx', hss', hrr']
      exact hpos x s r hx' hs0 hsℓ hr0 (by linarith)
    have h2 : 0 < m.ht (x₀ + μ * x') (μ * s') (2 * (μ * r')) := by
      rw [hxx', hss', hrr']
      exact hpos x s (2 * r) hx' hs0 hsℓ (by linarith) (by linarith)
    have hlog := rescale_log_diff m x₀ μ hμ hμ1 hμC hx hC₀ x' s' r' hr0' h1 h2
    rw [hxx', hss', hrr'] at hlog
    rw [hlog]
    exact hm' x' s' r' hx1 hs0' hsℓ' hr0' hrℓ'

/-- Masses of the rescaled model. -/
theorem rescale_mass (m : HalfModel R lam Lam C₀) (x₀ μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ * C₀ ≤ 1) (hx : |x₀| + μ ≤ R) (hC₀ : 0 ≤ C₀) (δ x s r : ℝ) (hr : 0 < r) :
    m.mass (μ * δ) (x₀ + μ * x) (μ * s) (μ * r) =
      μ ^ 3 * (m.rescale x₀ μ hμ hμ1 hμC hx hC₀).mass δ x s r := by
  have _ := hr
  have hopen : ∀ d a b rad : ℝ, IsOpen {y : E3 | d < y 2 ∧ ‖y - pt a b‖ < rad} := fun d a b rad =>
    (isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hs : MeasurableSet {y : E3 | δ < y 2 ∧ ‖y - pt x s‖ < r} := (hopen δ x s r).measurableSet
  have ht : MeasurableSet {y : E3 | μ * δ < y 2 ∧ ‖y - pt (x₀ + μ * x) (μ * s)‖ < μ * r} :=
    (hopen (μ * δ) (x₀ + μ * x) (μ * s) (μ * r)).measurableSet
  have hst : ∀ y : E3,
      σ3 x₀ μ y ∈ {y : E3 | μ * δ < y 2 ∧ ‖y - pt (x₀ + μ * x) (μ * s)‖ < μ * r} ↔
        y ∈ {y : E3 | δ < y 2 ∧ ‖y - pt x s‖ < r} := by
    intro y
    have h2 : σ3 x₀ μ y 2 = μ * y 2 := by simp [σ3]
    have hnorm : ‖σ3 x₀ μ y - pt (x₀ + μ * x) (μ * s)‖ = μ * ‖y - pt x s‖ := by
      rw [← σ3_pt, σ3_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    simp only [mem_setOf_eq, h2, hnorm]
    exact ⟨fun ⟨h1, h2'⟩ => ⟨lt_of_mul_lt_mul_left h1 hμ.le, lt_of_mul_lt_mul_left h2' hμ.le⟩,
      fun ⟨h1, h2'⟩ => ⟨mul_lt_mul_of_pos_left h1 hμ, mul_lt_mul_of_pos_left h2' hμ⟩⟩
  unfold mass
  rw [setIntegral_comp_σ3 x₀ μ hμ hs ht hst]
  simp_rw [← rescale_vv m x₀ μ hμ hμ1 hμC hx hC₀]

end YauNodal.Boundary.HalfModel
