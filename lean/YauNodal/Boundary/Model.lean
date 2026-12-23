-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.Uses

/-!
# The planar model of an eigenfunction near the boundary, and its lift

Points are `z = (x, s) : Fin 2 → ℝ`; `s ≥ 0` is the distance-like coordinate, `s = 0` the boundary.
`HalfModel R lam Lam C₀` is a function `W` with `div (a ∇W) + d k² W = c W` for `s > 0` in the box
`|x|, |s| < R`, `C¹` up to `s = 0`, with a Dirichlet or Robin condition at `s = 0`. Its lift
`v(x, t, s) = e^{kt} W(x, s)` solves `div (A ∇v) = c v` in three dimensions.
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary

/-- Points of the plane. -/
abbrev E2 : Type := Fin 2 → ℝ

/-- The planar divergence. -/
def dvg2 (F : E2 → E2) (z : E2) : ℝ := ∑ i, fderiv ℝ F z (Pi.single i 1) i

/-- The open box `|x|, |s| < R`. -/
def box (R : ℝ) : Set E2 := {z | |z 0| < R ∧ |z 1| < R}

/-- An eigenfunction near a boundary piece in straightened coordinates; `G = ∇W`. -/
structure HalfModel (R lam Lam C₀ : ℝ) where
  a : E2 → Matrix (Fin 2) (Fin 2) ℝ
  d : E2 → ℝ
  c : E2 → ℝ
  b : ℝ → ℝ
  W : E2 → ℝ
  G : E2 → E2
  k : ℝ
  α : ℝ
  dir : Prop
  symm : ∀ z ∈ box R, 0 ≤ z 1 → (a z)ᵀ = a z
  lower : ∀ z ∈ box R, 0 ≤ z 1 → ∀ ξ : E2, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a z *ᵥ ξ)
  upper : ∀ z ∈ box R, 0 ≤ z 1 → ∀ ξ : E2, ξ ⬝ᵥ (a z *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)
  d_lower : ∀ z ∈ box R, 0 ≤ z 1 → lam ≤ d z
  d_upper : ∀ z ∈ box R, 0 ≤ z 1 → d z ≤ Lam
  block : ∀ z ∈ box R, z 1 = 0 → a z 0 1 = 0
  cont_a : ∀ i j, ContinuousOn (fun z => a z i j) (box R ∩ {z | 0 ≤ z 1})
  cont_d : ContinuousOn d (box R ∩ {z | 0 ≤ z 1})
  diff_a : ∀ z ∈ box R, 0 < z 1 → ∀ i j, DifferentiableAt ℝ (fun z => a z i j) z
  diff_d : ∀ z ∈ box R, 0 < z 1 → DifferentiableAt ℝ d z
  bound_da : ∀ z ∈ box R, 0 < z 1 → ∀ i j l, |fderiv ℝ (fun z => a z i j) z (Pi.single l 1)| ≤ C₀
  bound_dd : ∀ z ∈ box R, 0 < z 1 → ∀ l, |fderiv ℝ d z (Pi.single l 1)| ≤ C₀
  cont_W : ContinuousOn W (box R ∩ {z | 0 ≤ z 1})
  cont_G : ContinuousOn G (box R ∩ {z | 0 ≤ z 1})
  grad_W : ∀ z ∈ box R, 0 < z 1 →
    DifferentiableAt ℝ W z ∧ ∀ i, fderiv ℝ W z (Pi.single i 1) = G z i
  grad_W_boundary : ∀ x, |x| < R → HasDerivAt (fun x => W ![x, 0]) (G ![x, 0] 0) x
  diff_G : ∀ z ∈ box R, 0 < z 1 → DifferentiableAt ℝ G z
  eqn : ∀ z ∈ box R, 0 < z 1 → dvg2 (fun z => a z *ᵥ G z) z + d z * k ^ 2 * W z = c z * W z
  bound_c : ∀ z ∈ box R, 0 < z 1 → |c z| ≤ C₀
  k_nonneg : 0 ≤ k
  α_nonneg : 0 ≤ α
  b_lower : ∀ x, |x| < R → lam ≤ b x
  b_upper : ∀ x, |x| < R → b x ≤ Lam
  b_lip : ∀ x x', |x| < R → |x'| < R → |b x - b x'| ≤ C₀ * |x - x'|
  dirichlet : dir → ∀ x, |x| < R → W ![x, 0] = 0
  robin : ¬dir → ∀ x, |x| < R → (a ![x, 0] *ᵥ G ![x, 0]) 1 = α * b x * W ![x, 0]

namespace HalfModel

variable {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)

/-- The coordinates `(x, s)` of a point `(x, t, s)`. -/
def proj (y : E3) : E2 := ![y 0, y 2]

/-- The lifted matrix: `a` in the directions `x, s` and `d` in the direction `t`. -/
def liftA (y : E3) : Mat3 :=
  !![m.a (proj y) 0 0, 0, m.a (proj y) 0 1;
     0, m.d (proj y), 0;
     m.a (proj y) 1 0, 0, m.a (proj y) 1 1]

/-- The region `|x|, |s| < R`, all `t`. -/
def liftU (R : ℝ) : Set E3 := {y | |y 0| < R ∧ |y 2| < R}

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma vec2_zero {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_one {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private def projCLM : E3 →L[ℝ] E2 where
  toFun := proj
  map_add' x y := by
    ext i
    rcases fin2_cases i with rfl | rfl <;> rfl
  map_smul' c x := by
    ext i
    rcases fin2_cases i with rfl | rfl <;> rfl
  cont := by
    refine continuous_pi fun i => ?_
    rcases fin2_cases i with rfl | rfl
    · exact continuous_apply (0 : Fin 3)
    · exact continuous_apply (2 : Fin 3)

private lemma continuous_proj : Continuous proj := projCLM.continuous

private lemma hasFDerivAt_proj (y : E3) : HasFDerivAt proj projCLM y := projCLM.hasFDerivAt

private lemma differentiableAt_proj (y : E3) : DifferentiableAt ℝ proj y :=
  (hasFDerivAt_proj y).differentiableAt

private lemma proj_mem_box {y : E3} (hy : y ∈ liftU R) : proj y ∈ box R := by
  simpa [liftU, box, proj] using hy

private lemma proj_mapsTo {δ : ℝ} (hδ : 0 ≤ δ) :
    MapsTo proj (liftU R ∩ {y | δ ≤ y 2}) (box R ∩ {z | 0 ≤ z 1}) := by
  intro y ⟨hyU, hyδ⟩
  exact ⟨proj_mem_box hyU, le_trans hδ hyδ⟩

private lemma projCLM_single_zero :
    projCLM (Pi.single (0 : Fin 3) (1 : ℝ)) = Pi.single (0 : Fin 2) 1 := by
  ext i
  rcases fin2_cases i with rfl | rfl
  · change (Pi.single (0 : Fin 3) 1 : E3) 0 = (Pi.single (0 : Fin 2) 1 : E2) 0
    simp [Pi.single_apply]
  · change (Pi.single (0 : Fin 3) 1 : E3) 2 = (Pi.single (0 : Fin 2) 1 : E2) 1
    simp [Pi.single_apply]

private lemma projCLM_single_one :
    projCLM (Pi.single (1 : Fin 3) (1 : ℝ)) = 0 := by
  ext i
  rcases fin2_cases i with rfl | rfl
  · change (Pi.single (1 : Fin 3) 1 : E3) 0 = 0
    simp [Pi.single_apply]
  · change (Pi.single (1 : Fin 3) 1 : E3) 2 = 0
    simp [Pi.single_apply]

private lemma projCLM_single_two :
    projCLM (Pi.single (2 : Fin 3) (1 : ℝ)) = Pi.single (1 : Fin 2) 1 := by
  ext i
  rcases fin2_cases i with rfl | rfl
  · change (Pi.single (2 : Fin 3) 1 : E3) 0 = (Pi.single (1 : Fin 2) 1 : E2) 0
    simp [Pi.single_apply]
  · change (Pi.single (2 : Fin 3) 1 : E3) 2 = (Pi.single (1 : Fin 2) 1 : E2) 1
    simp [Pi.single_apply]

private lemma single_zero_one : (Pi.single (0 : Fin 3) 1 : E3) 1 = 0 := by
  simp [Pi.single_apply]

private lemma single_one_one : (Pi.single (1 : Fin 3) 1 : E3) 1 = 1 := by
  simp [Pi.single_apply]

private lemma single_two_one : (Pi.single (2 : Fin 3) 1 : E3) 1 = 0 := by
  simp [Pi.single_apply]

private lemma fderiv_comp_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E2 → E} {y : E3} (hf : DifferentiableAt ℝ f (proj y)) (v : E3) :
    fderiv ℝ (fun y => f (proj y)) y v = fderiv ℝ f (proj y) (projCLM v) := by
  have h : HasFDerivAt (fun y => f (proj y)) ((fderiv ℝ f (proj y)).comp projCLM) y :=
    hf.hasFDerivAt.comp y (hasFDerivAt_proj y)
  rw [h.fderiv]
  rfl

private lemma fderiv_eval {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {y v : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F y) (i : Fin n) :
    fderiv ℝ F y v i = fderiv ℝ (fun y => F y i) y v := by
  have h1 : HasFDerivAt (fun y => F y i)
      ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ F y)) y :=
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp y hF.hasFDerivAt
  rw [h1.fderiv]
  rfl

private lemma bound_fderiv_comp_proj {f : E2 → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f (proj y))
    (hbound : ∀ l : Fin 2, |fderiv ℝ f (proj y) (Pi.single l 1)| ≤ C₀)
    (hC₀ : 0 ≤ C₀) (k : Fin 3) :
    |fderiv ℝ (fun y => f (proj y)) y (Pi.single k 1)| ≤ 4 * C₀ := by
  rw [fderiv_comp_proj hf]
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [projCLM_single_zero]; linarith [hbound 0]
  · rw [projCLM_single_one, map_zero, abs_zero]; linarith
  · rw [projCLM_single_two]; linarith [hbound 1]

private lemma bound_fderiv_zero {y : E3} (hC₀ : 0 ≤ C₀) (k : Fin 3) :
    |fderiv ℝ (fun _ : E3 => (0 : ℝ)) y (Pi.single k 1)| ≤ 4 * C₀ := by
  rw [(hasFDerivAt_const (0 : ℝ) y).fderiv, ContinuousLinearMap.zero_apply, abs_zero]
  linarith

private lemma continuous_exp_k (k : ℝ) : Continuous (fun y : E3 => Real.exp (k * y 1)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_apply (1 : Fin 3)))

private lemma hasFDerivAt_exp_k (k : ℝ) (y : E3) :
    HasFDerivAt (fun y : E3 => Real.exp (k * y 1))
      ((Real.exp (k * y 1) * k) • (ContinuousLinearMap.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) y := by
  have h1 : HasFDerivAt (fun y : E3 => y 1)
      (ContinuousLinearMap.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) y :=
    (ContinuousLinearMap.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E3 => k * y 1)
      (k • (ContinuousLinearMap.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) + y 1 • (0 : E3 →L[ℝ] ℝ)) y :=
    (hasFDerivAt_const k y).mul h1
  have h3 := (Real.hasDerivAt_exp (k * y 1)).hasFDerivAt.comp y h2
  have h3' : HasFDerivAt (fun y : E3 => Real.exp (k * y 1))
      ((ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (k * y 1))).comp
        (k • (ContinuousLinearMap.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) +
          y 1 • (0 : E3 →L[ℝ] ℝ))) y := h3
  convert h3' using 1
  ext v
  simp <;> ring

private lemma differentiableAt_exp_k (k : ℝ) (y : E3) :
    DifferentiableAt ℝ (fun y : E3 => Real.exp (k * y 1)) y :=
  (hasFDerivAt_exp_k k y).differentiableAt

private lemma fderiv_exp_mul_comp_proj (k : ℝ) {h : E2 → ℝ} {y : E3}
    (hh : DifferentiableAt ℝ h (proj y)) (v : E3) :
    fderiv ℝ (fun y => Real.exp (k * y 1) * h (proj y)) y v =
      Real.exp (k * y 1) * fderiv ℝ h (proj y) (projCLM v) +
        h (proj y) * (Real.exp (k * y 1) * k * v 1) := by
  have hcomp : HasFDerivAt (fun y => h (proj y)) ((fderiv ℝ h (proj y)).comp projCLM) y :=
    hh.hasFDerivAt.comp y (hasFDerivAt_proj y)
  have hprod : HasFDerivAt (fun y => Real.exp (k * y 1) * h (proj y))
      (Real.exp (k * y 1) • ((fderiv ℝ h (proj y)).comp projCLM) +
        h (proj y) • ((Real.exp (k * y 1) * k) •
          (ContinuousLinearMap.proj (1 : Fin 3) : E3 →L[ℝ] ℝ))) y :=
    (hasFDerivAt_exp_k k y).mul hcomp
  rw [hprod.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] <;> ring

private lemma quad_liftA (y ξ : E3) :
    ξ ⬝ᵥ (m.liftA y *ᵥ ξ) =
      ![ξ 0, ξ 2] ⬝ᵥ (m.a (proj y) *ᵥ ![ξ 0, ξ 2]) + m.d (proj y) * (ξ 1) ^ 2 := by
  simp only [liftA, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.of_apply, vec2_zero, vec2_one, vec3_zero, vec3_one, vec3_two]
  ring

private lemma dot_self_eq (ξ : E3) :
    ξ ⬝ᵥ ξ = ![ξ 0, ξ 2] ⬝ᵥ ![ξ 0, ξ 2] + (ξ 1) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, vec2_zero, vec2_one]
  ring

private lemma liftA_mulVec_g (y : E3) :
    m.liftA y *ᵥ
      (Real.exp (m.k * y 1) • ![m.G (proj y) 0, m.k * m.W (proj y), m.G (proj y) 1]) =
      Real.exp (m.k * y 1) •
        ![(m.a (proj y) *ᵥ m.G (proj y)) 0,
          m.d (proj y) * m.k * m.W (proj y),
          (m.a (proj y) *ᵥ m.G (proj y)) 1] := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    vec3_zero, vec3_one, vec3_two]
  rcases fin3_cases i with rfl | rfl | rfl
  · change m.a (proj y) 0 0 * _ + 0 * _ + m.a (proj y) 0 1 * _ =
      Real.exp (m.k * y 1) * (m.a (proj y) *ᵥ m.G (proj y)) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · change 0 * _ + m.d (proj y) * _ + 0 * _ =
      Real.exp (m.k * y 1) * (m.d (proj y) * m.k * m.W (proj y))
    ring
  · change m.a (proj y) 1 0 * _ + 0 * _ + m.a (proj y) 1 1 * _ =
      Real.exp (m.k * y 1) * (m.a (proj y) *ᵥ m.G (proj y)) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

private lemma diff_a_mulVec_G {z : E2} (hz : z ∈ box R) (hzpos : 0 < z 1) :
    DifferentiableAt ℝ (fun z => m.a z *ᵥ m.G z) z := by
  rw [differentiableAt_pi]
  intro i
  have hG := differentiableAt_pi.1 (m.diff_G z hz hzpos)
  have h0 := (m.diff_a z hz hzpos i 0).mul (hG 0)
  have h1 := (m.diff_a z hz hzpos i 1).mul (hG 1)
  have heq : (fun z => (m.a z *ᵥ m.G z) i) =
      fun z => m.a z i 0 * m.G z 0 + m.a z i 1 * m.G z 1 := by
    ext z
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact h0.add h1

/-- The function `e^{kt} W` with the lifted coefficients is a one-sided solution. -/
theorem exists_lift (δ : ℝ) (hδ : 0 ≤ δ) : ∃ S : OneSided δ (liftU R) lam Lam (4 * C₀),
    S.A = m.liftA ∧ (S.v = fun y => Real.exp (m.k * y 1) * m.W (proj y)) ∧
      (S.g = fun y => Real.exp (m.k * y 1) •
        ![m.G (proj y) 0, m.k * m.W (proj y), m.G (proj y) 1]) ∧
      S.c = fun y => m.c (proj y) := by
  refine ⟨{
    A := m.liftA
    v := fun y => Real.exp (m.k * y 1) * m.W (proj y)
    g := fun y => Real.exp (m.k * y 1) • ![m.G (proj y) 0, m.k * m.W (proj y), m.G (proj y) 1]
    c := fun y => m.c (proj y)
    isOpen :=
      (isOpen_lt (continuous_abs.comp (continuous_apply (0 : Fin 3))) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_apply (2 : Fin 3))) continuous_const)
    symm := by
      intro y hy hyδ
      have hsym := m.symm (proj y) (proj_mem_box hy) (le_trans hδ hyδ)
      have h01 : m.a (proj y) 1 0 = m.a (proj y) 0 1 := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 1
      ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        first | rfl | exact h01 | exact h01.symm
    lower := by
      intro y hy hyδ ξ
      have ha := m.lower (proj y) (proj_mem_box hy) (le_trans hδ hyδ) ![ξ 0, ξ 2]
      have hd := m.d_lower (proj y) (proj_mem_box hy) (le_trans hδ hyδ)
      rw [m.quad_liftA, dot_self_eq]
      nlinarith [sq_nonneg (ξ 1)]
    upper := by
      intro y hy hyδ ξ
      have ha := m.upper (proj y) (proj_mem_box hy) (le_trans hδ hyδ) ![ξ 0, ξ 2]
      have hd := m.d_upper (proj y) (proj_mem_box hy) (le_trans hδ hyδ)
      rw [m.quad_liftA, dot_self_eq]
      nlinarith [sq_nonneg (ξ 1)]
    contA := by
      intro i j
      have hp : ContinuousOn proj (liftU R ∩ {y | δ ≤ y 2}) := continuous_proj.continuousOn
      have hm : MapsTo proj (liftU R ∩ {y | δ ≤ y 2}) (box R ∩ {z | 0 ≤ z 1}) :=
        proj_mapsTo (R := R) hδ
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      · exact (m.cont_a 0 0).comp hp hm
      · exact continuousOn_const
      · exact (m.cont_a 0 1).comp hp hm
      · exact continuousOn_const
      · exact m.cont_d.comp hp hm
      · exact continuousOn_const
      · exact (m.cont_a 1 0).comp hp hm
      · exact continuousOn_const
      · exact (m.cont_a 1 1).comp hp hm
    diffA := by
      intro y hy hyδ i j
      have hybox := proj_mem_box hy
      have hypos : 0 < proj y 1 := lt_of_le_of_lt hδ hyδ
      have hp := differentiableAt_proj y
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      · exact (m.diff_a (proj y) hybox hypos 0 0).comp y hp
      · exact differentiableAt_const 0
      · exact (m.diff_a (proj y) hybox hypos 0 1).comp y hp
      · exact differentiableAt_const 0
      · exact (m.diff_d (proj y) hybox hypos).comp y hp
      · exact differentiableAt_const 0
      · exact (m.diff_a (proj y) hybox hypos 1 0).comp y hp
      · exact differentiableAt_const 0
      · exact (m.diff_a (proj y) hybox hypos 1 1).comp y hp
    boundDA := by
      intro y hy hyδ i j k
      have hybox := proj_mem_box hy
      have hypos : 0 < proj y 1 := lt_of_le_of_lt hδ hyδ
      have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg _) (m.bound_c (proj y) hybox hypos)
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      · exact bound_fderiv_comp_proj (m.diff_a (proj y) hybox hypos 0 0)
          (m.bound_da (proj y) hybox hypos 0 0) hC₀ k
      · exact bound_fderiv_zero hC₀ k
      · exact bound_fderiv_comp_proj (m.diff_a (proj y) hybox hypos 0 1)
          (m.bound_da (proj y) hybox hypos 0 1) hC₀ k
      · exact bound_fderiv_zero hC₀ k
      · exact bound_fderiv_comp_proj (m.diff_d (proj y) hybox hypos)
          (m.bound_dd (proj y) hybox hypos) hC₀ k
      · exact bound_fderiv_zero hC₀ k
      · exact bound_fderiv_comp_proj (m.diff_a (proj y) hybox hypos 1 0)
          (m.bound_da (proj y) hybox hypos 1 0) hC₀ k
      · exact bound_fderiv_zero hC₀ k
      · exact bound_fderiv_comp_proj (m.diff_a (proj y) hybox hypos 1 1)
          (m.bound_da (proj y) hybox hypos 1 1) hC₀ k
    contv :=
      (continuous_exp_k m.k).continuousOn.mul
        (m.cont_W.comp continuous_proj.continuousOn (proj_mapsTo hδ))
    contg := by
      have hp : ContinuousOn proj (liftU R ∩ {y | δ ≤ y 2}) := continuous_proj.continuousOn
      have hm : MapsTo proj (liftU R ∩ {y | δ ≤ y 2}) (box R ∩ {z | 0 ≤ z 1}) :=
        proj_mapsTo (R := R) hδ
      have hG : ∀ i : Fin 2, ContinuousOn (fun y => m.G (proj y) i) (liftU R ∩ {y | δ ≤ y 2}) :=
        continuousOn_pi.1 (m.cont_G.comp hp hm)
      have hW : ContinuousOn (fun y => m.W (proj y)) (liftU R ∩ {y | δ ≤ y 2}) :=
        m.cont_W.comp hp hm
      have hvec : ContinuousOn
          (fun y : E3 => ![m.G (proj y) 0, m.k * m.W (proj y), m.G (proj y) 1])
          (liftU R ∩ {y | δ ≤ y 2}) := by
        rw [continuousOn_pi]
        intro i
        rcases fin3_cases i with rfl | rfl | rfl
        · exact hG 0
        · exact (continuousOn_const : ContinuousOn (fun _ : E3 => m.k) _).mul hW
        · exact hG 1
      exact (continuous_exp_k m.k).continuousOn.smul hvec
    gradv := by
      intro y hy hyδ
      have hybox := proj_mem_box hy
      have hypos : 0 < proj y 1 := lt_of_le_of_lt hδ hyδ
      obtain ⟨hWdiff, hWgrad⟩ := m.grad_W (proj y) hybox hypos
      refine ⟨(differentiableAt_exp_k m.k y).mul (hWdiff.comp y (differentiableAt_proj y)),
        fun i => ?_⟩
      rw [fderiv_exp_mul_comp_proj m.k hWdiff]
      rcases fin3_cases i with rfl | rfl | rfl
      · rw [projCLM_single_zero, hWgrad 0, single_zero_one]
        simp only [Pi.smul_apply, smul_eq_mul, vec3_zero]
        ring
      · rw [projCLM_single_one, map_zero, single_one_one]
        simp only [Pi.smul_apply, smul_eq_mul, vec3_one]
        ring
      · rw [projCLM_single_two, hWgrad 1, single_two_one]
        simp only [Pi.smul_apply, smul_eq_mul, vec3_two]
        ring
    diffg := by
      intro y hy hyδ
      have hybox := proj_mem_box hy
      have hypos : 0 < proj y 1 := lt_of_le_of_lt hδ hyδ
      have hp := differentiableAt_proj y
      have hG := differentiableAt_pi.1 ((m.diff_G (proj y) hybox hypos).comp y hp)
      have hW := (m.grad_W (proj y) hybox hypos).1.comp y hp
      refine (differentiableAt_exp_k m.k y).smul (differentiableAt_pi.2 fun i => ?_)
      rcases fin3_cases i with rfl | rfl | rfl
      · exact hG 0
      · exact (differentiableAt_const m.k).mul hW
      · exact hG 1
    eqn := by
      intro y hy hyδ
      have hybox := proj_mem_box hy
      have hypos : 0 < proj y 1 := lt_of_le_of_lt hδ hyδ
      have hp := differentiableAt_proj y
      have hF2 : DifferentiableAt ℝ (fun z => m.a z *ᵥ m.G z) (proj y) :=
        m.diff_a_mulVec_G hybox hypos
      have hF20 : DifferentiableAt ℝ (fun z => (m.a z *ᵥ m.G z) 0) (proj y) :=
        differentiableAt_pi.1 hF2 0
      have hF21 : DifferentiableAt ℝ (fun z => (m.a z *ᵥ m.G z) 1) (proj y) :=
        differentiableAt_pi.1 hF2 1
      have hdW : DifferentiableAt ℝ (fun z => m.d z * m.k * m.W z) (proj y) :=
        ((m.diff_d (proj y) hybox hypos).mul (differentiableAt_const m.k)).mul
          (m.grad_W (proj y) hybox hypos).1
      let F3 : E3 → E3 := fun y => Real.exp (m.k * y 1) •
        ![(m.a (proj y) *ᵥ m.G (proj y)) 0,
          m.d (proj y) * m.k * m.W (proj y),
          (m.a (proj y) *ᵥ m.G (proj y)) 1]
      have hflux : (fun y => m.liftA y *ᵥ
          (Real.exp (m.k * y 1) • ![m.G (proj y) 0, m.k * m.W (proj y), m.G (proj y) 1])) = F3 :=
        funext m.liftA_mulVec_g
      have hF3 : DifferentiableAt ℝ F3 y := by
        refine (differentiableAt_exp_k m.k y).smul (differentiableAt_pi.2 fun i => ?_)
        rcases fin3_cases i with rfl | rfl | rfl
        · exact hF20.comp y hp
        · exact hdW.comp y hp
        · exact hF21.comp y hp
      have h0 : fderiv ℝ F3 y (Pi.single 0 1) 0 =
          Real.exp (m.k * y 1) * fderiv ℝ (fun z => m.a z *ᵥ m.G z) (proj y) (Pi.single 0 1) 0 := by
        rw [fderiv_eval hF3 0]
        have heq : (fun y => F3 y 0) =
            fun y => Real.exp (m.k * y 1) * (m.a (proj y) *ᵥ m.G (proj y)) 0 := by
          ext y'
          simp only [F3, Pi.smul_apply, vec3_zero, smul_eq_mul]
        rw [heq, fderiv_exp_mul_comp_proj m.k hF20, projCLM_single_zero, single_zero_one,
          ← fderiv_eval hF2 0]
        ring
      have h1 : fderiv ℝ F3 y (Pi.single 1 1) 1 =
          Real.exp (m.k * y 1) * (m.d (proj y) * m.k ^ 2 * m.W (proj y)) := by
        rw [fderiv_eval hF3 1]
        have heq : (fun y => F3 y 1) =
            fun y => Real.exp (m.k * y 1) * (m.d (proj y) * m.k * m.W (proj y)) := by
          ext y'
          simp only [F3, Pi.smul_apply, vec3_one, smul_eq_mul]
        rw [heq, fderiv_exp_mul_comp_proj m.k hdW, projCLM_single_one, map_zero, single_one_one]
        ring
      have h2 : fderiv ℝ F3 y (Pi.single 2 1) 2 =
          Real.exp (m.k * y 1) * fderiv ℝ (fun z => m.a z *ᵥ m.G z) (proj y) (Pi.single 1 1) 1 := by
        rw [fderiv_eval hF3 2]
        have heq : (fun y => F3 y 2) =
            fun y => Real.exp (m.k * y 1) * (m.a (proj y) *ᵥ m.G (proj y)) 1 := by
          ext y'
          simp only [F3, Pi.smul_apply, vec3_two, smul_eq_mul]
        rw [heq, fderiv_exp_mul_comp_proj m.k hF21, projCLM_single_two, single_two_one,
          ← fderiv_eval hF2 1]
        ring
      have heqn := m.eqn (proj y) hybox hypos
      simp only [dvg2, Fin.sum_univ_two] at heqn
      rw [hflux]
      simp only [dvg, Fin.sum_univ_three]
      rw [h0, h1, h2]
      linear_combination Real.exp (m.k * y 1) * heqn
    boundc := by
      intro y hy hyδ
      have hc := m.bound_c (proj y) (proj_mem_box hy) (lt_of_le_of_lt hδ hyδ)
      have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg _) hc
      linarith }, rfl, rfl, rfl, rfl⟩

/-- The lift `v = e^{kt} W` on the side `s > δ`, for `δ ≥ 0`. -/
def lift (δ : ℝ) (hδ : 0 ≤ δ) : OneSided δ (liftU R) lam Lam (4 * C₀) where
  A := m.liftA
  v := fun y => Real.exp (m.k * y 1) * m.W (proj y)
  g := fun y => Real.exp (m.k * y 1) • ![m.G (proj y) 0, m.k * m.W (proj y), m.G (proj y) 1]
  c := fun y => m.c (proj y)
  isOpen := (m.exists_lift δ hδ).choose.isOpen
  symm := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.symm
    simp only [hA, hv, hg, hc] at h
    exact h
  lower := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.lower
    simp only [hA, hv, hg, hc] at h
    exact h
  upper := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.upper
    simp only [hA, hv, hg, hc] at h
    exact h
  contA := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.contA
    simp only [hA, hv, hg, hc] at h
    exact h
  diffA := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.diffA
    simp only [hA, hv, hg, hc] at h
    exact h
  boundDA := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.boundDA
    simp only [hA, hv, hg, hc] at h
    exact h
  contv := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.contv
    simp only [hA, hv, hg, hc] at h
    exact h
  contg := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.contg
    simp only [hA, hv, hg, hc] at h
    exact h
  gradv := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.gradv
    simp only [hA, hv, hg, hc] at h
    exact h
  diffg := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.diffg
    simp only [hA, hv, hg, hc] at h
    exact h
  eqn := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.eqn
    simp only [hA, hv, hg, hc] at h
    exact h
  boundc := by
    obtain ⟨S, hA, hv, hg, hc⟩ := m.exists_lift δ hδ
    have h := S.boundc
    simp only [hA, hv, hg, hc] at h
    exact h

/-- The point `(x, 0, s)` of `ℝ³`. -/
def pt (x s : ℝ) : E3 := ![x, 0, s]

/-- The height at the center `(x, 0, s)`, `s ≥ 0`, with the mirror image. -/
def ht (x s r : ℝ) : ℝ := (m.lift 0 le_rfl).hh (m.liftA (pt x s)) (pt x s) r

/-- `N` bounds the doubling index of the piece with center `x₀` and length `ℓ`. -/
def IndexLE (x₀ ℓ N : ℝ) : Prop :=
  ∀ x s r, |x - x₀| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ → 0 < r → r ≤ ℓ →
    Real.log (m.ht x s (2 * r)) - Real.log (m.ht x s r) ≤ N

/-- `W` is not zero near any point of the closed side. -/
def Nonzero : Prop :=
  ∀ z ∈ box R, 0 ≤ z 1 → ∀ ε > 0, ∃ z' ∈ box R, 0 < z' 1 ∧ ‖z' - z‖ < ε ∧ m.W z' ≠ 0

end HalfModel

end YauNodal.Boundary
