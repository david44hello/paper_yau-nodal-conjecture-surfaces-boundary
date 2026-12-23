-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.Model
public import OAI.Analysis.NodalLength.MetricFlux

/-!
# The equation in straightened coordinates (plane part)

A metric `(a, b; b, c)` on the plane, a map `Y = (φ₀, φ₁)` of the half plane to the plane and a gauge
`ψ`. For `W = e^ψ U ∘ Y` the vector field `coefA ∇W` has the divergence that comes from the metric
Laplacian of `U`; the gauge only adds a bounded potential.
-/

@[expose] public section


open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane coordPartial)
open YauNodal.Boundary (E2 dvg2)

/-- The partial derivative of a function on `E2`. -/
def pd (F : E2 → ℝ) (i : Fin 2) (z : E2) : ℝ := fderiv ℝ F z (Pi.single i 1)

/-- The point `(p, q)` of the plane. -/
def pt2 (p q : ℝ) : Plane := p • EuclideanSpace.single 0 1 + q • EuclideanSpace.single 1 1

@[simp] lemma pt2_zero (p q : ℝ) : pt2 p q 0 = p := by simp [pt2]
@[simp] lemma pt2_one (p q : ℝ) : pt2 p q 1 = q := by simp [pt2]

lemma pt2_eta (y : Plane) : pt2 (y 0) (y 1) = y := by
  ext i; fin_cases i <;> simp

section calculus

variable {F G φ₀ φ₁ : E2 → ℝ} {z : E2}

lemma hasFDerivAt_pt2 {φ₀' φ₁' : E2 →L[ℝ] ℝ} (h0 : HasFDerivAt φ₀ φ₀' z)
    (h1 : HasFDerivAt φ₁ φ₁' z) : HasFDerivAt (fun z => pt2 (φ₀ z) (φ₁ z))
      (φ₀'.smulRight (EuclideanSpace.single 0 1 : Plane) +
        φ₁'.smulRight (EuclideanSpace.single 1 1 : Plane)) z :=
  (h0.smul_const _).add (h1.smul_const _)

@[fun_prop]
lemma differentiableAt_pt2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {x : E} (h0 : DifferentiableAt ℝ f x) (h1 : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun z => pt2 (f z) (g z)) x := by
  unfold pt2; fun_prop

lemma pd_add (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (i : Fin 2) :
    pd (fun z => F z + G z) i z = pd F i z + pd G i z := by
  unfold pd; rw [fderiv_fun_add hF hG]; rfl

lemma pd_sub (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (i : Fin 2) :
    pd (fun z => F z - G z) i z = pd F i z - pd G i z := by
  unfold pd; rw [fderiv_fun_sub hF hG]; rfl

lemma pd_mul (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (i : Fin 2) :
    pd (fun z => F z * G z) i z = pd F i z * G z + F z * pd G i z := by
  unfold pd; rw [fderiv_fun_mul hF hG]; simp; ring

lemma pd_exp (hF : DifferentiableAt ℝ F z) (i : Fin 2) :
    pd (fun z => Real.exp (F z)) i z = Real.exp (F z) * pd F i z := by
  unfold pd; rw [fderiv_exp hF]; simp

lemma pd_exp_neg (hF : DifferentiableAt ℝ F z) (i : Fin 2) :
    pd (fun z => Real.exp (-F z)) i z = -(Real.exp (-F z) * pd F i z) := by
  unfold pd; rw [show (fun z => Real.exp (-F z)) = fun z => Real.exp ((-F) z) from rfl, fderiv_exp hF.neg,
    fderiv_neg]; simp

lemma pd_comp (h0 : DifferentiableAt ℝ φ₀ z) (h1 : DifferentiableAt ℝ φ₁ z) {U : Plane → ℝ}
    (hU : DifferentiableAt ℝ U (pt2 (φ₀ z) (φ₁ z))) (i : Fin 2) :
    pd (fun z => U (pt2 (φ₀ z) (φ₁ z))) i z =
      coordPartial U 0 (pt2 (φ₀ z) (φ₁ z)) * pd φ₀ i z +
      coordPartial U 1 (pt2 (φ₀ z) (φ₁ z)) * pd φ₁ i z := by
  have h := hU.hasFDerivAt.comp z (hasFDerivAt_pt2 h0.hasFDerivAt h1.hasFDerivAt)
  unfold pd coordPartial
  rw [show (fun z => U (pt2 (φ₀ z) (φ₁ z))) = U ∘ fun z => pt2 (φ₀ z) (φ₁ z) from rfl, h.fderiv]
  simp
  ring

lemma differentiableAt_pd (hF : ContDiffAt ℝ 2 F z) (i : Fin 2) :
    DifferentiableAt ℝ (pd F i) z :=
  ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

lemma pd_pd_comm (hF : ContDiffAt ℝ 2 F z) (i j : Fin 2) :
    pd (pd F i) j z = pd (pd F j) i z := by
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h (p q : Fin 2) : pd (pd F p) q z =
      fderiv ℝ (fderiv ℝ F) z (Pi.single q 1) (Pi.single p 1) := by
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [h, h]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

lemma dvg2_eq {V : E2 → E2} (h : ∀ i, DifferentiableAt ℝ (fun z => V z i) z) :
    dvg2 V z = pd (fun z => V z 0) 0 z + pd (fun z => V z 1) 1 z := by
  have h1 := hasFDerivAt_pi.2 fun i => (h i).hasFDerivAt
  rw [dvg2, show V = fun z i => V z i from rfl, h1.fderiv, Fin.sum_univ_two]
  rfl

lemma dvg2_congr {V V' : E2 → E2} (h : V =ᶠ[𝓝 z] V') : dvg2 V z = dvg2 V' z := by
  unfold dvg2; rw [h.fderiv_eq]

end calculus

section coefficients

variable (a b c : Plane → ℝ) (φ₀ φ₁ ψ : E2 → ℝ)

/-- The pulled back metric, first diagonal entry. -/
def metA (z : E2) : ℝ :=
  a (pt2 (φ₀ z) (φ₁ z)) * pd φ₀ 0 z ^ 2 +
    2 * b (pt2 (φ₀ z) (φ₁ z)) * pd φ₀ 0 z * pd φ₁ 0 z + c (pt2 (φ₀ z) (φ₁ z)) * pd φ₁ 0 z ^ 2

/-- The pulled back metric, entry off the diagonal. -/
def metB (z : E2) : ℝ :=
  a (pt2 (φ₀ z) (φ₁ z)) * pd φ₀ 0 z * pd φ₀ 1 z +
    b (pt2 (φ₀ z) (φ₁ z)) * (pd φ₀ 0 z * pd φ₁ 1 z + pd φ₀ 1 z * pd φ₁ 0 z) +
    c (pt2 (φ₀ z) (φ₁ z)) * pd φ₁ 0 z * pd φ₁ 1 z

/-- The pulled back metric, second diagonal entry. -/
def metC (z : E2) : ℝ :=
  a (pt2 (φ₀ z) (φ₁ z)) * pd φ₀ 1 z ^ 2 +
    2 * b (pt2 (φ₀ z) (φ₁ z)) * pd φ₀ 1 z * pd φ₁ 1 z + c (pt2 (φ₀ z) (φ₁ z)) * pd φ₁ 1 z ^ 2

/-- The Jacobian of `(φ₀, φ₁)`. -/
def jac (z : E2) : ℝ := pd φ₀ 0 z * pd φ₁ 1 z - pd φ₀ 1 z * pd φ₁ 0 z

/-- The density of the metric in the plane. -/
def dens (y : Plane) : ℝ := √(a y * c y - b y ^ 2)

/-- The density of the pulled back metric. -/
def rho (z : E2) : ℝ := jac φ₀ φ₁ z * dens a b c (pt2 (φ₀ z) (φ₁ z))

/-- The coefficient matrix. -/
def coefA (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp (-ψ z) ^ 2 * (metC a b c φ₀ φ₁ z / rho a b c φ₀ φ₁ z),
      -(Real.exp (-ψ z) ^ 2 * (metB a b c φ₀ φ₁ z / rho a b c φ₀ φ₁ z));
    -(Real.exp (-ψ z) ^ 2 * (metB a b c φ₀ φ₁ z / rho a b c φ₀ φ₁ z)),
      Real.exp (-ψ z) ^ 2 * (metA a b c φ₀ φ₁ z / rho a b c φ₀ φ₁ z)]

/-- The weight in front of the eigenvalue. -/
def coefD (z : E2) : ℝ := Real.exp (-ψ z) ^ 2 * rho a b c φ₀ φ₁ z

/-- The flux of the gauge. -/
def gaugeFlux (z : E2) : E2 :=
  ![(metC a b c φ₀ φ₁ z * pd ψ 0 z - metB a b c φ₀ φ₁ z * pd ψ 1 z) / rho a b c φ₀ φ₁ z,
    (metA a b c φ₀ φ₁ z * pd ψ 1 z - metB a b c φ₀ φ₁ z * pd ψ 0 z) / rho a b c φ₀ φ₁ z]

/-- The potential in the new coordinates; `pot` is the old one. -/
def coefQ (pot : E2 → ℝ) (z : E2) : ℝ :=
  if 0 < z 1 then Real.exp (-ψ z) ^ 2 * (rho a b c φ₀ φ₁ z * pot z +
    dvg2 (gaugeFlux a b c φ₀ φ₁ ψ) z -
    (pd ψ 0 z * gaugeFlux a b c φ₀ φ₁ ψ z 0 + pd ψ 1 z * gaugeFlux a b c φ₀ φ₁ ψ z 1)) else 0

/-- The gradient of `e^ψ U ∘ Y`, where `(U₀, U₁)` is the gradient of `U`. -/
def gradW (U U₀ U₁ : Plane → ℝ) (z : E2) : E2 := fun i =>
  Real.exp (ψ z) * (U₀ (pt2 (φ₀ z) (φ₁ z)) * pd φ₀ i z + U₁ (pt2 (φ₀ z) (φ₁ z)) * pd φ₁ i z +
    U (pt2 (φ₀ z) (φ₁ z)) * pd ψ i z)

/-- The first component of the metric flux in the plane. -/
def flux0 (U₀ U₁ : Plane → ℝ) (y : Plane) : ℝ := (c y * U₀ y - b y * U₁ y) / dens a b c y

/-- The second component of the metric flux in the plane. -/
def flux1 (U₀ U₁ : Plane → ℝ) (y : Plane) : ℝ := (a y * U₁ y - b y * U₀ y) / dens a b c y

variable {a b c φ₀ φ₁ ψ} {z : E2} {U U₀ U₁ : Plane → ℝ}

private lemma alg0 {E E' j r p0 p1 q0 q1 a b c U0 U1 u s0 s1 B C : ℝ} (hE : E' * E = 1)
    (hj : j ≠ 0) (hr : r ≠ 0) (hj' : j = p0 * q1 - p1 * q0)
    (hB : B = a * p0 * p1 + b * (p0 * q1 + p1 * q0) + c * q0 * q1)
    (hC : C = a * p1 ^ 2 + 2 * b * p1 * q1 + c * q1 ^ 2) :
    E' ^ 2 * (C / (j * r)) * (E * (U0 * p0 + U1 * q0 + u * s0)) +
      -(E' ^ 2 * (B / (j * r))) * (E * (U0 * p1 + U1 * q1 + u * s1)) =
    E' * (q1 * ((c * U0 - b * U1) / r) - p1 * ((a * U1 - b * U0) / r) +
      u * ((C * s0 - B * s1) / (j * r))) := by
  have key : C * (U0 * p0 + U1 * q0) - B * (U0 * p1 + U1 * q1) =
      j * (q1 * (c * U0 - b * U1) - p1 * (a * U1 - b * U0)) := by
    rw [hC, hB, hj']; ring
  calc _ = (E' * E) * E' * ((C * (U0 * p0 + U1 * q0) - B * (U0 * p1 + U1 * q1) +
        u * (C * s0 - B * s1)) / (j * r)) := by ring
    _ = _ := by rw [hE, key]; field_simp

private lemma alg1 {E E' j r p0 p1 q0 q1 a b c U0 U1 u s0 s1 A B : ℝ} (hE : E' * E = 1)
    (hj : j ≠ 0) (hr : r ≠ 0) (hj' : j = p0 * q1 - p1 * q0)
    (hA : A = a * p0 ^ 2 + 2 * b * p0 * q0 + c * q0 ^ 2)
    (hB : B = a * p0 * p1 + b * (p0 * q1 + p1 * q0) + c * q0 * q1) :
    -(E' ^ 2 * (B / (j * r))) * (E * (U0 * p0 + U1 * q0 + u * s0)) +
      E' ^ 2 * (A / (j * r)) * (E * (U0 * p1 + U1 * q1 + u * s1)) =
    E' * (p0 * ((a * U1 - b * U0) / r) - q0 * ((c * U0 - b * U1) / r) +
      u * ((A * s1 - B * s0) / (j * r))) := by
  have key : A * (U0 * p1 + U1 * q1) - B * (U0 * p0 + U1 * q0) =
      j * (p0 * (a * U1 - b * U0) - q0 * (c * U0 - b * U1)) := by
    rw [hA, hB, hj']; ring
  calc _ = (E' * E) * E' * ((A * (U0 * p1 + U1 * q1) - B * (U0 * p0 + U1 * q0) +
        u * (A * s1 - B * s0)) / (j * r)) := by ring
    _ = _ := by rw [hE, key]; field_simp

/-- The new flux in terms of the old one. -/
lemma coefA_mulVec_gradW (hJ : jac φ₀ φ₁ z ≠ 0) (hρ : dens a b c (pt2 (φ₀ z) (φ₁ z)) ≠ 0) :
    (coefA a b c φ₀ φ₁ ψ z).mulVec (gradW φ₀ φ₁ ψ U U₀ U₁ z) =
      ![Real.exp (-ψ z) * (pd φ₁ 1 z * flux0 a b c U₀ U₁ (pt2 (φ₀ z) (φ₁ z)) -
          pd φ₀ 1 z * flux1 a b c U₀ U₁ (pt2 (φ₀ z) (φ₁ z)) +
          U (pt2 (φ₀ z) (φ₁ z)) * gaugeFlux a b c φ₀ φ₁ ψ z 0),
        Real.exp (-ψ z) * (pd φ₀ 0 z * flux1 a b c U₀ U₁ (pt2 (φ₀ z) (φ₁ z)) -
          pd φ₁ 0 z * flux0 a b c U₀ U₁ (pt2 (φ₀ z) (φ₁ z)) +
          U (pt2 (φ₀ z) (φ₁ z)) * gaugeFlux a b c φ₀ φ₁ ψ z 1)] := by
  have hE : Real.exp (-ψ z) * Real.exp (ψ z) = 1 := by rw [← Real.exp_add]; simp
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coefA, gradW, gaugeFlux, flux0, flux1,
      rho] using alg0 hE hJ hρ rfl (B := metB a b c φ₀ φ₁ z) rfl
        (C := metC a b c φ₀ φ₁ z) rfl
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coefA, gradW, gaugeFlux, flux0, flux1,
      rho] using alg1 hE hJ hρ rfl (A := metA a b c φ₀ φ₁ z) rfl
        (B := metB a b c φ₀ φ₁ z) rfl

/-- The symmetry that makes the first order terms of the gauge cancel. -/
lemma gauge_cancel (hJ : jac φ₀ φ₁ z ≠ 0) (hρ : dens a b c (pt2 (φ₀ z) (φ₁ z)) ≠ 0) :
    pd ψ 0 z * (pd φ₁ 1 z * flux0 a b c U₀ U₁ (pt2 (φ₀ z) (φ₁ z)) -
          pd φ₀ 1 z * flux1 a b c U₀ U₁ (pt2 (φ₀ z) (φ₁ z))) +
      pd ψ 1 z * (pd φ₀ 0 z * flux1 a b c U₀ U₁ (pt2 (φ₀ z) (φ₁ z)) -
          pd φ₁ 0 z * flux0 a b c U₀ U₁ (pt2 (φ₀ z) (φ₁ z))) =
    (U₀ (pt2 (φ₀ z) (φ₁ z)) * pd φ₀ 0 z + U₁ (pt2 (φ₀ z) (φ₁ z)) * pd φ₁ 0 z) *
        gaugeFlux a b c φ₀ φ₁ ψ z 0 +
      (U₀ (pt2 (φ₀ z) (φ₁ z)) * pd φ₀ 1 z + U₁ (pt2 (φ₀ z) (φ₁ z)) * pd φ₁ 1 z) *
        gaugeFlux a b c φ₀ φ₁ ψ z 1 := by
  simp only [gaugeFlux, flux0, flux1, rho, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp
  simp only [metA, metB, metC, jac]
  ring

/-- What is needed at a point `z` with `s > 0`. -/
structure GoodAt (a b c : Plane → ℝ) (φ₀ φ₁ ψ : E2 → ℝ) (z : E2) : Prop where
  hφ₀ : ContDiffAt ℝ 2 φ₀ z
  hφ₁ : ContDiffAt ℝ 2 φ₁ z
  hψ : ContDiffAt ℝ 2 ψ z
  ha : ContDiffAt ℝ 1 a (pt2 (φ₀ z) (φ₁ z))
  hb : ContDiffAt ℝ 1 b (pt2 (φ₀ z) (φ₁ z))
  hc : ContDiffAt ℝ 1 c (pt2 (φ₀ z) (φ₁ z))
  pos : 0 < a (pt2 (φ₀ z) (φ₁ z)) * c (pt2 (φ₀ z) (φ₁ z)) - b (pt2 (φ₀ z) (φ₁ z)) ^ 2
  jac_pos : 0 < jac φ₀ φ₁ z

namespace GoodAt

variable (h : GoodAt a b c φ₀ φ₁ ψ z)
include h

lemma dφ₀ : DifferentiableAt ℝ φ₀ z := h.hφ₀.differentiableAt (by norm_num)
lemma dφ₁ : DifferentiableAt ℝ φ₁ z := h.hφ₁.differentiableAt (by norm_num)
lemma dψ : DifferentiableAt ℝ ψ z := h.hψ.differentiableAt (by norm_num)

lemma dY : DifferentiableAt ℝ (fun z => pt2 (φ₀ z) (φ₁ z)) z :=
  (hasFDerivAt_pt2 h.dφ₀.hasFDerivAt h.dφ₁.hasFDerivAt).differentiableAt

lemma dcomp {U : Plane → ℝ} (hU : DifferentiableAt ℝ U (pt2 (φ₀ z) (φ₁ z))) :
    DifferentiableAt ℝ (fun z => U (pt2 (φ₀ z) (φ₁ z))) z := hU.comp z h.dY

lemma dens_pos : 0 < dens a b c (pt2 (φ₀ z) (φ₁ z)) := Real.sqrt_pos.2 h.pos

lemma dDens : DifferentiableAt ℝ (dens a b c) (pt2 (φ₀ z) (φ₁ z)) := by
  have h1 := h.ha.differentiableAt one_ne_zero
  have h2 := h.hb.differentiableAt one_ne_zero
  have h3 := h.hc.differentiableAt one_ne_zero
  exact ((h1.mul h3).sub (h2.pow 2)).sqrt h.pos.ne'

lemma rho_pos : 0 < rho a b c φ₀ φ₁ z := mul_pos h.jac_pos h.dens_pos

lemma diff_all : DifferentiableAt ℝ (metA a b c φ₀ φ₁) z ∧ DifferentiableAt ℝ (metB a b c φ₀ φ₁) z ∧
    DifferentiableAt ℝ (metC a b c φ₀ φ₁) z ∧ DifferentiableAt ℝ (rho a b c φ₀ φ₁) z := by
  have h1 := h.ha.differentiableAt one_ne_zero
  have h2 := h.hb.differentiableAt one_ne_zero
  have h3 := h.hc.differentiableAt one_ne_zero
  have h4 := h.dDens
  have h5 := h.dφ₀
  have h6 := h.dφ₁
  have p0 := differentiableAt_pd h.hφ₀ 0
  have p1 := differentiableAt_pd h.hφ₀ 1
  have q0 := differentiableAt_pd h.hφ₁ 0
  have q1 := differentiableAt_pd h.hφ₁ 1
  unfold metA metB metC rho jac
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop

lemma diff_coefA (i j : Fin 2) : DifferentiableAt ℝ (fun z => coefA a b c φ₀ φ₁ ψ z i j) z := by
  obtain ⟨h1, h2, h3, h4⟩ := h.diff_all
  have h5 := h.dψ
  have h6 := h.rho_pos.ne'
  fin_cases i <;> fin_cases j <;> simp only [coefA, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    fun_prop (disch := assumption)

lemma diff_coefD : DifferentiableAt ℝ (coefD a b c φ₀ φ₁ ψ) z := by
  obtain ⟨h1, h2, h3, h4⟩ := h.diff_all
  have h5 := h.dψ
  unfold coefD
  fun_prop

lemma diff_gaugeFlux (i : Fin 2) :
    DifferentiableAt ℝ (fun z => gaugeFlux a b c φ₀ φ₁ ψ z i) z := by
  obtain ⟨h1, h2, h3, h4⟩ := h.diff_all
  have h5 := differentiableAt_pd h.hψ 0
  have h7 := differentiableAt_pd h.hψ 1
  have h6 := h.rho_pos.ne'
  fin_cases i <;> simp only [gaugeFlux, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    fun_prop (disch := assumption)

lemma diff_gradW (hU : DifferentiableAt ℝ U (pt2 (φ₀ z) (φ₁ z)))
    (hU₀ : DifferentiableAt ℝ U₀ (pt2 (φ₀ z) (φ₁ z)))
    (hU₁ : DifferentiableAt ℝ U₁ (pt2 (φ₀ z) (φ₁ z))) :
    DifferentiableAt ℝ (gradW φ₀ φ₁ ψ U U₀ U₁) z := by
  rw [differentiableAt_pi]
  intro i
  have h1 := h.dφ₀
  have h2 := h.dφ₁
  have h4 := h.dψ
  have h5 := differentiableAt_pd h.hψ i
  have h6 := differentiableAt_pd h.hφ₀ i
  have h7 := differentiableAt_pd h.hφ₁ i
  unfold gradW
  fun_prop

lemma pd_W (hU : DifferentiableAt ℝ U (pt2 (φ₀ z) (φ₁ z)))
    (h0 : coordPartial U 0 (pt2 (φ₀ z) (φ₁ z)) = U₀ (pt2 (φ₀ z) (φ₁ z)))
    (h1 : coordPartial U 1 (pt2 (φ₀ z) (φ₁ z)) = U₁ (pt2 (φ₀ z) (φ₁ z))) (i : Fin 2) :
    DifferentiableAt ℝ (fun z => Real.exp (ψ z) * U (pt2 (φ₀ z) (φ₁ z))) z ∧
    pd (fun z => Real.exp (ψ z) * U (pt2 (φ₀ z) (φ₁ z))) i z = gradW φ₀ φ₁ ψ U U₀ U₁ z i := by
  refine ⟨h.dψ.exp.mul (h.dcomp hU), ?_⟩
  rw [pd_mul h.dψ.exp (h.dcomp hU), pd_exp h.dψ, pd_comp h.dφ₀ h.dφ₁ hU, h0, h1, gradW]
  ring

/-- The divergence of the new flux. -/
lemma dvg2_coefA (hU : DifferentiableAt ℝ U (pt2 (φ₀ z) (φ₁ z)))
    (h0 : coordPartial U 0 (pt2 (φ₀ z) (φ₁ z)) = U₀ (pt2 (φ₀ z) (φ₁ z)))
    (h1 : coordPartial U 1 (pt2 (φ₀ z) (φ₁ z)) = U₁ (pt2 (φ₀ z) (φ₁ z)))
    (hP₀ : DifferentiableAt ℝ (flux0 a b c U₀ U₁) (pt2 (φ₀ z) (φ₁ z)))
    (hP₁ : DifferentiableAt ℝ (flux1 a b c U₀ U₁) (pt2 (φ₀ z) (φ₁ z))) :
    dvg2 (fun z => (coefA a b c φ₀ φ₁ ψ z).mulVec (gradW φ₀ φ₁ ψ U U₀ U₁ z)) z =
      Real.exp (-ψ z) * (jac φ₀ φ₁ z *
        (coordPartial (flux0 a b c U₀ U₁) 0 (pt2 (φ₀ z) (φ₁ z)) +
          coordPartial (flux1 a b c U₀ U₁) 1 (pt2 (φ₀ z) (φ₁ z))) +
        U (pt2 (φ₀ z) (φ₁ z)) * (dvg2 (gaugeFlux a b c φ₀ φ₁ ψ) z -
          (pd ψ 0 z * gaugeFlux a b c φ₀ φ₁ ψ z 0 + pd ψ 1 z * gaugeFlux a b c φ₀ φ₁ ψ z 1))) := by
  have p0 := differentiableAt_pd h.hφ₀ 0
  have p1 := differentiableAt_pd h.hφ₀ 1
  have q0 := differentiableAt_pd h.hφ₁ 0
  have q1 := differentiableAt_pd h.hφ₁ 1
  have hJ : ∀ᶠ w in 𝓝 z, jac φ₀ φ₁ w ≠ 0 := by
    have : ContinuousAt (jac φ₀ φ₁) z :=
      ((p0.mul q1).sub (p1.mul q0)).continuousAt
    exact this.eventually_ne h.jac_pos.ne'
  have hD : ∀ᶠ w in 𝓝 z, dens a b c (pt2 (φ₀ w) (φ₁ w)) ≠ 0 :=
    (h.dcomp h.dDens).continuousAt.eventually_ne h.dens_pos.ne'
  have hev : (fun z => (coefA a b c φ₀ φ₁ ψ z).mulVec (gradW φ₀ φ₁ ψ U U₀ U₁ z)) =ᶠ[𝓝 z] _ :=
    (hJ.and hD).mono fun w hw => coefA_mulVec_gradW hw.1 hw.2
  have e : DifferentiableAt ℝ (fun z => Real.exp (-ψ z)) z := h.dψ.fun_neg.exp
  have u := h.dcomp hU
  have f0 := h.dcomp hP₀
  have f1 := h.dcomp hP₁
  have g0 := h.diff_gaugeFlux 0
  have g1 := h.diff_gaugeFlux 1
  rw [dvg2_congr hev, dvg2_eq]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [pd_mul e (((q1.fun_mul f0).fun_sub (p1.fun_mul f1)).fun_add (u.fun_mul g0)),
      pd_mul e (((p0.fun_mul f1).fun_sub (q0.fun_mul f0)).fun_add (u.fun_mul g1)),
      pd_add ((q1.fun_mul f0).fun_sub (p1.fun_mul f1)) (u.fun_mul g0),
      pd_add ((p0.fun_mul f1).fun_sub (q0.fun_mul f0)) (u.fun_mul g1),
      pd_sub (q1.fun_mul f0) (p1.fun_mul f1), pd_sub (p0.fun_mul f1) (q0.fun_mul f0),
      pd_mul q1 f0, pd_mul p1 f1, pd_mul p0 f1, pd_mul q0 f0, pd_mul u g0, pd_mul u g1,
      pd_exp_neg h.dψ, pd_exp_neg h.dψ, pd_comp h.dφ₀ h.dφ₁ hP₀, pd_comp h.dφ₀ h.dφ₁ hP₀,
      pd_comp h.dφ₀ h.dφ₁ hP₁, pd_comp h.dφ₀ h.dφ₁ hP₁, pd_comp h.dφ₀ h.dφ₁ hU,
      pd_comp h.dφ₀ h.dφ₁ hU, h0, h1, pd_pd_comm h.hφ₀ 1 0, pd_pd_comm h.hφ₁ 1 0,
      dvg2_eq h.diff_gaugeFlux]
    have hc := gauge_cancel (ψ := ψ) (U₀ := U₀) (U₁ := U₁) h.jac_pos.ne' h.dens_pos.ne'
    rw [jac]
    linear_combination (-Real.exp (-ψ z)) * hc
  · intro i
    fin_cases i
    · exact e.mul (((q1.mul f0).sub (p1.mul f1)).add (u.mul g0))
    · exact e.mul (((p0.mul f1).sub (q0.mul f0)).add (u.mul g1))

/-- The equation for `W = e^ψ U ∘ Y`. -/
theorem equation {pot : E2 → ℝ} {ev : ℝ} (hz : 0 < z 1)
    (hU : DifferentiableAt ℝ U (pt2 (φ₀ z) (φ₁ z)))
    (h0 : coordPartial U 0 (pt2 (φ₀ z) (φ₁ z)) = U₀ (pt2 (φ₀ z) (φ₁ z)))
    (h1 : coordPartial U 1 (pt2 (φ₀ z) (φ₁ z)) = U₁ (pt2 (φ₀ z) (φ₁ z)))
    (hP₀ : DifferentiableAt ℝ (flux0 a b c U₀ U₁) (pt2 (φ₀ z) (φ₁ z)))
    (hP₁ : DifferentiableAt ℝ (flux1 a b c U₀ U₁) (pt2 (φ₀ z) (φ₁ z)))
    (heq : coordPartial (flux0 a b c U₀ U₁) 0 (pt2 (φ₀ z) (φ₁ z)) +
      coordPartial (flux1 a b c U₀ U₁) 1 (pt2 (φ₀ z) (φ₁ z)) =
        dens a b c (pt2 (φ₀ z) (φ₁ z)) * ((pot z - ev) * U (pt2 (φ₀ z) (φ₁ z)))) :
    dvg2 (fun z => (coefA a b c φ₀ φ₁ ψ z).mulVec (gradW φ₀ φ₁ ψ U U₀ U₁ z)) z +
        ev * coefD a b c φ₀ φ₁ ψ z * (Real.exp (ψ z) * U (pt2 (φ₀ z) (φ₁ z))) =
      coefQ a b c φ₀ φ₁ ψ pot z * (Real.exp (ψ z) * U (pt2 (φ₀ z) (φ₁ z))) := by
  have hE : Real.exp (-ψ z) * Real.exp (ψ z) = 1 := by rw [← Real.exp_add]; simp
  rw [h.dvg2_coefA hU h0 h1 hP₀ hP₁, heq, coefQ, if_pos hz, coefD]
  generalize dvg2 (gaugeFlux a b c φ₀ φ₁ ψ) z = dg
  generalize pd ψ 0 z * gaugeFlux a b c φ₀ φ₁ ψ z 0 + pd ψ 1 z * gaugeFlux a b c φ₀ φ₁ ψ z 1 = gg
  generalize Real.exp (ψ z) = E at *
  generalize Real.exp (-ψ z) = E' at *
  rw [rho]
  generalize U (pt2 (φ₀ z) (φ₁ z)) = u
  generalize dens a b c (pt2 (φ₀ z) (φ₁ z)) = r
  generalize jac φ₀ φ₁ z = j
  linear_combination (E' * u * (ev * j * r - (j * r * pot z + dg - gg))) * hE

end GoodAt

end coefficients

end YauNodal.Surface
