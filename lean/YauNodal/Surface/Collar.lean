-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.Lifting
public import YauNodal.Surface.LipNear
public import YauNodal.Surface.PullEquation

/-!
# The collar map at a `C^{1,1}` graph (plane part)

`exists_collar`: for a metric `(a, b; b, c)` and a graph `y₁ = f(y₀)` with `f ∈ C^{1,1}` there are
`φ₀, φ₁, ψ`, all `C^{1,1}` and `C²` for `s > 0`, so that `(φ₀, φ₁)(x, 0)` runs along the graph, its
`s`-derivative there is a metric normal, and the gauge `ψ` has prescribed `s`-derivative.
The other lemmas give the properties near `0` of the coefficients of `PullEquation.lean`.
-/

@[expose] public section


open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane coordPartial)
open YauNodal.Boundary (E2 dvg2 box)

/-- The metric is `C¹` at `y` and positive definite. -/
structure MetAt (a b c : Plane → ℝ) (y : Plane) : Prop where
  ca : ContDiffAt ℝ 1 a y
  cb : ContDiffAt ℝ 1 b y
  cc : ContDiffAt ℝ 1 c y
  apos : 0 < a y
  dpos : 0 < a y * c y - b y ^ 2

/-- The properties of the collar map and the gauge. -/
structure Collar (a b c : Plane → ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (τ₀ : ℝ → ℝ) (φ₀ φ₁ ψ : E2 → ℝ) :
    Prop where
  c1₀ : ContDiff ℝ 1 φ₀
  c1₁ : ContDiff ℝ 1 φ₁
  c1ψ : ContDiff ℝ 1 ψ
  lip₀ : ∃ L, LipschitzWith L (fderiv ℝ φ₀)
  lip₁ : ∃ L, LipschitzWith L (fderiv ℝ φ₁)
  lipψ : ∃ L, LipschitzWith L (fderiv ℝ ψ)
  c2₀ : ∀ z : E2, 0 < z 1 → ContDiffAt ℝ 2 φ₀ z
  c2₁ : ∀ z : E2, 0 < z 1 → ContDiffAt ℝ 2 φ₁ z
  c2ψ : ∀ z : E2, 0 < z 1 → ContDiffAt ℝ 2 ψ z
  val₀ : ∀ x, φ₀ ![x, 0] = x₀ + x
  val₁ : ∀ x, φ₁ ![x, 0] = f (x₀ + x)
  valψ : ∀ x, ψ ![x, 0] = 0
  dx₀ : ∀ x, pd φ₀ 0 ![x, 0] = 1
  dx₁ : ∀ x, pd φ₁ 0 ![x, 0] = deriv f (x₀ + x)
  dxψ : ∀ x, pd ψ 0 ![x, 0] = 0
  ds₀ : ∀ᶠ x in 𝓝 (0 : ℝ), pd φ₀ 1 ![x, 0] =
    -(c (pt2 (x₀ + x) (f (x₀ + x))) * deriv f (x₀ + x) + b (pt2 (x₀ + x) (f (x₀ + x))))
  ds₁ : ∀ᶠ x in 𝓝 (0 : ℝ), pd φ₁ 1 ![x, 0] =
    b (pt2 (x₀ + x) (f (x₀ + x))) * deriv f (x₀ + x) + a (pt2 (x₀ + x) (f (x₀ + x)))
  dsψ : ∀ᶠ x in 𝓝 (0 : ℝ), pd ψ 1 ![x, 0] = -(√(metC a b c φ₀ φ₁ ![x, 0]) * τ₀ x)

lemma contDiff_pt2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} {f g : E → ℝ}
    (h0 : ContDiff ℝ n f) (h1 : ContDiff ℝ n g) : ContDiff ℝ n fun x => pt2 (f x) (g x) :=
  (h0.smul contDiff_const).add (h1.smul contDiff_const)

lemma contDiff_line : ContDiff ℝ 1 fun x : ℝ => (![x, 0] : E2) := by
  rw [contDiff_pi]
  intro i; fin_cases i <;> simp <;> fun_prop

lemma line_zero : (![0, 0] : E2) = 0 := by ext i; fin_cases i <;> rfl

lemma tendsto_line : Tendsto (fun x : ℝ => (![x, 0] : E2)) (𝓝 0) (𝓝 0) := by
  have := contDiff_line.continuous.tendsto 0
  rwa [line_zero] at this

lemma lipNear_pd {F : E2 → ℝ} (h : ∃ L, LipschitzWith L (fderiv ℝ F)) (i : Fin 2) (z : E2) :
    LipNear (pd F i) z := by
  obtain ⟨L, hL⟩ := h
  exact LipNear.comp_contDiffAt (H := fun T : E2 →L[ℝ] ℝ => T (Pi.single i 1)) (by fun_prop)
    (LipNear.of_lipschitzWith hL)

section met

variable {a b c : Plane → ℝ} {φ₀ φ₁ : E2 → ℝ} {z : E2}

lemma lipNear_met (hm : MetAt a b c (pt2 (φ₀ z) (φ₁ z))) (h0 : ContDiff ℝ 1 φ₀)
    (h1 : ContDiff ℝ 1 φ₁) (hl0 : ∃ L, LipschitzWith L (fderiv ℝ φ₀))
    (hl1 : ∃ L, LipschitzWith L (fderiv ℝ φ₁)) :
    LipNear (metA a b c φ₀ φ₁) z ∧ LipNear (metB a b c φ₀ φ₁) z ∧ LipNear (metC a b c φ₀ φ₁) z ∧
      LipNear (jac φ₀ φ₁) z ∧ LipNear (rho a b c φ₀ φ₁) z := by
  have hY : LipNear (fun z => pt2 (φ₀ z) (φ₁ z)) z :=
    LipNear.of_contDiffAt (contDiff_pt2 h0 h1).contDiffAt
  have A := LipNear.comp_contDiffAt (F := fun z => pt2 (φ₀ z) (φ₁ z)) hm.ca hY
  have B := LipNear.comp_contDiffAt (F := fun z => pt2 (φ₀ z) (φ₁ z)) hm.cb hY
  have C := LipNear.comp_contDiffAt (F := fun z => pt2 (φ₀ z) (φ₁ z)) hm.cc hY
  have p0 := lipNear_pd hl0 0 z
  have p1 := lipNear_pd hl0 1 z
  have q0 := lipNear_pd hl1 0 z
  have q1 := lipNear_pd hl1 1 z
  have two : LipNear (fun _ : E2 => (2 : ℝ)) z := LipNear.const 2
  have J : LipNear (jac φ₀ φ₁) z := (p0.mul q1).sub (p1.mul q0)
  refine ⟨?_, ?_, ?_, J, ?_⟩
  · exact ((A.mul (p0.pow 2)).add (((two.mul B).mul p0).mul q0)).add (C.mul (q0.pow 2))
  · exact (((A.mul p0).mul p1).add (B.mul ((p0.mul q1).add (p1.mul q0)))).add ((C.mul q0).mul q1)
  · exact ((A.mul (p1.pow 2)).add (((two.mul B).mul p1).mul q1)).add (C.mul (q1.pow 2))
  · exact J.mul (((A.mul C).sub (B.pow 2)).sqrt hm.dpos.ne')

/-- The quadratic form of the metric on the tangent `(1, t)` is positive. -/
lemma MetAt.form_pos {y : Plane} (hm : MetAt a b c y) (t : ℝ) :
    0 < a y + 2 * b y * t + c y * t ^ 2 := by
  have h1 : a y * (a y + 2 * b y * t + c y * t ^ 2) =
    (a y + b y * t) ^ 2 + (a y * c y - b y ^ 2) * t ^ 2 := by ring
  have h2 : 0 < a y * (a y + 2 * b y * t + c y * t ^ 2) := by
    rw [h1]
    rcases eq_or_ne t 0 with rfl | ht
    · have := pow_pos hm.apos 2; simpa using this
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hm.dpos (by positivity))
  exact pos_of_mul_pos_of_pos_left' h2 hm.apos
where
  pos_of_mul_pos_of_pos_left' {p q : ℝ} (h : 0 < p * q) (hp : 0 < p) : 0 < q :=
    (mul_pos_iff_of_pos_left hp).1 h

end met

/-- Existence of the collar map. -/
theorem exists_collar {a b c : Plane → ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {τ₀ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf' : ∃ L, LipschitzWith L (deriv f))
    (hm : MetAt a b c (pt2 x₀ (f x₀))) (hτ : LipNear τ₀ 0) :
    ∃ φ₀ φ₁ ψ : E2 → ℝ, Collar a b c f x₀ τ₀ φ₀ φ₁ ψ := by
  obtain ⟨L, hL⟩ := hf'
  have hd0 : deriv (fun x : ℝ => x₀ + x) = fun _ => 1 := by ext x; simp
  have hd1 : deriv (fun x : ℝ => f (x₀ + x)) = fun x => deriv f (x₀ + x) := by
    ext x; exact deriv_comp_const_add _ _ _
  have hs : LipschitzWith 1 fun x : ℝ => x₀ + x := by
    simpa using (LipschitzWith.const x₀).add (LipschitzWith.id (α := ℝ))
  have h1c : ContDiff ℝ 1 fun x : ℝ => f (x₀ + x) := hf.comp (by fun_prop)
  have hL1 : LipschitzWith (L * 1) fun x => deriv f (x₀ + x) := hL.comp hs
  have hγ : LipNear (fun x : ℝ => pt2 (x₀ + x) (f (x₀ + x))) 0 :=
    LipNear.of_contDiffAt (contDiff_pt2 (by fun_prop) h1c).contDiffAt
  have hγ0 : pt2 (x₀ + 0) (f (x₀ + 0)) = pt2 x₀ (f x₀) := by simp
  have hm' : MetAt a b c (pt2 (x₀ + 0) (f (x₀ + 0))) := by rwa [hγ0]
  have A := LipNear.comp_contDiffAt (F := fun x : ℝ => pt2 (x₀ + x) (f (x₀ + x))) hm'.ca hγ
  have B := LipNear.comp_contDiffAt (F := fun x : ℝ => pt2 (x₀ + x) (f (x₀ + x))) hm'.cb hγ
  have C := LipNear.comp_contDiffAt (F := fun x : ℝ => pt2 (x₀ + x) (f (x₀ + x))) hm'.cc hγ
  have D : LipNear (fun x => deriv f (x₀ + x)) 0 := LipNear.of_lipschitzWith hL1
  obtain ⟨n0, hn0, he0⟩ := ((C.mul D).add B).neg.exists_extension
  obtain ⟨n1, hn1, he1⟩ := ((B.mul D).add A).exists_extension
  obtain ⟨φ₀, p1, p2, p3, p4, p5, p6⟩ := exists_lift (h := fun x => x₀ + x) (by fun_prop)
    ⟨0, by rw [hd0]; exact LipschitzWith.const 1⟩ hn0
  obtain ⟨φ₁, q1, q2, q3, q4, q5, q6⟩ := exists_lift h1c ⟨L * 1, by rw [hd1]; exact hL1⟩ hn1
  have hv : pt2 (φ₀ ![0, 0]) (φ₁ ![0, 0]) = pt2 x₀ (f x₀) := by rw [p4, q4, hγ0]
  have hm0 : MetAt a b c (pt2 (φ₀ ![0, 0]) (φ₁ ![0, 0])) := by rwa [hv]
  have hC := (lipNear_met hm0 p1 q1 p2 q2).2.2.1
  have hCl : LipNear (fun x : ℝ => metC a b c φ₀ φ₁ ![x, 0]) 0 :=
    LipNear.comp (F := fun x : ℝ => (![x, 0] : E2)) hC
      (LipNear.of_contDiffAt contDiff_line.contDiffAt)
  have hCpos : 0 < metC a b c φ₀ φ₁ ![0, 0] := by
    have e0 : pd φ₀ 1 ![0, 0] = _ := (p6 0).trans he0.self_of_nhds
    have e1 : pd φ₁ 1 ![0, 0] = _ := (q6 0).trans he1.self_of_nhds
    rw [metC, hv, e0, e1]
    beta_reduce
    rw [hγ0]
    have h1 := hm.form_pos (deriv f (x₀ + 0))
    have h2 := mul_pos hm.dpos h1
    refine h2.trans_le (le_of_eq ?_)
    ring
  obtain ⟨n2, hn2, he2⟩ := ((hCl.sqrt hCpos.ne').mul hτ).neg.exists_extension
  obtain ⟨ψ, r1, r2, r3, r4, r5, r6⟩ := exists_lift (h := fun _ => 0) contDiff_const
    ⟨0, by simp⟩ hn2
  exact ⟨φ₀, φ₁, ψ,
    { c1₀ := p1, c1₁ := q1, c1ψ := r1, lip₀ := p2, lip₁ := q2, lipψ := r2
      c2₀ := p3, c2₁ := q3, c2ψ := r3, val₀ := p4, val₁ := q4, valψ := r4
      dx₀ := fun x => (p5 x).trans (by rw [hd0])
      dx₁ := fun x => (q5 x).trans (by rw [hd1])
      dxψ := fun x => (r5 x).trans (by simp)
      ds₀ := he0.mono fun x hx => (p6 x).trans hx
      ds₁ := he1.mono fun x hx => (q6 x).trans hx
      dsψ := he2.mono fun x hx => (r6 x).trans hx }⟩

end YauNodal.Surface
