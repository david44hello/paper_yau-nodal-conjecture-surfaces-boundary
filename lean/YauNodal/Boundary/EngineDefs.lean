-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The weighted frequency on one side of a plane: definitions

Points of `ℝ³` are functions `Fin 3 → ℝ`, coordinate `2` is the distance `s` to the boundary plane.
`OneSided δ U lam Lam C₀` is a solution `v` of `div (A ∇v) = c v` on the part `δ < s` of the open
set `U`, which is `C¹` up to the plane `s = δ`, with an elliptic matrix `A` that is Lipschitz.
All quantities have the weight `wt M p r y = max (r² - ρ(y)) 0` with `ρ(y) = (y - p) · M (y - p)`.
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary

/-- Points of `ℝ³`. -/
abbrev E3 : Type := Fin 3 → ℝ

/-- Real `3 × 3` matrices. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- The divergence of a field at a point. -/
def dvg (F : E3 → E3) (y : E3) : ℝ := ∑ i, fderiv ℝ F y (Pi.single i 1) i

/-- The open side `s > δ` of the plane `s = δ`. -/
def side (δ : ℝ) : Set E3 := {y | δ < y 2}

/-- The point of the plane `s = δ` with coordinates `z`. -/
def onPlane (δ : ℝ) (z : Fin 2 → ℝ) : E3 := ![z 0, z 1, δ]

/-- A solution of `div (A ∇v) = c v` on one side of a plane, `C¹` up to the plane; `g = ∇v`. -/
structure OneSided (δ : ℝ) (U : Set E3) (lam Lam C₀ : ℝ) where
  A : E3 → Mat3
  v : E3 → ℝ
  g : E3 → E3
  c : E3 → ℝ
  isOpen : IsOpen U
  symm : ∀ y ∈ U, δ ≤ y 2 → (A y)ᵀ = A y
  lower : ∀ y ∈ U, δ ≤ y 2 → ∀ ξ : E3, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A y *ᵥ ξ)
  upper : ∀ y ∈ U, δ ≤ y 2 → ∀ ξ : E3, ξ ⬝ᵥ (A y *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)
  contA : ∀ i j, ContinuousOn (fun y => A y i j) (U ∩ {y | δ ≤ y 2})
  diffA : ∀ y ∈ U, δ < y 2 → ∀ i j, DifferentiableAt ℝ (fun y => A y i j) y
  boundDA : ∀ y ∈ U, δ < y 2 → ∀ i j k, |fderiv ℝ (fun y => A y i j) y (Pi.single k 1)| ≤ C₀
  contv : ContinuousOn v (U ∩ {y | δ ≤ y 2})
  contg : ContinuousOn g (U ∩ {y | δ ≤ y 2})
  gradv : ∀ y ∈ U, δ < y 2 → DifferentiableAt ℝ v y ∧ ∀ i, fderiv ℝ v y (Pi.single i 1) = g y i
  diffg : ∀ y ∈ U, δ < y 2 → DifferentiableAt ℝ g y
  eqn : ∀ y ∈ U, δ < y 2 → dvg (fun y => A y *ᵥ g y) y = c y * v y
  boundc : ∀ y ∈ U, δ < y 2 → |c y| ≤ C₀

/-- `Ap` is an elliptic matrix that approximates `A` near `p` to first order. The center `p` may
lie on either side of the plane. -/
structure Center {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided δ U lam Lam C₀)
    (p : E3) (Ap : Mat3) : Prop where
  symm : Apᵀ = Ap
  lower : ∀ ξ : E3, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (Ap *ᵥ ξ)
  upper : ∀ ξ : E3, ξ ⬝ᵥ (Ap *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)
  close : ∀ y ∈ U, δ ≤ y 2 → ∀ i j, |S.A y i j - Ap i j| ≤ C₀ * ‖y - p‖

/-- `Z = M (y - p)`. -/
def zz (M : Mat3) (p y : E3) : E3 := M *ᵥ (y - p)

/-- `ρ = (y - p) · M (y - p)`. -/
def rho (M : Mat3) (p y : E3) : ℝ := (y - p) ⬝ᵥ (M *ᵥ (y - p))

/-- The weight `(r² - ρ)₊`. -/
def wt (M : Mat3) (p : E3) (r : ℝ) (y : E3) : ℝ := max (r ^ 2 - rho M p y) 0

section Quantities

variable {δ : ℝ} {U : Set E3} {lam Lam C₀ : ℝ} (S : OneSided δ U lam Lam C₀) (Ap : Mat3) (p : E3)

/-- `P = A ∇v`. -/
def OneSided.P (y : E3) : E3 := S.A y *ᵥ S.g y

/-- `e = ∇v · A ∇v`. -/
def OneSided.en (y : E3) : ℝ := S.g y ⬝ᵥ (S.A y *ᵥ S.g y)

/-- `γ = (Z · A Z) / ρ` with `M = Ap⁻¹`. -/
def OneSided.gam (y : E3) : ℝ :=
  (zz Ap⁻¹ p y ⬝ᵥ (S.A y *ᵥ zz Ap⁻¹ p y)) / rho Ap⁻¹ p y

/-- `X = A Z / γ`. -/
def OneSided.X (y : E3) : E3 := (S.gam Ap p y)⁻¹ • (S.A y *ᵥ zz Ap⁻¹ p y)

/-- `Z · P`. -/
def OneSided.zP (y : E3) : ℝ := zz Ap⁻¹ p y ⬝ᵥ S.P y

/-- The Rellich field `Ξ = X e - 2 (X · ∇v) P`. -/
def OneSided.Xi (y : E3) : E3 :=
  S.en y • S.X Ap p y - (2 * (S.X Ap p y ⬝ᵥ S.g y)) • S.P y

/-- `H(r) = ∫ w² γ v²`. -/
def OneSided.H (r : ℝ) : ℝ := ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.gam Ap p y * S.v y ^ 2

/-- `E(r) = 6 ∫ w² v (Z · P)`. -/
def OneSided.E (r : ℝ) : ℝ := 6 * ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * S.v y * S.zP Ap p y

/-- `D(r) = ∫ w³ e`. -/
def OneSided.D (r : ℝ) : ℝ := ∫ y in side δ, wt Ap⁻¹ p r y ^ 3 * S.en y

/-- `Q(r) = ∫ w² (Z · P)² / γ`. -/
def OneSided.Q (r : ℝ) : ℝ :=
  ∫ y in side δ, wt Ap⁻¹ p r y ^ 2 * (S.zP Ap p y ^ 2 / S.gam Ap p y)

/-- Boundary term of `H`: `∫_{s = δ} w² v² (A Z)₃`. -/
def OneSided.bH (r : ℝ) : ℝ :=
  ∫ z : Fin 2 → ℝ, wt Ap⁻¹ p r (onPlane δ z) ^ 2 * S.v (onPlane δ z) ^ 2 *
    (S.A (onPlane δ z) *ᵥ zz Ap⁻¹ p (onPlane δ z)) 2

/-- Boundary term of `E`: `∫_{s = δ} w³ v P₃`. -/
def OneSided.bE (r : ℝ) : ℝ :=
  ∫ z : Fin 2 → ℝ, wt Ap⁻¹ p r (onPlane δ z) ^ 3 * S.v (onPlane δ z) * S.P (onPlane δ z) 2

/-- Boundary term of `D`: `∫_{s = δ} w³ Ξ₃`. -/
def OneSided.bD (r : ℝ) : ℝ :=
  ∫ z : Fin 2 → ℝ, wt Ap⁻¹ p r (onPlane δ z) ^ 3 * S.Xi Ap p (onPlane δ z) 2

end Quantities

end YauNodal.Boundary
