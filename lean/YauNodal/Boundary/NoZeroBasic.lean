-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.CauchySpread
public import YauNodal.Boundary.Rescale

/-!
# Elementary facts on the planar model, for Lemma 4.5
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

/-- The linear form with coefficients `g`. -/
def lin (g : E2) : E2 →L[ℝ] ℝ :=
  g 0 • (ContinuousLinearMap.proj 0 : E2 →L[ℝ] ℝ) + g 1 • (ContinuousLinearMap.proj 1 : E2 →L[ℝ] ℝ)

theorem lin_apply (g v : E2) : lin g v = g 0 * v 0 + g 1 * v 1 := by simp [lin]

theorem lin_single (g : E2) (i : Fin 2) : lin g (Pi.single i 1) = g i := by
  fin_cases i <;> simp [lin_apply]

theorem lin_add (g g' : E2) : lin (g + g') = lin g + lin g' := by
  ext v; simp [lin_apply]; ring

theorem lin_sub (g g' : E2) : lin (g - g') = lin g - lin g' := by
  ext v; simp [lin_apply]; ring

theorem lin_smul (t : ℝ) (g : E2) : lin (t • g) = t • lin g := by
  ext v; simp [lin_apply]; ring

theorem vec_eta (z : E2) : ![z 0, z 1] = z := by
  ext i; fin_cases i <;> rfl

theorem eq_lin (L : E2 →L[ℝ] ℝ) : L = lin (fun i => L (Pi.single i 1)) := by
  ext v
  have hv : v = v 0 • (Pi.single 0 1 : E2) + v 1 • (Pi.single 1 1 : E2) := by
    ext i; fin_cases i <;> simp
  rw [lin_apply]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

theorem isOpen_box (R : ℝ) : IsOpen (box R) := by
  have h0 : IsOpen {z : E2 | |z 0| < R} :=
    isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const
  have h1 : IsOpen {z : E2 | |z 1| < R} :=
    isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const
  exact h0.inter h1

theorem mem_box {R x s : ℝ} (hx : |x| < R) (h0 : 0 ≤ s) (hs : s < R) : (![x, s] : E2) ∈ box R := by
  refine ⟨by simpa using hx, ?_⟩
  simpa [abs_of_nonneg h0] using hs

theorem hasDerivAt_vec0 (x s : ℝ) : HasDerivAt (fun x => (![x, s] : E2)) (Pi.single 0 1) x := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_id' x
  · simpa using hasDerivAt_const x s

theorem hasDerivAt_vec1 (x s : ℝ) : HasDerivAt (fun s => (![x, s] : E2)) (Pi.single 1 1) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_const s x
  · simpa using hasDerivAt_id' s

theorem continuous_vec : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : E2)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Values on the line `s = 0` are limits of the values for `s > 0`. -/
theorem tendsto_boundary {X : Type*} [TopologicalSpace X] {R : ℝ} {F : E2 → X}
    (hF : ContinuousOn F (box R ∩ {z | 0 ≤ z 1})) {x : ℝ} (hx : |x| < R) :
    Tendsto (fun s => F ![x, s]) (𝓝[>] 0) (𝓝 (F ![x, 0])) := by
  have hR : 0 < R := (abs_nonneg x).trans_lt hx
  have hmem : (![x, 0] : E2) ∈ box R ∩ {z | 0 ≤ z 1} := ⟨mem_box hx le_rfl hR, by simp⟩
  refine (hF _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Continuous (fun s : ℝ => (![x, s] : E2)) :=
      continuous_vec.comp (continuous_const.prodMk continuous_id)
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hR] with s hs
    exact ⟨mem_box hx hs.1.le hs.2, by simpa using hs.1.le⟩

theorem dot2 (p q : E2) : p ⬝ᵥ q = p 0 * q 0 + p 1 * q 1 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem mulVec2 (M : Matrix (Fin 2) (Fin 2) ℝ) (q : E2) (i : Fin 2) :
    (M *ᵥ q) i = M i 0 * q 0 + M i 1 * q 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem dot_self_nonneg (p : E2) : 0 ≤ p ⬝ᵥ p := by
  rw [dot2]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- Young's inequality for a bilinear form with bounded coefficients. -/
theorem young_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) {Λ : ℝ} (hM : ∀ i j, |M i j| ≤ Λ) (p q : E2)
    {t : ℝ} (ht : 0 < t) :
    |p ⬝ᵥ (M *ᵥ q)| ≤ Λ * (t * (p ⬝ᵥ p) + t⁻¹ * (q ⬝ᵥ q)) := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hM 0 0)
  have key : ∀ i j, |p i * (M i j * q j)| ≤ Λ * ((t * p i ^ 2 + t⁻¹ * q j ^ 2) / 2) := by
    intro i j
    have h1 : |p i| * |q j| ≤ (t * p i ^ 2 + t⁻¹ * q j ^ 2) / 2 := by
      have h2 : 0 ≤ t⁻¹ * (t * |p i| - |q j|) ^ 2 := by positivity
      have h3 : t⁻¹ * (t * |p i| - |q j|) ^ 2 =
          t * |p i| ^ 2 - 2 * (|p i| * |q j|) + t⁻¹ * |q j| ^ 2 := by
        field_simp
        ring
      rw [sq_abs, sq_abs] at h3
      linarith
    calc |p i * (M i j * q j)| = |M i j| * (|p i| * |q j|) := by
          rw [abs_mul, abs_mul]; ring
      _ ≤ Λ * (|p i| * |q j|) := by
          exact mul_le_mul_of_nonneg_right (hM i j) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hΛ
  have h00 := abs_le.1 (key 0 0)
  have h01 := abs_le.1 (key 0 1)
  have h10 := abs_le.1 (key 1 0)
  have h11 := abs_le.1 (key 1 1)
  rw [dot2 p (M *ᵥ q), mulVec2, mulVec2, dot2, dot2, abs_le]
  constructor <;> nlinarith

namespace HalfModel

variable {R lam Lam C₀ : ℝ} (m : HalfModel R lam Lam C₀)

/-- The flux `a ∇W`. -/
def flux (z : E2) : E2 := m.a z *ᵥ m.G z

theorem hasFDerivAt_W {z : E2} (hz : z ∈ box R) (h0 : 0 < z 1) :
    HasFDerivAt m.W (lin (m.G z)) z := by
  obtain ⟨h1, h2⟩ := m.grad_W z hz h0
  have h := h1.hasFDerivAt
  rwa [eq_lin (fderiv ℝ m.W z), funext h2] at h

theorem hasDerivAt_W0 {x s : ℝ} (hx : |x| < R) (h0 : 0 ≤ s) (hs : s < R) :
    HasDerivAt (fun x => m.W ![x, s]) (m.G ![x, s] 0) x := by
  rcases h0.eq_or_lt with rfl | h0
  · exact m.grad_W_boundary x hx
  · have h := (m.hasFDerivAt_W (mem_box hx h0.le hs) (by simpa using h0)).comp_hasDerivAt x
      (hasDerivAt_vec0 x s)
    rwa [lin_single] at h

theorem hasDerivAt_W1 {x s : ℝ} (hx : |x| < R) (h0 : 0 < s) (hs : s < R) :
    HasDerivAt (fun s => m.W ![x, s]) (m.G ![x, s] 1) s := by
  have h := (m.hasFDerivAt_W (mem_box hx h0.le hs) (by simpa using h0)).comp_hasDerivAt s
    (hasDerivAt_vec1 x s)
  rwa [lin_single] at h

theorem hasDerivAt_G0 {x s : ℝ} (hx : |x| < R) (h0 : 0 < s) (hs : s < R) (i : Fin 2) :
    HasDerivAt (fun x => m.G ![x, s] i) (fderiv ℝ m.G ![x, s] (Pi.single 0 1) i) x := by
  have h := (m.diff_G _ (mem_box hx h0.le hs) (by simpa using h0)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_vec0 x s)
  exact (hasDerivAt_pi.1 h) i

theorem hasDerivAt_G1 {x s : ℝ} (hx : |x| < R) (h0 : 0 < s) (hs : s < R) (i : Fin 2) :
    HasDerivAt (fun s => m.G ![x, s] i) (fderiv ℝ m.G ![x, s] (Pi.single 1 1) i) s := by
  have h := (m.diff_G _ (mem_box hx h0.le hs) (by simpa using h0)).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_vec1 x s)
  exact (hasDerivAt_pi.1 h) i

theorem flux_apply (z : E2) (i : Fin 2) :
    m.flux z i = m.a z i 0 * m.G z 0 + m.a z i 1 * m.G z 1 := mulVec2 _ _ _

theorem cont_flux : ContinuousOn m.flux (box R ∩ {z | 0 ≤ z 1}) := by
  refine continuousOn_pi.2 fun i => ?_
  have hG := continuousOn_pi.1 m.cont_G
  have : m.flux = fun z i => m.a z i 0 * m.G z 0 + m.a z i 1 * m.G z 1 := by
    ext z i; exact m.flux_apply z i
  rw [this]
  exact ((m.cont_a i 0).mul (hG 0)).add ((m.cont_a i 1).mul (hG 1))

theorem diff_G_apply {z : E2} (hz : z ∈ box R) (h0 : 0 < z 1) (i : Fin 2) :
    DifferentiableAt ℝ (fun z => m.G z i) z :=
  differentiableAt_pi.1 (m.diff_G z hz h0) i

theorem diff_flux {z : E2} (hz : z ∈ box R) (h0 : 0 < z 1) : DifferentiableAt ℝ m.flux z := by
  refine differentiableAt_pi.2 fun i => ?_
  simp only [flux_apply]
  exact ((m.diff_a z hz h0 i 0).mul (m.diff_G_apply hz h0 0)).add
    ((m.diff_a z hz h0 i 1).mul (m.diff_G_apply hz h0 1))

theorem dvg_flux {z : E2} (hz : z ∈ box R) (h0 : 0 < z 1) :
    dvg2 m.flux z = (m.c z - m.d z * m.k ^ 2) * m.W z := by
  have h := m.eqn z hz h0
  have h' : dvg2 (fun z => m.a z *ᵥ m.G z) z = dvg2 m.flux z := rfl
  rw [h'] at h
  linarith

/-- The right side of the equation is bounded by a multiple of `W`. -/
theorem abs_dvg_flux {z : E2} (hz : z ∈ box R) (h0 : 0 < z 1) (hlam : 0 ≤ lam) {κ : ℝ}
    (hκ : m.k ≤ κ) : |dvg2 m.flux z| ≤ (C₀ + Lam * κ ^ 2) * |m.W z| := by
  rw [m.dvg_flux hz h0, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 := abs_le.1 (m.bound_c z hz h0)
  have h2 := m.d_lower z hz h0.le
  have h3 := m.d_upper z hz h0.le
  have h4 : m.k ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ m.k_nonneg hκ 2
  have h5 : m.d z * m.k ^ 2 ≤ Lam * κ ^ 2 :=
    mul_le_mul h3 h4 (sq_nonneg _) (hlam.trans (h2.trans h3))
  have h6 : 0 ≤ m.d z * m.k ^ 2 := mul_nonneg (hlam.trans h2) (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith

theorem a_symm {z : E2} (hz : z ∈ box R) (h0 : 0 ≤ z 1) : m.a z 1 0 = m.a z 0 1 := by
  have h := congrFun (congrFun (m.symm z hz h0) 0) 1
  simpa [Matrix.transpose_apply] using h

theorem a_diag {z : E2} (hz : z ∈ box R) (h0 : 0 ≤ z 1) (i : Fin 2) :
    lam ≤ m.a z i i ∧ m.a z i i ≤ Lam := by
  have h1 := m.lower z hz h0 (Pi.single i 1)
  have h2 := m.upper z hz h0 (Pi.single i 1)
  simp only [dot2, mulVec2] at h1 h2
  fin_cases i <;> simp at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

theorem a_bound {z : E2} (hz : z ∈ box R) (h0 : 0 ≤ z 1) (hlam : 0 ≤ lam) (i j : Fin 2) :
    |m.a z i j| ≤ Lam := by
  have hd0 := m.a_diag hz h0 0
  have hd1 := m.a_diag hz h0 1
  have hs := m.a_symm hz h0
  have h1 := m.upper z hz h0 ![1, 1]
  have h2 := m.upper z hz h0 ![1, -1]
  simp only [dot2, mulVec2] at h1 h2
  simp at h1 h2
  have h01 : |m.a z 0 1| ≤ Lam := by rw [abs_le]; constructor <;> linarith
  fin_cases i <;> fin_cases j
  · show |m.a z 0 0| ≤ Lam
    exact abs_le.2 ⟨by linarith [hd0.1, hd0.2], hd0.2⟩
  · exact h01
  · show |m.a z 1 0| ≤ Lam
    rw [hs]; exact h01
  · show |m.a z 1 1| ≤ Lam
    exact abs_le.2 ⟨by linarith [hd1.1, hd1.2], hd1.2⟩

/-- The flux at the boundary line. -/
theorem flux_boundary {x : ℝ} (hx : |x| < R) :
    m.flux ![x, 0] 1 = m.a ![x, 0] 1 1 * m.G ![x, 0] 1 := by
  have hR : 0 < R := (abs_nonneg x).trans_lt hx
  have hz : (![x, 0] : E2) ∈ box R := mem_box hx le_rfl hR
  rw [flux_apply, m.a_symm hz (by simp), m.block _ hz (by simp)]
  ring

/-- The coefficients are Lipschitz in the direction `x`, up to `s = 0`. -/
theorem a_shift {x h s : ℝ} (hx : |x| < R) (hxh : |x + h| < R) (h0 : 0 ≤ s) (hs : s < R)
    (i j : Fin 2) : |m.a ![x + h, s] i j - m.a ![x, s] i j| ≤ C₀ * |h| := by
  have pos : ∀ s, 0 < s → s < R → |m.a ![x + h, s] i j - m.a ![x, s] i j| ≤ C₀ * |h| := by
    intro s h0 hs
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun x => m.a ![x, s] i j)
      (f' := fun x => fderiv ℝ (fun z => m.a z i j) ![x, s] (Pi.single 0 1)) (C := C₀)
      (s := Ioo (-R) R) (x := x) (y := x + h) ?_ ?_ (convex_Ioo _ _) (abs_lt.1 hx) (abs_lt.1 hxh)
    · simpa [Real.norm_eq_abs] using key
    · intro y hy
      have hz := mem_box (abs_lt.2 hy) h0.le hs
      exact ((m.diff_a _ hz (by simpa using h0) i j).hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_vec0 y s)).hasDerivWithinAt
    · intro y hy
      exact m.bound_da _ (mem_box (abs_lt.2 hy) h0.le hs) (by simpa using h0) i j 0
  rcases h0.eq_or_lt with rfl | h0
  · have hlim : Tendsto (fun s => |m.a ![x + h, s] i j - m.a ![x, s] i j|) (𝓝[>] 0)
        (𝓝 |m.a ![x + h, 0] i j - m.a ![x, 0] i j|) :=
      ((tendsto_boundary (m.cont_a i j) hxh).sub (tendsto_boundary (m.cont_a i j) hx)).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with s hs'
    exact pos s hs'.1 hs'.2
  · exact pos s h0 hs

/-- The mixed second derivatives agree. -/
theorem fderiv_G_symm {z : E2} (hz : z ∈ box R) (h0 : 0 < z 1) :
    fderiv ℝ m.G z (Pi.single 1 1) 0 = fderiv ℝ m.G z (Pi.single 0 1) 1 := by
  have hopen : IsOpen (box R ∩ {z : E2 | 0 < z 1}) :=
    (isOpen_box R).inter (isOpen_lt continuous_const (continuous_apply 1))
  have hev : ∀ᶠ w in 𝓝 z, HasFDerivAt m.W (lin (m.G w)) w := by
    filter_upwards [hopen.mem_nhds ⟨hz, h0⟩] with w hw
    exact m.hasFDerivAt_W hw.1 hw.2
  have hG := hasFDerivAt_pi'.1 (m.diff_G z hz h0).hasFDerivAt
  have h2 : HasFDerivAt (fun w => lin (m.G w))
      (((ContinuousLinearMap.proj 0 : E2 →L[ℝ] ℝ).comp (fderiv ℝ m.G z)).smulRight
          (ContinuousLinearMap.proj 0 : E2 →L[ℝ] ℝ) +
        ((ContinuousLinearMap.proj 1 : E2 →L[ℝ] ℝ).comp (fderiv ℝ m.G z)).smulRight
          (ContinuousLinearMap.proj 1 : E2 →L[ℝ] ℝ)) z := by
    unfold lin
    exact ((hG 0).smul_const (ContinuousLinearMap.proj 0 : E2 →L[ℝ] ℝ)).add
      ((hG 1).smul_const (ContinuousLinearMap.proj 1 : E2 →L[ℝ] ℝ))
  have h := second_derivative_symmetric_of_eventually hev h2 (Pi.single 1 1) (Pi.single 0 1)
  simpa using h

/-- The equation, written out. -/
theorem eqn_expanded {z : E2} (hz : z ∈ box R) (h0 : 0 < z 1) :
    (∑ i, ∑ j, fderiv ℝ (fun z => m.a z i j) z (Pi.single i 1) * m.G z j) +
      ∑ i, ∑ j, m.a z i j * fderiv ℝ m.G z (Pi.single i 1) j = dvg2 m.flux z := by
  have hflux : ∀ i, HasFDerivAt (fun z => m.flux z i)
      ((m.a z i 0 • ((ContinuousLinearMap.proj 0 : E2 →L[ℝ] ℝ).comp (fderiv ℝ m.G z)) +
          m.G z 0 • fderiv ℝ (fun z => m.a z i 0) z) +
        (m.a z i 1 • ((ContinuousLinearMap.proj 1 : E2 →L[ℝ] ℝ).comp (fderiv ℝ m.G z)) +
          m.G z 1 • fderiv ℝ (fun z => m.a z i 1) z)) z := by
    intro i
    have hG := hasFDerivAt_pi'.1 (m.diff_G z hz h0).hasFDerivAt
    simp only [flux_apply]
    exact ((m.diff_a z hz h0 i 0).hasFDerivAt.mul (hG 0)).add
      ((m.diff_a z hz h0 i 1).hasFDerivAt.mul (hG 1))
  have hpi := (m.diff_flux hz h0).hasFDerivAt
  have hi : ∀ i v, fderiv ℝ m.flux z v i = ((m.a z i 0 •
      ((ContinuousLinearMap.proj 0 : E2 →L[ℝ] ℝ).comp (fderiv ℝ m.G z)) +
          m.G z 0 • fderiv ℝ (fun z => m.a z i 0) z) +
        (m.a z i 1 • ((ContinuousLinearMap.proj 1 : E2 →L[ℝ] ℝ).comp (fderiv ℝ m.G z)) +
          m.G z 1 • fderiv ℝ (fun z => m.a z i 1) z)) v := by
    intro i v
    have := (hasFDerivAt_pi'.1 hpi i).unique (hflux i)
    rw [← this]; rfl
  unfold dvg2
  simp only [Fin.sum_univ_two, hi]
  simp
  ring

/-- Multiplication of a solution with a number. -/
def scale (t : ℝ) : HalfModel R lam Lam C₀ where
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
  cont_W := continuousOn_const.mul m.cont_W
  cont_G := m.cont_G.const_smul t
  grad_W := by
    intro z hz h0
    have h := (m.hasFDerivAt_W hz h0).const_mul t
    refine ⟨h.differentiableAt, fun i => ?_⟩
    rw [h.fderiv]
    simp [lin_single]
  grad_W_boundary := by
    intro x hx
    simpa using (m.grad_W_boundary x hx).const_mul t
  diff_G := fun z hz h0 => (m.diff_G z hz h0).const_smul t
  eqn := by
    intro z hz h0
    have h1 : (fun z => m.a z *ᵥ (t • m.G z)) = fun z => t • m.flux z := by
      ext z i; simp [flux, mulVec_smul]
    have h2 : dvg2 (fun z => t • m.flux z) z = t * dvg2 m.flux z := by
      unfold dvg2
      have := (m.diff_flux hz h0).hasFDerivAt.const_smul t
      rw [show (fun z => t • m.flux z) = t • m.flux from rfl, this.fderiv, Finset.mul_sum]
      simp
    rw [h1, h2, m.dvg_flux hz h0]
    ring
  bound_c := m.bound_c
  k_nonneg := m.k_nonneg
  α_nonneg := m.α_nonneg
  b_lower := m.b_lower
  b_upper := m.b_upper
  b_lip := m.b_lip
  dirichlet := by
    intro hd x hx
    simp [m.dirichlet hd x hx]
  robin := by
    intro hd x hx
    have h := m.robin hd x hx
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, h]
    ring

@[simp] theorem scale_W (t : ℝ) (z : E2) : (m.scale t).W z = t * m.W z := rfl
@[simp] theorem scale_G (t : ℝ) (z : E2) : (m.scale t).G z = t • m.G z := rfl
@[simp] theorem scale_k (t : ℝ) : (m.scale t).k = m.k := rfl

theorem scale_mass (t δ x s r : ℝ) : (m.scale t).mass δ x s r = t ^ 2 * m.mass δ x s r := by
  unfold mass
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [vv, scale_W, scale_k]
  ring

theorem scale_fderiv (t : ℝ) {z : E2} (hz : z ∈ box R) (h0 : 0 < z 1) (v : E2) (i : Fin 2) :
    fderiv ℝ (m.scale t).G z v i = t * fderiv ℝ m.G z v i := by
  have h := (m.diff_G z hz h0).hasFDerivAt.const_smul t
  have h' : fderiv ℝ (m.scale t).G z = t • fderiv ℝ m.G z := h.fderiv
  rw [h']; simp

end HalfModel

end YauNodal.Boundary
