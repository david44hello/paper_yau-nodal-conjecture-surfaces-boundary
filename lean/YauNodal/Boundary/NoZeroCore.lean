-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroMass
public import YauNodal.Boundary.NoZeroLayer

/-!
# Dense zeros near the boundary contradict a doubling bound
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

namespace HalfModel

variable {lam Lam : ℝ}

/-- The Cauchy data of the model magnified eight times, on a disk in the plane `s = const`. -/
theorem cauchy_data (m : HalfModel 1 lam Lam 1) {κ : ℝ} (hk : m.k ≤ κ) {s ρ : ℝ} (hs : 0 ≤ s)
    (hs1 : s < 1) (hρ : 0 < ρ) (hρ1 : ρ < 1) (h1 : (0 : ℝ) < 1 / 8) (h2 : (1 / 8 : ℝ) ≤ 1)
    (h3 : (1 / 8 : ℝ) * 1 ≤ 1) (h4 : |(0 : ℝ)| + 1 / 8 ≤ 1) (h5 : (0 : ℝ) ≤ 1) :
    ∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ},
      ((m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).vv (onPlane (8 * s) z) ^ 2 +
        (m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).gg (onPlane (8 * s) z) ⬝ᵥ
          (m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).gg (onPlane (8 * s) z)) ≤
      16 * (Real.exp (2 * κ) * (1 + κ ^ 2)) * ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8),
        (m.W ![x, s] ^ 2 + m.G ![x, s] ⬝ᵥ m.G ![x, s]) := by
  set F : ℝ → ℝ := fun x => m.W ![x, s] ^ 2 + m.G ![x, s] ⬝ᵥ m.G ![x, s] with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => add_nonneg (sq_nonneg _) (dot_self_nonneg _)
  set Ec : ℝ := Real.exp (2 * κ) * (1 + κ ^ 2) with hEc
  have hEc0 : 0 < Ec := by positivity
  have hk0 := m.k_nonneg
  -- continuity on the line
  have cF : ContinuousOn F (Icc (-(1 / 8)) (1 / 8)) := by
    have hline : Continuous fun x : ℝ => (![x, s] : E2) :=
      continuous_vec.comp (continuous_id.prodMk continuous_const)
    have hmaps : MapsTo (fun x : ℝ => (![x, s] : E2)) (Icc (-(1 / 8)) (1 / 8))
        (box 1 ∩ {z | 0 ≤ z 1}) := fun x hx =>
      ⟨mem_box (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) hs hs1, by simpa using hs⟩
    exact ((m.cont_W.pow 2).add m.cont_GG).comp hline.continuousOn hmaps
  have hmaps8 : MapsTo (fun x : ℝ => x / 8) (Icc (-ρ) ρ) (Icc (-(1 / 8)) (1 / 8)) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have cF8 : ContinuousOn (fun x : ℝ => F (x / 8)) (Icc (-ρ) ρ) :=
    cF.comp (by fun_prop) hmaps8
  have iF8 : IntegrableOn (fun x : ℝ => F (x / 8)) (Icc (-ρ) ρ) :=
    cF8.integrableOn_compact isCompact_Icc
  -- the set in coordinates
  have hset : {p : ℝ × ℝ | (![p.1, p.2] : E2) ∈ {z : Fin 2 → ℝ | ‖z‖ ≤ ρ}} =
      Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ := by
    ext ⟨x, t⟩
    simp only [mem_ofPred_eq, pi_norm_le_iff_of_nonneg hρ.le, Fin.forall_fin_two, cons_val_zero,
      cons_val_one, Real.norm_eq_abs, abs_le, mem_prod, mem_Icc]
  rw [integral_half, hset]
  -- the pointwise bound
  have hpt : ∀ᵐ p ∂volume.restrict (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ : Set (ℝ × ℝ)),
      ((m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).vv (onPlane (8 * s) ![p.1, p.2]) ^ 2 +
        (m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).gg (onPlane (8 * s) ![p.1, p.2]) ⬝ᵥ
          (m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).gg (onPlane (8 * s) ![p.1, p.2])) ≤
        Ec * F (p.1 / 8) * 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    obtain ⟨-, ht1, ht2⟩ := hp
    have hv : (![0 + 1 / 8 * p.1, 1 / 8 * (8 * s)] : E2) = ![p.1 / 8, s] := by
      ext i
      fin_cases i
      · simp; ring
      · simp
    have hp : proj (onPlane (8 * s) ![p.1, p.2]) = ![p.1, 8 * s] := by
      ext i; fin_cases i <;> rfl
    have hW : (m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).W ![p.1, 8 * s] = m.W ![p.1 / 8, s] := by
      rw [← hv]; rfl
    have hG : (m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).G ![p.1, 8 * s] =
        (1 / 8 : ℝ) • m.G ![p.1 / 8, s] := by
      rw [← hv]; rfl
    have hk' : (m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).k = 1 / 8 * m.k := rfl
    have e1 : (m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).vv (onPlane (8 * s) ![p.1, p.2]) =
        Real.exp (1 / 8 * m.k * p.2) * m.W ![p.1 / 8, s] := by
      unfold vv
      rw [hp, hW, hk']; rfl
    have e2 : (m.rescale 0 (1 / 8) h1 h2 h3 h4 h5).gg (onPlane (8 * s) ![p.1, p.2]) =
        Real.exp (1 / 8 * m.k * p.2) • ![1 / 8 * m.G ![p.1 / 8, s] 0,
          1 / 8 * m.k * m.W ![p.1 / 8, s], 1 / 8 * m.G ![p.1 / 8, s] 1] := by
      unfold gg
      rw [hp, hW, hG, hk']; rfl
    rw [e1, e2]
    set E := Real.exp (1 / 8 * m.k * p.2) with hE
    set w := m.W ![p.1 / 8, s] with hw
    set g := m.G ![p.1 / 8, s] with hg
    have hE2 : E ^ 2 ≤ Real.exp (2 * κ) := by
      rw [hE, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have : m.k * p.2 ≤ m.k * 1 := mul_le_mul_of_nonneg_left (by linarith) hk0
      linarith
    have hk2 : (1 / 8 * m.k) ^ 2 ≤ κ ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e3 : (E * w) ^ 2 + (E • ![1 / 8 * g 0, 1 / 8 * m.k * w, 1 / 8 * g 1]) ⬝ᵥ
        (E • ![1 / 8 * g 0, 1 / 8 * m.k * w, 1 / 8 * g 1]) =
        E ^ 2 * ((1 + (1 / 8 * m.k) ^ 2) * w ^ 2 + 1 / 64 * (g 0 * g 0 + g 1 * g 1)) := by
      simp [dotProduct, Fin.sum_univ_three]
      ring
    rw [e3, mul_one]
    have e4 : F (p.1 / 8) = w ^ 2 + (g 0 * g 0 + g 1 * g 1) := by
      rw [hF]; simp only [dot2]; rfl
    rw [e4, hEc, mul_assoc]
    have hg0 : 0 ≤ g 0 * g 0 + g 1 * g 1 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    refine mul_le_mul hE2 ?_ (by positivity) (Real.exp_pos _).le
    have k1 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg w)
    have k2 : 0 ≤ κ ^ 2 * (g 0 * g 0 + g 1 * g 1) := by positivity
    linarith
  have iR : IntegrableOn (fun p : ℝ × ℝ => Ec * F (p.1 / 8) * 1)
      (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) := by
    have := (iF8.const_mul Ec).mul_prod (integrableOn_const (C := (1 : ℝ)) (μ := volume)
      (s := Icc (-ρ) ρ) (by simp))
    rwa [Measure.prod_restrict] at this
  refine (integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) iR hpt).trans ?_
  · refine add_nonneg (sq_nonneg _) ?_
    simp only [dotProduct, Fin.sum_univ_three]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have h6 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x => Ec * F (x / 8)) (fun _ => (1 : ℝ)) (Icc (-ρ) ρ) (Icc (-ρ) ρ)
  rw [← Measure.volume_eq_prod] at h6
  rw [h6, integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
  have h7 : ∫ x in Icc (-ρ) ρ, F (x / 8) ≤ 8 * ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), F x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_div F (by norm_num : (8 : ℝ) ≠ 0), smul_eq_mul,
      intervalIntegral.integral_of_le (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact setIntegral_mono_set
      ((cF.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall hF0) (Ioc_subset_Ioc (by linarith) (by linarith)).eventuallyLE
  have h8 : 0 ≤ ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), F x := integral_nonneg hF0
  simp only [smul_eq_mul, mul_one]
  have h9 := mul_le_mul_of_nonneg_left h7 hEc0.le
  have h10 : 0 ≤ Ec * (8 * ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), F x) := by positivity
  calc Ec * (∫ x in Icc (-ρ) ρ, F (x / 8)) * (ρ - -ρ)
      ≤ Ec * (8 * ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), F x) * 2 :=
        mul_le_mul h9 (by linarith) (by linarith) h10
    _ = _ := by ring

/-- A small width at which the bounds of the proof contradict each other. -/
theorem exists_width {δ₁ δ₀ A₃ A₄ K D θ c : ℝ} (hδ₁ : 0 < δ₁) (hδ₀ : 0 < δ₀) (hθ : 0 < θ) :
    ∃ n : ℕ, 0 < n ∧ 1 / (8 * (n : ℝ)) ≤ δ₁ ∧ 1 / (8 * (n : ℝ)) ≤ 1 / 16 ∧
      8 * (1 / (8 * (n : ℝ))) ≤ δ₀ ∧ A₄ * (1 / (8 * (n : ℝ))) ≤ 1 ∧
      D * (K * (A₄ * (1 / (8 * (n : ℝ)))) ^ θ + c * (A₃ * (1 / (8 * (n : ℝ))) ^ 2)) <
        1 / 512 := by
  have h0 : Tendsto (fun n : ℕ => 1 / (8 * (n : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h' := h.const_mul (1 / 8 : ℝ)
    rw [mul_zero] at h'
    refine h'.congr fun n => ?_
    rw [one_div_mul_one_div]
  have h1 : Tendsto (fun n : ℕ => A₄ * (1 / (8 * (n : ℝ)))) atTop (𝓝 0) := by
    simpa using h0.const_mul A₄
  have h2 : Tendsto (fun n : ℕ => (A₄ * (1 / (8 * (n : ℝ)))) ^ θ) atTop (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto.comp h1
    rwa [Real.zero_rpow hθ.ne'] at this
  have h3 : Tendsto (fun n : ℕ => D * (K * (A₄ * (1 / (8 * (n : ℝ)))) ^ θ +
      c * (A₃ * (1 / (8 * (n : ℝ))) ^ 2))) atTop (𝓝 0) := by
    have := (((h2.const_mul K).add (((h0.pow 2).const_mul A₃).const_mul c)).const_mul D)
    simpa using this
  have h8 : Tendsto (fun n : ℕ => 8 * (1 / (8 * (n : ℝ)))) atTop (𝓝 0) := by
    simpa using h0.const_mul 8
  obtain ⟨n, hn⟩ := ((eventually_gt_atTop 0).and ((h0.eventually_le_const hδ₁).and
    ((h0.eventually_le_const (show (0 : ℝ) < 1 / 16 by norm_num)).and
    ((h8.eventually_le_const hδ₀).and ((h1.eventually_le_const one_pos).and
    (h3.eventually_lt_const (show (0 : ℝ) < 1 / 512 by norm_num))))))).exists
  exact ⟨n, hn⟩

/-- Zeros close to every boundary point contradict a doubling bound of the masses. -/
theorem core (hlam : 0 < lam) (hLam : lam ≤ Lam) {ρ₁ ρ₂ δ₀ K θ : ℝ} (hρ₂ : 0 < ρ₂)
    (hρ : ρ₂ < ρ₁) (hρ₁ : ρ₁ < 1) (hδ₀ : 0 < δ₀) (hθ : 0 < θ)
    (hcs : ∀ (m : HalfModel 1 lam Lam 1) (δ e : ℝ), 0 ≤ δ → δ ≤ δ₀ → 0 < e → e ≤ 1 →
        (∫ z in {z : Fin 2 → ℝ | ‖z‖ ≤ ρ₁},
          (m.vv (onPlane δ z) ^ 2 + m.gg (onPlane δ z) ⬝ᵥ m.gg (onPlane δ z))) ≤ e →
        m.mass δ 0 0 ρ₁ ≤ 1 → m.mass δ 0 0 ρ₂ ≤ K * e ^ θ) (hK : 1 ≤ K) (κ : ℝ) {D : ℝ}
    (hD : 0 ≤ D) :
    ∃ η : ℝ, 0 < η ∧ ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ → 0 < m.mass 0 0 0 (1 / 2) →
      m.mass 0 0 0 (1 / 2) ≤ D * m.mass 0 0 0 (ρ₂ / 8) →
      ¬ (∀ x, |x| ≤ 1 / 4 → ∃ x' s, |x' - x| ≤ η ∧ 0 < s ∧ s ≤ η ∧ m.W ![x', s] = 0) := by
  obtain ⟨A, δ₁, hA, hδ₁, hlay⟩ := layer_bound hlam hLam κ
  set A₃ : ℝ := A * Real.exp κ with hA₃
  have hA₃0 : 0 < A₃ := by positivity
  set A₄ : ℝ := 16 * (Real.exp (2 * κ) * (1 + κ ^ 2)) * (2 * A₃) with hA₄
  have hA₄0 : 0 < A₄ := by positivity
  obtain ⟨n, hn, hn1, hn2, hn3, hn4, hn5⟩ := exists_width (A₃ := A₃) (A₄ := A₄) (K := K) (D := D)
    (c := 2 * Real.exp (2 * κ)) hδ₁ hδ₀ hθ
  obtain ⟨η, hη, hη'⟩ := hlay n hn hn1 hn2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set δ : ℝ := 1 / (8 * (n : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨η, hη, fun m hk hpos hle hz => ?_⟩
  -- normalise
  set μm : ℝ := m.mass 0 0 0 (1 / 2) with hμm
  set t : ℝ := √(1 / (512 * μm)) with ht
  have ht2 : t ^ 2 = 1 / (512 * μm) := Real.sq_sqrt (by positivity)
  set m₀ := m.scale t with hm₀
  have hk₀ : m₀.k ≤ κ := hk
  have hmass : m₀.mass 0 0 0 (1 / 2) = 1 / 512 := by
    rw [hm₀, scale_mass, ht2, ← hμm]; field_simp
  have hle₀ : 1 / 512 ≤ D * m₀.mass 0 0 0 (ρ₂ / 8) := by
    rw [← hmass, hm₀, scale_mass, scale_mass]
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg t)
    linarith
  have hz₀ : ∀ x, |x| ≤ 1 / 4 → ∃ x' s, |x' - x| ≤ η ∧ 0 < s ∧ s ≤ η ∧ m₀.W ![x', s] = 0 := by
    intro x hx
    obtain ⟨x', s, h1, h2, h3, h4⟩ := hz x hx
    exact ⟨x', s, h1, h2, h3, by rw [hm₀, scale_W, h4, mul_zero]⟩
  have hM : ∫ z in bx (1 / 2), m₀.W z ^ 2 ≤ Real.exp κ := by
    have h1 := m₀.planar_le_mass hk₀
    rw [hmass] at h1
    linarith [Real.exp_pos κ]
  have hlayer : ∫ z in {z ∈ bx (1 / 8) | z 1 ≤ δ}, (m₀.W z ^ 2 + m₀.G z ⬝ᵥ m₀.G z) ≤
      A₃ * δ ^ 2 := by
    refine (hη' m₀ hk₀ hz₀).trans ?_
    have := mul_le_mul_of_nonneg_left hM (show 0 ≤ A * δ ^ 2 by positivity)
    rw [hA₃]; linarith
  have hδ18 : δ < 1 / 8 := by linarith
  obtain ⟨s, hs, hsδ, hlev⟩ := m₀.exists_level hδ0 hδ18 hlayer
  set I : ℝ := ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8),
    (m₀.W ![x, s] ^ 2 + m₀.G ![x, s] ⬝ᵥ m₀.G ![x, s]) with hI
  have hI' : I ≤ 2 * A₃ * δ := by
    have h1 : I * δ ≤ 2 * A₃ * δ * δ := by linarith
    exact le_of_mul_le_mul_right h1 hδ0
  -- the magnified model
  have p1 : (0 : ℝ) < 1 / 8 := by norm_num
  have p2 : (1 / 8 : ℝ) ≤ 1 := by norm_num
  have p3 : (1 / 8 : ℝ) * 1 ≤ 1 := by norm_num
  have p4 : |(0 : ℝ)| + 1 / 8 ≤ 1 := by norm_num
  have p5 : (0 : ℝ) ≤ 1 := by norm_num
  have hcd := m₀.cauchy_data hk₀ hs.le (by linarith) (hρ₂.trans hρ) hρ₁ p1 p2 p3 p4 p5
  set m₂ := m₀.rescale 0 (1 / 8) p1 p2 p3 p4 p5 with hm₂
  have hmr : ∀ ρ, 0 < ρ → m₀.mass s 0 0 (ρ / 8) = 1 / 512 * m₂.mass (8 * s) 0 0 ρ := by
    intro ρ hρ0
    have h := m₀.rescale_mass 0 (1 / 8) p1 p2 p3 p4 p5 (8 * s) 0 0 ρ hρ0
    have q1 : (1 / 8 : ℝ) * (8 * s) = s := by ring
    have q2 : (0 : ℝ) + 1 / 8 * 0 = 0 := by norm_num
    have q3 : (1 / 8 : ℝ) * 0 = 0 := by norm_num
    have q4 : (1 / 8 : ℝ) * ρ = ρ / 8 := by ring
    rw [q1, q2, q3, q4] at h
    have q5 : ((1 : ℝ) / 8) ^ 3 = 1 / 512 := by norm_num
    rw [h, q5]
  have hcd' : 16 * (Real.exp (2 * κ) * (1 + κ ^ 2)) * I ≤ A₄ * δ := by
    have := mul_le_mul_of_nonneg_left hI'
      (show 0 ≤ 16 * (Real.exp (2 * κ) * (1 + κ ^ 2)) by positivity)
    rw [hA₄]; linarith
  have hmass1 : m₂.mass (8 * s) 0 0 ρ₁ ≤ 1 := by
    have h1 := hmr ρ₁ (hρ₂.trans hρ)
    have h2 := m₀.mass_mono (δ := s) (δ' := 0) (r := ρ₁ / 8) (r' := 1 / 2) le_rfl hs.le
      (by linarith) (by linarith) (by norm_num)
    rw [hmass] at h2
    linarith
  have hsp := hcs m₂ (8 * s) (A₄ * δ) (by positivity) (by linarith) (by positivity) hn4
    (hcd.trans hcd') hmass1
  -- collect
  have h1 := hmr ρ₂ hρ₂
  have h2 := m₀.mass_layer hk₀ (show 0 < ρ₂ / 8 by positivity) (by linarith) (by norm_num) hs.le
  have iF : IntegrableOn (fun z => m₀.W z ^ 2 + m₀.G z ⬝ᵥ m₀.G z) (bx (1 / 8)) :=
    (m₀.integrable_W_sq (by norm_num)).add (integrableOn_bx (by norm_num) m₀.cont_GG)
  have h3 : ∫ z in {z ∈ bx (1 / 8) | z 1 ≤ s}, m₀.W z ^ 2 ≤ A₃ * δ ^ 2 := by
    have hsub : {z ∈ bx (1 / 8) | z 1 ≤ s} ⊆ {z ∈ bx (1 / 8) | z 1 ≤ δ} := fun z hz =>
      ⟨hz.1, hz.2.trans hsδ⟩
    refine le_trans ?_ hlayer
    refine le_trans ?_ (setIntegral_mono_set (iF.mono_set fun z hz => hz.1)
      (Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (dot_self_nonneg _))
      hsub.eventuallyLE)
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (iF.mono_set fun z hz => hz.1) (Eventually.of_forall fun z => ?_)
    have := dot_self_nonneg (m₀.G z)
    simp only
    linarith
  have hKe : 0 ≤ K * (A₄ * δ) ^ θ := by positivity
  have h4 : m₀.mass 0 0 0 (ρ₂ / 8) ≤
      K * (A₄ * δ) ^ θ + 2 * Real.exp (2 * κ) * (A₃ * δ ^ 2) := by
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * Real.exp (2 * κ) by positivity)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h4 hD
  linarith

end HalfModel

end YauNodal.Boundary
