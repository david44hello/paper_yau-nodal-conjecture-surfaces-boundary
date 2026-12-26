-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.CauchySpread
public import YauNodal.Boundary.Caccioppoli
public import YauNodal.Boundary.Tree
public import YauNodal.Boundary.NoZeroCore

/-!
# One part has no zeros when the index is bounded (Lemma 4.5)
-/

@[expose] public section


open MeasureTheory Set Matrix

noncomputable section

namespace YauNodal.Boundary.HalfModel

variable {lam Lam : ℝ}

/-- Second derivatives in `L²` up to the boundary, uniformly in `α`. -/
theorem second_derivatives (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ → ∀ i j : Fin 2,
      IntegrableOn (fun z => fderiv ℝ m.G z (Pi.single j 1) i ^ 2) {z ∈ box (1 / 4) | 0 < z 1} ∧
      ∫ z in {z ∈ box (1 / 4) | 0 < z 1}, fderiv ℝ m.G z (Pi.single j 1) i ^ 2 ≤
        C * ∫ z in {z ∈ box (1 / 2) | 0 < z 1}, m.W z ^ 2 :=
  second_derivatives_aux hlam hLam κ

/-- On a cell of width `δ` on which every short piece of the boundary has a zero of `W` above it,
`W` and its gradient are controlled by the second derivatives. -/
theorem cell_bound (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) :
    ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 16 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ η : ℝ, 0 < η ∧
      ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ → ∀ x₀ : ℝ, |x₀| ≤ 1 / 8 →
        (∀ i j : Fin 2, IntegrableOn (fun z => fderiv ℝ m.G z (Pi.single j 1) i ^ 2)
          {z ∈ box (1 / 4) | 0 < z 1}) →
        (∀ x, |x - x₀| ≤ δ → ∃ x' s, |x' - x| ≤ η ∧ 0 < s ∧ s ≤ η ∧ m.W ![x', s] = 0) →
        ∫ z in {z : E2 | |z 0 - x₀| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ}, (m.W z ^ 2 + m.G z ⬝ᵥ m.G z) ≤
          A * δ ^ 2 * ∑ i, ∑ j, ∫ z in {z : E2 | |z 0 - x₀| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ},
            fderiv ℝ m.G z (Pi.single j 1) i ^ 2 :=
  cell_bound_aux hlam hLam κ

/-- Every point of the base lies in one of the `J` parts. -/
theorem exists_child {ℓ X : ℝ} (hℓ : 0 < ℓ) {J : ℕ} (hJ : 0 < J) (hX1 : -(ℓ / 2) ≤ X)
    (hX2 : X < ℓ / 2) : ∃ i < J, |X - child 0 ℓ J i| ≤ ℓ / J / 2 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  have hw : 0 < ℓ / J := by positivity
  set u : ℝ := (X + ℓ / 2) / (ℓ / J) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hw.le
  have huJ : u < J := by
    rw [hu, div_lt_iff₀ hw]
    have : (J : ℝ) * (ℓ / J) = ℓ := by field_simp
    linarith
  refine ⟨⌊u⌋₊, (Nat.floor_lt hu0).2 huJ, ?_⟩
  have h1 := Nat.floor_le hu0
  have h2 := Nat.lt_floor_add_one u
  have h3 : X = u * (ℓ / J) - ℓ / 2 := by
    rw [hu, div_mul_cancel₀ _ hw.ne']; ring
  have h4 : X - child 0 ℓ J ⌊u⌋₊ = (u - ⌊u⌋₊ - 1 / 2) * (ℓ / J) := by
    unfold child
    rw [h3]; ring
  rw [h4, abs_mul, abs_of_pos hw]
  have h5 : |u - ⌊u⌋₊ - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ 1 / 2 * (ℓ / J) := mul_le_mul_of_nonneg_right h5 hw.le
    _ = _ := by ring

/-- The index bounds the quotient of two heights. -/
theorem ht_double (m : HalfModel 1 lam Lam 1) {ℓ N₀ : ℝ} (hℓ : 0 < ℓ)
    (hpos : ∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ → 0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r)
    (hidx : m.IndexLE 0 ℓ N₀) {r : ℝ} (hr : 0 < r) (hrℓ : r ≤ ℓ) :
    m.ht 0 0 (2 * r) ≤ Real.exp N₀ * m.ht 0 0 r := by
  have h0 : |(0 : ℝ)| ≤ ℓ / 2 := by rw [abs_zero]; positivity
  have h1 := hidx 0 0 r (by rw [sub_zero]; exact h0) le_rfl hℓ.le hr hrℓ
  have p1 := hpos 0 0 r h0 le_rfl hℓ.le hr (by linarith)
  have p2 := hpos 0 0 (2 * r) h0 le_rfl hℓ.le (by linarith) (by linarith)
  calc m.ht 0 0 (2 * r) = Real.exp (Real.log (m.ht 0 0 (2 * r))) := (Real.exp_log p2).symm
    _ ≤ Real.exp (N₀ + Real.log (m.ht 0 0 r)) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log p1]

set_option maxHeartbeats 1000000 in
/-- Lemma 4.5: when the index is at most `N₀`, one of `J` parts has no zeros above it. -/
theorem no_zero (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 / 4 ∧ ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ → ∀ N₀ : ℝ, ∃ J₁ : ℕ, 2 ≤ J₁ ∧
      ∀ (m : HalfModel 1 lam Lam 1) (J : ℕ), J₁ ≤ J →
        (∀ x s r, |x| ≤ ℓ / 2 → 0 ≤ s → s ≤ ℓ → 0 < r → r ≤ 2 * ℓ → 0 < m.ht x s r) →
        m.IndexLE 0 ℓ N₀ → ∃ i < J, ∀ x s, |x - child 0 ℓ J i| ≤ ℓ / J / 2 → 0 < s → s ≤ ℓ / J →
          m.W ![x, s] ≠ 0 := by
  obtain ⟨Ks, rs, hKs, hrs, -, hshift⟩ := ht_shift hlam hLam (one_pos : (0 : ℝ) < 1)
  obtain ⟨Kh, rh, hKh, hrh, -, hmass⟩ := ht_mass hlam hLam (one_pos : (0 : ℝ) < 1)
  obtain ⟨ρ₁, ρ₂, δ₀, K, θ, hρ₂, hρ, hρ₁, hδ₀, -, hK, hθ, -, hcs⟩ := cauchy_spread hlam hLam
  have hKs0 : 0 < Ks := by linarith
  have hKh0 : 0 < Kh := by linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (4 * Kh ^ 2 / ρ₂) (one_lt_two : (1 : ℝ) < 2)
  set μ₀ : ℝ := 1 / (2 * 2 ^ j) with hμ₀
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hμ₀0 : 0 < μ₀ := by positivity
  have hjμ : 2 ^ j * μ₀ = 1 / 2 := by rw [hμ₀]; field_simp
  have hμ₀1 : μ₀ ≤ 1 / 2 := by
    rw [← hjμ]
    exact le_mul_of_one_le_left hμ₀0.le (one_le_pow₀ one_le_two)
  refine ⟨min (1 / 4) (min rs (min rh (min (1 / (4 * Ks)) (1 / (2 * Kh))))), by positivity,
    min_le_left _ _, fun ℓ hℓ hℓ₀ N₀ => ?_⟩
  simp only [le_min_iff] at hℓ₀
  obtain ⟨hℓ4, hℓs, hℓh, hℓKs, hℓKh⟩ := hℓ₀
  have hKsℓ : 2 * Ks * ℓ < 1 := by
    have := mul_le_mul_of_nonneg_left hℓKs (show 0 ≤ 2 * Ks by positivity)
    have h2 : 2 * Ks * (1 / (4 * Ks)) = 1 / 2 := by field_simp; norm_num
    linarith
  have hKhℓ : Kh * ℓ < 1 := by
    have := mul_le_mul_of_nonneg_left hℓKh hKh0.le
    have h2 : Kh * (1 / (2 * Kh)) = 1 / 2 := by field_simp
    linarith
  set D : ℝ := Kh ^ 2 * Real.exp N₀ ^ j with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨η, hη, hcore⟩ := core hlam hLam hρ₂ hρ hρ₁ hδ₀ hθ hcs hK
    (μ₀ * (Ks * (Real.log Ks + N₀))) hD0.le
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (1 / (μ₀ * η))
  refine ⟨max 2 J₀, le_max_left _ _, fun m J hJ hpos hidx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hJ2 : 2 ≤ J := (le_max_left _ _).trans hJ
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.2 (by omega)
  have hJη : 1 / (μ₀ * η) ≤ J := hJ₀.trans (Nat.cast_le.2 ((le_max_right _ _).trans hJ))
  have habs0 : |(0 : ℝ)| ≤ ℓ / 2 := by rw [abs_zero]; positivity
  have htpos : ∀ r, 0 < r → r ≤ 2 * ℓ → 0 < m.ht 0 0 r := fun r hr hr' =>
    hpos 0 0 r habs0 le_rfl hℓ.le hr hr'
  -- the frequency is bounded
  have hk : m.k * ℓ ≤ Ks * (Real.log Ks + N₀) := by
    have h1 := hshift 1 m 0 0 ℓ le_rfl hℓ hℓs (by rw [abs_zero]; linarith) (by linarith)
    have h2 := m.ht_double hℓ hpos hidx hℓ le_rfl
    have h3 := htpos ℓ hℓ (by linarith)
    have h4 : Ks⁻¹ * Real.exp (m.k * ℓ / Ks) ≤ Real.exp N₀ :=
      le_of_mul_le_mul_right (h1.trans h2) h3
    rw [inv_mul_le_iff₀ hKs0] at h4
    have h5 : m.k * ℓ / Ks ≤ Real.log Ks + N₀ := by
      rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hKs0]
      exact h4
    rw [div_le_iff₀ hKs0] at h5
    linarith
  -- the rescaled model
  set μ : ℝ := μ₀ * ℓ with hμ
  have hμ0 : 0 < μ := by positivity
  have hμℓ : μ ≤ ℓ / 2 := by
    have := mul_le_mul_of_nonneg_right hμ₀1 hℓ.le
    linarith
  have p2 : μ ≤ 1 := by linarith
  have p3 : μ * 1 ≤ 1 := by linarith
  have p4 : |(0 : ℝ)| + μ ≤ 1 := by rw [abs_zero]; linarith
  have p5 : (0 : ℝ) ≤ 1 := by norm_num
  set m' := m.rescale 0 μ hμ0 p2 p3 p4 p5 with hm'
  have hmr : ∀ ρ, 0 < ρ → m.mass 0 0 0 (μ * ρ) = μ ^ 3 * m'.mass 0 0 0 ρ := by
    intro ρ hρ0
    have h := m.rescale_mass 0 μ hμ0 p2 p3 p4 p5 0 0 0 ρ hρ0
    rwa [mul_zero, add_zero] at h
  have hk' : m'.k ≤ μ₀ * (Ks * (Real.log Ks + N₀)) := by
    have h1 : m'.k = μ₀ * (m.k * ℓ) := by
      have : m'.k = μ * m.k := rfl
      rw [this, hμ]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hk hμ₀0.le
  -- doubling of the heights
  set r₁ : ℝ := ρ₂ * μ / (8 * Kh) with hr₁
  set r₂ : ℝ := Kh * μ / 2 with hr₂
  have hr₁0 : 0 < r₁ := by positivity
  have hr₂0 : 0 < r₂ := by positivity
  have hρ₂1 : ρ₂ < 1 := hρ.trans hρ₁
  have hjr : 2 ^ j * r₁ ≤ ℓ := by
    have h1 : 2 ^ j * r₁ = (2 ^ j * μ₀) * (ρ₂ / (8 * Kh)) * ℓ := by rw [hr₁, hμ]; ring
    have h2 : ρ₂ / (8 * Kh) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h3 : (2 ^ j * μ₀) * (ρ₂ / (8 * Kh)) ≤ 1 := by
      rw [hjμ]; linarith
    rw [h1]
    calc _ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right h3 hℓ.le
      _ = ℓ := one_mul ℓ
  have hrr : r₂ ≤ 2 ^ j * r₁ := by
    have h1 := mul_le_mul_of_nonneg_right hj.le hr₁0.le
    have h2 : 4 * Kh ^ 2 / ρ₂ * r₁ = r₂ := by
      rw [hr₁, hr₂]; field_simp; norm_num
    linarith
  have hchain : ∀ i ≤ j, m.ht 0 0 (2 ^ i * r₁) ≤ Real.exp N₀ ^ i * m.ht 0 0 r₁ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : (2 : ℝ) ^ i * r₁ ≤ ℓ := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hr₁0.le) hjr
        exact pow_le_pow_right₀ one_le_two (by omega)
      have h3 := m.ht_double hℓ hpos hidx (r := 2 ^ i * r₁) (by positivity) h2
      have h4 : (2 : ℝ) ^ (i + 1) * r₁ = 2 * (2 ^ i * r₁) := by ring
      rw [h4]
      refine h3.trans ?_
      calc _ ≤ Real.exp N₀ * (Real.exp N₀ ^ i * m.ht 0 0 r₁) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = _ := by ring
  have hmassℓ : ∀ r, 0 < r → r ≤ ℓ →
      Kh⁻¹ * r ^ 4 * m.mass 0 0 0 (r / Kh) ≤ m.ht 0 0 r ∧
        m.ht 0 0 r ≤ Kh * r ^ 4 * m.mass 0 0 0 (Kh * r) ∧
        ∀ r', 0 < r' → r' ≤ r → m.ht 0 0 r' ≤ m.ht 0 0 r := by
    intro r hr hrℓ
    have h1 : Kh * r < 1 := (mul_le_mul_of_nonneg_left hrℓ hKh0.le).trans_lt hKhℓ
    exact hmass 1 m 0 0 r le_rfl hr (hrℓ.trans hℓh) (by rw [abs_zero, zero_add]; exact h1)
      (by rw [zero_add]; exact h1)
  have hr₁j : r₁ ≤ 2 ^ j * r₁ := le_mul_of_one_le_left hr₁0.le (one_le_pow₀ one_le_two)
  have b1 := (hmassℓ r₂ hr₂0 (hrr.trans hjr)).1
  have b2 := (hmassℓ (2 ^ j * r₁) (by positivity) hjr).2.2 r₂ hr₂0 hrr
  have b3 := hchain j le_rfl
  have b4 := (hmassℓ r₁ hr₁0 (hr₁j.trans hjr)).2.1
  have e1 : r₂ / Kh = μ * (1 / 2) := by rw [hr₂]; field_simp
  have e2 : Kh * r₁ = μ * (ρ₂ / 8) := by rw [hr₁]; field_simp
  rw [e1] at b1
  rw [e2] at b4
  set M₁ : ℝ := m.mass 0 0 0 (μ * (1 / 2)) with hM₁
  set M₂ : ℝ := m.mass 0 0 0 (μ * (ρ₂ / 8)) with hM₂
  have hM₂pos : 0 < M₂ := by
    have h1 := (htpos r₁ hr₁0 (by linarith)).trans_le b4
    exact (mul_pos_iff_of_pos_left (show 0 < Kh * r₁ ^ 4 by positivity)).1 h1
  have hr₁₂ : r₁ ≤ r₂ := by
    rw [hr₁, hr₂, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ρ₂ * 2 ≤ Kh * (8 * Kh) := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hμ0.le
    linarith
  have hM : M₁ ≤ D * M₂ := by
    have h1 : r₁ ^ 4 ≤ r₂ ^ 4 := pow_le_pow_left₀ hr₁0.le hr₁₂ 4
    have h2 : Real.exp N₀ ^ j * m.ht 0 0 r₁ ≤ Real.exp N₀ ^ j * (Kh * r₂ ^ 4 * M₂) := by
      refine mul_le_mul_of_nonneg_left (b4.trans ?_) (by positivity)
      gcongr
    have h3 : Kh⁻¹ * r₂ ^ 4 * M₁ ≤ Real.exp N₀ ^ j * (Kh * r₂ ^ 4 * M₂) :=
      b1.trans (b2.trans (b3.trans h2))
    have h4 : r₂ ^ 4 * M₁ ≤ r₂ ^ 4 * (D * M₂) := by
      have h5 := mul_le_mul_of_nonneg_left h3 hKh0.le
      have h6 : Kh * (Kh⁻¹ * r₂ ^ 4 * M₁) = r₂ ^ 4 * M₁ := by field_simp
      rw [h6] at h5
      refine h5.trans (le_of_eq ?_)
      rw [hD]; ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hμ3 : 0 < μ ^ 3 := by positivity
  have c1 := hmr (1 / 2) (by norm_num)
  have c2 := hmr (ρ₂ / 8) (by positivity)
  rw [← hM₁] at c1
  rw [← hM₂] at c2
  have hle' : m'.mass 0 0 0 (1 / 2) ≤ D * m'.mass 0 0 0 (ρ₂ / 8) := by
    rw [c1, c2] at hM
    have h1 : μ ^ 3 * m'.mass 0 0 0 (1 / 2) ≤ μ ^ 3 * (D * m'.mass 0 0 0 (ρ₂ / 8)) := by
      linarith
    exact le_of_mul_le_mul_left h1 hμ3
  have hpos' : 0 < m'.mass 0 0 0 (1 / 2) := by
    have h1 : 0 < m'.mass 0 0 0 (ρ₂ / 8) := by
      rw [c2] at hM₂pos
      exact (mul_pos_iff_of_pos_left hμ3).1 hM₂pos
    exact h1.trans_le (m'.mass_mono le_rfl le_rfl (by positivity) (by linarith) (by norm_num))
  -- the zeros
  refine hcore m' hk' hpos' hle' fun x hx => ?_
  have hx' := abs_le.1 hx
  have hX1 := mul_le_mul_of_nonneg_left hx'.1 hμ0.le
  have hX2 := mul_le_mul_of_nonneg_left hx'.2 hμ0.le
  obtain ⟨i, hi, hXi⟩ := exists_child (X := μ * x) hℓ (show 0 < J by omega)
    (by linarith) (by linarith)
  obtain ⟨y, s, hy, hs, hs', hW⟩ := hcon i hi
  have hsize : ℓ / J ≤ μ * η := by
    rw [div_le_iff₀ hJpos]
    rw [div_le_iff₀ (by positivity)] at hJη
    have := mul_le_mul_of_nonneg_left hJη hℓ.le
    rw [hμ]; linarith
  have hyX : |y - μ * x| ≤ ℓ / J := by
    have h1 := abs_le.1 hy
    have h2 := abs_le.1 hXi
    rw [abs_le]; constructor <;> linarith
  refine ⟨y / μ, s / μ, ?_, by positivity, ?_, ?_⟩
  · have h1 : y / μ - x = (y - μ * x) / μ := by field_simp
    rw [h1, abs_div, abs_of_pos hμ0, div_le_iff₀ hμ0]
    linarith
  · rw [div_le_iff₀ hμ0]; linarith
  · have h1 : m'.W ![y / μ, s / μ] = m.W ![0 + μ * (y / μ), μ * (s / μ)] := rfl
    rw [h1, mul_div_cancel₀ _ hμ0.ne', mul_div_cancel₀ _ hμ0.ne', zero_add]
    exact hW

end YauNodal.Boundary.HalfModel
