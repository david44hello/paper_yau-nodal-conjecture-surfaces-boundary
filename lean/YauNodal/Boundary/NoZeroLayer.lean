-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.NoZeroCell
public import YauNodal.Boundary.NoZeroSecond

/-!
# The layer near the boundary: sum over the cells, and a level with small Cauchy data
-/

@[expose] public section


open MeasureTheory Set Matrix Filter Topology

noncomputable section

namespace YauNodal.Boundary

namespace HalfModel

variable {lam Lam : ℝ}

/-- The layer `|x| < r`, `0 < s ≤ δ` in coordinates, up to null sets. -/
theorem layer_ae {r δ : ℝ} (hδr : δ < r) :
    (Ioc (-r) r ×ˢ Ioc 0 δ : Set (ℝ × ℝ)) =ᵐ[volume]
      {p : ℝ × ℝ | (![p.1, p.2] : E2) ∈ {z ∈ bx r | z 1 ≤ δ}} := by
  have h1 : {p : ℝ × ℝ | (![p.1, p.2] : E2) ∈ {z ∈ bx r | z 1 ≤ δ}} = Ioo (-r) r ×ˢ Ioc 0 δ := by
    ext ⟨x, s⟩
    simp only [bx, box, mem_ofPred_eq, cons_val_zero, cons_val_one, mem_prod, mem_Ioo, mem_Ioc,
      ← abs_lt]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨h1, by rw [abs_of_pos h2]; linarith⟩, h2⟩, h3⟩
  rw [h1, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc.symm (ae_eq_refl _)

theorem integral_layer (f : E2 → ℝ) {r δ : ℝ} (hδr : δ < r) :
    ∫ z in {z ∈ bx r | z 1 ≤ δ}, f z = ∫ p in Ioc (-r) r ×ˢ Ioc 0 δ, f ![p.1, p.2] := by
  rw [integral_half, setIntegral_congr_set (layer_ae hδr)]

theorem integrableOn_layer {f : E2 → ℝ} {r δ : ℝ} (hδr : δ < r) (hf : IntegrableOn f (bx r)) :
    IntegrableOn (fun p : ℝ × ℝ => f ![p.1, p.2]) (Ioc (-r) r ×ˢ Ioc 0 δ) := by
  rw [integrableOn_congr_set_ae (layer_ae hδr), ← integrableOn_pair]
  exact hf.mono_set fun z hz => hz.1

/-- A strip is the sum of its cells. -/
theorem sum_strips (f : ℝ × ℝ → ℝ) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (J : Set ℝ)
    (hJ : MeasurableSet J) (n : ℕ) (hf : IntegrableOn f (Ioc a (a + 2 * δ * n) ×ˢ J)) :
    ∫ p in Ioc a (a + 2 * δ * n) ×ˢ J, f p = ∑ l ∈ Finset.range n,
      ∫ p in Ioc (a + (2 * l + 1) * δ - δ) (a + (2 * l + 1) * δ + δ) ×ˢ J, f p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : a + (2 * n + 1) * δ - δ = a + 2 * δ * n := by ring
    have e2 : a + (2 * n + 1) * δ + δ = a + 2 * δ * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have h1 : a ≤ a + 2 * δ * n := by
      have : 0 ≤ 2 * δ * n := by positivity
      linarith
    have h2 : a + 2 * δ * n ≤ a + 2 * δ * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hun : Ioc a (a + 2 * δ * ((n + 1 : ℕ) : ℝ)) ×ˢ J = Ioc a (a + 2 * δ * n) ×ˢ J ∪
        Ioc (a + 2 * δ * n) (a + 2 * δ * ((n + 1 : ℕ) : ℝ)) ×ˢ J := by
      rw [← union_prod, Ioc_union_Ioc_eq_Ioc h1 h2]
    rw [hun] at hf ⊢
    rw [Finset.sum_range_succ, e1, e2, ← ih (hf.mono_set subset_union_left)]
    refine setIntegral_union ?_ (measurableSet_Ioc.prod hJ) (hf.mono_set subset_union_left)
      (hf.mono_set subset_union_right)
    exact Set.Disjoint.set_prod_left (Ioc_disjoint_Ioc_of_le le_rfl) _ _

/-- The bound on the layer: when zeros are dense enough, `W` and `G` are small near `s = 0`. -/
theorem layer_bound (hlam : 0 < lam) (hLam : lam ≤ Lam) (κ : ℝ) :
    ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧ ∀ n : ℕ, 0 < n → 1 / (8 * (n : ℝ)) ≤ δ₀ →
      1 / (8 * (n : ℝ)) ≤ 1 / 16 → ∃ η : ℝ, 0 < η ∧
      ∀ m : HalfModel 1 lam Lam 1, m.k ≤ κ →
        (∀ x, |x| ≤ 1 / 4 → ∃ x' s, |x' - x| ≤ η ∧ 0 < s ∧ s ≤ η ∧ m.W ![x', s] = 0) →
        ∫ z in {z ∈ bx (1 / 8) | z 1 ≤ 1 / (8 * (n : ℝ))}, (m.W z ^ 2 + m.G z ⬝ᵥ m.G z) ≤
          A * (1 / (8 * (n : ℝ))) ^ 2 * ∫ z in bx (1 / 2), m.W z ^ 2 := by
  obtain ⟨C, hC, h2⟩ := second_derivatives_aux hlam hLam κ
  obtain ⟨A, δ₀, hA, hδ₀, hδ₀1, hcell⟩ := cell_bound_aux hlam hLam κ
  refine ⟨A * (4 * C), δ₀, by positivity, hδ₀, fun n hn hnδ hn16 => ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set δ : ℝ := 1 / (8 * (n : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ18 : δ < 1 / 8 := by linarith
  have hnδ1 : 2 * δ * n = 1 / 4 := by rw [hδ]; field_simp; norm_num
  obtain ⟨η, hη, hη'⟩ := hcell δ hδ0 hnδ
  refine ⟨η, hη, fun m hk hz => ?_⟩
  set M : ℝ := ∫ z in bx (1 / 2), m.W z ^ 2 with hM
  -- strips for an integrable function
  have strip : ∀ f : E2 → ℝ, IntegrableOn f (bx (1 / 4)) →
      ∫ z in {z ∈ bx (1 / 8) | z 1 ≤ δ}, f z = ∑ l ∈ Finset.range n,
        ∫ z in {z : E2 | |z 0 - (-(1 / 8) + (2 * l + 1) * δ)| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ}, f z := by
    intro f hf
    have h1 := integrableOn_layer hδ18 (hf.mono_set (bx_mono (by norm_num)))
    have h3 : -(1 / 8 : ℝ) + 2 * δ * n = 1 / 8 := by rw [hnδ1]; norm_num
    rw [integral_layer f hδ18]
    have h4 := sum_strips (fun p : ℝ × ℝ => f ![p.1, p.2]) (-(1 / 8)) hδ0 (Ioc 0 δ)
      measurableSet_Ioc n (by rw [h3]; exact h1)
    rw [h3] at h4
    rw [h4]
    exact Finset.sum_congr rfl fun l _ => (integral_cell f _ δ).symm
  have iF : IntegrableOn (fun z => m.W z ^ 2 + m.G z ⬝ᵥ m.G z) (bx (1 / 4)) :=
    (m.integrable_W_sq (by norm_num)).add (integrableOn_bx (by norm_num) m.cont_GG)
  rw [strip _ iF]
  have hcells : ∀ l ∈ Finset.range n,
      ∫ z in {z : E2 | |z 0 - (-(1 / 8) + (2 * l + 1) * δ)| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ},
        (m.W z ^ 2 + m.G z ⬝ᵥ m.G z) ≤ A * δ ^ 2 * ∑ i, ∑ j,
          ∫ z in {z : E2 | |z 0 - (-(1 / 8) + (2 * l + 1) * δ)| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ},
            fderiv ℝ m.G z (Pi.single j 1) i ^ 2 := by
    intro l hl
    have hl' : (l : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hl
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have h3 : (2 * (l : ℝ) + 1) * δ ≤ 1 / 4 - δ := by
      have := mul_le_mul_of_nonneg_right hl' (show 0 ≤ 2 * δ by linarith)
      linarith
    have h4 : 0 ≤ (2 * (l : ℝ) + 1) * δ := by positivity
    have hx : |(-(1 / 8) + (2 * (l : ℝ) + 1) * δ)| ≤ 1 / 8 := by
      rw [abs_le]; constructor <;> linarith
    refine hη' m hk _ hx (fun i j => (h2 m hk i j).1) fun x hx' => hz x ?_
    have h5 := abs_le.1 hx'
    have h6 := abs_le.1 hx
    rw [abs_le]; constructor <;> linarith
  refine (Finset.sum_le_sum hcells).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hfin : ∑ i, ∑ l ∈ Finset.range n, ∑ j,
      ∫ z in {z : E2 | |z 0 - (-(1 / 8) + (2 * l + 1) * δ)| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ},
        fderiv ℝ m.G z (Pi.single j 1) i ^ 2 ≤ 4 * (C * M) := by
    have h3 : ∀ i j : Fin 2, ∑ l ∈ Finset.range n,
        ∫ z in {z : E2 | |z 0 - (-(1 / 8) + (2 * l + 1) * δ)| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ},
          fderiv ℝ m.G z (Pi.single j 1) i ^ 2 ≤ C * M := by
      intro i j
      rw [← strip _ (h2 m hk i j).1]
      refine le_trans ?_ (h2 m hk i j).2
      have hsub : {z ∈ bx (1 / 8) | z 1 ≤ δ} ⊆ bx (1 / 4) := fun z hz =>
        bx_mono (by norm_num) hz.1
      exact setIntegral_mono_set (h2 m hk i j).1 (Eventually.of_forall fun _ => sq_nonneg _)
        hsub.eventuallyLE
    calc _ = ∑ i, ∑ j, ∑ l ∈ Finset.range n,
        ∫ z in {z : E2 | |z 0 - (-(1 / 8) + (2 * l + 1) * δ)| ≤ δ ∧ 0 < z 1 ∧ z 1 ≤ δ},
          fderiv ℝ m.G z (Pi.single j 1) i ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, C * M :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h3 i j
      _ = 4 * (C * M) := by simp; ring
  have := mul_le_mul_of_nonneg_left hfin (show 0 ≤ A * δ ^ 2 by positivity)
  linarith

/-- A level at which the integral of `W² + |G|²` is at most twice its mean over the layer. -/
theorem exists_level (m : HalfModel 1 lam Lam 1) {δ B : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8)
    (hB : ∫ z in {z ∈ bx (1 / 8) | z 1 ≤ δ}, (m.W z ^ 2 + m.G z ⬝ᵥ m.G z) ≤ B) :
    ∃ s, 0 < s ∧ s ≤ δ ∧ δ * ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8),
      (m.W ![x, s] ^ 2 + m.G ![x, s] ⬝ᵥ m.G ![x, s]) ≤ 2 * B := by
  have iF : IntegrableOn (fun z => m.W z ^ 2 + m.G z ⬝ᵥ m.G z) (bx (1 / 8)) :=
    (m.integrable_W_sq (by norm_num)).add (integrableOn_bx (by norm_num) m.cont_GG)
  have i1 := integrableOn_layer hδ1 iF
  rw [integral_layer _ hδ1] at hB
  set F : ℝ × ℝ → ℝ := fun p => m.W ![p.1, p.2] ^ 2 + m.G ![p.1, p.2] ⬝ᵥ m.G ![p.1, p.2] with hF
  have hF0 : ∀ p, 0 ≤ F p := fun p => add_nonneg (sq_nonneg _) (dot_self_nonneg _)
  have i2 : Integrable F ((volume.restrict (Ioc (-(1 / 8) : ℝ) (1 / 8))).prod
      (volume.restrict (Ioc 0 δ))) := by
    rw [Measure.prod_restrict]; exact i1
  have i3 : IntegrableOn (fun s => ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), F (x, s)) (Ioc 0 δ) :=
    i2.integral_prod_right
  have e1 : ∫ s in Ioc 0 δ, ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), F (x, s) ≤ B := by
    refine le_trans (le_of_eq ?_) hB
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ i2]
  obtain ⟨s, hs, -, hle⟩ := exists_good_point (p := fun _ => True) (show δ / 2 < δ by linarith)
    (i3.mono_set (Ioc_subset_Ioc_left (by linarith))) (Eventually.of_forall fun _ => trivial)
  refine ⟨s, by linarith [hs.1], hs.2, ?_⟩
  have h2 : ∫ s in Ioc (δ / 2) δ, ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), F (x, s) ≤ B :=
    (setIntegral_mono_set i3 (Eventually.of_forall fun s => integral_nonneg fun x => hF0 _)
      (Ioc_subset_Ioc_left (by linarith)).eventuallyLE).trans e1
  have h3 := hle.trans h2
  simp only [hF] at h3
  linarith

end HalfModel

end YauNodal.Boundary
