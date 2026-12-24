-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Boundary.EngineDefs

/-!
# Summation over the boundary intervals (Proposition 5.2, without any analysis)
-/

@[expose] public section


open MeasureTheory Set

noncomputable section

namespace YauNodal.Boundary

/-- The center of the `i`-th of the `J` equal parts of the interval with center `x₀`, length `ℓ`. -/
def child (x₀ ℓ : ℝ) (J i : ℕ) : ℝ := x₀ - ℓ / 2 + (i + 1 / 2) * (ℓ / J)

section TreeSumAux

open Classical

private def box (x₀ ℓ : ℝ) : Set (Fin 2 → ℝ) :=
  {z | |z 0 - x₀| ≤ ℓ / 2 ∧ 0 < z 1 ∧ z 1 ≤ ℓ}

private def layer (x₀ ℓ : ℝ) (J : ℕ) : Set (Fin 2 → ℝ) :=
  {z | |z 0 - x₀| ≤ ℓ / 2 ∧ ℓ / J ≤ z 1 ∧ z 1 ≤ ℓ}

private lemma exists_child_mem {x₀ ℓ x : ℝ} {J : ℕ} (hJ : 2 ≤ J) (hℓ : 0 < ℓ)
    (hx : |x - x₀| ≤ ℓ / 2) :
    ∃ i : Fin J, |x - child x₀ ℓ J i| ≤ ℓ / J / 2 := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  let d : ℝ := ℓ / (J : ℝ)
  have hd_pos : 0 < d := div_pos hℓ hJ_pos
  have hx' := abs_le.mp hx
  let t : ℝ := (x - (x₀ - ℓ / 2)) / d
  have htd : t * d = x - (x₀ - ℓ / 2) := div_mul_cancel₀ _ hd_pos.ne'
  have hJd : (J : ℝ) * d = ℓ := by
    dsimp only [d]
    rw [mul_comm, div_mul_cancel₀ ℓ hJ_pos.ne']
  have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) hd_pos.le
  have ht_le : t ≤ (J : ℝ) := by nlinarith
  let m : ℕ := min (Nat.floor t) (J - 1)
  have hm_lt : m < J := by
    have : m ≤ J - 1 := min_le_right _ _
    omega
  have hm_le : (m : ℝ) ≤ t :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le ht_nonneg)
  have ht_le_m : t ≤ (m : ℝ) + 1 := by
    by_cases hfl : Nat.floor t ≤ J - 1
    · have hm_eq : m = Nat.floor t := min_eq_left hfl
      rw [hm_eq]
      exact le_of_lt (Nat.lt_floor_add_one t)
    · have hm_eq : m = J - 1 := min_eq_right (by omega)
      have hsub : ((J - 1 : ℕ) : ℝ) + 1 = (J : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one]
        ring
      rw [hm_eq, hsub]
      exact ht_le
  refine ⟨⟨m, hm_lt⟩, ?_⟩
  dsimp only
  have hdiff : x - child x₀ ℓ J m = (t - ((m : ℝ) + 1 / 2)) * d := by
    unfold child
    rw [sub_mul, htd]
    dsimp only [d]
    ring
  rw [hdiff, abs_le]
  change -(d / 2) ≤ (t - ((m : ℝ) + 1 / 2)) * d ∧ (t - ((m : ℝ) + 1 / 2)) * d ≤ d / 2
  have h1 : -(1 / 2 : ℝ) ≤ t - ((m : ℝ) + 1 / 2) := by linarith
  have h2 : t - ((m : ℝ) + 1 / 2) ≤ 1 / 2 := by linarith
  constructor <;> nlinarith

private lemma step_arith {J : ℕ} (hJ : 2 ≤ J) {A k ℓ N : ℝ}
    (hA : 0 < A) (hk : 0 ≤ k) (hℓ : 0 < ℓ) :
    A * (ℓ ^ 2 * k + ℓ * (1 + N)) +
      ((2 * A) * (ℓ / J) ^ 2 * k + (4 * (J : ℝ) * A) * (ℓ / J) * (3 / 4 * (1 + N)) +
        ((J - 1 : ℕ) : ℝ) * ((2 * A) * (ℓ / J) ^ 2 * k + (4 * (J : ℝ) * A) * (ℓ / J) * (1 + N))) ≤
      (2 * A) * ℓ ^ 2 * k + (4 * (J : ℝ) * A) * ℓ * (1 + N) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
  have hJ_ge : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ_sub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one]
  rw [hJ_sub]
  have hd_pos : 0 < ℓ / (J : ℝ) := div_pos hℓ hJ_pos
  have hd_mul : (ℓ / (J : ℝ)) * (J : ℝ) = ℓ := div_mul_cancel₀ ℓ hJ_ne
  have h1 :
      A * (ℓ ^ 2 * k + ℓ * (1 + N)) +
        ((2 * A) * (ℓ / J) ^ 2 * k + (4 * (J : ℝ) * A) * (ℓ / J) * (3 / 4 * (1 + N)) +
          ((J : ℝ) - 1) * ((2 * A) * (ℓ / J) ^ 2 * k + (4 * (J : ℝ) * A) * (ℓ / J) * (1 + N))) =
      A * ℓ ^ 2 * k + 2 * A * ((ℓ / J) * J) * (ℓ / J) * k +
        A * ℓ * (1 + N) + (4 * (J : ℝ) - 1) * A * ((ℓ / J) * J) * (1 + N) := by
    ring
  rw [hd_mul] at h1
  have hd_le : 2 * (ℓ / (J : ℝ)) ≤ ℓ := by nlinarith
  have hAk : 0 ≤ A * ℓ * k := mul_nonneg (mul_nonneg hA.le hℓ.le) hk
  have hterm : 2 * A * ℓ * (ℓ / (J : ℝ)) * k ≤ A * ℓ ^ 2 * k := by nlinarith
  linarith

private lemma nat_succ_le_pow_succ {J : ℕ} (hJ : 2 ≤ J) : ∀ n : ℕ, n + 1 ≤ J ^ (n + 1)
  | 0 => by rw [pow_one]; omega
  | n + 1 => by
    have ih := nat_succ_le_pow_succ hJ n
    calc n + 2 ≤ J ^ (n + 1) * 2 := by omega
      _ ≤ J ^ (n + 1) * J := Nat.mul_le_mul_left _ hJ
      _ = J ^ (n + 2) := (pow_succ J (n + 1)).symm

private structure Ctx where
  J : ℕ
  hJ : 2 ≤ J
  N₀ : ℝ
  hN₀ : 1 ≤ N₀
  A : ℝ
  hA : 0 < A
  ν : OuterMeasure (Fin 2 → ℝ)
  Z : Set (Fin 2 → ℝ)
  k : ℝ
  ℓm : ℝ
  Idx : ℝ → ℝ → ℝ → Prop
  good : ℝ → ℝ → Prop
  hk : 0 ≤ k
  hstep : ∀ x₀ ℓ N, good x₀ ℓ → 0 < ℓ → ℓ ≤ ℓm → 0 ≤ N → Idx x₀ ℓ N →
    (∀ i < J, good (child x₀ ℓ J i) (ℓ / J) ∧ Idx (child x₀ ℓ J i) (ℓ / J) N) ∧
    ν (Z ∩ layer x₀ ℓ J) ≤ ENNReal.ofReal (A * (ℓ ^ 2 * k + ℓ * (1 + N))) ∧
    ((N₀ < N ∧ ∃ i < J, Idx (child x₀ ℓ J i) (ℓ / J) (N / 2)) ∨
      ∃ i < J, Z ∩ box (child x₀ ℓ J i) (ℓ / J) = ∅)

private structure AliveNode (c : Ctx) where
  x₀ : ℝ
  ℓ : ℝ
  N : ℝ
  hgood : c.good x₀ ℓ
  hℓ_pos : 0 < ℓ
  hℓ_le : ℓ ≤ c.ℓm
  hN : 0 ≤ N
  hIdx : c.Idx x₀ ℓ N

private def AliveNode.step {c : Ctx} (u : AliveNode c) :=
  c.hstep u.x₀ u.ℓ u.N u.hgood u.hℓ_pos u.hℓ_le u.hN u.hIdx

private def AliveNode.regChild {c : Ctx} (u : AliveNode c) (i : Fin c.J) : AliveNode c where
  x₀ := child u.x₀ u.ℓ c.J i
  ℓ := u.ℓ / c.J
  N := u.N
  hgood := ((u.step).1 i i.isLt).1
  hℓ_pos := div_pos u.hℓ_pos (by exact_mod_cast (by have := c.hJ; omega : 0 < c.J))
  hℓ_le := le_trans
    (div_le_self u.hℓ_pos.le (by exact_mod_cast (by have := c.hJ; omega : 1 ≤ c.J))) u.hℓ_le
  hN := u.hN
  hIdx := ((u.step).1 i i.isLt).2

private def AliveNode.children {c : Ctx} (u : AliveNode c) (i : Fin c.J) :
    Option (AliveNode c) :=
  if h1 : c.N₀ < u.N ∧ ∃ j < c.J, c.Idx (child u.x₀ u.ℓ c.J j) (u.ℓ / c.J) (u.N / 2) then
    if hi : (i : ℕ) = Classical.choose h1.2 then
      some
        { x₀ := child u.x₀ u.ℓ c.J i
          ℓ := u.ℓ / c.J
          N := u.N / 2
          hgood := ((u.step).1 i i.isLt).1
          hℓ_pos := div_pos u.hℓ_pos (by exact_mod_cast (by have := c.hJ; omega : 0 < c.J))
          hℓ_le := le_trans
            (div_le_self u.hℓ_pos.le (by exact_mod_cast (by have := c.hJ; omega : 1 ≤ c.J)))
            u.hℓ_le
          hN := by linarith [u.hN]
          hIdx := by
            have hspec := Classical.choose_spec h1.2
            rw [hi]
            exact hspec.2 }
    else
      some (u.regChild i)
  else
    if (i : ℕ) = Classical.choose ((u.step).2.2.resolve_left h1) then
      none
    else
      some (u.regChild i)

private def children (c : Ctx) : Option (AliveNode c) → Fin c.J → Option (AliveNode c)
  | none, _ => none
  | some u, i => u.children i

private def nodeSet (c : Ctx) : Option (AliveNode c) → Set (Fin 2 → ℝ)
  | none => ∅
  | some u => c.Z ∩ box u.x₀ u.ℓ

private def nodeLayer (c : Ctx) : Option (AliveNode c) → Set (Fin 2 → ℝ)
  | none => ∅
  | some u => c.Z ∩ layer u.x₀ u.ℓ c.J

private def nodeLayerBound (c : Ctx) : Option (AliveNode c) → ℝ
  | none => 0
  | some u => c.A * (u.ℓ ^ 2 * c.k + u.ℓ * (1 + u.N))

private def nodeTotalBound (c : Ctx) : Option (AliveNode c) → ℝ
  | none => 0
  | some u => (2 * c.A) * u.ℓ ^ 2 * c.k + (4 * (c.J : ℝ) * c.A) * u.ℓ * (1 + u.N)

private lemma children_ℓ (c : Ctx) (u : AliveNode c) (i : Fin c.J) (v : AliveNode c)
    (hv : u.children i = some v) : v.ℓ = u.ℓ / c.J := by
  unfold AliveNode.children at hv
  by_cases h1 : c.N₀ < u.N ∧ ∃ j < c.J, c.Idx (child u.x₀ u.ℓ c.J j) (u.ℓ / c.J) (u.N / 2)
  · rw [dif_pos h1] at hv
    by_cases hi : (i : ℕ) = Classical.choose h1.2
    · rw [dif_pos hi] at hv; cases hv; rfl
    · rw [dif_neg hi] at hv; cases hv; rfl
  · rw [dif_neg h1] at hv
    by_cases hi : (i : ℕ) = Classical.choose ((u.step).2.2.resolve_left h1)
    · rw [if_pos hi] at hv; cases hv
    · rw [if_neg hi] at hv; cases hv; rfl

private lemma mem_nodeSet_children (c : Ctx) (u : AliveNode c) (i : Fin c.J) {z : Fin 2 → ℝ}
    (hz : z ∈ c.Z ∩ box (child u.x₀ u.ℓ c.J i) (u.ℓ / c.J)) :
    z ∈ nodeSet c (u.children i) := by
  unfold AliveNode.children
  by_cases h1 : c.N₀ < u.N ∧ ∃ j < c.J, c.Idx (child u.x₀ u.ℓ c.J j) (u.ℓ / c.J) (u.N / 2)
  · rw [dif_pos h1]
    by_cases hi : (i : ℕ) = Classical.choose h1.2
    · rw [dif_pos hi]; exact hz
    · rw [dif_neg hi]; exact hz
  · rw [dif_neg h1]
    by_cases hi : (i : ℕ) = Classical.choose ((u.step).2.2.resolve_left h1)
    · exfalso
      have hspec := (Classical.choose_spec ((u.step).2.2.resolve_left h1)).2
      rw [← hi] at hspec
      rw [hspec] at hz
      simp at hz
    · rw [if_neg hi]; exact hz

private lemma nodeLayerBound_nonneg (c : Ctx) (o : Option (AliveNode c)) :
    0 ≤ nodeLayerBound c o := by
  cases o with
  | none => exact le_rfl
  | some u =>
    dsimp only [nodeLayerBound]
    exact mul_nonneg c.hA.le
      (add_nonneg (mul_nonneg (sq_nonneg u.ℓ) c.hk) (mul_nonneg u.hℓ_pos.le (by linarith [u.hN])))

private lemma nodeTotalBound_nonneg (c : Ctx) (o : Option (AliveNode c)) :
    0 ≤ nodeTotalBound c o := by
  cases o with
  | none => exact le_rfl
  | some u =>
    dsimp only [nodeTotalBound]
    have hJ_pos : (0 : ℝ) < (c.J : ℝ) := by exact_mod_cast (by have := c.hJ; omega : 0 < c.J)
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) c.hA.le) (sq_nonneg u.ℓ)) c.hk)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ_pos.le) c.hA.le) u.hℓ_pos.le)
        (by linarith [u.hN]))

private lemma measure_nodeLayer_le (c : Ctx) (o : Option (AliveNode c)) :
    c.ν (nodeLayer c o) ≤ ENNReal.ofReal (nodeLayerBound c o) := by
  cases o with
  | none => simp [nodeLayer, nodeLayerBound, measure_empty]
  | some u => exact (u.step).2.1

private lemma nodeTotalBound_step (c : Ctx) (o : Option (AliveNode c)) :
    nodeLayerBound c o + ∑ i : Fin c.J, nodeTotalBound c (children c o i) ≤
      nodeTotalBound c o := by
  cases o with
  | none =>
    simp [nodeLayerBound, nodeTotalBound, children]
  | some u =>
    dsimp only [children]
    let C_reg : ℝ :=
      (2 * c.A) * (u.ℓ / c.J) ^ 2 * c.k + (4 * (c.J : ℝ) * c.A) * (u.ℓ / c.J) * (1 + u.N)
    let C_spec : ℝ :=
      (2 * c.A) * (u.ℓ / c.J) ^ 2 * c.k +
        (4 * (c.J : ℝ) * c.A) * (u.ℓ / c.J) * (3 / 4 * (1 + u.N))
    have hJ_pos : (0 : ℝ) < (c.J : ℝ) := by exact_mod_cast (by have := c.hJ; omega : 0 < c.J)
    have hspecial :
        ∃ i₀ : Fin c.J,
          nodeTotalBound c (u.children i₀) ≤ C_spec ∧
          ∀ i : Fin c.J, i ≠ i₀ → nodeTotalBound c (u.children i) ≤ C_reg := by
      by_cases h1 : c.N₀ < u.N ∧ ∃ j < c.J, c.Idx (child u.x₀ u.ℓ c.J j) (u.ℓ / c.J) (u.N / 2)
      · let i₀ : Fin c.J := ⟨Classical.choose h1.2, (Classical.choose_spec h1.2).1⟩
        refine ⟨i₀, ?_, ?_⟩
        · unfold AliveNode.children
          rw [dif_pos h1, dif_pos (rfl : (i₀ : ℕ) = Classical.choose h1.2)]
          dsimp only [nodeTotalBound, C_spec]
          have hN_red : 1 + u.N / 2 ≤ 3 / 4 * (1 + u.N) := by linarith [c.hN₀, h1.1]
          have hcoef : 0 ≤ (4 * (c.J : ℝ) * c.A) * (u.ℓ / c.J) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ_pos.le) c.hA.le)
              (div_pos u.hℓ_pos hJ_pos).le
          nlinarith
        · intro i hne
          have hi : (i : ℕ) ≠ Classical.choose h1.2 := fun h => hne (Fin.ext h)
          unfold AliveNode.children
          rw [dif_pos h1, dif_neg hi]
          exact le_rfl
      · let i₀ : Fin c.J :=
          ⟨Classical.choose ((u.step).2.2.resolve_left h1),
            (Classical.choose_spec ((u.step).2.2.resolve_left h1)).1⟩
        refine ⟨i₀, ?_, ?_⟩
        · unfold AliveNode.children
          rw [dif_neg h1, if_pos (rfl : (i₀ : ℕ) = Classical.choose ((u.step).2.2.resolve_left h1))]
          dsimp only [nodeTotalBound, C_spec]
          exact add_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) c.hA.le) (sq_nonneg (u.ℓ / c.J))) c.hk)
            (mul_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ_pos.le) c.hA.le)
                (div_pos u.hℓ_pos hJ_pos).le)
              (by linarith [u.hN]))
        · intro i hne
          have hi : (i : ℕ) ≠ Classical.choose ((u.step).2.2.resolve_left h1) :=
            fun h => hne (Fin.ext h)
          unfold AliveNode.children
          rw [dif_neg h1, if_neg hi]
          exact le_rfl
    obtain ⟨i₀, hi₀, hother⟩ := hspecial
    have hsum : ∑ i : Fin c.J, nodeTotalBound c (u.children i) ≤
        C_spec + ((c.J - 1 : ℕ) : ℝ) * C_reg := by
      rw [← Finset.add_sum_erase Finset.univ (fun i : Fin c.J => nodeTotalBound c (u.children i))
        (Finset.mem_univ i₀)]
      have herase : ∑ i ∈ Finset.univ.erase i₀, nodeTotalBound c (u.children i) ≤
          ((c.J - 1 : ℕ) : ℝ) * C_reg := by
        calc ∑ i ∈ Finset.univ.erase i₀, nodeTotalBound c (u.children i)
            ≤ ∑ _i ∈ Finset.univ.erase i₀, C_reg :=
              Finset.sum_le_sum fun i hi => hother i (Finset.ne_of_mem_erase hi)
          _ = ((Finset.univ.erase i₀).card : ℝ) * C_reg := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((c.J - 1 : ℕ) : ℝ) * C_reg := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      linarith
    have harith := step_arith c.hJ c.hA c.hk u.hℓ_pos (N := u.N)
    dsimp only [nodeLayerBound, nodeTotalBound, C_spec, C_reg] at hsum ⊢
    linarith

private def levelSet (c : Ctx) : ℕ → Option (AliveNode c) → Set (Fin 2 → ℝ)
  | 0, o => nodeLayer c o
  | n + 1, o => ⋃ i ∈ (Finset.univ : Finset (Fin c.J)), levelSet c n (children c o i)

private def levelBound (c : Ctx) : ℕ → Option (AliveNode c) → ℝ
  | 0, o => nodeLayerBound c o
  | n + 1, o => ∑ i : Fin c.J, levelBound c n (children c o i)

private lemma levelBound_nonneg (c : Ctx) : ∀ n o, 0 ≤ levelBound c n o
  | 0, o => nodeLayerBound_nonneg c o
  | n + 1, o => Finset.sum_nonneg fun i _ => levelBound_nonneg c n (children c o i)

private lemma measure_levelSet_le (c : Ctx) :
    ∀ n o, c.ν (levelSet c n o) ≤ ENNReal.ofReal (levelBound c n o)
  | 0, o => measure_nodeLayer_le c o
  | n + 1, o => by
    dsimp only [levelSet, levelBound]
    calc c.ν (⋃ i ∈ (Finset.univ : Finset (Fin c.J)), levelSet c n (children c o i))
        ≤ ∑ i : Fin c.J, c.ν (levelSet c n (children c o i)) :=
          measure_biUnion_finset_le Finset.univ _
      _ ≤ ∑ i : Fin c.J, ENNReal.ofReal (levelBound c n (children c o i)) :=
          Finset.sum_le_sum fun i _ => measure_levelSet_le c n (children c o i)
      _ = ENNReal.ofReal (∑ i : Fin c.J, levelBound c n (children c o i)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => levelBound_nonneg c n (children c o i)).symm

private lemma sum_range_levelBound_le (c : Ctx) :
    ∀ M o, ∑ n ∈ Finset.range M, levelBound c n o ≤ nodeTotalBound c o
  | 0, o => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact nodeTotalBound_nonneg c o
  | M + 1, o => by
    rw [Finset.sum_range_succ']
    calc (∑ n ∈ Finset.range M, levelBound c (n + 1) o) + levelBound c 0 o
        = (∑ n ∈ Finset.range M, ∑ i : Fin c.J, levelBound c n (children c o i)) +
            nodeLayerBound c o := rfl
      _ = (∑ i : Fin c.J, ∑ n ∈ Finset.range M, levelBound c n (children c o i)) +
            nodeLayerBound c o := by rw [Finset.sum_comm]
      _ ≤ (∑ i : Fin c.J, nodeTotalBound c (children c o i)) + nodeLayerBound c o :=
          add_le_add (Finset.sum_le_sum fun i _ => sum_range_levelBound_le c M (children c o i))
            le_rfl
      _ = nodeLayerBound c o + ∑ i : Fin c.J, nodeTotalBound c (children c o i) :=
          add_comm _ _
      _ ≤ nodeTotalBound c o := nodeTotalBound_step c o

private lemma nodeSet_subset_union (c : Ctx) (o : Option (AliveNode c)) :
    nodeSet c o ⊆ nodeLayer c o ∪ ⋃ i : Fin c.J, nodeSet c (children c o i) := by
  cases o with
  | none => exact Set.empty_subset _
  | some u =>
    intro z hz
    rcases hz with ⟨hzZ, hx, hz1_pos, hz1_le⟩
    by_cases hlayer : u.ℓ / c.J ≤ z 1
    · exact Or.inl ⟨hzZ, hx, hlayer, hz1_le⟩
    · refine Or.inr ?_
      obtain ⟨i, hi⟩ := exists_child_mem c.hJ u.hℓ_pos hx
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      exact mem_nodeSet_children c u i ⟨hzZ, hi, hz1_pos, by linarith⟩

private lemma mem_levelSet_of_ge (c : Ctx) :
    ∀ (n : ℕ) (o : Option (AliveNode c)) {z : Fin 2 → ℝ},
      z ∈ nodeSet c o →
      (∀ u, o = some u → u.ℓ / (c.J : ℝ) ^ (n + 1) ≤ z 1) →
      ∃ m ≤ n, z ∈ levelSet c m o
  | 0, o, z, hz, hbound => by
    cases o with
    | none => simp [nodeSet] at hz
    | some u =>
      refine ⟨0, le_rfl, ?_⟩
      rcases hz with ⟨hzZ, hx, _, hz1_le⟩
      have hlb : u.ℓ / (c.J : ℝ) ≤ z 1 := by
        simpa [pow_one] using hbound u rfl
      exact ⟨hzZ, hx, hlb, hz1_le⟩
  | n + 1, o, z, hz, hbound => by
    rcases nodeSet_subset_union c o hz with h0 | hch
    · exact ⟨0, Nat.zero_le _, h0⟩
    · rcases Set.mem_iUnion.mp hch with ⟨i, hzi⟩
      have hbound_ch : ∀ v, children c o i = some v → v.ℓ / (c.J : ℝ) ^ (n + 1) ≤ z 1 := by
        intro v hv
        cases o with
        | none => simp [children] at hv
        | some u =>
          have hvℓ : v.ℓ = u.ℓ / c.J := children_ℓ c u i v hv
          rw [hvℓ, div_div, ← pow_succ']
          exact hbound u rfl
      obtain ⟨m, hm, hzm⟩ := mem_levelSet_of_ge c n (children c o i) hzi hbound_ch
      refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
      dsimp only [levelSet]
      simp only [Set.mem_iUnion]
      exact ⟨i, Finset.mem_univ i, hzm⟩

private lemma nodeSet_subset_iUnion_levelSet (c : Ctx) (u : AliveNode c) :
    nodeSet c (some u) ⊆ ⋃ n : ℕ, levelSet c n (some u) := by
  intro z hz
  have hz1_pos : 0 < z 1 := hz.2.2.1
  have hJ_pos : (0 : ℝ) < (c.J : ℝ) := by exact_mod_cast (by have := c.hJ; omega : 0 < c.J)
  obtain ⟨n, hn⟩ := exists_nat_gt (u.ℓ / z 1)
  have hnat : n ≤ c.J ^ (n + 1) := le_trans (Nat.le_succ n) (nat_succ_le_pow_succ c.hJ n)
  have hreal : (n : ℝ) ≤ (c.J : ℝ) ^ (n + 1) := by exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < (c.J : ℝ) ^ (n + 1) := pow_pos hJ_pos (n + 1)
  have hdiv1 : (u.ℓ / z 1) * z 1 = u.ℓ := div_mul_cancel₀ u.ℓ hz1_pos.ne'
  have hdiv2 : (u.ℓ / (c.J : ℝ) ^ (n + 1)) * (c.J : ℝ) ^ (n + 1) = u.ℓ :=
    div_mul_cancel₀ u.ℓ hpow_pos.ne'
  have hbound : u.ℓ / (c.J : ℝ) ^ (n + 1) ≤ z 1 := by
    have hmul : u.ℓ ≤ (c.J : ℝ) ^ (n + 1) * z 1 := by nlinarith
    nlinarith
  obtain ⟨m, _, hzm⟩ := mem_levelSet_of_ge c n (some u) hz (fun u' hu' => by
    cases hu'
    exact hbound)
  simp only [Set.mem_iUnion]
  exact ⟨m, hzm⟩

end TreeSumAux

/-- `Idx x₀ ℓ N` stands for "the doubling index of the interval is at most `N`" and `Z` for the zero
set. If the index of one part is at most half, or one part has no zeros, and if the zeros in the
layer `ℓ/J ≤ s ≤ ℓ` have length at most `A (ℓ² k + ℓ (1 + N))`, then so have all zeros. -/
theorem tree_sum (J : ℕ) (hJ : 2 ≤ J) (N₀ : ℝ) (hN₀ : 1 ≤ N₀) (A : ℝ) (hA : 0 < A) :
    ∃ A' : ℝ, 0 < A' ∧ ∀ (ν : OuterMeasure (Fin 2 → ℝ)) (Z : Set (Fin 2 → ℝ)) (k ℓm : ℝ)
      (Idx : ℝ → ℝ → ℝ → Prop) (good : ℝ → ℝ → Prop), 0 ≤ k →
      (∀ x₀ ℓ N N', Idx x₀ ℓ N → N ≤ N' → Idx x₀ ℓ N') →
      (∀ x₀ ℓ N, good x₀ ℓ → 0 < ℓ → ℓ ≤ ℓm → 0 ≤ N → Idx x₀ ℓ N →
        (∀ i < J, good (child x₀ ℓ J i) (ℓ / J) ∧ Idx (child x₀ ℓ J i) (ℓ / J) N) ∧
        ν (Z ∩ {z | |z 0 - x₀| ≤ ℓ / 2 ∧ ℓ / J ≤ z 1 ∧ z 1 ≤ ℓ}) ≤
          ENNReal.ofReal (A * (ℓ ^ 2 * k + ℓ * (1 + N))) ∧
        ((N₀ < N ∧ ∃ i < J, Idx (child x₀ ℓ J i) (ℓ / J) (N / 2)) ∨
          ∃ i < J, Z ∩ {z | |z 0 - child x₀ ℓ J i| ≤ ℓ / J / 2 ∧ 0 < z 1 ∧ z 1 ≤ ℓ / J} = ∅)) →
      ∀ x₀ ℓ N, good x₀ ℓ → 0 < ℓ → ℓ ≤ ℓm → 0 ≤ N → Idx x₀ ℓ N →
        ν (Z ∩ {z | |z 0 - x₀| ≤ ℓ / 2 ∧ 0 < z 1 ∧ z 1 ≤ ℓ}) ≤
          ENNReal.ofReal (A' * (ℓ ^ 2 * k + ℓ * (1 + N))) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  refine ⟨4 * (J : ℝ) * A, mul_pos (mul_pos (by norm_num) hJ_pos) hA, ?_⟩
  intro ν Z k ℓm Idx good hk _ hstep x₀ ℓ N hgood hℓ_pos hℓ_le hN hIdx
  let c : Ctx := ⟨J, hJ, N₀, hN₀, A, hA, ν, Z, k, ℓm, Idx, good, hk, hstep⟩
  let u : AliveNode c := ⟨x₀, ℓ, N, hgood, hℓ_pos, hℓ_le, hN, hIdx⟩
  have hbound_le : nodeTotalBound c (some u) ≤
      (4 * (J : ℝ) * A) * (ℓ ^ 2 * k + ℓ * (1 + N)) := by
    dsimp only [nodeTotalBound]
    have hJ_ge : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have hℓk : 0 ≤ ℓ ^ 2 * k := mul_nonneg (sq_nonneg ℓ) hk
    have hA_le : 2 * A ≤ 4 * (J : ℝ) * A := by nlinarith
    nlinarith
  calc c.ν (nodeSet c (some u))
      ≤ c.ν (⋃ n : ℕ, levelSet c n (some u)) :=
        measure_mono (nodeSet_subset_iUnion_levelSet c u)
    _ ≤ ∑' n : ℕ, c.ν (levelSet c n (some u)) :=
        measure_iUnion_le _
    _ ≤ ENNReal.ofReal (nodeTotalBound c (some u)) := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        calc ∑ n ∈ s, c.ν (levelSet c n (some u))
            ≤ ∑ n ∈ s, ENNReal.ofReal (levelBound c n (some u)) :=
              Finset.sum_le_sum fun n _ => measure_levelSet_le c n (some u)
          _ = ENNReal.ofReal (∑ n ∈ s, levelBound c n (some u)) :=
              (ENNReal.ofReal_sum_of_nonneg fun n _ => levelBound_nonneg c n (some u)).symm
          _ ≤ ENNReal.ofReal (∑ n ∈ Finset.range (s.sup (id : ℕ → ℕ) + 1),
                levelBound c n (some u)) :=
              ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
                (fun n hn => Finset.mem_range.mpr
                  (Nat.lt_succ_of_le (Finset.le_sup (f := (id : ℕ → ℕ)) hn)))
                (fun n _ _ => levelBound_nonneg c n (some u)))
          _ ≤ ENNReal.ofReal (nodeTotalBound c (some u)) :=
              ENNReal.ofReal_le_ofReal (sum_range_levelBound_le c (s.sup (id : ℕ → ℕ) + 1) (some u))
    _ ≤ ENNReal.ofReal ((4 * (J : ℝ) * A) * (ℓ ^ 2 * k + ℓ * (1 + N))) :=
        ENNReal.ofReal_le_ofReal hbound_le

end YauNodal.Boundary
