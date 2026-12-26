-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# From local three-ball inequalities to a global bound
-/

@[expose] public section


open Set Metric

noncomputable section

namespace YauNodal.Surface

private lemma rpow_le_rpow_of_le_one {x a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  rcases hx0.eq_or_lt with rfl | hpos
  · have ha' : a ≠ 0 := ne_of_gt ha
    have hb' : b ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hab)
    rw [Real.zero_rpow hb', Real.zero_rpow ha']
  · rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos]
    have hlog : Real.log x ≤ 0 := by
      have h := Real.log_le_log hpos hx1
      rwa [Real.log_one] at h
    exact Real.exp_le_exp.mpr (by nlinarith)

private lemma m_biUnion_le {X α : Type*} {M : Set X} {m : Set X → ℝ}
    (m_union : ∀ A B, A ⊆ M → B ⊆ M → m (A ∪ B) ≤ m A + m B)
    (s : Finset α) (hs : s.Nonempty) {f : α → Set X} (hf : ∀ j ∈ s, f j ⊆ M) :
    m (⋃ j ∈ s, f j) ≤ ∑ j ∈ s, m (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hU : (⋃ j ∈ insert a s, f j) = f a ∪ ⋃ j ∈ s, f j := by
        ext z
        simp only [mem_iUnion, Finset.mem_insert, mem_union, exists_prop]
        constructor
        · rintro ⟨j, rfl | hj, hz⟩
          · exact Or.inl hz
          · exact Or.inr ⟨j, hj, hz⟩
        · rintro (hz | ⟨j, hj, hz⟩)
          · exact ⟨a, Or.inl rfl, hz⟩
          · exact ⟨j, Or.inr hj, hz⟩
      rw [hU, Finset.sum_insert ha]
      have hfa : f a ⊆ M := hf a (Finset.mem_insert_self a s)
      have hfs : (⋃ j ∈ s, f j) ⊆ M := fun z hz => by
        rcases mem_iUnion₂.mp hz with ⟨j, hj, hzj⟩
        exact hf j (Finset.mem_insert_of_mem hj) hzj
      have hih : m (⋃ j ∈ s, f j) ≤ ∑ j ∈ s, m (f j) :=
        ih hne fun j hj => hf j (Finset.mem_insert_of_mem hj)
      linarith [m_union _ _ hfa hfs]

private lemma pointwise_bound {X ι : Type*} [MetricSpace X] {M : Set X} (hM : IsCompact M)
    (hMc : IsConnected M) {κ : ι → ℝ} (hκ : ∀ i, 1 ≤ κ i) {m : ι → Set X → ℝ}
    (m_nonneg : ∀ i A, 0 ≤ m i A) (m_one : ∀ i, m i M = 1)
    (m_mono : ∀ i A B, A ⊆ B → B ⊆ M → m i A ≤ m i B)
    (m_union : ∀ i A B, A ⊆ M → B ⊆ M → m i (A ∪ B) ≤ m i A + m i B)
    (three : ∀ x₀ ∈ M, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ, 0 < ρ → ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ ≤ 1 ∧
      ∀ i, ∀ y ∈ M, dist y x₀ < r₀ →
        m i (ball y r₀ ∩ M) ≤ Real.exp (C * κ i) * m i (ball y ρ ∩ M) ^ ϑ)
    {x : X} (hxM : x ∈ M) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, Real.exp (-(C * κ i)) ≤ m i (ball x ρ ∩ M) := by
  let T : Set X :=
    {y | y ∈ M ∧ ∃ r C ϑ : ℝ, 0 < r ∧ 0 < C ∧ 0 < ϑ ∧ ϑ ≤ 1 ∧
      ∀ i, m i (ball y r ∩ M) ≤ Real.exp (C * κ i) * m i (ball x ρ ∩ M) ^ ϑ}
  have hxT : x ∈ T := by
    refine ⟨hxM, ρ, 1, 1, hρ, by norm_num, by norm_num, le_rfl, fun i => ?_⟩
    rw [Real.rpow_one]
    have hexp : (1 : ℝ) ≤ Real.exp (1 * κ i) := by
      have h : Real.exp 0 ≤ Real.exp (1 * κ i) := Real.exp_le_exp.mpr (by linarith [hκ i])
      rwa [Real.exp_zero] at h
    have hm0 : 0 ≤ m i (ball x ρ ∩ M) := m_nonneg i _
    nlinarith
  let U : Set X := ⋃ (y : X) (r : ℝ) (_ : ball y r ∩ M ⊆ T), ball y r
  have hU_open : IsOpen U :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hMU_sub_T : M ∩ U ⊆ T := by
    rintro z ⟨hzM, hzU⟩
    rcases mem_iUnion.mp hzU with ⟨y, hzU⟩
    rcases mem_iUnion.mp hzU with ⟨r, hzU⟩
    rcases mem_iUnion.mp hzU with ⟨hsub, hzball⟩
    exact hsub ⟨hzball, hzM⟩
  have hT_sub_U : T ⊆ U := by
    intro y hyT
    rcases hyT with ⟨_, r, C, ϑ, hr, hC, hϑ, hϑ1, hbound⟩
    have hr2 : 0 < r / 2 := by linarith
    have hsub : ball y (r / 2) ∩ M ⊆ T := by
      rintro y' ⟨hy'ball, hy'M⟩
      refine ⟨hy'M, r / 2, C, ϑ, hr2, hC, hϑ, hϑ1, fun i => ?_⟩
      have hball : ball y' (r / 2) ⊆ ball y r := by
        intro z hz
        rw [mem_ball] at hz hy'ball ⊢
        linarith [dist_triangle z y' y]
      calc
        m i (ball y' (r / 2) ∩ M) ≤ m i (ball y r ∩ M) :=
          m_mono i _ _ (fun z ⟨hz1, hz2⟩ => ⟨hball hz1, hz2⟩) inter_subset_right
        _ ≤ Real.exp (C * κ i) * m i (ball x ρ ∩ M) ^ ϑ := hbound i
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨r / 2, mem_iUnion.mpr ⟨hsub, mem_ball_self hr2⟩⟩⟩
  have hclosure_sub_T : closure T ∩ M ⊆ T := by
    rintro y ⟨hy_cl, hyM⟩
    obtain ⟨r₀, hr₀, hthree⟩ := three y hyM
    have hr₀2 : 0 < r₀ / 2 := by linarith
    obtain ⟨y', hy'T, hyy'⟩ := Metric.mem_closure_iff.mp hy_cl (r₀ / 2) hr₀2
    rcases hy'T with ⟨hy'M, r', C', ϑ', hr', hC', hϑ', hϑ'1, hbound'⟩
    obtain ⟨C, ϑ, hC, hϑ, hϑ1, hbound⟩ := hthree r' hr'
    have hy'y : dist y' y < r₀ := by
      rw [dist_comm]
      linarith
    have hball : ball y (r₀ / 2) ⊆ ball y' r₀ := by
      intro z hz
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z y y']
    refine ⟨hyM, r₀ / 2, C + ϑ * C', ϑ * ϑ', hr₀2, by nlinarith, mul_pos hϑ hϑ',
      by nlinarith, fun i => ?_⟩
    have hstep1 : m i (ball y (r₀ / 2) ∩ M) ≤ m i (ball y' r₀ ∩ M) :=
      m_mono i _ _ (fun z ⟨hz1, hz2⟩ => ⟨hball hz1, hz2⟩) inter_subset_right
    have hstep2 : m i (ball y' r₀ ∩ M) ≤ Real.exp (C * κ i) * m i (ball y' r' ∩ M) ^ ϑ :=
      hbound i y' hy'M hy'y
    have hstep3 :
        m i (ball y' r' ∩ M) ^ ϑ ≤
          (Real.exp (C' * κ i) * m i (ball x ρ ∩ M) ^ ϑ') ^ ϑ :=
      Real.rpow_le_rpow (m_nonneg i _) (hbound' i) hϑ.le
    have hstep4 :
        (Real.exp (C' * κ i) * m i (ball x ρ ∩ M) ^ ϑ') ^ ϑ =
          Real.exp (C' * κ i * ϑ) * m i (ball x ρ ∩ M) ^ (ϑ' * ϑ) := by
      rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (m_nonneg i _) _),
        ← Real.exp_mul, ← Real.rpow_mul (m_nonneg i _)]
    calc
      m i (ball y (r₀ / 2) ∩ M)
          ≤ m i (ball y' r₀ ∩ M) := hstep1
      _ ≤ Real.exp (C * κ i) * m i (ball y' r' ∩ M) ^ ϑ := hstep2
      _ ≤ Real.exp (C * κ i) * (Real.exp (C' * κ i) * m i (ball x ρ ∩ M) ^ ϑ') ^ ϑ :=
          mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos _).le
      _ = Real.exp (C * κ i) * (Real.exp (C' * κ i * ϑ) * m i (ball x ρ ∩ M) ^ (ϑ' * ϑ)) := by
          rw [hstep4]
      _ = (Real.exp (C * κ i) * Real.exp (C' * κ i * ϑ)) * m i (ball x ρ ∩ M) ^ (ϑ' * ϑ) := by
          ring
      _ = Real.exp (C * κ i + C' * κ i * ϑ) * m i (ball x ρ ∩ M) ^ (ϑ' * ϑ) := by
          rw [← Real.exp_add]
      _ = Real.exp ((C + ϑ * C') * κ i) * m i (ball x ρ ∩ M) ^ (ϑ * ϑ') := by
          rw [show C * κ i + C' * κ i * ϑ = (C + ϑ * C') * κ i by ring,
            show ϑ' * ϑ = ϑ * ϑ' by ring]
  have hMT : M ⊆ T := by
    let V : Set X := (closure T)ᶜ
    have hV_open : IsOpen V := isClosed_closure.isOpen_compl
    have hM_sub_UV : M ⊆ U ∪ V := by
      intro y hyM
      by_cases hy : y ∈ closure T
      · exact Or.inl (hT_sub_U (hclosure_sub_T ⟨hy, hyM⟩))
      · exact Or.inr hy
    have hMU_ne : (M ∩ U).Nonempty := ⟨x, hxM, hT_sub_U hxT⟩
    have hMV_empty : ¬ (M ∩ V).Nonempty := by
      intro hMV_ne
      obtain ⟨z, hzM, hzU, hzV⟩ :=
        hMc.isPreconnected U V hU_open hV_open hM_sub_UV hMU_ne hMV_ne
      exact hzV (subset_closure (hMU_sub_T ⟨hzM, hzU⟩))
    intro y hyM
    rcases hM_sub_UV hyM with hyU | hyV
    · exact hMU_sub_T ⟨hyM, hyU⟩
    · exact absurd ⟨y, hyM, hyV⟩ hMV_empty
  have hall : ∀ y : M, ∃ r C ϑ : ℝ, 0 < r ∧ 0 < C ∧ 0 < ϑ ∧ ϑ ≤ 1 ∧
      ∀ i, m i (ball y.1 r ∩ M) ≤ Real.exp (C * κ i) * m i (ball x ρ ∩ M) ^ ϑ :=
    fun y => (hMT y.2).2
  choose r C ϑ hr hC hϑ _hϑ1 hbound using hall
  obtain ⟨t, ht⟩ := hM.elim_finite_subcover (fun y : M => ball y.1 (r y))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨z, hzM⟩ := hMc.nonempty
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (ht hzM)
    exact ⟨y, hy⟩
  obtain ⟨yMax, _, hCmax⟩ := t.exists_max_image C ht_ne
  obtain ⟨yMin, _, hϑmin⟩ := t.exists_min_image ϑ ht_ne
  set C₀ := C yMax
  set ϑ₀ := ϑ yMin
  have hC₀ : 0 < C₀ := hC yMax
  have hϑ₀ : 0 < ϑ₀ := hϑ yMin
  have hn1 : 1 ≤ t.card := ht_ne.card_pos
  have hn_ge1 : (1 : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (t.card : ℝ) := by linarith
  have hlogn : 0 ≤ Real.log (t.card : ℝ) := Real.log_nonneg hn_ge1
  let C'' : ℝ := (C₀ + Real.log (t.card : ℝ)) / ϑ₀
  have hC'' : 0 < C'' := div_pos (by linarith) hϑ₀
  refine ⟨C'', hC'', fun i => ?_⟩
  set q := m i (ball x ρ ∩ M)
  have hq0 : 0 ≤ q := m_nonneg i _
  have hq1 : q ≤ 1 := by
    calc
      q ≤ m i M := m_mono i _ M inter_subset_right Subset.rfl
      _ = 1 := m_one i
  have hM_sub : M ⊆ ⋃ y ∈ t, (ball y.1 (r y) ∩ M) := by
    intro z hzM
    rcases mem_iUnion₂.mp (ht hzM) with ⟨y, hy, hzy⟩
    exact mem_iUnion₂.mpr ⟨y, hy, hzy, hzM⟩
  have hU_sub : (⋃ y ∈ t, (ball y.1 (r y) ∩ M)) ⊆ M := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨_, _, _, hzM⟩
    exact hzM
  have h1_sum : (1 : ℝ) ≤ ∑ _y ∈ t, (Real.exp (C₀ * κ i) * q ^ ϑ₀) := by
    calc
      (1 : ℝ) = m i M := (m_one i).symm
      _ ≤ m i (⋃ y ∈ t, (ball y.1 (r y) ∩ M)) := m_mono i M _ hM_sub hU_sub
      _ ≤ ∑ y ∈ t, m i (ball y.1 (r y) ∩ M) :=
        m_biUnion_le (m_union i) t ht_ne (fun _ _ => inter_subset_right)
      _ ≤ ∑ y ∈ t, (Real.exp (C y * κ i) * q ^ ϑ y) :=
        Finset.sum_le_sum fun y _ => hbound y i
      _ ≤ ∑ _y ∈ t, (Real.exp (C₀ * κ i) * q ^ ϑ₀) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have h1' : Real.exp (C y * κ i) ≤ Real.exp (C₀ * κ i) := by
          refine Real.exp_le_exp.mpr ?_
          have hκ0 : 0 ≤ κ i := by linarith [hκ i]
          exact mul_le_mul_of_nonneg_right (hCmax y hy) hκ0
        have h2' : q ^ ϑ y ≤ q ^ ϑ₀ :=
          rpow_le_rpow_of_le_one hq0 hq1 hϑ₀ (hϑmin y hy)
        exact mul_le_mul h1' h2' (Real.rpow_nonneg hq0 _) (Real.exp_pos _).le
  have h1_mul : (1 : ℝ) ≤ (t.card : ℝ) * (Real.exp (C₀ * κ i) * q ^ ϑ₀) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using h1_sum
  have hq_pos : 0 < q := by
    rcases hq0.eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, Real.zero_rpow hϑ₀.ne', mul_zero, mul_zero] at h1_mul
      linarith
    · exact hpos
  have h1_exp : Real.exp 0 ≤ Real.exp (Real.log (t.card : ℝ) + (C₀ * κ i + Real.log q * ϑ₀)) := by
    rw [Real.exp_zero, Real.exp_add, Real.exp_add, Real.exp_log hn_pos,
      ← Real.rpow_def_of_pos hq_pos ϑ₀]
    exact h1_mul
  have hlog_ineq : 0 ≤ Real.log (t.card : ℝ) + (C₀ * κ i + Real.log q * ϑ₀) :=
    Real.exp_le_exp.mp h1_exp
  have hC''_mul : C'' * ϑ₀ = C₀ + Real.log (t.card : ℝ) :=
    div_mul_cancel₀ _ hϑ₀.ne'
  have hmul_le : -(C'' * κ i) * ϑ₀ ≤ Real.log q * ϑ₀ := by
    have hκ1 : 1 ≤ κ i := hκ i
    have h1 : Real.log (t.card : ℝ) ≤ Real.log (t.card : ℝ) * κ i := by nlinarith
    have h2 : -(C'' * κ i) * ϑ₀ = -(C₀ * κ i) - Real.log (t.card : ℝ) * κ i := by
      rw [show -(C'' * κ i) * ϑ₀ = -(C'' * ϑ₀) * κ i by ring, hC''_mul]
      ring
    linarith
  have hle_log : -(C'' * κ i) ≤ Real.log q := le_of_mul_le_mul_right hmul_le hϑ₀
  calc
    Real.exp (-(C'' * κ i)) ≤ Real.exp (Real.log q) := Real.exp_le_exp.mpr hle_log
    _ = q := Real.exp_log hq_pos

/-- On a compact connected set, local three-ball inequalities for a family of set functions `m i`
with `m i M = 1` give a lower bound for every ball of a fixed radius. -/
theorem global_of_three_ball {X ι : Type*} [MetricSpace X] (M : Set X) (hM : IsCompact M)
    (hMc : IsConnected M) (κ : ι → ℝ) (hκ : ∀ i, 1 ≤ κ i) (m : ι → Set X → ℝ)
    (m_nonneg : ∀ i A, 0 ≤ m i A) (m_one : ∀ i, m i M = 1)
    (m_mono : ∀ i A B, A ⊆ B → B ⊆ M → m i A ≤ m i B)
    (m_union : ∀ i A B, A ⊆ M → B ⊆ M → m i (A ∪ B) ≤ m i A + m i B)
    (three : ∀ x₀ ∈ M, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ, 0 < ρ → ∃ C ϑ : ℝ, 0 < C ∧ 0 < ϑ ∧ ϑ ≤ 1 ∧
      ∀ i, ∀ y ∈ M, dist y x₀ < r₀ →
        m i (ball y r₀ ∩ M) ≤ Real.exp (C * κ i) * m i (ball y ρ ∩ M) ^ ϑ)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ x ∈ M, Real.exp (-(C * κ i)) ≤ m i (ball x ρ ∩ M) := by
  have hρ2 : 0 < ρ / 2 := by linarith
  obtain ⟨s, hs⟩ := hM.elim_finite_subcover (fun l : M => ball l.1 (ρ / 2))
    (fun _ => isOpen_ball) (fun l hl => mem_iUnion.mpr ⟨⟨l, hl⟩, mem_ball_self hρ2⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨z, hzM⟩ := hMc.nonempty
    obtain ⟨l, hl, _⟩ := mem_iUnion₂.mp (hs hzM)
    exact ⟨l, hl⟩
  have hall : ∀ l : M, ∃ C : ℝ, 0 < C ∧
      ∀ i, Real.exp (-(C * κ i)) ≤ m i (ball l.1 (ρ / 2) ∩ M) :=
    fun l => pointwise_bound hM hMc hκ m_nonneg m_one m_mono m_union three l.2 hρ2
  choose C hC hCbound using hall
  obtain ⟨lMax, _, hCmax⟩ := s.exists_max_image C hs_ne
  refine ⟨C lMax, hC lMax, fun i x hxM => ?_⟩
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp (hs hxM)
  have hball : ball l.1 (ρ / 2) ⊆ ball x ρ := by
    intro z hz
    rw [mem_ball] at hz hxl ⊢
    have hdist : dist l.1 x < ρ / 2 := by
      rw [dist_comm]
      exact hxl
    linarith [dist_triangle z l.1 x]
  have hexp_le : Real.exp (-(C lMax * κ i)) ≤ Real.exp (-(C l * κ i)) := by
    refine Real.exp_le_exp.mpr ?_
    have hκ0 : 0 ≤ κ i := by linarith [hκ i]
    have hCl : C l ≤ C lMax := hCmax l hl
    nlinarith
  calc
    Real.exp (-(C lMax * κ i)) ≤ Real.exp (-(C l * κ i)) := hexp_le
    _ ≤ m i (ball l.1 (ρ / 2) ∩ M) := hCbound l i
    _ ≤ m i (ball x ρ ∩ M) :=
      m_mono i _ _ (fun z ⟨hz1, hz2⟩ => ⟨hball hz1, hz2⟩) inter_subset_right

end YauNodal.Surface
