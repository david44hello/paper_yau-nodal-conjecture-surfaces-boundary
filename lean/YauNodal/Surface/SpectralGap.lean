-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.BarrierSurface
public import YauNodal.Surface.EigenLocal

/-!
# When `V = 0` and `τ = 0`, an eigenfunction with an interior zero has `λ ≥ c > 0`

Proof by contradiction. Let `v n` be multiples of eigenfunctions with interior zeros, `|v n| ≤ 1`,
`v n = 1` at a point `x n` of `M`, and `λ n → 0`. All limits are taken along an ultrafilter.
1. The set of interior points `y` with `v n y → 1` is relatively clopen by the Harnack inequality,
   and not empty: near an interior limit of `x n` by the Harnack inequality, near a boundary limit by
   the barrier. So `v n → 1` in the whole interior, locally uniformly.
2. `v n ≥ 0` on `M` for most `n`: otherwise the barrier for `v n / min (v n)` gives a contradiction
   near the limit of the minimum points.
3. `v n ≥ 0` is superharmonic with an interior zero, so it is zero in the interior, against 1.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)

/-- Limits along an ultrafilter in a compact set. -/
lemma ultra_lim {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) (F : Ultrafilter ℕ)
    {s : ℕ → X} (hs : ∀ n, s n ∈ K) : ∃ a ∈ K, Tendsto s F (𝓝 a) :=
  hK.ultrafilter_le_nhds (F.map s) (le_principal_iff.2 (Ultrafilter.mem_map.2
    (Filter.Eventually.of_forall hs)))

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

/-- A sequence of multiples `v n = c n * u n` of eigenfunctions with `|v n| ≤ 1` on `M`, the value
`1` at `x n ∈ M`, and `λ n → 0` along the filter. -/
structure FlatSeq (M : Set S) (σ : S → ℝ) (F : Ultrafilter ℕ) (ev : ℕ → ℝ) (α : ℕ → S → ENNReal)
    (u : ℕ → S → ℝ) (c : ℕ → ℝ) (x : ℕ → S) : Prop where
  ev_pos : ∀ n, 0 < ev n
  ev_lim : Tendsto ev F (𝓝 0)
  const : ∀ n, ConstOnBoundaryComponents M (α n)
  eig : ∀ n, IsEigenfunction M 0 (α n) σ 0 (ev n) (u n)
  bound : ∀ n, ∀ y ∈ M, |c n * u n y| ≤ 1
  mem : ∀ n, x n ∈ M
  one : ∀ n, c n * u n (x n) = 1

namespace FlatSeq

variable {M : Set S} {σ : S → ℝ} {F : Ultrafilter ℕ} {ev : ℕ → ℝ} {α : ℕ → S → ENNReal}
  {u : ℕ → S → ℝ} {c : ℕ → ℝ} {x : ℕ → S}

omit [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] in
lemma le_one (h : FlatSeq M σ F ev α u c x) (n : ℕ) : ∀ y ∈ M, c n * u n y ≤ 1 := fun y hy =>
  (abs_le.1 (h.bound n y hy)).2

/-- Values near an interior point `y` tend to `1` as soon as they do so along one sequence. -/
lemma transfer (h : FlatSeq M σ F ev α u c x) {y : S} (hy : y ∈ interior M) {a b : ℕ → S}
    (ha : Tendsto a F (𝓝 y)) (hb : Tendsto b F (𝓝 y))
    (hlim : Tendsto (fun n => c n * u n (b n)) F (𝓝 1)) :
    Tendsto (fun n => c n * u n (a n)) F (𝓝 1) := by
  obtain ⟨r, C, hr, hC, hrM, hH⟩ := harnack_surface hy
  have hlow : Tendsto (fun n => 1 - (4 * (1 - c n * u n (b n)) + C * ev n)) F (𝓝 1) := by
    have h1 := ((hlim.const_sub 1).const_mul 4).add (h.ev_lim.const_mul C)
    have h2 := h1.const_sub 1
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [ha.eventually (ball_mem_nhds y hr), hb.eventually (ball_mem_nhds y hr)] with n h1 h2
    have := hH (ev n) _ (h.ev_pos n) ((h.eig n).innerSol (c n)) (h.bound n) _ h1 _ h2
    linarith
  · filter_upwards [ha.eventually (ball_mem_nhds y hr)] with n h1
    exact h.le_one n _ (interior_subset (hrM h1))

variable [IsRiemannianManifold 𝓘(ℝ, Plane) S]

/-- Step 1: `v n → 1` at every interior point. -/
lemma tendsto_one (h : FlatSeq M σ F ev α u c x) (hM : IsC11Domain M)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∀ y ∈ interior M, Tendsto (fun n => c n * u n y) F (𝓝 1) := by
  set A : Set S := {y | y ∈ interior M ∧ Tendsto (fun n => c n * u n y) F (𝓝 1)} with hA
  -- the Harnack inequality at two fixed points
  have hloc : ∀ y ∈ interior M, ∃ r > 0, ball y r ⊆ interior M ∧ ∀ a ∈ ball y r, ∀ b ∈ ball y r,
      Tendsto (fun n => c n * u n b) F (𝓝 1) → Tendsto (fun n => c n * u n a) F (𝓝 1) := by
    intro y hy
    obtain ⟨r, C, hr, hC, hrM, hH⟩ := harnack_surface hy
    refine ⟨r, hr, hrM, fun a ha b hb hlim => ?_⟩
    have hlow : Tendsto (fun n => 1 - (4 * (1 - c n * u n b) + C * ev n)) F (𝓝 1) := by
      have h1 := ((hlim.const_sub 1).const_mul 4).add (h.ev_lim.const_mul C)
      have h2 := h1.const_sub 1
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
    · intro n
      have := hH (ev n) _ (h.ev_pos n) ((h.eig n).innerSol (c n)) (h.bound n) _ ha _ hb
      simp only at this ⊢
      linarith
    · intro n
      exact h.le_one n _ (interior_subset (hrM ha))
  have hAopen : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hy, hylim⟩
    obtain ⟨r, hr, hrM, hH⟩ := hloc y hy
    exact ⟨r, hr, fun z hz => ⟨hrM hz, hH z hz y (mem_ball_self hr) hylim⟩⟩
  have hAc : IsOpen (interior M \ A) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hy, hyA⟩
    obtain ⟨r, hr, hrM, hH⟩ := hloc y hy
    exact ⟨r, hr, fun z hz => ⟨hrM hz, fun hzA => hyA ⟨hy, hH y (mem_ball_self hr) z hz hzA.2⟩⟩⟩
  have hAne : A.Nonempty := by
    obtain ⟨x₀, hx₀M, hx₀'⟩ := ultra_lim hM.isCompact F h.mem
    by_cases hx₀i : x₀ ∈ interior M
    · refine ⟨x₀, hx₀i, h.transfer hx₀i tendsto_const_nhds hx₀' ?_⟩
      simp only [h.one]
      exact tendsto_const_nhds
    · obtain ⟨T, hT, hTne, hTM, δ, ε, hδ, hε, hbar⟩ :=
        bdry_barrier hM hσ hσ0 (⟨subset_closure hx₀M, hx₀i⟩ : x₀ ∈ frontier M)
      -- the maximum points on `T`
      have hmax : ∀ n, ∃ t ∈ T, ∀ y ∈ T, c n * u n y ≤ c n * u n t := fun n =>
        hT.exists_isMaxOn hTne
          (((h.eig n).innerSol (c n)).cont.mono (hTM.trans interior_subset))
      choose t htT ht using hmax
      obtain ⟨t₀, ht₀T, ht₀'⟩ := ultra_lim hT F htT
      refine ⟨t₀, hTM ht₀T, h.transfer (hTM ht₀T) tendsto_const_nhds ht₀' ?_⟩
      rw [Metric.tendsto_nhds]
      intro η hη
      set m := min η 1 with hm
      have hm0 : 0 < m := lt_min hη one_pos
      filter_upwards [hx₀'.eventually (ball_mem_nhds x₀ hδ),
        h.ev_lim.eventually (gt_mem_nhds (mul_pos hε hm0))] with n h1 h2
      have h3 : 1 - m < c n * u n (t n) := by
        by_contra hcon
        push Not at hcon
        have := hbar (ev n) (α n) (u n) (c n) m (h.ev_pos n) (h.const n) (h.eig n) (h.le_one n) hm0
          (min_le_right _ _) h2.le (fun y hy => (ht n y hy).trans hcon) (x n) ⟨h1, h.mem n⟩
        rw [h.one n] at this
        exact lt_irrefl _ this
      have h4 := h.le_one n _ (interior_subset (hTM (htT n)))
      rw [Real.dist_eq, abs_sub_lt_iff]
      have h5 : m ≤ η := min_le_left _ _
      constructor <;> linarith
  have hall := interior_clopen hM hσ hσ0 (fun y hy => hy.1) hAopen hAc hAne
  intro y hy
  rw [← hall] at hy
  exact hy.2

/-- Step 2: `v n ≥ 0` for most `n`. -/
lemma eventually_nonneg (h : FlatSeq M σ F ev α u c x) (hM : IsC11Domain M)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∀ᶠ n in F, ∀ y ∈ M, 0 ≤ c n * u n y := by
  have hone := h.tendsto_one hM hσ hσ0
  have hmin : ∀ n, ∃ t ∈ M, ∀ y ∈ M, c n * u n t ≤ c n * u n y := fun n =>
    hM.isCompact.exists_isMinOn hM.isConnected.nonempty ((h.eig n).innerSol (c n)).cont
  choose t htM ht using hmin
  suffices hs : ∀ᶠ n in F, 0 ≤ c n * u n (t n) by
    filter_upwards [hs] with n hn y hy using hn.trans (ht n y hy)
  by_contra hcon
  have hneg : ∀ᶠ n in F, c n * u n (t n) < 0 := by
    have := Ultrafilter.eventually_not.2 hcon
    filter_upwards [this] with n hn using not_le.1 hn
  obtain ⟨t₀, ht₀M, ht₀'⟩ := ultra_lim hM.isCompact F htM
  by_cases ht₀i : t₀ ∈ interior M
  · have h1 := h.transfer ht₀i ht₀' tendsto_const_nhds (hone t₀ ht₀i)
    obtain ⟨n, h2, h3⟩ := (hneg.and (h1.eventually (lt_mem_nhds one_pos))).exists
    exact lt_asymm h2 h3
  · obtain ⟨T, hT, hTne, hTM, δ, ε, hδ, hε, hbar⟩ :=
      bdry_barrier hM hσ hσ0 (⟨subset_closure ht₀M, ht₀i⟩ : t₀ ∈ frontier M)
    -- the minimum points on `T`
    have hminT : ∀ n, ∃ q ∈ T, ∀ y ∈ T, c n * u n q ≤ c n * u n y := fun n =>
      hT.exists_isMinOn hTne (((h.eig n).innerSol (c n)).cont.mono (hTM.trans interior_subset))
    choose q hqT hq using hminT
    obtain ⟨q₀, hq₀T, hq₀'⟩ := ultra_lim hT F hqT
    have h1 := h.transfer (hTM hq₀T) hq₀' tendsto_const_nhds (hone q₀ (hTM hq₀T))
    obtain ⟨n, ⟨h2, h3⟩, h4, h5⟩ := ((hneg.and (h1.eventually (lt_mem_nhds one_pos))).and
      ((ht₀'.eventually (ball_mem_nhds t₀ hδ)).and
        (h.ev_lim.eventually (gt_mem_nhds hε)))).exists
    -- the barrier for `v n / v n (t n)`
    have hscale : ∀ y, (c n * u n (t n))⁻¹ * c n * u n y = (c n * u n y) / (c n * u n (t n)) := by
      intro y
      rw [mul_assoc, div_eq_inv_mul]
    have := hbar (ev n) (α n) (u n) ((c n * u n (t n))⁻¹ * c n) 1 (h.ev_pos n) (h.const n) (h.eig n)
      (fun y hy => by
        rw [hscale, div_le_one_of_neg h2]
        exact ht n y hy) one_pos le_rfl (by linarith)
      (fun y hy => by
        rw [hscale, sub_self]
        exact div_nonpos_of_nonneg_of_nonpos (h3.le.trans (hq n y hy)) h2.le) (t n) ⟨h4, htM n⟩
    rw [hscale, div_self h2.ne] at this
    exact lt_irrefl _ this

/-- Step 3: a member of the sequence without interior zeros. -/
lemma exists_no_zero (h : FlatSeq M σ F ev α u c x) (hM : IsC11Domain M)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∃ n, ∀ y ∈ interior M, u n y ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hM.boundary_nonempty
  obtain ⟨y₀, hy₀⟩ : (interior M).Nonempty :=
    closure_nonempty_iff.1 ⟨x₀, (bdry_local hM hσ hσ0 hx₀).1⟩
  obtain ⟨n, h1, h2⟩ := ((h.eventually_nonneg hM hσ hσ0).and
    ((h.tendsto_one hM hσ hσ0 y₀ hy₀).eventually (lt_mem_nhds one_pos))).exists
  refine ⟨n, fun y hy hzero => ?_⟩
  have hsol := (h.eig n).innerSol (c n)
  have hall := interior_clopen hM hσ hσ0 (A := {y | y ∈ interior M ∧ c n * u n y = 0})
    (fun y hy => hy.1) ?_ ?_ ⟨y, hy, by rw [hzero, mul_zero]⟩
  · have h3 : y₀ ∈ {y | y ∈ interior M ∧ c n * u n y = 0} := by rw [hall]; exact hy₀
    exact h2.ne' h3.2
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hz0⟩
    filter_upwards [isOpen_interior.mem_nhds hz, zero_near hz (h.ev_pos n) hsol h1 hz0] with w h4 h5
    exact ⟨h4, h5⟩
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hz0⟩
    have hne : c n * u n z ≠ 0 := fun h0 => hz0 ⟨hz, h0⟩
    have hcz : ContinuousAt (fun y => c n * u n y) z :=
      hsol.cont.continuousAt (mem_interior_iff_mem_nhds.1 hz)
    filter_upwards [isOpen_interior.mem_nhds hz, hcz.eventually_ne hne] with w h4 h5
    exact ⟨h4, fun hw => h5 hw.2⟩

end FlatSeq

variable [IsRiemannianManifold 𝓘(ℝ, Plane) S]

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
  (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)] [IsRiemannianManifold 𝓘(ℝ, Plane) S] in
/-- Normalization: a multiple with `|c u| ≤ 1` and the value `1` at a point of `M`. -/
lemma IsEigenfunction.normalize {M : Set S} (hM : IsCompact M) {V : S → ℝ} {α : S → ENNReal}
    {σ τ : S → ℝ} {ev : ℝ} {u : S → ℝ} (hu : IsEigenfunction M V α σ τ ev u) :
    ∃ (c : ℝ) (x : S), x ∈ M ∧ (∀ y ∈ M, |c * u y| ≤ 1) ∧ c * u x = 1 := by
  obtain ⟨y, hy, hy0⟩ := hu.nontrivial
  obtain ⟨x, hx, hmax⟩ := hM.exists_isMaxOn ⟨y, hy⟩ hu.contMDiffOn.continuousOn.abs
  have hux : 0 < |u x| := (abs_pos.2 hy0).trans_le (hmax hy)
  refine ⟨(u x)⁻¹, x, hx, fun z hz => ?_, inv_mul_cancel₀ (abs_pos.1 hux)⟩
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ hux, mul_one]
  exact hmax hz

/-- When `V = 0` and `τ = 0`, an eigenfunction with an interior zero has `λ ≥ c > 0`. -/
theorem spectral_gap_proved (M : Set S) (hM : IsC11Domain M) (σ : S → ℝ)
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ ev : ℝ, 0 < ev → ∀ (α : S → ENNReal) (u : S → ℝ),
      ConstOnBoundaryComponents M α → IsEigenfunction M 0 α σ 0 ev u →
        (∃ x ∈ interior M, u x = 0) → c ≤ ev := by
  by_contra hcon
  push Not at hcon
  choose ev hev α u hα hu hzero hlt using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose c x hxM hbound hone using fun n => (hu n).normalize hM.isCompact
  have hflat : FlatSeq M σ (hyperfilter ℕ) ev α u c x :=
    { ev_pos := hev
      ev_lim := (squeeze_zero (fun n => (hev n).le) (fun n => (hlt n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop
      const := hα
      eig := hu
      bound := hbound
      mem := hxM
      one := hone }
  obtain ⟨n, hn⟩ := hflat.exists_no_zero hM hσ hσ0
  obtain ⟨y, hy, hy0⟩ := hzero n
  exact hn y hy hy0

end YauNodal.Surface
