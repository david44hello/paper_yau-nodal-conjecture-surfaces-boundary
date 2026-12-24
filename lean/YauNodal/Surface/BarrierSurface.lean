-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.ChartOne
public import YauNodal.Surface.BarrierBox

/-!
# The barrier near a boundary point of the surface, and the interior of `M` is connected

* `bdry_barrier`: near a boundary point `x₀` there is a compact set `T` in the interior of `M` such
  that a multiple `c u ≤ 1` of an eigenfunction with `c u ≤ 1 - m` on `T` and `λ ≤ ε m` is `< 1`
  near `x₀`.
* `interior_clopen`: a nonempty subset of the interior of `M` that is open, with open complement in
  the interior, is the whole interior.
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle Metric
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane)
open YauNodal.Boundary (E2 dvg2 box)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]

omit [IsManifold 𝓘(ℝ, Plane) ∞ S] in
lemma BdryChart.continuousOn {M : Set S} {V σ τ : S → ℝ} (B : BdryChart M V σ τ) :
    ContinuousOn B.Φ (halfBox B.R) := by
  have h : LipschitzOnWith (Real.toNNReal B.K) B.Φ (halfBox B.R) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    rw [Real.coe_toNNReal _ (zero_le_one.trans B.K_one), dist_eq_norm z z']
    exact (B.bilip z hz z' hz').1
  exact h.continuousOn

lemma dvg2_const_smul (c : ℝ) (F : E2 → E2) (z : E2) :
    dvg2 (fun z => c • F z) z = c * dvg2 F z := by
  have h : fderiv ℝ (fun z => c • F z) z = c • fderiv ℝ F z :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := F) c) z
  unfold dvg2
  rw [h, Finset.mul_sum]
  simp

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

/-- The barrier near a boundary point. -/
theorem bdry_barrier {M : Set S} (hM : IsC11Domain M) {σ : S → ℝ}
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    {x₀ : S} (hx₀ : x₀ ∈ frontier M) :
    ∃ T : Set S, IsCompact T ∧ T.Nonempty ∧ T ⊆ interior M ∧ ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ (ev : ℝ) (α : S → ENNReal) (u : S → ℝ) (c m : ℝ), 0 < ev → ConstOnBoundaryComponents M α →
        IsEigenfunction M 0 α σ 0 ev u → (∀ x ∈ M, c * u x ≤ 1) → 0 < m → m ≤ 1 → ev ≤ ε * m →
        (∀ y ∈ T, c * u y ≤ 1 - m) → ∀ x ∈ ball x₀ δ ∩ M, c * u x < 1 := by
  obtain ⟨B, -, hone, hcov⟩ := exists_bdryChart_one M hM σ hσ hσ0 x₀ hx₀
  obtain ⟨r, ρ, ε, hr, hrR, hρ, hρR, hε, hbar⟩ := B.barrier
  have htopbox : ∀ x : ℝ, |x| ≤ r → (![x, ρ] : E2) ∈ halfBox B.R := fun x hx =>
    mem_halfBox_of hrR hρR (by simpa using hx) (by simpa using hρ.le) (by simp)
  have hΦM : ∀ z ∈ halfBox B.R, B.Φ z ∈ M := by
    intro z hz
    rcases hz.2.eq_or_lt with h | h
    · exact hM.isCompact.isClosed.frontier_subset (B.onBoundary z hz h.symm)
    · exact interior_subset (B.inside z hz h)
  have hcurve : Continuous fun x : ℝ => (![x, ρ] : E2) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hmaps : MapsTo (fun x : ℝ => (![x, ρ] : E2)) (Icc (-r) r) (halfBox B.R) := fun x hx =>
    htopbox x (abs_le.2 hx)
  obtain ⟨δ, hδ, hδsub⟩ := hcov (min (r / 4) ρ) (lt_min (by linarith) hρ)
    ((min_le_right _ _).trans hρR.le)
  refine ⟨(fun x : ℝ => B.Φ ![x, ρ]) '' Icc (-r) r,
    isCompact_Icc.image_of_continuousOn (B.continuousOn.comp hcurve.continuousOn hmaps),
    ⟨_, mem_image_of_mem _ (⟨by linarith, hr.le⟩ : (0 : ℝ) ∈ Icc (-r) r)⟩, ?_, δ, ε, hδ, hε, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact B.inside _ (hmaps hx) (by simpa using hρ)
  intro ev α u c m hev hα hu hu1 hm hm1 hevm hT x hx
  obtain ⟨z, hz, rfl⟩ := hδsub hx
  obtain ⟨G, hWc, hGc, hWd, -, hGd, heq, hbc⟩ := B.model ev α u hα hu
  have hzR : z ∈ halfBox B.R :=
    ⟨⟨hz.1.1.trans_le ((min_le_right _ _).trans hρR.le),
      hz.1.2.trans_le ((min_le_right _ _).trans hρR.le)⟩, hz.2⟩
  have hval : ∀ z ∈ halfBox B.R, c * (B.θ z * u (B.Φ z)) = c * u (B.Φ z) := by
    intro z hz
    rw [(hone z hz).1, one_mul]
  have key := hbar (fun z => c * (B.θ z * u (B.Φ z))) (fun z => c • G z) ev m hev hm hm1 hevm
    (continuousOn_const.mul hWc) (hGc.const_smul c) ?_ ?_ ?_ ?_ ?_ ?_ z
    (hz.1.1.le.trans (min_le_left _ _)) hz.2 ((le_abs_self _).trans (hz.1.2.le.trans (min_le_right _ _)))
  · rwa [hval z hzR] at key
  · intro z hz hz1
    obtain ⟨h1, h2⟩ := hWd z hz hz1
    refine ⟨h1.const_mul c, fun i => ?_⟩
    have h3 := (h1.hasFDerivAt.const_mul c).fderiv
    rw [h3]
    simp [h2 i]
  · intro z hz hz1
    exact (hGd z hz hz1).const_smul c
  · intro z hz hz1
    have h1 := heq z hz hz1
    rw [(hone z hz).2, zero_mul] at h1
    have h2 : (fun z => (B.a z).mulVec (c • G z)) = fun z => c • (B.a z).mulVec (G z) := by
      funext z
      rw [Matrix.mulVec_smul]
    rw [h2, dvg2_const_smul]
    linear_combination c * h1
  · rcases hbc with hbc | ⟨A, hA, hbc⟩
    · left
      intro x hx
      simp [hbc x hx]
    · right
      refine ⟨A, hA, fun x hx => ?_⟩
      rw [Matrix.mulVec_smul, Pi.smul_apply, hbc x hx, smul_eq_mul]
      ring
  · intro z hz
    rw [hval z hz]
    exact hu1 _ (hΦM z hz)
  · intro x hx
    rw [hval _ (htopbox x hx)]
    exact hT _ ⟨x, abs_le.1 hx, rfl⟩

/-- Near a boundary point the interior of `M` is connected and not empty. -/
lemma bdry_local {M : Set S} (hM : IsC11Domain M) {σ : S → ℝ}
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    {x₀ : S} (hx₀ : x₀ ∈ frontier M) :
    x₀ ∈ closure (interior M) ∧ ∃ (C : Set S) (δ : ℝ), 0 < δ ∧ IsPreconnected C ∧
      C ⊆ interior M ∧ ball x₀ δ ∩ interior M ⊆ C := by
  obtain ⟨B, hB0, -, hcov⟩ := exists_bdryChart_one M hM σ hσ hσ0 x₀ hx₀
  have hR := B.R_pos
  have hK : 0 < B.K := zero_lt_one.trans_le B.K_one
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set s := min (B.R / 2) (ε / (2 * B.K)) with hs
    have hs0 : 0 < s := lt_min (by linarith) (by positivity)
    have hsR : s < B.R := (min_le_left _ _).trans_lt (by linarith)
    have hsε : B.K * s < ε := by
      have h1 : s * (2 * B.K) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      linarith
    have h0 : (0 : E2) ∈ halfBox B.R := ⟨by simp [box, hR], by simp⟩
    have h1 : (![0, s] : E2) ∈ halfBox B.R :=
      mem_halfBox_of (r := 0) hR hsR (by simp) (by simpa using hs0.le) (by simp)
    refine ⟨B.Φ ![0, s], B.inside _ h1 (by simpa using hs0), ?_⟩
    have h2 := (B.bilip 0 h0 _ h1).1
    rw [hB0] at h2
    refine h2.trans_lt (lt_of_le_of_lt ?_ hsε)
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [zero_sub, norm_neg, pi_norm_le_iff_of_nonneg hs0.le]
    intro i
    fin_cases i
    · simpa using hs0.le
    · simp [abs_of_pos hs0]
  · obtain ⟨δ, hδ, hsub⟩ := hcov B.R hR le_rfl
    have hconv : Convex ℝ {z : E2 | z ∈ halfBox B.R ∧ 0 < z 1} := by
      have h1 : {z : E2 | z ∈ halfBox B.R ∧ 0 < z 1} =
          Set.pi univ (fun i : Fin 2 => if i = 0 then Ioo (-B.R) B.R else Ioo 0 B.R) := by
        ext z
        simp only [halfBox, box, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies,
          Fin.forall_fin_two, ite_true, abs_lt, mem_Ioo]
        simp only [Fin.isValue, one_ne_zero, ite_false, mem_Ioo]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          exact ⟨h1, h4, h2.2⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨⟨h1, by linarith, h3⟩, h2.le⟩, h2⟩
      rw [h1]
      refine convex_pi fun i _ => ?_
      split_ifs
      · exact convex_Ioo _ _
      · exact convex_Ioo _ _
    refine ⟨B.Φ '' {z : E2 | z ∈ halfBox B.R ∧ 0 < z 1}, δ, hδ,
      hconv.isPreconnected.image _ (B.continuousOn.mono fun z hz => hz.1), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact B.inside z hz.1 hz.2
    · rintro y ⟨hy, hyM⟩
      obtain ⟨z, hz, rfl⟩ := hsub ⟨hy, interior_subset hyM⟩
      refine ⟨z, ⟨hz, lt_of_le_of_ne hz.2 fun h => ?_⟩, rfl⟩
      exact (B.onBoundary z hz h.symm).2 hyM

/-- The interior of `M` is connected: a relatively clopen subset that is not empty is all. -/
theorem interior_clopen {M : Set S} (hM : IsC11Domain M) {σ : S → ℝ}
    (hσ : ∃ L, LipschitzOnWith L σ (frontier M)) (hσ0 : ∀ x ∈ frontier M, 0 < σ x)
    {A : Set S} (hAM : A ⊆ interior M) (hA : IsOpen A) (hA' : IsOpen (interior M \ A))
    (hne : A.Nonempty) : A = interior M := by
  have hMi : ∀ x ∈ M, x ∉ interior M → x ∈ frontier M := fun x hx hxi => ⟨subset_closure hx, hxi⟩
  set P : Set S := {y | ∃ U ∈ 𝓝 y, U ∩ interior M ⊆ A} with hP
  set Q : Set S := {y | ∃ U ∈ 𝓝 y, U ∩ interior M ⊆ interior M \ A} with hQ
  have hopen : ∀ D : Set S, IsOpen {y | ∃ U ∈ 𝓝 y, U ∩ interior M ⊆ D} := by
    intro D
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨U, hU, hUD⟩
    filter_upwards [eventually_mem_nhds_iff.2 hU] with z hz using ⟨U, hz, hUD⟩
  have hcover : M ⊆ P ∪ Q := by
    intro x hx
    by_cases hxi : x ∈ interior M
    · by_cases hxA : x ∈ A
      · exact Or.inl ⟨A, hA.mem_nhds hxA, inter_subset_left⟩
      · exact Or.inr ⟨interior M \ A, hA'.mem_nhds ⟨hxi, hxA⟩, inter_subset_left⟩
    · obtain ⟨-, C, δ, hδ, hC, hCM, hsub⟩ := bdry_local hM hσ hσ0 (hMi x hx hxi)
      by_cases h : (C ∩ A).Nonempty
      · left
        refine ⟨ball x δ, ball_mem_nhds x hδ, hsub.trans ?_⟩
        refine hC.subset_left_of_subset_union hA hA' disjoint_sdiff_right ?_ h
        intro y hy
        by_cases hyA : y ∈ A
        · exact Or.inl hyA
        · exact Or.inr ⟨hCM hy, hyA⟩
      · right
        refine ⟨ball x δ, ball_mem_nhds x hδ, hsub.trans fun y hy => ⟨hCM hy, fun hyA => h ⟨y, hy, hyA⟩⟩⟩
  obtain ⟨a, ha⟩ := hne
  have hMP : (M ∩ P).Nonempty :=
    ⟨a, interior_subset (hAM ha), A, hA.mem_nhds ha, inter_subset_left⟩
  have hnoQ : ¬(M ∩ Q).Nonempty := by
    intro hMQ
    obtain ⟨y, hyM, ⟨U, hU, hUA⟩, ⟨U', hU', hUA'⟩⟩ :=
      hM.isConnected.isPreconnected P Q (hopen _) (hopen _) hcover hMP hMQ
    have hcl : y ∈ closure (interior M) := by
      by_cases hyi : y ∈ interior M
      · exact subset_closure hyi
      · exact (bdry_local hM hσ hσ0 (hMi y hyM hyi)).1
    obtain ⟨w, hw, hwM⟩ := mem_closure_iff_nhds.1 hcl _ (Filter.inter_mem hU hU')
    exact (hUA' ⟨hw.2, hwM⟩).2 (hUA ⟨hw.1, hwM⟩)
  refine Subset.antisymm hAM fun x hx => ?_
  rcases hcover (interior_subset hx) with ⟨U, hU, hUA⟩ | h
  · exact hUA ⟨mem_of_mem_nhds hU, hx⟩
  · exact absurd ⟨x, interior_subset hx, h⟩ hnoQ

end YauNodal.Surface
