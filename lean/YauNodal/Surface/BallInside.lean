-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import YauNodal.Surface.ChartDefs

/-!
# Small balls stay inside the surface
-/

@[expose] public section


open MeasureTheory Set Manifold Bundle
open scoped ContDiff Topology

noncomputable section

namespace YauNodal.Surface

open OAI.SharpNodal (Plane laplaceBeltrami)
open YauNodal.Boundary (E2 dvg2 box)

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i; decide

private lemma mem_halfBox_mono {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) {z : E2} (hz : z ∈ halfBox ρ₁) :
    z ∈ halfBox ρ₂ :=
  ⟨⟨lt_of_lt_of_le hz.1.1 h, lt_of_lt_of_le hz.1.2 h⟩, hz.2⟩

private lemma zero_mem_halfBox {R : ℝ} (hR : 0 < R) : (0 : E2) ∈ halfBox R :=
  ⟨⟨by simpa using hR, by simpa using hR⟩, by simp⟩

private lemma norm_lt_of_mem_halfBox {ρ : ℝ} {z : E2} (hz : z ∈ halfBox ρ) : ‖z‖ < ρ := by
  have hmax : max |z 0| |z 1| < ρ := max_lt hz.1.1 hz.1.2
  have hle : ‖z‖ ≤ max |z 0| |z 1| := by
    rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg (z 0)))]
    intro i
    rcases fin2_eq i with rfl | rfl
    · simpa [Real.norm_eq_abs] using le_max_left |z 0| |z 1|
    · simpa [Real.norm_eq_abs] using le_max_right |z 0| |z 1|
  exact lt_of_le_of_lt hle hmax

private lemma abs_coord_le_norm (z : E2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm z i

private lemma exists_frontier_of_isPreconnected {α : Type*} [TopologicalSpace α] {O U : Set α}
    (hO : IsPreconnected O) (hU : IsOpen U)
    (h1 : (O ∩ U).Nonempty) (h2 : (O ∩ Uᶜ).Nonempty) :
    ∃ p ∈ O, p ∈ closure U ∧ p ∉ U := by
  by_contra h
  have hcl : ∀ x ∈ O, x ∈ closure U → x ∈ U := fun x hx hxcl => by
    by_contra hxU
    exact h ⟨x, hx, hxcl, hxU⟩
  have hsub : O ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr fun hxcl => hxU (hcl x hx hxcl)
  have h2' : (O ∩ (closure U)ᶜ).Nonempty := by
    obtain ⟨q, hqO, hqU⟩ := h2
    exact ⟨q, hqO, fun hqcl => hqU (hcl q hqO hqcl)⟩
  obtain ⟨x, _, hxU, hxcl⟩ := hO U (closure U)ᶜ hU isClosed_closure.isOpen_compl hsub h1 h2'
  exact hxcl (subset_closure hxU)

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : S => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) S]

private lemma exists_continuous_path_in_ball (x y : S) (r : ℝ)
    (hy : y ∈ Metric.ball x r) :
    ∃ γ : ℝ → S, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x r := by
  have hedist_eq : ∀ a b : S, edist a b = riemannianEDist 𝓘(ℝ, Plane) a b := by
    obtain ⟨h⟩ := ‹IsRiemannianManifold 𝓘(ℝ, Plane) S›
    intro a b
    first
      | exact h a b
      | exact h
      | exact (h a b).symm
      | exact h.symm
      | exact congrFun (congrFun h a) b
      | exact (congrFun (congrFun h a) b).symm
  have hdist : dist x y < r := by
    rw [dist_comm]
    exact Metric.mem_ball.1 hy
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hdist
  have hxy : riemannianEDist 𝓘(ℝ, Plane) x y < ENNReal.ofReal r := by
    rw [← hedist_eq x y, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]
    exact hdist
  obtain ⟨γ, hγ0, hγ1, hγ_smooth, hγ_len⟩ := exists_lt_of_riemannianEDist_lt hxy
  refine ⟨γ, hγ_smooth.continuousOn, hγ0, hγ1, ?_⟩
  intro t ht
  have hγt_le : riemannianEDist 𝓘(ℝ, Plane) x (γ t) ≤ pathELength 𝓘(ℝ, Plane) γ 0 t :=
    riemannianEDist_le_pathELength (hγ_smooth.mono (Icc_subset_Icc (le_refl (0 : ℝ)) ht.2))
      hγ0 rfl ht.1
  have hlen_le : pathELength 𝓘(ℝ, Plane) γ 0 t ≤ pathELength 𝓘(ℝ, Plane) γ 0 1 :=
    pathELength_mono le_rfl ht.2
  have hγt_ed : edist x (γ t) < ENNReal.ofReal r := by
    rw [hedist_eq x (γ t)]
    exact lt_of_le_of_lt (hγt_le.trans hlen_le) hγ_len
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hγt_ed
  rw [Metric.mem_ball, dist_comm]
  exact hγt_ed

/-- Balls of the Riemannian distance are connected. -/
theorem isPreconnected_ball (x : S) (r : ℝ) : IsPreconnected (Metric.ball x r) := by
  intro u v hu hv huv ⟨y₁, hy₁, hy₁u⟩ ⟨y₂, hy₂, hy₂v⟩
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hy₁)
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  rcases huv hx with hxu | hxv
  · obtain ⟨γ, hγc, hγ0, hγ1, hγb⟩ := exists_continuous_path_in_ball x y₂ r hy₂
    have hTsub : γ '' Icc (0 : ℝ) 1 ⊆ Metric.ball x r := by
      rintro _ ⟨t, ht, rfl⟩
      exact hγb t ht
    have hTconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγc
    obtain ⟨p, hpT, hpu, hpv⟩ := hTconn u v hu hv (hTsub.trans huv)
      ⟨x, ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩, hxu⟩
      ⟨y₂, ⟨1, right_mem_Icc.2 zero_le_one, hγ1⟩, hy₂v⟩
    exact ⟨p, hTsub hpT, hpu, hpv⟩
  · obtain ⟨γ, hγc, hγ0, hγ1, hγb⟩ := exists_continuous_path_in_ball x y₁ r hy₁
    have hTsub : γ '' Icc (0 : ℝ) 1 ⊆ Metric.ball x r := by
      rintro _ ⟨t, ht, rfl⟩
      exact hγb t ht
    have hTconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγc
    obtain ⟨p, hpT, hpu, hpv⟩ := hTconn u v hu hv (hTsub.trans huv)
      ⟨y₁, ⟨1, right_mem_Icc.2 zero_le_one, hγ1⟩, hy₁u⟩
      ⟨x, ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩, hxv⟩
    exact ⟨p, hTsub hpT, hpu, hpv⟩

/-- A ball around `Φ(z)` with a radius that is a small part of the height `z₁` lies in the interior
of `M` and in the coordinate patch. -/
theorem ball_inside {M : Set S} (hM : IsC11Domain M) {V σ τ : S → ℝ} (B : BdryChart M V σ τ)
    (hB : ∀ ρ, 0 < ρ → ρ ≤ B.R → ∃ ε > 0, Metric.ball (B.Φ 0) ε ∩ M ⊆ B.Φ '' (halfBox ρ)) :
    ∃ c ρ₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ρ₀ ∧ ρ₀ ≤ B.R / 2 ∧ ∀ z ∈ halfBox ρ₀, 0 < z 1 → ∀ t, 0 < t → t ≤ c →
      Metric.ball (B.Φ z) (t * z 1) ⊆ interior M ∧
      Metric.ball (B.Φ z) (t * z 1) ⊆ B.Φ '' {w ∈ halfBox B.R | 0 < w 1 ∧ ‖w - z‖ ≤ B.K * (t * z 1)} := by
  have hR2_pos : 0 < B.R / 2 := half_pos B.R_pos
  have hR2_le : B.R / 2 ≤ B.R := by linarith [B.R_pos]
  obtain ⟨ε, hε, hε_sub⟩ := hB (B.R / 2) hR2_pos hR2_le
  have hK_pos : 0 < B.K := lt_of_lt_of_le zero_lt_one B.K_one
  refine ⟨1 / (2 * B.K), min (B.R / 2) (ε / (4 * B.K)), ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · rw [div_le_one (by positivity)]
    linarith [B.K_one]
  · exact lt_min hR2_pos (by positivity)
  · exact min_le_left _ _
  · intro z hz hz1 t ht0 htc
    have hρ₀_pos : 0 < min (B.R / 2) (ε / (4 * B.K)) := lt_min hR2_pos (by positivity)
    have hρ₀_R2 : min (B.R / 2) (ε / (4 * B.K)) ≤ B.R / 2 := min_le_left _ _
    have hρ₀_ε : min (B.R / 2) (ε / (4 * B.K)) ≤ ε / (4 * B.K) := min_le_right _ _
    have hzR : z ∈ halfBox B.R := mem_halfBox_mono (le_trans hρ₀_R2 hR2_le) hz
    have h0R : (0 : E2) ∈ halfBox B.R := zero_mem_halfBox B.R_pos
    have hnorm_z : ‖z‖ < min (B.R / 2) (ε / (4 * B.K)) := norm_lt_of_mem_halfBox hz
    have hz1_lt : z 1 < min (B.R / 2) (ε / (4 * B.K)) := lt_of_le_of_lt (le_abs_self (z 1)) hz.1.2
    have hKt : B.K * t ≤ 1 / 2 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * B.K)).1 htc
      have h2 : 2 * (B.K * t) = t * (2 * B.K) := by ring
      linarith
    have ht1 : t ≤ 1 := by
      have hc1 : 1 / (2 * B.K) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [B.K_one]
      exact le_trans htc hc1
    have hdist_z0 : dist (B.Φ z) (B.Φ 0) ≤ B.K * ‖z‖ := by
      simpa [sub_zero] using (B.bilip z hzR 0 h0R).1
    have hO_ball : Metric.ball (B.Φ z) (t * z 1) ⊆ Metric.ball (B.Φ 0) ε := by
      intro q hq
      rw [Metric.mem_ball] at hq ⊢
      have htri : dist q (B.Φ 0) ≤ dist q (B.Φ z) + dist (B.Φ z) (B.Φ 0) :=
        dist_triangle q (B.Φ z) (B.Φ 0)
      have htz : t * z 1 < B.K * min (B.R / 2) (ε / (4 * B.K)) := by
        have h1 : t * z 1 ≤ z 1 := by simpa using mul_le_mul_of_nonneg_right ht1 (le_of_lt hz1)
        have h2 : min (B.R / 2) (ε / (4 * B.K)) ≤ B.K * min (B.R / 2) (ε / (4 * B.K)) :=
          le_mul_of_one_le_left (le_of_lt hρ₀_pos) B.K_one
        linarith
      have hKz : B.K * ‖z‖ < B.K * min (B.R / 2) (ε / (4 * B.K)) :=
        mul_lt_mul_of_pos_left hnorm_z hK_pos
      have h4K : 4 * (B.K * min (B.R / 2) (ε / (4 * B.K))) ≤ ε := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * B.K)).1 hρ₀_ε
        have h2 : 4 * (B.K * min (B.R / 2) (ε / (4 * B.K))) =
            min (B.R / 2) (ε / (4 * B.K)) * (4 * B.K) := by ring
        linarith
      linarith
    have hO_int : Metric.ball (B.Φ z) (t * z 1) ⊆ interior M := by
      by_contra hnot
      obtain ⟨q₀, hq₀O, hq₀_nint⟩ := Set.not_subset.1 hnot
      have hconn : IsPreconnected (Metric.ball (B.Φ z) (t * z 1)) :=
        isPreconnected_ball (B.Φ z) (t * z 1)
      have h1 : (Metric.ball (B.Φ z) (t * z 1) ∩ interior M).Nonempty :=
        ⟨B.Φ z, Metric.mem_ball_self (mul_pos ht0 hz1), B.inside z hzR hz1⟩
      have h2 : (Metric.ball (B.Φ z) (t * z 1) ∩ (interior M)ᶜ).Nonempty :=
        ⟨q₀, hq₀O, hq₀_nint⟩
      obtain ⟨p, hpO, hp_cl, hp_nint⟩ :=
        exists_frontier_of_isPreconnected hconn isOpen_interior h1 h2
      have hpM : p ∈ M := closure_minimal interior_subset hM.isCompact.isClosed hp_cl
      have hp_img : p ∈ B.Φ '' (halfBox (B.R / 2)) := hε_sub ⟨hO_ball hpO, hpM⟩
      obtain ⟨w, hw_half, hΦw⟩ := hp_img
      have hwR : w ∈ halfBox B.R := mem_halfBox_mono hR2_le hw_half
      have hw1_zero : w 1 = 0 := by
        rcases lt_or_eq_of_le hw_half.2 with hw1_pos | hw1_eq
        · exact False.elim (hp_nint (hΦw ▸ B.inside w hwR hw1_pos))
        · exact hw1_eq.symm
      have hz1_le : z 1 ≤ ‖z - w‖ := by
        have h1 : |z 1 - w 1| ≤ ‖z - w‖ := by
          simpa [Pi.sub_apply] using abs_coord_le_norm (z - w) 1
        rw [hw1_zero, sub_zero, abs_of_pos hz1] at h1
        exact h1
      have hbilip : ‖z - w‖ ≤ B.K * dist (B.Φ z) (B.Φ w) := (B.bilip z hzR w hwR).2
      have hdist_lt : dist (B.Φ z) (B.Φ w) < t * z 1 := by
        rw [hΦw, dist_comm]
        exact Metric.mem_ball.1 hpO
      have hKdist : B.K * dist (B.Φ z) (B.Φ w) < B.K * (t * z 1) :=
        mul_lt_mul_of_pos_left hdist_lt hK_pos
      have hKt_z1 : B.K * (t * z 1) ≤ z 1 / 2 := by
        have h1 : B.K * (t * z 1) = (B.K * t) * z 1 := by ring
        have h2 : (B.K * t) * z 1 ≤ (1 / 2) * z 1 :=
          mul_le_mul_of_nonneg_right hKt (le_of_lt hz1)
        linarith
      linarith
    refine ⟨hO_int, ?_⟩
    intro q hqO
    have hq_int : q ∈ interior M := hO_int hqO
    have hqM : q ∈ M := interior_subset hq_int
    obtain ⟨w, hw_half, hΦw⟩ := hε_sub ⟨hO_ball hqO, hqM⟩
    have hwR : w ∈ halfBox B.R := mem_halfBox_mono hR2_le hw_half
    have hw1_pos : 0 < w 1 := by
      rcases lt_or_eq_of_le hw_half.2 with hpos | heq
      · exact hpos
      · have hfr : B.Φ w ∈ frontier M := B.onBoundary w hwR heq.symm
        rw [hΦw] at hfr
        exact False.elim (hfr.2 hq_int)
    have hnorm_wz : ‖w - z‖ ≤ B.K * (t * z 1) := by
      have h1 : ‖w - z‖ ≤ B.K * dist (B.Φ w) (B.Φ z) := (B.bilip w hwR z hzR).2
      have h2 : dist (B.Φ w) (B.Φ z) ≤ t * z 1 := by
        rw [hΦw]
        exact le_of_lt (Metric.mem_ball.1 hqO)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos))
    exact ⟨w, ⟨hwR, hw1_pos, hnorm_wz⟩, hΦw⟩

end YauNodal.Surface
