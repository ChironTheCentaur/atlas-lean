/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatWired3D
public import MathlibExt.Analysis.Scattering.NearFlatSimpleCube3D

/-!
# Local boundary rigidity of the flat cube: simplicity wired in (AH104 / BR1, rung 2d-6)

STATUS: PARTIAL. `LocalBoundaryRigidityFlatWired3D.local_boundary_rigidity_flat_cube_of_small`
assumed the simplicity bundle `SimpleCubeHyps` for `g`. The simplicity thread's
`NearFlatSimpleCube3D.simpleCubeHyps_of_noConjugatePoints` derives it from `C¹`-closeness and the
absence of conjugate points on `Q_{2L}`. Here `δ` is shrunk so that its smallness conditions hold,
and the capstone `local_boundary_rigidity_flat_cube_of_noConj` asks of `g` only "no conjugate points
on `Q_{2L}`" (`MetricNoConjugatePointsOn`), besides the named smallness estimate
`GaugeSmallnessFlatCube`.

Burago–Ivanov (2010) proved boundary rigidity near the flat metric on paper, in a stronger form;
this is a formal proof of a local special case.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatNoConj3D

open Real Metric Set Filter
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D (GaugeSmallnessFlatCube)

local notation "E3" => Ed 3

/-- **Local boundary rigidity of the flat cube, simplicity reduced to no conjugate points**
(AH104 / BR1, rung 2d-6, PARTIAL). As `local_boundary_rigidity_flat_cube_of_small`, with
`SimpleCubeHyps` replaced by: `g` has no conjugate points on the cube `Q_{2L}`. The remaining
named input is the smallness estimate `GaugeSmallnessFlatCube`. -/
theorem local_boundary_rigidity_flat_cube_of_noConj {L r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρL : ρ < L / 2) (hLR : 6 * L ≤ R)
    (hsmall : GaugeSmallnessFlatCube L hR (closedBall 0 r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = ContinuousLinearMap.id ℝ E3) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      MetricNoConjugatePointsOn hG hR (openCube 3 (2 * L)) →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g p p' =
          riemDist (closure (openCube 3 L)) (flatMetric 3) p p') →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = 1 := by
  have hL : 0 < L := by linarith
  obtain ⟨δ₀, hδ₀, hmain⟩ :=
    LocalBoundaryRigidityFlatWired3D.local_boundary_rigidity_flat_cube_of_small hR hr hrρ hρL hLR
      hsmall
  have h3L : 0 < Real.sqrt 3 * L := mul_pos (Real.sqrt_pos.2 (by norm_num)) hL
  set δ := min δ₀ (min (1 / 2) (1 / (2 * (Real.sqrt 3 * L)))) with hδdef
  have hδ0 : 0 < δ := lt_min hδ₀ (lt_min (by norm_num) (by positivity))
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδh : δ ≤ 1 / 2 := (min_le_right δ₀ _).trans (min_le_left _ _)
  have hδL : δ * (Real.sqrt 3 * L) ≤ 1 / 2 := by
    have h : δ ≤ 1 / (2 * (Real.sqrt 3 * L)) :=
      (min_le_right δ₀ _).trans (min_le_right (1 / 2 : ℝ) (1 / (2 * (Real.sqrt 3 * L))))
    have : δ * (Real.sqrt 3 * L) ≤ 1 / (2 * (Real.sqrt 3 * L)) * (Real.sqrt 3 * L) :=
      mul_le_mul_of_nonneg_right h h3L.le
    rw [div_mul_eq_mul_div, one_mul, div_mul_cancel_right₀ h3L.ne'] at this
    linarith
  refine ⟨δ, hδ0, fun G hG gL g hgG hlink hsym hsm hGK hGδ hconj hdist => ?_⟩
  have hGδ₀ : ∀ k : ℕ, k ≤ 18 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ₀ :=
    fun k hk x => (hGδ k hk x).trans hδδ₀
  have hG2 : ∀ k : ℕ, k ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ :=
    fun k hk x => hGδ k (hk.trans (by norm_num)) x
  have hgc : Continuous g :=
    continuous_pi fun k => continuous_pi fun l => (hsm k l 0).continuous
  have hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp := fun x v => by
    rw [← hlink, ← ContinuousLinearMap.comp_apply, hgG]; rfl
  have hKQ : closedBall (0 : E3) r ⊆ openCube 3 L :=
    RayLowerBoundFlat3D.closedBall_subset_openCube (hrρ.trans hρL)
  have hS := NearFlatSimpleCube3D.simpleCubeHyps_of_noConjugatePoints hG hR hL hLR hgc hg
    isClosed_closedBall hKQ hGK (NearFlatSimpleCube3D.norm_sub_id_le_of_iteratedFDeriv hG2)
    (NearFlatSimpleCube3D.norm_fderiv_le_of_iteratedFDeriv hG2) hδh hδL hconj
  exact hmain G hG gL g hgG hlink hsym hsm hGK hGδ₀ hS hdist

end MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatNoConj3D
