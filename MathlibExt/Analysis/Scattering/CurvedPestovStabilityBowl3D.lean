/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStability3D
public import MathlibExt.Analysis.Scattering.CurvedTomographyVolumeRigidity3D

/-!
# Stability of the tensor ray transform on the bowl metric (AH104, rung 1)

`exists_tensor_stability` for `g₀ = e^{2ε|x|²}δ` on `ball 0 ρ`, `0 ≤ ε`, `4ερ² ≤ 1`, `ρ ≤ R`. For
`ε > 0` this metric has negative curvature. Every hypothesis on the metric is proved.

## Main results
* `exists_tensor_stability_bowl`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStability3D

open MeasureTheory Set Filter _root_.Topology Metric
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D (bowlFactor contDiff_bowlFactor
  fderiv_bowlFactor)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (contDiff_ballDefining
  ball_eq_ballDefining convexFoliation_ball)
open MathlibExt.Analysis.Scattering.CurvedTomographyVolumeRigidity3D (curvForm_bowl_nonpos
  strictlyConvexOver_bowl)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv)

noncomputable section

local notation "E3" => CurvedPestovTensorTomography3D.Ed 3

/-- The stability estimate on a ball in the bowl metric `e^{2ε|x|²}δ`. -/
theorem exists_tensor_stability_bowl {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ}
    (hρ : 0 < ρ) (hερ : 4 * ε * ρ ^ 2 ≤ 1) (hρR : ρ ≤ R) {K : Set E3} (hKc : IsCompact K)
    (hKρ : K ⊆ ball 0 ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
        ∫ x in ball (0 : E3) ρ, Real.exp (-(ε * ‖x‖ ^ 2)) *
            ∑ i, ∑ j, (f i j x - symDeriv (bowlFactor ε) W i j x) ^ 2 ≤
          C * ∫ x in ball (0 : E3) ρ, ∫ s,
            (rayTensor (contDiff_bowlFactor ε) hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor (contDiff_bowlFactor ε) hR f x) (s : E3)‖ ^ 2) ∂sphMeas :=
  exists_tensor_stability (contDiff_bowlFactor ε) hR (curvForm_bowl_nonpos hε)
    (contDiff_ballDefining ρ)
    (convexFoliation_ball (contDiff_bowlFactor ε) hR ρ fun x _ => by
      rw [fderiv_bowlFactor, real_inner_self_eq_norm_sq]; positivity)
    (ball_eq_ballDefining hρ) (convex_ball 0 ρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_bowl hR hε hερ hρR) hKc hKρ

end

end MathlibExt.Analysis.Scattering.CurvedPestovStability3D
