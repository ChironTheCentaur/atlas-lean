/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchCoordJoint3D
public import MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D

/-!
# Derivative sizes of the true launch coordinates on the near-axis cone
(rung K2B-4c, step 3, item 5, region A, second part)

On the cone the joint comparisons of `joint_coord_cmps` are not available (they need
`δ ≤ s/2`), but the TRUE launch coordinates still have derivatives of polynomial size: the joint
derivative of the true launch is bounded everywhere on the box by `L + δ′`
(`joint_coord_bounds`), and `s = cylS`, `λ = cylL` are differentiable off the axis with
`‖ds‖ ≤ 1`, `‖dλ‖ ≤ (1 + |λ|)/s` (`norm_sD_le`, `norm_lD_le`).

* `norm_jUv'_le`: `‖U′‖ ≤ L + δ′` at `(Z, Δ)`.
* `cone_s_deriv`, `cone_lam_deriv`: `s(U(·))` and `λ(U(·))` have joint derivatives of size
  `L + δ′` and `(1 + |λ|)/s · (L + δ′)`; on the cone `1/s = |λ|/|U₀|`, so both are polynomial in
  `λ` and `1/|Δ|`, and the Gaussian of the weight pays them (`LaunchConeDeriv3D`).

What this does NOT do: the derivative sizes of the directions, the bend `κ` (own coefficients
depend on `Z`), the weight, the density and the tensors on the cone.
-/

@[expose] public section

noncomputable section

open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (BoxHyp)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jUv' hasFDerivAt_jUv
  joint_coord_bounds)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (sD lD hasFDerivAt_cylS hasFDerivAt_cylL
  norm_sD_le norm_lD_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchConeCoord3D

variable {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}

/-- The joint derivative of the true launch is bounded on the whole box. -/
theorem norm_jUv'_le (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃)
    (hG0 : ∀ k : E3, fderiv ℝ ψ (boxMapA a t c Z, boxMapA a t c Z) (k, k) = 0)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (boxMapA a t c Z, boxMapA a t c Z) (k, k)
      ((0 : E3), v) = 0) :
    ‖jUv' ψ c a t (Z, Δ)‖ ≤
      (1 + 2 * (|ownA₁ a ψ (boxMapA a t c Z)| + 2 * |ownB a ψ (boxMapA a t c Z)| +
          |ownA₂ a ψ (boxMapA a t c Z)|) * ‖Δ‖ + M₃ / (2 * a) * t * ‖Δ‖ ^ 2) +
        (t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2) + 3 / 2 * (M₃ / a) * t * ‖Δ‖ ^ 2) := by
  obtain ⟨-, h2, h3⟩ := joint_coord_bounds (c := c) h hG0 hG1
  have := norm_le_insert' (jUv' ψ c a t (Z, Δ))
    (MathlibExt.Analysis.Scattering.LaunchCoordJoint3D.jVv' ψ c a t (Z, Δ))
  linarith

/-- **`s` of the true launch on the cone:** derivative size `L + δ′`. -/
theorem cone_s_deriv (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃) {Lu : ℝ}
    (hLu : ‖jUv' ψ c a t (Z, Δ)‖ ≤ Lu) (hs : 0 < cylS (jUv ψ c a t (Z, Δ))) :
    HasFDerivAt (fun y => cylS (jUv ψ c a t y))
        ((sD (jUv ψ c a t (Z, Δ))).comp (jUv' ψ c a t (Z, Δ))) (Z, Δ) ∧
      ‖(sD (jUv ψ c a t (Z, Δ))).comp (jUv' ψ c a t (Z, Δ))‖ ≤ Lu := by
  refine ⟨(hasFDerivAt_cylS hs).comp (Z, Δ) (hasFDerivAt_jUv (p := (Z, Δ)) h.differentiableAt),
    ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := norm_sD_le hs
  have h0 : 0 ≤ ‖jUv' ψ c a t (Z, Δ)‖ := norm_nonneg _
  nlinarith [norm_nonneg (sD (jUv ψ c a t (Z, Δ)))]

/-- **`λ` of the true launch on the cone:** derivative size `(1 + |λ|)/s · (L + δ′)`. -/
theorem cone_lam_deriv (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃) {Lu : ℝ}
    (hLu : ‖jUv' ψ c a t (Z, Δ)‖ ≤ Lu) (hs : 0 < cylS (jUv ψ c a t (Z, Δ))) :
    HasFDerivAt (fun y => cylL (jUv ψ c a t y))
        ((lD (jUv ψ c a t (Z, Δ))).comp (jUv' ψ c a t (Z, Δ))) (Z, Δ) ∧
      ‖(lD (jUv ψ c a t (Z, Δ))).comp (jUv' ψ c a t (Z, Δ))‖ ≤
        (1 + |cylL (jUv ψ c a t (Z, Δ))|) / cylS (jUv ψ c a t (Z, Δ)) * Lu := by
  refine ⟨(hasFDerivAt_cylL hs).comp (Z, Δ) (hasFDerivAt_jUv (p := (Z, Δ)) h.differentiableAt),
    ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul (norm_lD_le hs) hLu (norm_nonneg _) (by positivity)

end MathlibExt.Analysis.Scattering.LaunchConeCoord3D
