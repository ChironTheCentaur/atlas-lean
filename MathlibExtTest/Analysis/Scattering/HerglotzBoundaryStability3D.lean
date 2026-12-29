/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HerglotzBoundaryStability3D

set_option autoImplicit false

open Set Real MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.HerglotzBoundaryStability3D

/-! Test twin of `HerglotzBoundaryStability3D`: the 3D statement re-applied, and its axioms. -/

example {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ M δ L : ℝ} (hR : 0 < R)
    (h₁ : IsSimpleHerglotzRadial n₁ R) (h₂ : IsSimpleHerglotzRadial n₂ R)
    (hP : rho n₁ R = rho n₂ R) (hM : 0 < M) (hδ : 0 < δ) (hsmall : 16 * δ < M * π ^ 2)
    (hL₁ : ∀ q ∈ Ioo 0 (rho n₁ R), ∀ q' ∈ Ioo 0 (rho n₁ R),
      |q - q'| ≤ M * |rayAngle n₁ R q - rayAngle n₁ R q'|)
    (hL₂ : ∀ q ∈ Ioo 0 (rho n₂ R), ∀ q' ∈ Ioo 0 (rho n₂ R),
      |q - q'| ≤ M * |rayAngle n₂ R q - rayAngle n₂ R q'|)
    (hdist : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = R → ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = R →
      |radialBdryDist n₁ R x y - radialBdryDist n₂ R x y| ≤ δ)
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |rho n₂ x - rho n₂ y| ≤ L * |x - y|) :
    |n₁ r₁ - n₂ r₁| ≤ L * R * √(2 * (2 * √(M * δ)) / rho n₁ r₁) / r₁ :=
  abs_index_sub_le_of_radialBdryDist hR h₁ h₂ hP hM hδ hsmall hL₁ hL₂ hdist hr₁ hr₂ hs hL0 hL

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBoundaryStability3D.abs_log_le_of_radialBdryDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_log_le_of_radialBdryDist

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBoundaryStability3D.abs_index_sub_le_of_radialBdryDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_index_sub_le_of_radialBdryDist
