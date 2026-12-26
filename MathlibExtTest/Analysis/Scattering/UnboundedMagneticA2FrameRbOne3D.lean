/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2FrameRbOne3D

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D (isUnitCR_rotFrameZ)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA2FrameRbOne3D`. -/

example (P₁ P₂ : MagPot) (θ : 𝓢(R3, ℂ)) (ψ : R3 → ℂ) (N τ : ℝ) (U : Rot)
    (r SA M K : ℝ) : ¬ HabA2Frame P₁ P₂ θ ψ N τ U r SA M K 1 :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA2FrameRbOne3D.not_habA2Frame_one P₁ P₂ θ ψ N τ U r SA M K

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2FrameRbOne3D.not_habA2Frame_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA2FrameRbOne3D.not_habA2Frame_one
