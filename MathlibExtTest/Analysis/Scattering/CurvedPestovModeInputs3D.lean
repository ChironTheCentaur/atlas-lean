/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeInputs3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/-- The H3 → E1 statement, pinned. -/
example {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 3 μ) (Ω : Set (Ed 3)) : ModeEstimateInputs μ fibreProj Ω :=
  modeEstimateInputs_fibreProj hμ Ω

/-- `ModeEstimate` for `fibreProj`, pinned. -/
example {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 3 μ) {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) : ModeEstimate μ fibreProj Ω :=
  modeEstimate_fibreProj hμ hΩo hΩc

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.modeEstimateInputs_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeEstimateInputs_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.modeEstimate_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeEstimate_fibreProj
