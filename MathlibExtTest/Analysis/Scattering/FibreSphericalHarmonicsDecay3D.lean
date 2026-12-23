/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsDecay3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/-- The H4b statement, pinned. -/
example {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set (Ed 3)) : ModeDecay μ fibreProj Ω :=
  modeDecay_fibreProj hμ Ω

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.modeDecay_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeDecay_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sum_vEnergy_fibreProj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_vEnergy_fibreProj_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.divV_vgrad_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divV_vgrad_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.vEnergy_eq_neg_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vEnergy_eq_neg_integral

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.dd_ex_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dd_ex_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sum_integral_weight_fibreProj_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_integral_weight_fibreProj_sq_le
