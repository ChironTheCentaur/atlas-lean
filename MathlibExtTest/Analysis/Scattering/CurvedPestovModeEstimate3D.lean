/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeEstimate3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integrable_pestovMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_pestovMode

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integrable_weighted_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_weighted_mul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.mode_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_estimate

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.modeEstimate_of_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeEstimate_of_inputs
