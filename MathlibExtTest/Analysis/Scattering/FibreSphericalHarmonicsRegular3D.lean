/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsRegular3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.modeRegular_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeRegular_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.pestovAdmissible_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestovAdmissible_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.contDiff_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.contDiff_sphCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_sphCoef
