/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsDegree3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.modeDegree_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeDegree_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.evalE_scalePoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalE_scalePoly

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.totalDegree_scalePoly_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalDegree_scalePoly_le
