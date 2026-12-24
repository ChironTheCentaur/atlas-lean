/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsEigen3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_gradSq_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_gradSq_harmonic

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_sphGradSq_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sphGradSq_harmonic

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sum_mul_evalE_pderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_mul_evalE_pderiv

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.radial_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_relation

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sphGradSq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphGradSq_eq
