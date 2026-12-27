/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzCGOWeakGradient3D

open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D.integral_mul_fderiv_of_eig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_fderiv_of_eig

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D.integral_mul_eq_of_fourierCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_eq_of_fourierCoeff

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D.integral_halfPhase_comp_mul_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_halfPhase_comp_mul_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D.cgoWaveR_weakDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoWaveR_weakDeriv

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D.memLp_cgoWaveRDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_cgoWaveRDeriv

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D.cgoRemainderG_eq_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoRemainderG_eq_resolvent

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D.mFourierCoeff_cgoGradField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mFourierCoeff_cgoGradField

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D.norm_cgoGradField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoGradField_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D.cgoWaveR_hasWeakDeriv_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoWaveR_hasWeakDeriv_box

end MathlibExtTest.Analysis.Scattering.HelmholtzCGOWeakGradient3D
