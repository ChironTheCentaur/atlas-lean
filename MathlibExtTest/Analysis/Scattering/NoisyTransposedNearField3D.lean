/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D`

Axiom hygiene checks for the transposed volume potential under noisy orthogonality (noisy dual
Runge, step R3a).
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyTransposedNearField3D

open MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D.farField_transposeH_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_transposeH_eq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D.integrable_transposeSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_transposeSource

/--
info: 'MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D.transposeSource_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transposeSource_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D.helmholtzVolumeRaw_transposeH_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_transposeH_eq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D.integral_transposeSource_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_transposeSource_mul_exp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D.norm_helmholtzVolumeRaw_transposeH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeRaw_transposeH_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D.norm_fderiv_helmholtzVolumeRaw_transposeH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_helmholtzVolumeRaw_transposeH_le

end MathlibExtTest.Analysis.Scattering.NoisyTransposedNearField3D
