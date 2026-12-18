/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D`

Axiom hygiene checks for hypothesis-free plane-wave inverse scattering uniqueness for passive
bounded contrasts in 3D.
-/

namespace MathlibExtTest.Analysis.Scattering.PlaneWaveUniquenessPassive3D

open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D.ae_lInfToSupportedL2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_lInfToSupportedL2_eq

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D.isUnit_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D.rammPropertyC_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rammPropertyC_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D.planeWave_farField_uniqueness_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D.planeWave_farField_determines_cgo_data_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_determines_cgo_data_of_passive

end MathlibExtTest.Analysis.Scattering.PlaneWaveUniquenessPassive3D
