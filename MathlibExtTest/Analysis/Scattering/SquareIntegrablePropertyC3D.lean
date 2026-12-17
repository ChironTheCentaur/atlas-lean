/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.SquareIntegrablePropertyC3D

open MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D.ae_norm_cgoWaveR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_cgoWaveR_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D.cgoProductPairingL2_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoProductPairingL2_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D.exists_supportedL2_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_supportedL2_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D.integral_mul_cgoWaves_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cgoWaves_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D.physical_planeWave_uniqueness_3D_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_planeWave_uniqueness_3D_L2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D.planeWave_farField_uniqueness_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_L2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D.planeWave_farField_uniqueness_of_passive_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_of_passive_L2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D.rammPropertyCL2_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rammPropertyCL2_holds

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D.supportedL2_eq_zero_of_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supportedL2_eq_zero_of_indicator

end MathlibExtTest.Analysis.Scattering.SquareIntegrablePropertyC3D
