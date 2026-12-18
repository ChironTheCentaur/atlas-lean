/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.SquareIntegrableRungeDual3D

open MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D.exists_integral_mul_cgoWaveR_cgoRemainderL2_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_integral_mul_cgoWaveR_cgoRemainderL2_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D.integral_kernel_mul_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_kernel_mul_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D.integral_mul_cgoWaveR_eq_zero_of_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cgoWaveR_eq_zero_of_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D.integral_mul_eq_zero_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_eq_zero_of_split

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D.integral_transposeH_mul_cgoPlaneWave_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_transposeH_mul_cgoPlaneWave_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D.integral_transposeH_mul_cgoTail_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_transposeH_mul_cgoTail_eq

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D.integral_transposeH_mul_tail_eq_of_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_transposeH_mul_tail_eq_of_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D.kernel_mul_fixedPoint_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_mul_fixedPoint_ae

end MathlibExtTest.Analysis.Scattering.SquareIntegrableRungeDual3D
