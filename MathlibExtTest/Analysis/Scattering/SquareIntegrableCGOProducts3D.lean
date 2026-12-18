/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.SquareIntegrableCGOProducts3D

open MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D.exists_norm_cgoRemainderL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_norm_cgoRemainderL2_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D.norm_torusPairing_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_torusPairing_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D.tendsto_cgoProductPairingL2_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cgoProductPairingL2_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D.fourier_ae_eq_L2_R3'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_ae_eq_L2_R3'

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D.integrable_indicator_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_indicator_L2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D.indicator_ae_eq_zero_of_cgoProductsL2_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_ae_eq_zero_of_cgoProductsL2_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D.indicator_ae_eq_of_cgoProductsL2_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_ae_eq_of_cgoProductsL2_orthogonal

end MathlibExtTest.Analysis.Scattering.SquareIntegrableCGOProducts3D
