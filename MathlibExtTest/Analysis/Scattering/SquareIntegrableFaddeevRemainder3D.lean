/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D

open MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.stronglyMeasurable_torusContrastL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_torusContrastL2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.memLp_torusContrastL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_torusContrastL2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.norm_torusSourceFunL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_torusSourceFunL2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.memLp_torusSourceFunL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_torusSourceFunL2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.norm_torusSourceL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_torusSourceL2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.exists_tsum_sq_norm_inv_faddeevEigG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tsum_sq_norm_inv_faddeevEigG_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.resolventBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolventBound_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.synthL1_eq_faddeevTorusOpG_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms synthL1_eq_faddeevTorusOpG_iff

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.exists_cgoRemainderL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cgoRemainderL2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.quasiMeasurePreserving_torusToBox'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quasiMeasurePreserving_torusToBox'

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.torusContrastL2_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms torusContrastL2_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D.synthL1_eq_cgoRemainderG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms synthL1_eq_cgoRemainderG

end MathlibExtTest.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D
