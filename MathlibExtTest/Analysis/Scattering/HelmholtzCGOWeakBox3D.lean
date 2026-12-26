/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzCGOWeakBox3D

open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D.integral_cgoPlaneWave_mul_helmholtz_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cgoPlaneWave_mul_helmholtz_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D.cgoWaveR_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoWaveR_distributional

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D.integrable_cgoWaveR_mul_potential_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cgoWaveR_mul_potential_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D.cgoWaveR_distributional_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoWaveR_distributional_potential

end MathlibExtTest.Analysis.Scattering.HelmholtzCGOWeakBox3D
