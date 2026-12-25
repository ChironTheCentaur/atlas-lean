/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzCGOGradientForm3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzCGOGradientForm3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzCGOGradientForm3D

open MathlibExt.Analysis.Scattering.HelmholtzCGOGradientForm3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOGradientForm3D.integrable_cgoWaveR_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cgoWaveR_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOGradientForm3D.cgoWaveR_gradientForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoWaveR_gradientForm

end MathlibExtTest.Analysis.Scattering.HelmholtzCGOGradientForm3D
