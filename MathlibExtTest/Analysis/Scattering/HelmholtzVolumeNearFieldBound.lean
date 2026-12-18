/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound`

Axiom hygiene checks for the split near-field bound of a Helmholtz volume potential (far-to-near-field
estimate, step R2c-2a).
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzVolumeNearFieldBound

open MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound.helmholtzBoundRadial_le_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzBoundRadial_le_tail

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound.norm_integral_helmholtzGreen3D_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_helmholtzGreen3D_mul_le

end MathlibExtTest.Analysis.Scattering.HelmholtzVolumeNearFieldBound
