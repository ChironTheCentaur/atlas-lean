/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy`

Axiom hygiene checks for the noisy-stability capstone (clause 6).
-/

namespace MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy

open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy.noisyPlaneWaveStability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyPlaneWaveStability

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy.physical_diffraction_tomography_3D_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_3D_noisy

end MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy
