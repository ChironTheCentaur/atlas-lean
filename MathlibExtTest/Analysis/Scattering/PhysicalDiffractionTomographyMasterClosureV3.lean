/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3

open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3.physical_diffraction_tomography_master_closure_v3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_master_closure_v3

end MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3
