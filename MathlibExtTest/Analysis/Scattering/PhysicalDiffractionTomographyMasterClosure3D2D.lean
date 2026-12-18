/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosure3D2D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosure3D2D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosure3D2D

open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosure3D2D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosure3D2D.physical_diffraction_tomography_master_closure_3D_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_master_closure_3D_2D

end MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosure3D2D
