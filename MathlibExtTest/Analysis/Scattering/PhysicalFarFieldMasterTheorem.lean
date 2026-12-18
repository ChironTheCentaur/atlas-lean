/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.PhysicalFarFieldMasterTheorem

/-!
# Physical far-field master theorem: API checks

Every theorem of `PhysicalFarFieldMasterTheorem` uses only the standard axioms.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.PhysicalFarFieldMasterTheorem

open MathlibExt.Analysis.Scattering.PhysicalFarFieldMasterTheorem

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldMasterTheorem.physical_master_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_master_theorem

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_master_theorem_with_2D_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_master_theorem_with_2D_bounded

end MathlibExtTest.Analysis.Scattering.PhysicalFarFieldMasterTheorem
