/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND

/-!
# Axiom-Hygiene Tests for `ForwardFieldExistencePassiveL23DND`

Verifies that every theorem of the DT closure link-1 `L²`-contrast module
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ForwardFieldExistencePassiveL23DND

open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND.eq_zero_of_homogeneous_of_farField_eq_zero_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_homogeneous_of_farField_eq_zero_L2

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND.eq_zero_of_homogeneous_of_passive_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_homogeneous_of_passive_L2

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtzVolumeBilin_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtz3DSystem_G_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtz3DSystem_G_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND.existsUnique_lippmannSchwinger_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_lippmannSchwinger_of_passive

end MathlibExtTest.Analysis.Scattering.ForwardFieldExistencePassiveL23DND
