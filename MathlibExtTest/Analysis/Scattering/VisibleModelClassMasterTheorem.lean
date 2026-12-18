/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem

/-!
# Master theorem on a visible model class: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem` depends only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.VisibleModelClassMasterTheorem

open MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem

/--
info: 'MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem.multiAngle_totalField_distributional_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_totalField_distributional_pde

/--
info: 'MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem.lt_one_and_lt_half_of_lt_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lt_one_and_lt_half_of_lt_quarter

/--
info: 'MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem.master_theorem_of_visibleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_theorem_of_visibleOn

/--
info: 'MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem.master_theorem_of_fup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_theorem_of_fup

/--
info: 'MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem.master_theorem_of_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_theorem_of_finiteDimensional

end MathlibExtTest.Analysis.Scattering.VisibleModelClassMasterTheorem
