/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D

open MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D

/--
info: 'MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D.exists_exposed_point_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_exposed_point_mem

/--
info: 'MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D.isakov_eq_of_regular_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isakov_eq_of_regular_mem

/--
info: 'MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D.exists_singular_solution_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_singular_solution_zero

/--
info: 'MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D.isakov_not_exposed_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isakov_not_exposed_patch
