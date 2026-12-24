/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PatchRungeApprox3D

open MathlibExt.Analysis.Scattering.PatchRungeApprox3D

/--
info: 'MathlibExt.Analysis.Scattering.PatchRungeApprox3D.patchRungeApprox_across' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms patchRungeApprox_across

/--
info: 'MathlibExt.Analysis.Scattering.PatchRungeApprox3D.patchRungeApprox_of_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms patchRungeApprox_of_one

/--
info: 'MathlibExt.Analysis.Scattering.PatchRungeApprox3D.patchData_upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms patchData_upgrade
