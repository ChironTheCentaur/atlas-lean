/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D`

Axiom guards on the checks (`of_shell` for both data, and `localAtt_zero`: `LocalAttStatement` at
zero attenuation, and `localW_id`: `LocalWStatement` at `W = id`, give `local_injective`'s
conclusion).
-/

open MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D.LocalWShellXRayVanishes.of_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LocalWShellXRayVanishes.of_shell

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D.LocalAttShellXRayVanishes.of_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LocalAttShellXRayVanishes.of_shell

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D.localAttShellXRayVanishes_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms localAttShellXRayVanishes_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D.localAtt_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms localAtt_zero


/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D.localW_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms localW_id
