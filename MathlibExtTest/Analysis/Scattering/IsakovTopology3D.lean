/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.IsakovTopology3D

open MathlibExt.Analysis.Scattering.IsakovTopology3D

/--
info: 'MathlibExt.Analysis.Scattering.IsakovTopology3D.isOpen_outerComp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_outerComp

/--
info: 'MathlibExt.Analysis.Scattering.IsakovTopology3D.outerComp_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerComp_comm

/--
info: 'MathlibExt.Analysis.Scattering.IsakovTopology3D.exists_exposed_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_exposed_point

/--
info: 'MathlibExt.Analysis.Scattering.IsakovTopology3D.isakov_closure_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_closure_eq

/--
info: 'MathlibExt.Analysis.Scattering.IsakovTopology3D.isakov_eq_of_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_eq_of_regular

/--
info: 'MathlibExt.Analysis.Scattering.IsakovTopology3D.isPreconnected_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPreconnected_shell

/--
info: 'MathlibExt.Analysis.Scattering.IsakovTopology3D.exists_exposed_point_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_exposed_point_ball
