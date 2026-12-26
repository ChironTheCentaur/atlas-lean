/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

import MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D`

Axiom hygiene checks: every public theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.TimeGatedBornKirchhoff3D

open MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.windowProfile_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms windowProfile_eq

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.norm_windowProfile_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_windowProfile_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.norm_windowProfile_zero_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_windowProfile_zero_ge

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.gatedOutput_rangeData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gatedOutput_rangeData

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.norm_gatedOutput_rangeData_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gatedOutput_rangeData_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.leak_opt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leak_opt

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.gatedOutput_rangeData_at_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gatedOutput_rangeData_at_gate

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.rangeData_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rangeData_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.gated_born_shell_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gated_born_shell_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.gated_born_shell_le_opt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gated_born_shell_le_opt

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D.gated_kirchhoff_skin_echo_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gated_kirchhoff_skin_echo_le

end MathlibExtTest.Analysis.Scattering.TimeGatedBornKirchhoff3D
