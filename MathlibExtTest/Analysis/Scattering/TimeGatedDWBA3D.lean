/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

import MathlibExt.Analysis.Scattering.TimeGatedDWBA3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TimeGatedDWBA3D`

Axiom hygiene checks: every public theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.TimeGatedDWBA3D

open MathlibExt.Analysis.Scattering.TimeGatedDWBA3D

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedDWBA3D.norm_gatedOutput_le_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gatedOutput_le_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedDWBA3D.gatedOutput_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gatedOutput_sub

/--
info: 'MathlibExt.Analysis.Scattering.TimeGatedDWBA3D.gated_dwba_remainder_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gated_dwba_remainder_le

end MathlibExtTest.Analysis.Scattering.TimeGatedDWBA3D
