/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarLensLocalisation3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CollarLensLocalisation3D`

Axiom guards: each headline theorem depends on exactly the standard axioms.
-/

open MathlibExt.Analysis.Scattering.CollarLensLocalisation3D

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.entry_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms entry_slope

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.dip_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dip_bound

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.collar_dip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collar_dip

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.geodesicOn_start_inward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesicOn_start_inward

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.geodesicOn_end_outward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesicOn_end_outward

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.geodesicOn_no_interior_touch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesicOn_no_interior_touch

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.geodesicUniqueIn_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesicUniqueIn_shell

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.geodesicContinues_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesicContinues_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.pushesGeodesics_of_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pushesGeodesics_of_local

/--
info: 'MathlibExt.Analysis.Scattering.CollarLensLocalisation3D.collar_lens_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collar_lens_data
