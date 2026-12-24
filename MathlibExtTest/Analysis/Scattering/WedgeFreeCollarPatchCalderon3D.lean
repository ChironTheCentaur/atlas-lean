/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D

open MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D.not_wedgeCore3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_wedgeCore3D

/--
info: 'MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D.vanishesOnWedgeFaces3D_of_vanishesOutsidePatch3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vanishesOnWedgeFaces3D_of_vanishesOutsidePatch3D

/--
info: 'MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D.vanishesOnWedgeFaces3D_of_vanishesOnBdryOutside3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vanishesOnWedgeFaces3D_of_vanishesOnBdryOutside3D

/--
info: 'MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D.h1AnisoBilin_eq_id_of_wedgeFreeCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1AnisoBilin_eq_id_of_wedgeFreeCollar

/--
info: 'MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D.weakAnisoDtNPairingMeas_eq_wedge_right_of_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakAnisoDtNPairingMeas_eq_wedge_right_of_patch

/--
info: 'MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D.wedge_free_collar_patch_dtn_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedge_free_collar_patch_dtn_3D_H1
