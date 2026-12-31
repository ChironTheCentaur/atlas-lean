/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.IsometryJets3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.IsometryJets3D`

Axiom guards: each headline theorem depends on exactly the standard axioms.
-/

open MathlibExt.Analysis.Scattering.IsometryJets3D

/--
info: 'MathlibExt.Analysis.Scattering.IsometryJets3D.isometry_fderiv2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isometry_fderiv2

/--
info: 'MathlibExt.Analysis.Scattering.IsometryJets3D.isometry_fderiv2_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isometry_fderiv2_polar

/--
info: 'MathlibExt.Analysis.Scattering.IsometryJets3D.isometry_norm_fderiv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isometry_norm_fderiv_le

/--
info: 'MathlibExt.Analysis.Scattering.IsometryJets3D.isometry_norm_fderiv2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isometry_norm_fderiv2_le

/--
info: 'MathlibExt.Analysis.Scattering.IsometryJets3D.isometry_fderiv2_bil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isometry_fderiv2_bil

/--
info: 'MathlibExt.Analysis.Scattering.IsometryJets3D.contDiffOn_christoffelBil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_christoffelBil

/--
info: 'MathlibExt.Analysis.Scattering.IsometryJets3D.continuousOn_christoffelBil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_christoffelBil
