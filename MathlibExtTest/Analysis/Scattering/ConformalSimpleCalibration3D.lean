/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalSimpleCalibration3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isOpen_polarDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_polarDomain

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.polarCalib_contDiffAt_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarCalib_contDiffAt_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.exists_calibration_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_calibration_of_simple

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.chordsCalibrated_of_isSimpleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordsCalibrated_of_isSimpleOn

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_rigidity_3D_simpleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_rigidity_3D_simpleOn

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_flat_3D_simpleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_flat_3D_simpleOn

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.volume_eq_of_boundary_distances_simpleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_eq_of_boundary_distances_simpleOn
