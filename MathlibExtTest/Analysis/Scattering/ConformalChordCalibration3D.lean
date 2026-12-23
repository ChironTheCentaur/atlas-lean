/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalChordCalibration3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.sub_le_riemCurveLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_le_riemCurveLen

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.chordsMinimize_of_calibrated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordsMinimize_of_calibrated

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.flat_flow_snd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_flow_snd

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.flat_chord_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_chord_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.chordsMinimize_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordsMinimize_flat

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_flat_3D'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_flat_3D'
