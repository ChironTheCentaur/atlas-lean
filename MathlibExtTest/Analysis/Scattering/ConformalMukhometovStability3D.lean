/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.santalo_le_of_pointwise_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santalo_le_of_pointwise_add

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.chord_le_add_of_dist_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_le_add_of_dist_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.volume_le_cross_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_le_cross_add

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.cross_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_sum_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.santaloMeasure_univ_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloMeasure_univ_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_simple

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D_simple_L3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_simple_L3
