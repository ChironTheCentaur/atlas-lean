/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityWitness3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D_simpleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_simpleOn

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D_noConjugatePoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_noConjugatePoints

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D_curved_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_curved_ball

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D_bowl_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_bowl_pair

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.exists_dist_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_dist_bound

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D_flat_vs_bowl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_flat_vs_bowl
