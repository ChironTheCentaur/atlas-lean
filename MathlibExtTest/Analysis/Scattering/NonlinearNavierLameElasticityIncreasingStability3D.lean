/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticityIncreasingStability3D

open MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticity3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticity3D.nonlinear_navier_lame_propagating_increasing_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_navier_lame_propagating_increasing_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticity3D.nonlinear_navier_lame_evanescent_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_navier_lame_evanescent_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticity3D.nonlinear_navier_lame_hybrid_increasing_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_navier_lame_hybrid_increasing_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticity3D.nonlinear_navier_lame_simultaneous_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_navier_lame_simultaneous_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticity3D.concrete_poisson_solid_nonlinear_navier_lame_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_poisson_solid_nonlinear_navier_lame_witness_3D
