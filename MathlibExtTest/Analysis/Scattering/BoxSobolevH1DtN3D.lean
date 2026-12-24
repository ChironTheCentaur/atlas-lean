/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

/--
info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10_poincare_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h10_poincare_ineq

/--
info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.exists_unique_weakAnisoDirichletLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_weakAnisoDirichletLift

/--
info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.corner_trace_dirichlet_solvable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms corner_trace_dirichlet_solvable

/--
info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weak_aniso_alessandrini_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_aniso_alessandrini_H1

/--
info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.hasEqualWeakH1AnisoDtN_pushforward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasEqualWeakH1AnisoDtN_pushforward

/--
info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.aniso_bilinear_perturbation_bound_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_bilinear_perturbation_bound_H1

/--
info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.box_sobolev_h1_dtn_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_sobolev_h1_dtn_3D_capstone
