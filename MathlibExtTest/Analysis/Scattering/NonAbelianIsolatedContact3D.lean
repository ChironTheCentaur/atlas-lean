/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D.fderiv_metricExp_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_metricExp_radial

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D.fderiv_metricExp_tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_metricExp_tangential

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D.vertSubspace_sup_eq_ker_ham' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertSubspace_sup_eq_ker_ham

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D.flowInvariant_nondegenerate_at_most_one_bad_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flowInvariant_nondegenerate_at_most_one_bad_time

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D.exists_open_cone_sublevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_open_cone_sublevel

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D.naIsolatedContact_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naIsolatedContact_of_simple
