/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D.tendsto_riemDist_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_riemDist_ray

/--
info: 'MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D.quadF_eq_of_riemDist_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadF_eq_of_riemDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D.faceTangential_eq_of_riemDist_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceTangential_eq_of_riemDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D.faceTangential_eq_of_riemDist_eq_cometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceTangential_eq_of_riemDist_eq_cometric
