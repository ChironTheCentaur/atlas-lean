/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricExitTime3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_flip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hamFlow_flip

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamExitTime_mem_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hamExitTime_mem_frontier

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.exists_backward_entry_ham' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_backward_entry_ham

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow_flat_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricFlow_flat_band

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isNonTrappingBandH_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNonTrappingBandH_flat
