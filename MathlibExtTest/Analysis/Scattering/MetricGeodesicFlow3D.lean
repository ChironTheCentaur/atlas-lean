/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.fderiv_hamField_smul_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_hamField_smul_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_ham' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hamFlow_ham

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_hasDerivAt_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hamFlow_hasDerivAt_field

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_eq_of_hamilton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hamFlow_eq_of_hamilton

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hamFlow_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCoerciveOn_metricHam

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.momGrad_metricHam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms momGrad_metricHam

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow_velocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricFlow_velocity

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow_unitSpeed_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricFlow_unitSpeed_metric

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricFlow_flat

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.posGrad_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms posGrad_conformal

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.toMomentum_conformalGeodesicFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toMomentum_conformalGeodesicFlow
