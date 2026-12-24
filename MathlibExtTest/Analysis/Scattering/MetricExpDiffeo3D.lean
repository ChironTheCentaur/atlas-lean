/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricExpDiffeo3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricExp_eq_lowFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricExp_eq_lowFlow

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiffAt_metricExp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_metricExp_zero

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.fderiv_metricExp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_metricExp_zero

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hasStrictFDerivAt_metricExp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasStrictFDerivAt_metricExp_zero

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.exists_hasStrictFDerivAt_metricExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_hasStrictFDerivAt_metricExp

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.bijOn_metricExp_expDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijOn_metricExp_expDomain

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isMetricSimpleOn_of_noConjugatePoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMetricSimpleOn_of_noConjugatePoints

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isMetricSimpleOn_of_noConjugatePoints_of_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMetricSimpleOn_of_noConjugatePoints_of_convex

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiffOn_metricExp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_metricExp_symm

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricExp_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricExp_flat
