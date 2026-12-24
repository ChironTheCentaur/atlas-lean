/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGaussLemma3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hasDerivAt_metricJacobi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_metricJacobi

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hasDerivAt_metricGaussQuantity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_metricGaussQuantity

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metric_gauss_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metric_gauss_lemma

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.inner_cometric_fderiv_metricDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cometric_fderiv_metricDir

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.inner_fderiv_metricExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_fderiv_metricExp
