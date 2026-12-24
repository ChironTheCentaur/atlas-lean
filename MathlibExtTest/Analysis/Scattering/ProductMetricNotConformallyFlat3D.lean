/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D

set_option autoImplicit false

/-! # Tests for `ProductMetricNotConformallyFlat3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D

/--
info: 'MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D.curvature_const_of_conformal_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D.curvature_const_of_conformal_chart

/--
info: 'MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D.no_conformal_chart_bowl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D.no_conformal_chart_bowl
