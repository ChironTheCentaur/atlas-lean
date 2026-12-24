/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncMetricFlow3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BncMetricFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.hamilton_of_eulerLagrange' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hamilton_of_eulerLagrange

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.fderiv_cometric_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_cometric_eq

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.isCometric_bncCometric' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCometric_bncCometric

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bncG_comp_bncCometric' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncG_comp_bncCometric

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bncCometric_comp_bncG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncCometric_comp_bncG

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.quadF_clmMetric_bncG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadF_clmMetric_bncG

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bncMat_mulVec_bncCometric' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncMat_mulVec_bncCometric

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.fderiv_bncG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_bncG

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.hamilton_of_isGeodesicOn' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hamilton_of_isGeodesicOn
