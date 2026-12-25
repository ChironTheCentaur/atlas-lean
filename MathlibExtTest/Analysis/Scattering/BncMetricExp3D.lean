/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncMetricExp3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BncMetricFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.eulerLagrange_of_hamilton' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eulerLagrange_of_hamilton

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.emb_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms emb_smul

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.metricHam_bnc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricHam_bnc

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.metricNorm_bnc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricNorm_bnc

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.metricNorm_bnc_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricNorm_bnc_boundary

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bncMom_ne_zero_of_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncMom_ne_zero_of_pos

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bnc_eq_metricFlow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bnc_eq_metricFlow

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.metricFlow_bnc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricFlow_bnc

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.metricExp_bnc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricExp_bnc

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bncPos_bncState' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncPos_bncState

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bncMom_bncState' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncMom_bncState

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bncState_bnc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncState_bnc

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.hasDerivAt_bncState' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_bncState

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.isGeodesicOn_metricFlow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGeodesicOn_metricFlow
