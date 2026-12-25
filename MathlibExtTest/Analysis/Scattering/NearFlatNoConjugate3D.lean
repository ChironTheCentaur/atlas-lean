/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D.first_order_bootstrap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_order_bootstrap

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D.eq_zero_of_jacobi_fst_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_jacobi_fst_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D.fderiv_metricExp_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_metricExp_apply

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D.injective_fderiv_metricExp_of_near_flat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms injective_fderiv_metricExp_of_near_flat

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D.metricNoConjugatePointsOn_of_near_flat_of_nonTrapping' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricNoConjugatePointsOn_of_near_flat_of_nonTrapping

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D.metricNoConjugatePointsOn_of_near_flat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricNoConjugatePointsOn_of_near_flat

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D.simpleCubeHyps_of_near_flat_explicit' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCubeHyps_of_near_flat_explicit

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D.simpleCubeHyps_of_nearFlat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCubeHyps_of_nearFlat
