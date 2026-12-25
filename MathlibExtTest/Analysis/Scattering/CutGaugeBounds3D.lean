/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CutGaugeBounds3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CutGaugeBounds3D

/--
info: 'MathlibExt.Analysis.Scattering.CutGaugeBounds3D.norm_iteratedFDeriv_smul_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_iteratedFDeriv_smul_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CutGaugeBounds3D.exists_bump_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bump_bound

/--
info: 'MathlibExt.Analysis.Scattering.CutGaugeBounds3D.exists_gaugeMap_sub_id_small' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeMap_sub_id_small

/--
info: 'MathlibExt.Analysis.Scattering.CutGaugeBounds3D.norm_fderiv_le_landau_annulus_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_le_landau_annulus_pow
