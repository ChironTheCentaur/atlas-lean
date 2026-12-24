/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D.exists_fderiv_gaugeMap_sub_id_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fderiv_gaugeMap_sub_id_le

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D.exists_gaugeSmall_C1' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeSmall_C1
