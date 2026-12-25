/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D.exists_iteratedFDeriv_gaugeTensor_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_iteratedFDeriv_gaugeTensor_le

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D.exists_gaugeSmall' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeSmall
