/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D.gaugeHatB_eq_gaugeMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeHatB_eq_gaugeMap

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D.gaugeHatB_bg_eventuallyEq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeHatB_bg_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D.exists_gaugeHatB_diff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeHatB_diff

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D.exists_localInverse' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_localInverse

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D.exists_gaugeSmall_height' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeSmall_height

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D.exists_gaugeSmall_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeSmall_hyp
