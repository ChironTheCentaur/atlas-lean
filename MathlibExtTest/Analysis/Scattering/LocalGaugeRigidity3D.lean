/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D.norm_fderiv_sq_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D.sq_iteratedFDeriv_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sq_iteratedFDeriv_le

/--
info: 'MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D.one_le_of_logConvex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_of_logConvex

/--
info: 'MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D.height_pow_five_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms height_pow_five_le

/--
info: 'MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D.exists_gauge_rigidity' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_rigidity

/--
info: 'MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D.exists_gauge_rigidity_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_rigidity_tilt
