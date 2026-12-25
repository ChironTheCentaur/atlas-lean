/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12MollifiedGrad3D

open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.fderiv_molH_eq_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_molH_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.fderiv_molH_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_molH_apply

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.tendsto_integral_sq_fderiv_molH_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_sq_fderiv_molH_sub

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.ae_inner_eq_zero_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_inner_eq_zero_of_far

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.ae_tendsto_molH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_tendsto_molH

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.abs_molH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_molH_le

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.fderiv_molChi_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_molChi_apply

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.coefR_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coefR_exp

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.coefG_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coefG_exp

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedGrad3D.coefV_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coefV_exp
