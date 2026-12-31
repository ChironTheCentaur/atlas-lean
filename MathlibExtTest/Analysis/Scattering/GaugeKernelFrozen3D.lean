/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D`
-/

open MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D

/-- The constant polynomial `1` evaluates to `1`. -/
example (ν : MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.E3) :
    (QP.mk 1 0 0).eval ν = 1 := by
  simp [QP.eval]

/-- `Γ(3/2) = √π / 2`, the constant behind `⟨ζ⟩⁻³`. -/
example : Real.Gamma (3 / 2) = √Real.pi / 2 := gamma_three_halves

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.inv_rpow_exp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_rpow_exp

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.poly2_exp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms poly2_exp

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.fourier_inner_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_inner_mul

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.fourier_coord_gauss'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_coord_gauss

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.fourier_coord2_gauss'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_coord2_gauss

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.fourier_amp_gauss'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_amp_gauss

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.integrable_gk_prod'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_gk_prod

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.integrable_gaugeKer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_gaugeKer

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.fourier_gaugeKer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_gaugeKer

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.norm_gaugeKer_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_gaugeKer_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.hasFDerivAt_gaugeKer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasFDerivAt_gaugeKer

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.norm_fderiv_gaugeKer_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_gaugeKer_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.frozenKernel_gaugeKer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenKernel_gaugeKer

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.scatGaugeOpSym_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scatGaugeOpSym_eq

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.fourier_gaugeKerMat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_gaugeKerMat

/--
info: 'MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D.frozenKernel_gaugeKerMat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenKernel_gaugeKerMat
