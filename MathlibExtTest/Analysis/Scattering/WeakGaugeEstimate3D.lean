/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D

/-!
# Axiom Verification for `WeakGaugeEstimate3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.continuous_pd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.continuous_pd

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.contDiff_one_pd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.contDiff_one_pd

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.pd_zero_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.pd_zero_off

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.integrable_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.integrable_ball

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.setIntegral_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.setIntegral_box

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.fderiv_ofReal_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.fderiv_ofReal_comp

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.sum_mul_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.sum_mul_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.continuous_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.continuous_flux

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.flux_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.flux_zero

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.test

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.test_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.test_real

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.weakGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.WeakPair.weakGauge

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.exists_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.exists_energy_le

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.contDiff_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.contDiff_wt

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.pd_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.pd_mul

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.pd_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.pd_sum

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.hat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.hat_add

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.hat_mul_pd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.hat_mul_pd

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.continuous_lowPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.continuous_lowPart

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.continuous_highPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.continuous_highPart

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.lowPart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.lowPart_zero

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.highPart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.highPart_zero

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.integrable_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.integrable_ofReal

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.divRem_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.divRem_eq

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.sq_sum_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.sq_sum_add_le

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.le_coeffSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.le_coeffSq

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.lowPart_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.lowPart_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.highPart_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.highPart_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.integrable_sq_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.integrable_sq_hat

/-- info: 'MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.exists_divDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGaugeEstimate3D.exists_divDefect
