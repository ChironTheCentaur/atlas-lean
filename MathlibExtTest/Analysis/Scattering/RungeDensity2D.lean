/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.RungeDensity2D

/-!
# 2D two-contrast identity and dual Runge density: API checks

Every theorem of `RungeDensity2D` uses only the standard axioms.
-/

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.lintegral_green_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.lintegral_green_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.integrable_green_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.integrable_green_mul

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.integrable_green_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.integrable_green_prod

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.integral_mul_greenX_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.integral_mul_greenX_comm

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.memLp_mul_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.memLp_mul_of_bdd

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.integrable_pairL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.integrable_pairL

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_comm

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_add_right

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_add_left

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.lsOp2D_ae_eq_greenX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.lsOp2D_ae_eq_greenX

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_lsOp2D_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_lsOp2D_cross

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_totalField2D_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_totalField2D_comm

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.planeWave2D_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.planeWave2D_neg

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.incidentPlaneWave2D_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.incidentPlaneWave2D_ae_eq

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.farField2D_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.farField2D_indicator

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.lsFarField2D_eq_pairL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.lsFarField2D_eq_pairL

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.twoContrast_identity2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.twoContrast_identity2D

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.integral_sub_mul_totalField_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.integral_sub_mul_totalField_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.memLp_one_volX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.memLp_one_volX

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.oneLp_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.oneLp_ae_eq

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.oneLp_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.oneLp_bdd

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_oneLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.pairL_oneLp

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.farField2D_dualSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.farField2D_dualSource

/-- info: 'MathlibExt.Analysis.Scattering.RungeDensity2D.dualRunge2D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RungeDensity2D.dualRunge2D
