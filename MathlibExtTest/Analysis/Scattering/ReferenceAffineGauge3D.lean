/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D

/-! Axiom checks for `ReferenceAffineGauge3D` (AH106a P5) and `InteriorIsolationAffineLayer3D`
(AH106a P4a). -/

open MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
open MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D

/-- info: 'MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.one_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.one_bounds

/-- info: 'MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.bilin_isoOne_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.bilin_isoOne_eq

/-- info: 'MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.pairing_one_eq_mul_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.pairing_one_eq_mul_lift

/-- info: 'MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.pairing_eq_reference_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.pairing_eq_reference_gauge

/-- info: 'MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.pairing_eq_reference_gauge_embH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D.pairing_eq_reference_gauge_embH1

/-- info: 'MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.measurableSet_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.measurableSet_core

/-- info: 'MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.integrable_coreEnergy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.integrable_coreEnergy

/-- info: 'MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.coreEnergy_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.coreEnergy_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.isoMat3_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.isoMat3_sub

/-- info: 'MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.remainder_eq_core_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.remainder_eq_core_integral

/-- info: 'MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.abs_sum_mul_le_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.abs_sum_mul_le_sqrt

/-- info: 'MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.integral_sqrt_mul_sqrt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.integral_sqrt_mul_sqrt_le

/-- info: 'MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.abs_remainder_le_core_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.abs_remainder_le_core_energy

/-- info: 'MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.agree_of_layers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D.agree_of_layers
