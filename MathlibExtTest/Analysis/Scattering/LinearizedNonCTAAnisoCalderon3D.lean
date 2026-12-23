/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D

/-!
# Axiom Verification for `LinearizedNonCTAAnisoCalderon3D` (`AH79B`)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D

open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.abs_dtnPairing_sub_le_of_entry_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_dtnPairing_sub_le_of_entry_bound

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.hasDerivAt_dtnPairing_of_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_dtnPairing_of_tangent

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.contDiff_flowInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_flowInv

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.clmToMat_fderiv_flowInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms clmToMat_fderiv_flowInv

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.hasEqualWeakH1AnisoDtN_flowMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasEqualWeakH1AnisoDtN_flowMat

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.eventually_unif_taylor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eventually_unif_taylor

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.hasDerivAt_flowMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_flowMat

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.IsGaugeField.eventually_flowMat_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsGaugeField.eventually_flowMat_close

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.gaugeDir_mem_ker_linearized_dtn_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeDir_mem_ker_linearized_dtn_3D_H1

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.hasDerivAt_dtnPairing_gaugeDir_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_dtnPairing_gaugeDir_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D.nonvacuous_linearized_gauge_kernel_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonvacuous_linearized_gauge_kernel_3D_H1

end MathlibExtTest.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
