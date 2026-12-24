/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D

/-!
# Axiom Verification for `LinearizedGaugeWeakSplit3D` (AH79B rung 2d)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.LinearizedGaugeWeakSplit3D

open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.exists_weak_gaugeSolenoidal_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_weak_gaugeSolenoidal_split

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.exists_weak_gaugeSolenoidal_split_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_weak_gaugeSolenoidal_split_of_bdd

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.integral_fderiv_mul_fderiv_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_fderiv_mul_fderiv_swap

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.gaugeField_integral_frob_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeField_integral_frob_transpose

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.gaugeField_integral_frob_gaugeDir_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeField_integral_frob_gaugeDir_one

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.two_mul_norm_sq_le_of_mem_jacSub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms two_mul_norm_sq_le_of_mem_jacSub

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.two_mul_norm_sq_le_norm_symTrL2_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms two_mul_norm_sq_le_norm_symTrL2_sq

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.isClosed_range_symTrH10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isClosed_range_symTrH10

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.gaugeClosure_one_le_map_h10Jac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeClosure_one_le_map_h10Jac

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.map_h10Jac_le_gaugeClosure_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms map_h10Jac_le_gaugeClosure_one

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D.exists_weak_gaugeSolenoidal_split_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_weak_gaugeSolenoidal_split_one

end MathlibExtTest.Analysis.Scattering.LinearizedGaugeWeakSplit3D
