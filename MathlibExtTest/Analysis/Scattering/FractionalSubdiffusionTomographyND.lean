/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND

/-!
# Fractional subdiffusion tomography in `ℝᵈ`: API checks

Confirms that every theorem of `MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND` depends only on the standard Lean
axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.FractionalSubdiffusionTomographyND

open MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.rpow_mul_Gamma_le_Gamma_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_mul_Gamma_le_Gamma_add

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.norm_mlTerm_succ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mlTerm_succ_le

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.summable_mlTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_mlTerm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.mittagLeffler_zero_arg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mittagLeffler_zero_arg

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.mittagLeffler_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mittagLeffler_one

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.continuous_mittagLeffler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_mittagLeffler

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.integral_lapTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_lapTerm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.integrable_lapTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_lapTerm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.lapTerm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lapTerm_eq

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.norm_lapTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lapTerm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.rpow_geom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_geom

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.laplace_mittagLeffler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplace_mittagLeffler

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.integral_sub_rpow_mul_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sub_rpow_mul_rpow

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.mlTerm_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mlTerm_rpow

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.integral_kernel_mlTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_kernel_mlTerm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.integrableOn_kernel_mlTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_kernel_mlTerm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.norm_kernel_mlTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kernel_mlTerm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.mlRelax_volterra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mlRelax_volterra

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.mlTerm_neg_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mlTerm_neg_abs

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.abs_mittagLeffler_neg_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_mittagLeffler_neg_sub_one_le

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.mittagLeffler_sub_one_le_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mittagLeffler_sub_one_le_mul

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.one_sub_mul_le_mittagLeffler_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_sub_mul_le_mittagLeffler_neg

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.mlRelax_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mlRelax_one

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.laplace_caputo_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplace_caputo_relation

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.subdiffData_volterra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subdiffData_volterra

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.subdiff_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subdiff_recover

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.subdiff_eqOn_of_data_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subdiff_eqOn_of_data_eq

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.norm_sub_le_div_multiplier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_div_multiplier

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.bandConst_le_multiplier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bandConst_le_multiplier

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.bandlimited_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bandlimited_stability

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.bandlimited_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bandlimited_unique

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.subdiffMultiplier_one_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subdiffMultiplier_one_pos

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.heat_backward_unstable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heat_backward_unstable

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.mittagLefflerPositive_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mittagLefflerPositive_one

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.subdiffMultiplier_pos_of_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subdiffMultiplier_pos_of_positive

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.initial_eq_of_subdiffData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms initial_eq_of_subdiffData_eq

/--
info: 'MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND.fractionalSubdiffusionTomographyND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fractionalSubdiffusionTomographyND

end MathlibExtTest.Analysis.Scattering.FractionalSubdiffusionTomographyND
