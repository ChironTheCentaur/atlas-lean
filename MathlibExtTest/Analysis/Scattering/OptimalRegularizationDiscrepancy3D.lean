/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D`

Axiom hygiene for the Lepskii balancing and Morozov discrepancy parameter-choice theorems.
-/

namespace MathlibExtTest.Analysis.Scattering.OptimalRegularizationDiscrepancy3D

open MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.lepskiiIndex_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lepskiiIndex_spec

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.lepskiiIndex_le_of_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lepskiiIndex_le_of_admissible

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.lepskii_oracle_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lepskii_oracle_inequality

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.lepskii_dyadic_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lepskii_dyadic_rate

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.bandRecon_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bandRecon_eq

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.noisy_cgo_lepskii_adaptive_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_cgo_lepskii_adaptive_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.discrepancy_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrepancy_error_le

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.morozovIndex_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms morozovIndex_spec

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.bornIterate_residual_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornIterate_residual_eq

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.norm_pow_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pow_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.bornResidual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornResidual_le

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.norm_le_of_sub_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_sub_contraction

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.exists_bornResidual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bornResidual_le

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.morozov_bornSeries_linear_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms morozov_bornSeries_linear_rate

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.bornSeries_linear_rate_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornSeries_linear_rate_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.helmholtz3D_morozov_bornSeries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_morozov_bornSeries

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.helmholtz3D_morozov_order_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_morozov_order_optimal

/--
info: 'MathlibExt.Analysis.Scattering.OptimalRegularizationDiscrepancy3D.firstBorn_morozov_linear_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms firstBorn_morozov_linear_rate

end MathlibExtTest.Analysis.Scattering.OptimalRegularizationDiscrepancy3D
