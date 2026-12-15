/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography

/-!
# Tests for `MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography`

Axiom hygiene and regression checks for the master grand unification theorem of the nonlinear
inverse scattering problem of diffraction tomography.
-/

namespace MathlibExtTest.Analysis.Scattering.GlobalNonlinearDiffractionTomography

open MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.farField_cgo_eq_of_matching_box_cauchy_data_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_cgo_eq_of_matching_box_cauchy_data_3D

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.tendsto_linear_div_holder_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_linear_div_holder_zero

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.tendsto_holder_div_alessandrini_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_holder_div_alessandrini_zero

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.tomography_three_tier_rate_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tomography_three_tier_rate_separation

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.nonlinear_diffraction_tomography_2D_quasiconformal_pillar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_diffraction_tomography_2D_quasiconformal_pillar

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.nonlinear_diffraction_tomography_2D_superResolved_Lp_pillar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_diffraction_tomography_2D_superResolved_Lp_pillar

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.nonlinear_diffraction_tomography_3D_unified_pillar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_diffraction_tomography_3D_unified_pillar

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.nonlinear_diffraction_tomography_ND_unified_pillar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_diffraction_tomography_ND_unified_pillar

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography.closedForm_nonlinear_diffraction_tomography_master_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedForm_nonlinear_diffraction_tomography_master_theorem

end MathlibExtTest.Analysis.Scattering.GlobalNonlinearDiffractionTomography
