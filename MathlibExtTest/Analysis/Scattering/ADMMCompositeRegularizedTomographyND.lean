/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND

/-!
# Axiom-Hygiene Tests for `ADMMCompositeRegularizedTomographyND`

Verifies that every theorem of the ADMM composite regularized tomography module (Track X, rung X2) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ADMMCompositeRegularizedTomographyND

open MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.nonneg_of_forall_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonneg_of_forall_small

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.isStrongConvex_zero_of_convexOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isStrongConvex_zero_of_convexOn

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.isStrongConvex_zero_of_strong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isStrongConvex_zero_of_strong

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.argmin_variational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms argmin_variational

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.IsADMMRun.x_opt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsADMMRun.x_opt

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.IsADMMRun.z_opt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsADMMRun.z_opt

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.step_alg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms step_alg

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admm_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admm_step

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admm_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admm_sum_le

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.IsStrongConvex.le_ergAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsStrongConvex.le_ergAvg

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admm_ergodic_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admm_ergodic_gap

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admm_ergodic_objective_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admm_ergodic_objective_le

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admm_ergodic_objective_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admm_ergodic_objective_ge

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admm_ergodic_feasibility_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admm_ergodic_feasibility_le

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admmIter_isRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admmIter_isRun

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admm_dr_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admm_dr_equivalence

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.resB_firm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resB_firm

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.resA_firm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resA_firm

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.IsFirm.nonexp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsFirm.nonexp

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.IsFirm.refl_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsFirm.refl_sq

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.IsFirm.refl_nonexp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsFirm.refl_nonexp

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.drOp_eq_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms drOp_eq_half

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.drOp_firm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms drOp_firm

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admm_dr_step_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admm_dr_step_antitone

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.drOp_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms drOp_contraction

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.dr_orbit_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dr_orbit_linear

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.admm_dual_linear_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admm_dual_linear_rate

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.reflB_contraction_consensus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflB_contraction_consensus

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.subgradient_eq_of_hasGradientAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subgradient_eq_of_hasGradientAt

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.sqnorm_segment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqnorm_segment

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.tomoFidelity_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tomoFidelity_convex

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.tomo_admm_ergodic_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tomo_admm_ergodic_gap

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.tikhonov_strongConvex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tikhonov_strongConvex

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.tikhonov_subgradient_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tikhonov_subgradient_unique

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.tikhonov_reflB_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tikhonov_reflB_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND.tikhonov_admm_linear_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tikhonov_admm_linear_rate

end MathlibExtTest.Analysis.Scattering.ADMMCompositeRegularizedTomographyND
