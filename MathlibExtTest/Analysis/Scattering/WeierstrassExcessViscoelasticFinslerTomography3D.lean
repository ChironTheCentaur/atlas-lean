/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D

/-!
# Axiom Audit for `WeierstrassExcessViscoelasticFinslerTomography3D` (Rung 21)

Verifies that all `15` principal declarations in
`MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D` depend solely on
Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

section AxiomAudit

open MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.weierstrassAngularDensity3D_identities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weierstrassAngularDensity3D_identities

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.velocity_dev_le_weighted_weierstrass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms velocity_dev_le_weighted_weierstrass

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.euclCurveLength3D_eq_two_T_add_weierstrassCurveExcess3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclCurveLength3D_eq_two_T_add_weierstrassCurveExcess3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.curved_trajectory_cylindrical_tube_localization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_trajectory_cylindrical_tube_localization_3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.fderiv_seismoEMCalibPotential3D_decomp_on_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_seismoEMCalibPotential3D_decomp_on_ball

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.seismoEM_coercive_weierstrass_subEikonal_on_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms seismoEM_coercive_weierstrass_subEikonal_on_ball

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.near_minimizing_seismoEM_weierstrass_and_tube_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms near_minimizing_seismoEM_weierstrass_and_tube_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.continuous_viscoelasticAttenRate3D_along_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_viscoelasticAttenRate3D_along_curve

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.viscoelasticCurveAtten3D_skewHooke_and_potential_invariance_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms viscoelasticCurveAtten3D_skewHooke_and_potential_invariance_3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.curved_geodesic_viscoelastic_attenuation_calibration_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_geodesic_viscoelastic_attenuation_calibration_3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.exists_near_minimizing_admissibleCurve_seismoEM_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_near_minimizing_admissibleCurve_seismoEM_3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.open_cap_rayTransform2_saintVenant_and_H4_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms open_cap_rayTransform2_saintVenant_and_H4_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.arbitrary_contrast_30param_viscoelastic_disjoint_cap_closure_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arbitrary_contrast_30param_viscoelastic_disjoint_cap_closure_3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.sixty_parameter_anelastic_curved_finsler_disjoint_cap_closure_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sixty_parameter_anelastic_curved_finsler_disjoint_cap_closure_3D

/--
info: 'MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D.concrete_arbitrary_contrast_viscoelastic_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_arbitrary_contrast_viscoelastic_witness_3D

end AxiomAudit
