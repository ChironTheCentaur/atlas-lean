/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D

open MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.bE_eq_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bE_eq_single

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.contDiff_gradVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_gradVec

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.continuous_gradVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_gradVec

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.continuous_lapR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lapR

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.support_gradVec_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms support_gradVec_subset

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.hasCompactSupport_gradVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_gradVec

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.hasCompactSupport_lapR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_lapR

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.dirDeriv_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.laplacian_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.memLp_mul_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mul_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.memLp_mul_of_bound_c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mul_of_bound_c

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.memLp_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.memLp_h1ValDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_h1ValDom

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.inner_toLp_h1ValLpDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_toLp_h1ValLpDom

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.embH1Dom_val_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms embH1Dom_val_ae

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.schrodFormDom_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodFormDom_sub

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.schrodFormDom_embH1Dom_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodFormDom_embH1Dom_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.le_zero_of_forall_le_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_zero_of_forall_le_mul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.memLp_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mollify

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.mollify_indicator_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mollify_indicator_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.integral_weakSol_mul_source_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_weakSol_mul_source_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.schrodFormDom_lift_sub_of_hasEqualWeakH1DtNDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodFormDom_lift_sub_of_hasEqualWeakH1DtNDom

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.integral_weakSol_mul_sub_mul_solution_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_weakSol_mul_sub_mul_solution_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.integral_weakSol_mul_eq_zero_of_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_weakSol_mul_eq_zero_of_orth

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.integral_sub_mul_mul_eq_zero_of_hasEqualWeakH1DtNDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sub_mul_mul_eq_zero_of_hasEqualWeakH1DtNDom

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.sph_calderon_eq_of_hasEqualWeakH1DtNDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sph_calderon_eq_of_hasEqualWeakH1DtNDom

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.calderon_eq_of_hasEqualWeakH1DtNDom_of_isBounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_eq_of_hasEqualWeakH1DtNDom_of_isBounded
