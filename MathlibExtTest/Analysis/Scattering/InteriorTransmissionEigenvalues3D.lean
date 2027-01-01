/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D`

Axiom hygiene for the box Wirtinger/Poincaré inequalities, the interior transmission eigenvalue
energy bound, the Faber–Krahn-type lower bound, and the non-scattering corollaries.
-/

namespace MathlibExtTest.Analysis.Scattering.InteriorTransmissionEigenvalues3D

open MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.wirtinger_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wirtinger_aux

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.wirtinger_dirichlet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wirtinger_dirichlet

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.integrableOn_boxSetND_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_boxSetND_real

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.integrableOn_boxCube_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_boxCube_real

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.continuous_boxPoint_uncurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_boxPoint_uncurry

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.integral_boxSetND_eq_iterated_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_boxSetND_eq_iterated_real

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.box_poincare_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_poincare_axis

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.box_poincare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_poincare

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.conjField_eq_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjField_eq_comp

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.contDiff_conjField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_conjField

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.dirDeriv_conjField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_conjField

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.laplacian_conjField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_conjField

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.continuous_laplacian_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_laplacian_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.zero_mem_boxSetND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_mem_boxSetND

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.isInteriorTransmissionEigenvalue_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isInteriorTransmissionEigenvalue_zero

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.transmission_energy_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transmission_energy_bound

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.openBoxND_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openBoxND_subset

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.isOpen_openBoxND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_openBoxND

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.boxSetND_subset_closure_openBoxND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxSetND_subset_closure_openBoxND

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.integral_norm_sub_sq_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sub_sq_pos

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.faberKrahn_transmissionEigenvalue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faberKrahn_transmissionEigenvalue

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.not_transmissionEigenvalue_below_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_transmissionEigenvalue_below_threshold

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.eq_zero_and_dirDeriv_eq_zero_of_mem_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_and_dirDeriv_eq_zero_of_mem_closure

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.nonScattering_cauchy_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonScattering_cauchy_data

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.isTransmissionEigenpair_of_nonScattering' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTransmissionEigenpair_of_nonScattering

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.nonScattering_eq_zero_below_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonScattering_eq_zero_below_threshold

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.faberKrahn_transmissionEigenvalue_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faberKrahn_transmissionEigenvalue_3D

/--
info: 'MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D.nonScattering_eq_zero_below_threshold_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonScattering_eq_zero_below_threshold_3D

end MathlibExtTest.Analysis.Scattering.InteriorTransmissionEigenvalues3D
