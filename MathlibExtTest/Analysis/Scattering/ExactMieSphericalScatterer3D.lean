/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D`

Axiom hygiene: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.ExactMieSphericalScatterer3D

open MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.measurePreserving_sliceEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_sliceEquiv

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.sliceEquiv_fst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sliceEquiv_fst

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.norm_sq_eq_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_slice

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.volume_real_ball_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_real_ball_R2

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.integral_R2_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_R2_radial

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.image_sqrt_Ioi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms image_sqrt_Ioi

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.integral_Ioi_sqrt_subst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioi_sqrt_subst

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.integral_window_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_window_exp

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.integral_window_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_window_const

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.integral_radial_exp_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_radial_exp_axis

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.integral_radial_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_radial_exp

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.fourier_eq_integral_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_integral_exp

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.fourier_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_radial

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.integral_sq_sinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_sinc

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.integral_ball_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ball_exp

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.fourier_indicator_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_indicator_ball

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.born_farField_uniformSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_farField_uniformSphere

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.continuous_fourier_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.radialFT_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialFT_inversion

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mieDen_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mieDen_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.exp_neg_IkR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_IkR

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.exp_IkR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_IkR

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mie_match_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mie_match_value

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mie_match_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mie_match_deriv

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mie_coeff_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mie_coeff_unique

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mieS_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mieS_eq

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.norm_mieS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mieS

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mie_exterior_eq_S' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mie_exterior_eq_S

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.hasDerivAt_mie_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_mie_interior

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.hasDerivAt_mie_interior_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_mie_interior_deriv

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.hasDerivAt_mie_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_mie_exterior

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.hasDerivAt_mie_exterior_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_mie_exterior_deriv

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mieKappa_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mieKappa_sq

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mieKappa_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mieKappa_zero

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mie_swave_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mie_swave_exact

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.mieB_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mieB_self

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.integral_sin_sq_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sin_sq_born

/--
info: 'MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D.hasDerivAt_mieB_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_mieB_born

end MathlibExtTest.Analysis.Scattering.ExactMieSphericalScatterer3D
