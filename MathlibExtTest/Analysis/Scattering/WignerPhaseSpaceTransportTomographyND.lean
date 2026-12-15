/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND

/-!
# Axiom-hygiene tests for `WignerPhaseSpaceTransportTomographyND`

Every theorem of the module depends only on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND

open MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.wignerMom_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wignerMom_eq

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.conj_fourierChar_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_fourierChar_smul

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.fourierChar_smul_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_smul_smul

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.smul_mul_conj_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_mul_conj_smul

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.conj_wigner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_wigner

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.wigner_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wigner_translate

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.norm_add_sq_sub_norm_sub_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_add_sq_sub_norm_sub_sq

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.wigner_quadPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wigner_quadPhase

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.freeProp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freeProp_zero

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.freeProp_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freeProp_add

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.norm_freeProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_freeProp

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.hasDerivAt_freeProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_freeProp

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.wignerMom_freeProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wignerMom_freeProp

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.hasDerivAt_wignerMom_freeProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_wignerMom_freeProp

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.liouville_wignerMom_freeProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_wignerMom_freeProp

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.fourierChar_smul_mul_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_smul_mul_smul

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.measurePreserving_halfShear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_halfShear

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.integral_integral_fourierChar_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_integral_fourierChar_mul

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.integral_wigner_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_wigner_position

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.integral_wignerMom_momentum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_wignerMom_momentum

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.integral_wignerMom_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_wignerMom_position

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.norm_sq_fourierInv_freeProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_fourierInv_freeProp

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.attenTransport_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attenTransport_eq

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.attenTransport_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attenTransport_zero

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.attenTransport_char' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attenTransport_char

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.hasDerivAt_attenTransport_char' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_attenTransport_char

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.attenuation_eq_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attenuation_eq_xray

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.integrable_of_bounded_of_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_bounded_of_compact

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.continuous_fourierChar_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourierChar_smul

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.fourier_eq_slab_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_slab_xray

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.exists_unit_perp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_perp

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.fourier_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.eq_of_xray_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_xray_eq

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.exists_support_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_support_radius

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.eq_of_attenuation_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_attenuation_eq

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.attenuation_eq_of_attenTransport_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attenuation_eq_of_attenTransport_eq

/--
info: 'MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND.wignerPhaseSpaceTransportTomographyND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wignerPhaseSpaceTransportTomographyND

end MathlibExtTest.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND
