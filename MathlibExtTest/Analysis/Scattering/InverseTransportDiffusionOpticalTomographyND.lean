/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND

/-!
# Diffusion optical tomography: axiom checks

Confirms every theorem of
`MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND` depends only on the
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND

open MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.pd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_mul

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.pd_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_sub

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.contDiff_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_pd

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.differentiable_of_contDiff_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_of_contDiff_two

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.differentiable_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_pd

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.diffOp_eq_mul_schOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffOp_eq_mul_schOp

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.diffOp_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffOp_transfer

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.exterior_data_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exterior_data_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.liouvillePot_alAbsorption' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePot_alAbsorption

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.pd_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_const

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.liouvillePot_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePot_one

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.pd_const_add_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_const_add_mul

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.lap_const_add_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_const_add_mul

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.continuous_lap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lap

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.lap_eq_zero_of_notMem_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_eq_zero_of_notMem_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.exists_alPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_alPair

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.dc_nonidentifiability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dc_nonidentifiability

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.pd_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.lap_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.freq_diffOp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freq_diffOp_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.freqPot_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freqPot_im

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.freqPot_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freqPot_re

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.inv_D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_D_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.mu_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mu_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.freq_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freq_separation

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.inv_D_eq_two_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_D_eq_two_freq

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.inv_D_logStability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_D_logStability

/--
info: 'MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND.inverseTransportDiffusionOpticalTomographyND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverseTransportDiffusionOpticalTomographyND

end MathlibExtTest.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND
