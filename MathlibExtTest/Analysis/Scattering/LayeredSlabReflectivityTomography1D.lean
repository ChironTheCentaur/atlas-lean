/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D

/-!
# 1D Layered Slab Reflectivity Tomography: axiom checks

Confirms the headline theorems of
`MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D` depend only on the
standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.LayeredSlabReflectivityTomography1D

open MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.det_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_transfer

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.scattering_eqs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scattering_eqs

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.stack_scattering' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stack_scattering

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.layerMatrix_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms layerMatrix_mulVec

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.hasDerivAt_layerField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_layerField

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.hasDerivAt_layerDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_layerDeriv

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.refl_imag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refl_imag

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.mobInv_mob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mobInv_mob

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.tendsto_topIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_topIndex

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.tendsto_travelTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_travelTime

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.eq_of_admY_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_admY_eq

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.strip_admY' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strip_admY

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.reflStrip_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflStrip_refl

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.eq_of_refl_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_refl_eq

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.hasSum_bornTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_bornTerm

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.not_summable_bornTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_summable_bornTerm

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.stripping_succeeds_born_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stripping_succeeds_born_diverges

/--
info: 'MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D.stripping_succeeds_born_diverges_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stripping_succeeds_born_diverges_two

end MathlibExtTest.Analysis.Scattering.LayeredSlabReflectivityTomography1D
