/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12ConvolutionTorus3D

open MathlibExt.Analysis.Scattering.W12ConvolutionBound3D

/--
info: 'MathlibExt.Analysis.Scattering.W12ConvolutionBound3D.lintegral_cyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_cyl

/--
info: 'MathlibExt.Analysis.Scattering.W12ConvolutionBound3D.lintegral_radial_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_radial_plane

/--
info: 'MathlibExt.Analysis.Scattering.W12ConvolutionBound3D.torus_lintegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms torus_lintegral_le

/--
info: 'MathlibExt.Analysis.Scattering.W12ConvolutionBound3D.tδ_le_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tδ_le_add

/--
info: 'MathlibExt.Analysis.Scattering.W12ConvolutionBound3D.dist3_γc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist3_γc

/--
info: 'MathlibExt.Analysis.Scattering.W12ConvolutionBound3D.βc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms βc_le

/--
info: 'MathlibExt.Analysis.Scattering.W12ConvolutionBound3D.inv_mul_tδ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_mul_tδ_le

/--
info: 'MathlibExt.Analysis.Scattering.W12ConvolutionBound3D.setLIntegral_inv_tδ_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setLIntegral_inv_tδ_mul_le
