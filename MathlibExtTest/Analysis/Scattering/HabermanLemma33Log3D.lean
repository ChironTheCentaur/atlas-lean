/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanLemma33Log3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.pairI_le_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairI_le_volume

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.pairI_le_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairI_le_near

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.pairI_le_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairI_le_far

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.rpow_neg_anti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_neg_anti

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.inv_max_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_max_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_inv_max_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_inv_max_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.volume_annulus_section_le_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_annulus_section_le_sharp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_Ann3_near_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Ann3_near_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_Ann3_slice_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Ann3_slice_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.far_geom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms far_geom

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_farFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_farFun

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.div_sqrt_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms div_sqrt_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.inv_max_abs_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_max_abs_abs_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_Ann3_far_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Ann3_far_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.pairI_le_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairI_le_split

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.exists_basis_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_basis_aligned

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habCyl0_pairI_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habCyl0_pairI_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tripleConv_habCyl_le_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tripleConv_habCyl_le_sharp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tripleConv_habCyl_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tripleConv_habCyl_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.shell_const_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_const_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma33_12_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma33_12_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habShellGain_body_of_lt_third' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habShellGain_body_of_lt_third
