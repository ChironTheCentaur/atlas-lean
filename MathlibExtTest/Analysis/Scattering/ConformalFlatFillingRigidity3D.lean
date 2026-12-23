/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D

open MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformalMetric3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalMetric3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.stdBasis3_eq_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stdBasis3_eq_single

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.inner_stdBasis3_eq_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_stdBasis3_eq_apply

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.norm_stdBasis3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_stdBasis3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.riemSpeed_conformalMetric3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemSpeed_conformalMetric3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.sqrt_det_conformalMetric3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_det_conformalMetric3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.riemVolumeBox_conformalMetric3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemVolumeBox_conformalMetric3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.boxSetND_stdBasis3_subset_closedBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxSetND_stdBasis3_subset_closedBox3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.volume_boxSetND_stdBasis3_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_boxSetND_stdBasis3_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.boxPoint_mem_closedBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxPoint_mem_closedBox3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.riemDist_le_curveLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_le_curveLen

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.chord_eq_boxPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_eq_boxPoint

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.face_sub_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms face_sub_face

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.norm_face_sub_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_face_sub_face

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.riemCurveLen_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemCurveLen_chord

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_line_integral_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_line_integral_ge

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.integrableOn_boxSetND_of_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_boxSetND_of_continuous

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.integral_boxSetND_real_iterated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_boxSetND_real_iterated

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.continuous_boxPoint_uncurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_boxPoint_uncurry

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_integral_ge_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_integral_ge_cube

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.cube_ge_stability_poly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cube_ge_stability_poly

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_filling_volume_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_filling_volume_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.openBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openBox3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.isOpen_openBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_openBox3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.openBox3_subset_boxSetND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openBox3_subset_boxSetND

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.closedBox3_subset_closure_openBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBox3_subset_closure_openBox3

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_filling_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_filling_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_filling_rigidity_metric_eq_one_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_filling_rigidity_metric_eq_one_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_filling_rigidity_of_faces_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_filling_rigidity_of_faces_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.riemDist_const_conformal_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_const_conformal_ge

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.riemVolumeBox_const_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemVolumeBox_const_conformal

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_filling_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_filling_witnesses

/--
info: 'MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_flat_filling_rigidity_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_flat_filling_rigidity_3D_capstone
