/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PartialDataSingleFaceLogLog3D

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLogLog3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLogLog3D.log_inv_lossDist_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms log_inv_lossDist_ge

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLogLog3D.rpow_log_inv_lossDist_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_log_inv_lossDist_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLogLog3D.single_face_loglog_stability_of_partial_to_full_loss_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_face_loglog_stability_of_partial_to_full_loss_3D_H1
