/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D`
-/

namespace MathlibExtTest.GlobalTensorRigidityMetric3D

open MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D.dsE_congr_ball'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D.dsE_congr_ball

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D.global_tensor_rigidity_metric'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms global_tensor_rigidity_metric

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D.metric_hyps_flat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metric_hyps_flat

end MathlibExtTest.GlobalTensorRigidityMetric3D
