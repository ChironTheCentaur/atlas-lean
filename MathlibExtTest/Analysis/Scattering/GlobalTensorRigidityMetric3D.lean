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

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D.global_tensor_rigidity_metric_fill'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms global_tensor_rigidity_metric_fill

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)

/-- **Control for `hMband` (REVIEW_HOLE §4)**: the flat example's `M = closedBall 0 2` meets it
at `τlo = 1/8`, `R₀ = 2`. -/
theorem flat_hMband :
    {z : E3 | (1 / 8 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 2} ⊆ Metric.closedBall (0 : E3) 2 :=
  fun z hz => by simpa using hz.2.le

/-- **Control for `hMband`: a holed `M` fails it.** `M = closedBall 0 2 \ ball p (1/4)` with
`p = e₀` in the band (`‖p‖ = 1`): `p` is in the band but not in `M`. -/
theorem holed_not_hMband :
    ¬ {z : E3 | (1 / 8 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 2} ⊆
      Metric.closedBall (0 : E3) 2 \ Metric.ball (EuclideanSpace.single 0 1) (1 / 4) := by
  intro h
  have hp : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp
  exact (h (show (EuclideanSpace.single 0 1 : E3) ∈ {z : E3 | (1 / 8 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 2} from
    ⟨by rw [hp]; norm_num, by rw [hp]; norm_num⟩)).2 (Metric.mem_ball_self (by norm_num))

end MathlibExtTest.GlobalTensorRigidityMetric3D
