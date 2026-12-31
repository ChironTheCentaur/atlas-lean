/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.LensFirstGauge3D
import Mathlib

open scoped ContDiff
open MathlibExt.Analysis.Scattering.LensFirstGauge3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

/-! Axiom audits are run by the gate script (`herglotz-d1/br-nl/a1/gate/gate_a1a3.sh`),
which greps the printed axiom lists. -/

namespace MathlibExtTest.LensFirstGauge3D

/-- Non-vacuity: the Euclidean metric is a smooth metric of the closed ball. -/
theorem euclid_isMetricOnBall (R : ℝ) : IsMetricOnBall euclid3D R :=
  ⟨fun _ a b => real_inner_comm b a, fun _ _ v hv => by
    change 0 < inner ℝ v v
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 hv) 2⟩

/-- Non-vacuity: the first-gauge data exist for the Euclidean pair on the unit sphere. -/
theorem euclid_gaugeData : Nonempty (GaugeData euclid3D euclid3D 1) :=
  exists_gaugeData_of_metric one_pos contDiff_const (euclid_isMetricOnBall 1) contDiff_const
    (euclid_isMetricOnBall 1)

end MathlibExtTest.LensFirstGauge3D
