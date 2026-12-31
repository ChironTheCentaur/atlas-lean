/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.LensCutoffMetric3D
import Mathlib

open scoped ContDiff
open MathlibExt.Analysis.Scattering.LensFirstGauge3D
open MathlibExt.Analysis.Scattering.LensCutoffMetric3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

/-! Axiom audits are run by the gate script (`herglotz-d1/br-nl/a1/gate/gate_a1w4.sh`),
which greps the printed axiom lists. -/

namespace MathlibExtTest.LensCutoffMetric3D

/-- The skeleton field `boundary_gauge` of `NonlinearRigidityInputs`, in its own type. -/
theorem boundary_gauge_field {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ} :
    PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∃ ψ₀ : ShellEmbedding R R, GoodFirstGauge g₁ g₂ ψ₀ :=
  boundary_gauge_of_pairHyp

theorem euclid_isMetricOnBall (R : ℝ) : IsMetricOnBall euclid3D R :=
  ⟨fun _ a b => real_inner_comm b a, fun _ _ v hv => by
    change 0 < inner ℝ v v
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 hv) 2⟩

/-- Non-vacuity: the Euclidean pair on the unit sphere has a collar (so a cut-off metric). -/
theorem euclid_collar : ∃ D : GaugeData euclid3D euclid3D 1, ∃ c, D.Collar c := by
  obtain ⟨D⟩ := exists_gaugeData_of_metric one_pos contDiff_const (euclid_isMetricOnBall 1)
    contDiff_const (euclid_isMetricOnBall 1)
  exact ⟨D, D.exists_collar⟩

/-- The cut-off switches: `0` well inside, `1` near the sphere. -/
example : cutoff 1 4 (0 : EuclideanSpace ℝ (Fin 3)) = 0 :=
  cutoff_eq_zero (by norm_num) (by simp)

end MathlibExtTest.LensCutoffMetric3D
