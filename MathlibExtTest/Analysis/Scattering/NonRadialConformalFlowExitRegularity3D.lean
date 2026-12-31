/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry Matrix
open scoped NNReal ENNReal
open MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D

/-! ## Axiom Audits for `NonRadialConformalFlowExitRegularity3D` -/

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.exists_linear_variational_ode_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_linear_variational_ode_solution

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.ode_flow_hasFDerivAt_of_variational_ode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ode_flow_hasFDerivAt_of_variational_ode

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.ode_flow_hasFDerivAt_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ode_flow_hasFDerivAt_joint

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.conformalHamiltonianVF_hasFDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalHamiltonianVF_hasFDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.nonradial_conformal_hamiltonian_flow_C1_and_liouville_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_hamiltonian_flow_C1_and_liouville_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.conformal_hamiltonian_morawetz_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_hamiltonian_morawetz_deriv

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.nonradial_conformal_nontrapping_time_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_nontrapping_time_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.nonradial_conformal_strict_convexity_and_transversal_exit_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_strict_convexity_and_transversal_exit_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.nonradial_conformal_exitTime_unique_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_exitTime_unique_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.exists_transversal_crossing_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transversal_crossing_near

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.transversal_exitTime_hasFDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transversal_exitTime_hasFDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.quadIndex_conformalHamiltonianVF_hasFDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_conformalHamiltonianVF_hasFDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D.quadIndex_nonradial_herglotz_convex_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_nonradial_herglotz_convex_3D

/-! ## Concrete Large-Amplitude `quadIndex 1 10` Smoke Test -/

example (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1) :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ => 0
    let gradf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ => 0
    let lam₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z =>
      (1 + f z) *
        MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10 ‖z‖ ^ 2
    let gradLam₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
      (MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10 ‖z‖ ^ 2) •
          gradf z +
        ((1 + f z) *
          (4 * 10 *
            MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10 ‖z‖)) • z
    (2 : ℝ) ≤ nonradialHerglotzFactor lam₁ gradLam₁ x :=
  quadIndex_nonradial_herglotz_convex_3D (c₀ := 1) (c₁ := 10) (R := 1) (c_H := 2)
    one_pos (by norm_num) hx (by norm_num) (by simp)
