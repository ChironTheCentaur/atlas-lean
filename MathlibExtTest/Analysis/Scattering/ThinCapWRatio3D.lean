/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapWRatio3D

/-!
# Tests for `ThinCapWRatio3D`

`wRatio_bounds` has exactly the type `WRatioStatement` of the plan file. The ratio of two phase
points is `I` on the diagonal for the identity weight and for a weight that is not constant, and
the diagonal value of `wRatio` is `I`. Axiom guards.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapWRatio3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

example : WRatioStatement := wRatio_bounds

/-- On the diagonal, `wRatio` is `I` whatever the weight. -/
example (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (W : MWeight 2) (z : E3) :
    wRatio g φ ψ W (z, z) = ContinuousLinearMap.id ℝ (Vec 2) := by
  simp [wRatio]

/-- A weight that depends on the velocity, `W(x, v) = (1 + |v|²) I`, still has ratio `I` on the
diagonal of phase points. -/
example (a : E3 × E3) :
    ratioM (N := 2) (fun _ v => (1 + ‖v‖ ^ 2) • ContinuousLinearMap.id ℝ (Vec 2)) (a, a) =
      ContinuousLinearMap.id ℝ (Vec 2) := by
  have hu : ∀ v : E3, IsUnit ((1 + ‖v‖ ^ 2) • ContinuousLinearMap.id ℝ (Vec 2)) := fun v => by
    have h : (1 + ‖v‖ ^ 2 : ℝ) ≠ 0 := by positivity
    refine ⟨⟨(1 + ‖v‖ ^ 2) • ContinuousLinearMap.id ℝ (Vec 2),
      (1 + ‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (Vec 2), ?_, ?_⟩, rfl⟩ <;>
      ext x : 1 <;> simp [smul_smul, h]
  exact ratioM_diag (hu _) (hu _)

/-- The entries of `I`. -/
example : entry (ContinuousLinearMap.id ℝ (Vec 2)) 0 1 = 0 ∧
    entry (ContinuousLinearMap.id ℝ (Vec 2)) 1 1 = 1 := by
  simp [entry_id]

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapWRatio3D.wRatio_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wRatio_bounds
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapWRatio3D.hasFDerivAt_velG_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_velG_zero
