/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D

/-!
# Tests for `ThinCapCurvedKernel3D`

`a3` has exactly the type `A2Statement → A3Statement` of the plan file. The two kernel
identities fire on the Euclidean metric (`c₀ = 1`) for an arbitrary family `φ`, inverse `ψ` and
the even cut-off `χ ≡ 1`, and at a zero displacement both sides are `0`. Axiom guards.
-/

open MeasureTheory Set Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric, as a constant metric field. -/
noncomputable def euclidT : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => conformalMetric (fun _ => 1) 0

lemma euclidT_low (x w : E3) : 1 * ‖w‖ ^ 2 ≤ euclidT x w w := by
  simp [euclidT, conformalMetric_apply]

/-- `a3` is the piece of the plan, with the plan's statement. -/
example : A2Statement → A3Statement := a3

/-- The forward sheet of the Euclidean metric, for any `φ` and `ψ`. -/
example (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (x₁ z y : E3) (d h : ℝ) :
    curvedKernel euclidT φ
        (launchWeight euclidT (fwdWeight (metricWeight euclidT (fun _ => 1) x₁ d h))) ψ (z, y) =
      sheetKer (fun _ => 1) x₁ d h z (ψ (z, y)) (expJac euclidT φ (z, ψ (z, y)))⁻¹ :=
  kernel_fwd one_pos euclidT_low φ ψ z y

/-- The backward sheet is the same kernel, since `χ ≡ 1` is even. -/
example (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (x₁ z y : E3) (d h : ℝ) :
    curvedKernel euclidT φ
        (launchWeight euclidT (bwdWeight (metricWeight euclidT (fun _ => 1) x₁ d h))) ψ (z, y) =
      sheetKer (fun _ => 1) x₁ d h z (ψ (z, y)) (expJac euclidT φ (z, ψ (z, y)))⁻¹ :=
  kernel_bwd one_pos euclidT_low (fun _ => rfl) φ ψ z y

/-- At a zero displacement the sheet kernel is `0`. -/
example (χ : ℝ → ℝ) (x₁ z : E3) (d h j : ℝ) : sheetKer χ x₁ d h z 0 j = 0 := by
  simp [sheetKer]

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D.a3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a3

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D.kernel_fwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_fwd

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D.kernel_bwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_bwd
