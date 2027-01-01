/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D`

Axiom guards, and the identity behind the change of background on a concrete pair of factors.
-/

open MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.CurvedConformalWitness3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D
  (bumpF contDiff_bumpF bumpF_ne_zero_on_shell)
open MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D (bumpF_eq_zero_of_le)

/-- With `f₁ = 1`, `f₂ = 3`: `e^{2·2} e^{2·1} g = e^{2·3} g`. -/
example (g : MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.Form3D) :
    conformalChange (fun _ => (3 : ℝ) - 1) (conformalChange (fun _ => 1) g) =
      conformalChange (fun _ => 3) g :=
  conformalChange_sub (fun _ => 1) (fun _ => 3) g

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D.two_factor_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_factor_rigidity
/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D.conformalChange_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalChange_sub
/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D.smoothMetric_conformalChange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothMetric_conformalChange

/-- `e^{2·0} g = g`. -/
theorem conformalChange_zero_G : conformalChange (fun _ => (0 : ℝ)) G = G := by
  funext z; simp [conformalChange]

/-- **Direct witness.** `two_factor_rigidity` on the curved, non-flat `G` with `f₁ = 0` and
`f₂ = bumpF` (smooth, zero outside the unit ball, nonzero at a point of the shell): every
hypothesis but the data is discharged, so the two backgrounds `e^{0} G` and `e^{2 bumpF} G` do not
have the same lens data on the unit sphere. -/
theorem two_factor_witness_G :
    ¬ SameShellLensData (conformalChange (fun _ => (0 : ℝ)) G) (conformalChange bumpF G)
      (metricDeriv (conformalChange (fun _ => (0 : ℝ)) G)) (metricDeriv (conformalChange bumpF G))
      (1 / 2) 1 := fun hd => by
  obtain ⟨x, hx, hne⟩ := bumpF_ne_zero_on_shell
  have hlow : ∀ x w, (1 : ℝ) * ‖w‖ ^ 2 ≤ conformalChange (fun _ => (0 : ℝ)) G x w w := by
    rw [conformalChange_zero_G]; exact lower_G
  have hb : CollarMetricBounds (conformalChange (fun _ => (0 : ℝ)) G)
      (metricDeriv (conformalChange (fun _ => (0 : ℝ)) G)) (1 / 2) 2 1 2 (2 / 25) := by
    rw [conformalChange_zero_G]; exact bounds_G _
  have := two_factor_rigidity (f₁ := fun _ => (0 : ℝ)) (f₂ := bumpF) smoothMetric_G contDiff_G
    contDiff_const contDiff_bumpF hlow (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) < 2)
    one_pos two_pos (by norm_num) hb convex_G
    (fun z hz => (bumpF_eq_zero_of_le hz).symm) hd x hx
  exact hne this.symm

/-- **Negative control.** Without the data hypothesis the conclusion is false for the witness's
factors: `0` and `bumpF` differ on the shell. So `two_factor_witness_G` is not vacuous. -/
theorem two_factor_negative_control :
    ¬ ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : _ => (0 : ℝ)) z = bumpF z := fun h => by
  obtain ⟨x, hx, hne⟩ := bumpF_ne_zero_on_shell
  exact hne (h x hx).symm

/--
info: '_private.MathlibExtTest.Analysis.Scattering.CurvedConformalTwoFactor3D.0.two_factor_witness_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_factor_witness_G
