/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverComplete3D

/-!
# Tests for `CapCoverComplete3D`: axiom guards and non-vacuity checks

Confirms `CapCoverComplete3D` depends only on `[propext, Classical.choice, Quot.sound]` and
non-vacuously produces an explicit `CapSplit` plus `CurvedClassData` on the flat Euclidean shell
(`R₀ = 2, R = 6, τlo = 1/8, r₁ = 1/4, r₀ = 1/2`).
-/

namespace MathlibExtTest.Analysis.Scattering.CapCoverComplete3D

open Set MeasureTheory Metric
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D)
open MathlibExt.Analysis.Scattering.ThinCapDefs3D (SmoothMetric)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)
open MathlibExt.Analysis.Scattering.ShellConvexExtension3D (sphereForm)
open MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D (chrBil_of_eq_euclid)
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (mem₁)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D (ShellData CapSplit)
open MathlibExt.Analysis.Scattering.ShellRestCurved3D (colC levC shellDataOf)
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)
open MathlibExt.Analysis.Scattering.CapCoverComplete3D

/-- **Non-vacuity check on `euclid3D`**: `exists_capSplit_of_curved` produces an explicit
`CapSplit` AND `CurvedClassData (Kof m)` on the ball `closedBall 0 2` inside `ball 0 6` for
`Nt := 0`. -/
theorem capSplit_flat_nonvacuous :
    let G : Form3D := euclid3D
    let D : ShellData 6 G :=
      shellDataOf (G := G) (Metric.closedBall (0 : E3) 2) (by norm_num) (by norm_num) Subset.rfl
    ∃ d > 0, ∃ Kof : (Fin 4 → ℝ) → ChartClass,
      (∀ m, CurvedClassData (Kof m)) ∧
      Nonempty (CapSplit D Kof (fun _ _ _ _ => 0) (colC D) (sphereMarg d (1 / 4) 6)
        Prod.fst (levC D (1 / 2))) := by
  intro G D
  have hGm : SmoothMetric G := mem₁.metric
  have hG4 : ContDiff ℝ 4 G := contDiff_const
  have hband : {z : E3 | (1 / 8 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < D.R₀} ⊆ D.Mset := fun z hz => by
    change z ∈ Metric.closedBall (0 : E3) 2
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.2.le
  have hsph : ∀ z v : E3, sphereForm G z v = ‖v‖ ^ 2 := fun z v => by
    rw [sphereForm, chrBil_of_eq_euclid Filter.EventuallyEq.rfl]
    simp
  have htan : ∃ κ > 0, ∀ z : E3, (1 / 8 : ℝ) ≤ ‖z‖ → ‖z‖ ≤ 6 → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v :=
    ⟨1, one_pos, fun z _ _ v _ => by rw [hsph, one_mul]⟩
  have hfull : ∃ κf > 0, ∃ C₁ ≥ 0, ∀ z : E3, (1 / 8 : ℝ) ≤ ‖z‖ → ‖z‖ ≤ 6 → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v :=
    ⟨1, one_pos, 0, le_rfl, fun z _ _ v => by rw [hsph]; linarith⟩
  obtain ⟨d, hd0, _, _, _, _, _, Kof, _, hdata, hSp⟩ :=
    exists_capSplit_of_curved defaultShellScalings D hGm hG4 (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) (r₀ := 1 / 2) hband (fun _ _ => rfl) htan hfull
  refine ⟨d, hd0, Kof, hdata, hSp (fun _ _ _ _ => 0) (fun m _ => ?_)⟩
  exact ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => rfl⟩⟩

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverComplete3D.exists_capSplit_of_curved' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_capSplit_of_curved

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverComplete3D.shellRest_of_rungOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shellRest_of_rungOpen

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverComplete3D.global_tensor_rigidity_of_rungOpen' depends
on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms global_tensor_rigidity_of_rungOpen

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverComplete3D.global_tensor_rigidity_of_singleClass'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms global_tensor_rigidity_of_singleClass

/--
info: 'MathlibExtTest.Analysis.Scattering.CapCoverComplete3D.capSplit_flat_nonvacuous' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capSplit_flat_nonvacuous

end MathlibExtTest.Analysis.Scattering.CapCoverComplete3D
