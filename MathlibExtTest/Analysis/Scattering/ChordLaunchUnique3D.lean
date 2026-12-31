/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordLaunchUnique3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordLaunchUnique3D`

* Axiom guards for every declaration of the module.
* `chord`: the straight line `t ↦ (3/5) e₂ + t e₀`, `|t| ≤ 4/5`, is a unit chord of the flat
  metric in the shell `1/2 ≤ ‖x‖ ≤ 1` with both exits on `S_1`.
* `chord_eq_nonvacuous`, `transform_nonvacuous`: `chord_eq` and `vecChordTransform_eq` apply to
  it with every hypothesis proved.
-/

open Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ChordLaunchUnique3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.exists_lipschitz_geodesicField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.exists_lipschitz_geodesicField

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.phase_eqOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.phase_eqOn

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.phase_of_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.phase_of_shell

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.phase_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.phase_shift

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.norm_lt_of_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.norm_lt_of_interior

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.fwd_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.fwd_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.bwd_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.bwd_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.chord_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.chord_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.vecChordTransform_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordLaunchUnique3D.vecChordTransform_eq

/-! ## A straight chord of the flat metric with exits on `S_1` -/

namespace Ctl

/-- The point `(3/5) e₂`. -/
noncomputable def p0 : E3 := (3 / 5 : ℝ) • EuclideanSpace.single 2 1

/-- The direction `e₀`. -/
noncomputable def u0 : E3 := EuclideanSpace.single 0 1

lemma norm_line (t : ℝ) : ‖p0 + t • u0‖ ^ 2 = 9 / 25 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [p0, u0, Fin.sum_univ_three]
  ring

lemma norm_end (t : ℝ) (ht : t ^ 2 = 16 / 25) : ‖p0 + t • u0‖ = 1 := by
  have h := norm_line t
  rw [ht] at h
  have h0 := norm_nonneg (p0 + t • u0)
  nlinarith

lemma metricDeriv_flat : metricDeriv flatForm3D = fun _ _ _ => 0 := by
  funext x a b
  have : fderiv ℝ flatForm3D x = 0 := fderiv_const_apply _
  ext u
  simp [metricDeriv_apply, this]

lemma smooth_flat : SmoothMetric flatForm3D where
  smooth := contDiff_const
  symm x u w := by simp only [flatForm3D_apply]; ring
  coercive x := ⟨1, one_pos, fun u => by
    rw [one_mul, ← sq, norm_sq_E3, flatForm3D_apply]; nlinarith⟩

lemma flat_bounds : CollarMetricBounds flatForm3D (metricDeriv flatForm3D) (1 / 2) 1 1 2 0 := by
  rw [metricDeriv_flat]; exact flatForm3D_bounds

/-- The line is a unit chord of the flat shell `1/2 ≤ ‖x‖ ≤ 1`. -/
theorem chord : IsUnitShellGeodesic3D flatForm3D (metricDeriv flatForm3D) (fun t => p0 + t • u0)
    (fun _ => u0) (fun _ => 0) (1 / 2) 1 (4 / 5) where
  hτ := by norm_num
  in_shell t ht := by
    have h := norm_line t
    have ht2 : t ^ 2 ≤ 16 / 25 := by nlinarith [ht.1, ht.2]
    constructor
    · nlinarith [norm_nonneg (p0 + t • u0), sq_nonneg t]
    · nlinarith [norm_nonneg (p0 + t • u0)]
  hasDeriv_γ t _ := by
    simpa using ((hasDerivAt_id t).smul_const u0).const_add p0 |>.hasDerivWithinAt
  hasDeriv_γ' t _ := hasDerivWithinAt_const _ _ _
  ode t _ w := by simp [metricDeriv_flat, koszulForm]
  unit t _ := by simp [flatForm3D_apply, u0]

lemma exit_neg : ‖(fun t => p0 + t • u0) (-(4 / 5 : ℝ))‖ = 1 := norm_end _ (by norm_num)

lemma exit_pos : ‖(fun t => p0 + t • u0) (4 / 5 : ℝ)‖ = 1 := norm_end _ (by norm_num)

/-- `chord_eq` fires on the line against itself, at time `0`. -/
theorem chord_eq_nonvacuous : (4 / 5 : ℝ) = 4 / 5 ∧ (0 : ℝ) = 0 ∧
    ∀ s ∈ Icc (-(4 / 5 : ℝ)) (4 / 5), p0 + s • u0 = p0 + s • u0 ∧ u0 = u0 :=
  chord_eq smooth_flat (by norm_num) (by norm_num) le_rfl (by norm_num) flat_bounds chord chord
    exit_neg exit_pos exit_neg exit_pos (by norm_num) (by norm_num) rfl rfl

/-- `vecChordTransform_eq` fires on the line, for any weight and field. -/
theorem transform_nonvacuous (DΦ₂ : Weight) (F : E3 → E3) :
    vecChordTransform flatForm3D (metricDeriv flatForm3D) DΦ₂ (1 / 2) 1 F (p0 + (0 : ℝ) • u0) u0 =
      chordTransform flatForm3D DΦ₂ F (fun t => p0 + t • u0) (fun _ => u0) (4 / 5) :=
  vecChordTransform_eq smooth_flat DΦ₂ F (by norm_num) (by norm_num) le_rfl (by norm_num)
    flat_bounds chord exit_neg exit_pos (by norm_num)

end Ctl
