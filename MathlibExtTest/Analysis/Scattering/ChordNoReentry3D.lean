/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordNoReentry3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordNoReentry3D`

* Axiom guards for every declaration of the module.
* `line_chord`: the straight line `t ↦ (3/5) e₂ + t e₀`, `|t| ≤ 1/10`, is a unit chord of the flat
  metric in the shell `1/2 ≤ ‖x‖ ≤ 1`, with the bounds `flatForm3D_bounds`.
* `noReentry_nonvacuous`: `chord_noReentry` applies to it with every hypothesis proved.
-/

open Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.ChordNoReentry3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordNoReentry3D.norm_sq_chord_ge'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordNoReentry3D.norm_sq_chord_ge

/--
info: 'MathlibExt.Analysis.Scattering.ChordNoReentry3D.chord_noReentry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordNoReentry3D.chord_noReentry

/-! ## A straight chord of the flat metric -/

namespace Ctl

/-- The point `(3/5) e₂`. -/
noncomputable def p0 : E3 := (3 / 5 : ℝ) • EuclideanSpace.single 2 1

/-- The direction `e₀`. -/
noncomputable def u0 : E3 := EuclideanSpace.single 0 1

lemma norm_line (t : ℝ) : ‖p0 + t • u0‖ ^ 2 = 9 / 25 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [p0, u0, Fin.sum_univ_three]
  ring

lemma mem_shell {t : ℝ} (ht : t ∈ Icc (-(1 / 10 : ℝ)) (1 / 10)) :
    p0 + t • u0 ∈ outerShell3D (1 / 2) 1 := by
  have h := norm_line t
  have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith [ht.1, ht.2]
  constructor
  · nlinarith [norm_nonneg (p0 + t • u0)]
  · nlinarith [norm_nonneg (p0 + t • u0)]

/-- The line is a unit chord of the flat shell `1/2 ≤ ‖x‖ ≤ 1`. -/
theorem line_chord : IsUnitShellGeodesic3D flatForm3D (fun _ _ _ => 0) (fun t => p0 + t • u0)
    (fun _ => u0) (fun _ => 0) (1 / 2) 1 (1 / 10) where
  hτ := by norm_num
  in_shell t ht := mem_shell ht
  hasDeriv_γ t _ := by
    simpa using ((hasDerivAt_id t).smul_const u0).const_add p0 |>.hasDerivWithinAt
  hasDeriv_γ' t _ := hasDerivWithinAt_const _ _ _
  ode t _ w := by simp [koszulForm]
  unit t _ := by simp [flatForm3D_apply, u0]

/-- `chord_noReentry` fires on the line, at `t₀ = 0`, `p = (3/5) e₂`, `ε = 1/10`, `s = 0`. -/
theorem noReentry_nonvacuous {t : ℝ} (ht : t ∈ Icc (-(1 / 10 : ℝ)) (1 / 10))
    (h₁ : ‖p0 + t • u0 - p0‖ ≤ 1 / 10) :
    |t - 0| ≤ 2 * 0 / convexConst 1 2 0 1 + 2 * √(3 / 5 * (1 / 10) / convexConst 1 2 0 1) :=
  chord_noReentry (by norm_num) (by norm_num) le_rfl (by norm_num) flatForm3D_bounds line_chord
    (p := p0) (by rw [p0, norm_smul]; simp) (by norm_num) (by norm_num) (by norm_num) ht
    (by simp) h₁
    (by simp [p0, u0, real_inner_smul_left, EuclideanSpace.inner_single_left])

end Ctl
