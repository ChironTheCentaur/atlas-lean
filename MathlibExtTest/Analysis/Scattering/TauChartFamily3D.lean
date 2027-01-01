/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TauChartFamily3D
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for `MathlibExt.Analysis.Scattering.TauChartFamily3D`

* The hypotheses of `uniform_layer_stripping_ae` are satisfiable on `ℝ` with Lebesgue measure,
  charts over `[0, 2] × Unit`, `d^s = id`, `f = 0`, collar `Ω_σ`.
* `sphere_uniform_class` on a compact level range `[2, 3]` of the shell `1 < r < 4` with `d = 1/2`,
  and (F6 regression) on `[1/4, 1/2]` of the shell `1/8 < r < 1`, below `1/(1 + d)`.
* Axiom guards for every theorem of the module.
-/

namespace MathlibExtTest.Analysis.Scattering.TauChartFamily3D

open Set MeasureTheory MathlibExt.Analysis.Scattering.TensorLayerStripping3D
open MathlibExt.Analysis.Scattering.UniformLayerStep3D
open MathlibExt.Analysis.Scattering.TauChartFamily3D

example : ∃ v : ℝ → ℝ, IsPotAE volume id (fun v => v) (fun _ => True) (fun _ => (0 : ℝ)) 0 v ∧
    ∀ᵐ p ∂volume, p ∈ Omega id 1 → v p = 0 :=
  uniform_layer_stripping_ae (ι := Unit) (P := ℝ) (B := Unit) (marg := fun _ _ => 1)
    (q := fun x => x.1) (S := Icc (0 : ℝ) 2 ×ˢ univ) (nullF := fun _ _ => True)
    (Col := Omega id) (isCompact_Icc.prod isCompact_univ)
    (fun _ _ => Filter.EventuallyEq.rfl) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ => continuousOn_const) (fun _ _ _ => one_pos)
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, fun _ _ _ g hg _ =>
      ⟨g, trivial, Filter.Eventually.of_forall fun _ _ => rfl, hg⟩⟩⟩)
    (fun _ => subset_rfl) (adm := fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ u _ hu _ => hu)
    (fun _ _ => trivial) (v₁ := fun _ => 0)
    ⟨Filter.Eventually.of_forall fun _ _ => rfl, trivial⟩
    ⟨(0, ()), ⟨⟨le_rfl, by norm_num⟩, trivial⟩, le_rfl⟩

example : (1 / 2 : ℝ) ∈ Ioc 0 1 ∧ ∃ m : Fin 4 → ℝ, (∀ i, 0 < m i) ∧
    ∀ x ∈ Icc (2 : ℝ) 3 ×ˢ (univ : Set Unit), x.1 ∈ ChartClass (sphereMarg (1 / 2) 1 4) m :=
  sphere_uniform_class (by norm_num) (by norm_num) (isCompact_Icc.prod isCompact_univ)
    (fun x hx => ⟨by linarith [hx.1.1], by linarith [hx.1.1], by linarith [hx.1.2]⟩)

/-- VACUITY_AUDIT F6 regression: levels BELOW `1/(1 + d) = 2/3` (here `[1/4, 1/2]` in the shell
`1/8 < r < 1`) now have one class. The dropped margin `(1 + d) r − 1` was negative on all of them. -/
example : (1 / 2 : ℝ) ∈ Ioc 0 1 ∧ ∃ m : Fin 4 → ℝ, (∀ i, 0 < m i) ∧
    ∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2) ×ˢ (univ : Set Unit),
      x.1 ∈ ChartClass (sphereMarg (1 / 2) (1 / 8) 1) m :=
  sphere_uniform_class (by norm_num) (by norm_num) (isCompact_Icc.prod isCompact_univ)
    (fun x hx => ⟨by linarith [hx.1.1], by linarith [hx.1.1], by linarith [hx.1.2]⟩)

end MathlibExtTest.Analysis.Scattering.TauChartFamily3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.IsPotAE.mono'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.IsPotAE.mono

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.layer_stripping_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.layer_stripping_ae

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.ds_sub_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.ds_sub_ae

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.cutoffAt_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.cutoffAt_self

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.localStepAE_of_cutoff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.localStepAE_of_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.uniform_localStepAE'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.uniform_localStepAE

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.uniform_layer_stripping_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.uniform_layer_stripping_ae

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.continuous_sphereMarg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.continuous_sphereMarg

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.sphereMarg_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.sphereMarg_pos

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.sphere_uniform_class'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.sphere_uniform_class

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.not_exists_class_of_flat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.not_exists_class_of_flat

/--
info: 'MathlibExt.Analysis.Scattering.TauChartFamily3D.flat_family_control'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TauChartFamily3D.flat_family_control
