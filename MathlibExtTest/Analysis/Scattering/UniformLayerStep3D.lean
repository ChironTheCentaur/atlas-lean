/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UniformLayerStep3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UniformLayerStep3D`

* The hypotheses of `uniform_layer_stripping` are satisfiable: a model with one margin, constant
  `1`, where every `v` is a potential; the theorem returns a potential agreeing with `v₁ = 7`.
* `exists_uniform_class` on a non-constant family: the margin `2 + τ` on `[-1, 1]`.
* Axiom guards for every theorem of the module.
-/

namespace MathlibExtTest.Analysis.Scattering.UniformLayerStep3D

open Set MathlibExt.Analysis.Scattering.TensorLayerStripping3D
open MathlibExt.Analysis.Scattering.UniformLayerStep3D

example : ∃ v : ℝ → ℝ, IsPot id (fun _ _ => (0 : ℝ)) (fun _ => True) (fun _ => (0 : ℝ)) 0 v ∧
    ∀ p ∈ Omega id 5, v p = 7 :=
  uniform_layer_stripping (ι := Unit) (P := ℝ) (marg := fun _ _ => 1) (q := id)
    (null := fun _ => True) (Col := Omega id)
    (fun _ _ => by funext p; simp) (fun _ _ _ _ => trivial)
    (fun _ => continuousOn_const) (fun _ _ _ => one_pos)
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, fun _ _ v _ _ =>
      ⟨0, trivial, fun _ _ => by simp, fun _ _ => rfl⟩⟩⟩)
    (fun _ _ _ _ _ hu p hp => hu p hp)
    (fun _ _ => trivial) (v₁ := fun _ => 7) ⟨fun _ _ => rfl, trivial⟩

example : ∃ m : Unit → ℝ, (∀ i, 0 < m i) ∧
    ∀ τ ∈ Icc (-1 : ℝ) 1, (2 + τ) ∈ ChartClass (fun p (_ : Unit) => p) m :=
  exists_uniform_class (X := ℝ) (q := fun τ => 2 + τ) isCompact_Icc
    (fun _ => (continuous_const.add continuous_id).continuousOn)
    (fun τ hτ _ => show (0 : ℝ) < 2 + τ by linarith [hτ.1])

end MathlibExtTest.Analysis.Scattering.UniformLayerStep3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.ChartClass.mono'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.ChartClass.mono

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.exists_pos_lower_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.exists_pos_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.exists_uniform_class'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.exists_uniform_class

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.exists_uniform_class_of_continuous'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.exists_uniform_class_of_continuous

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.localStep_of_localInj'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.localStep_of_localInj

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.uniform_localStep'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.uniform_localStep

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.uniform_layer_stripping'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.uniform_layer_stripping

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.pos_of_isPot'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.pos_of_isPot

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.not_localStep_of_vanishing_margin'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.not_localStep_of_vanishing_margin

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.localInj_model'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.localInj_model

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.not_localStep_model'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.not_localStep_model

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.bdryM_add'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.bdryM_add

/--
info: 'MathlibExt.Analysis.Scattering.UniformLayerStep3D.not_localStep_of_pointwise_depth'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UniformLayerStep3D.not_localStep_of_pointwise_depth
