/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TensorLayerStripping3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TensorLayerStripping3D`

* The hypotheses of `layer_stripping` are satisfiable: a trivial model where every `v` is a
  potential, so the theorem applies and returns `v₁` itself.
* Axiom guards for every theorem of the module.
-/

open MathlibExt.Analysis.Scattering.TensorLayerStripping3D

example : ∃ v : ℝ → ℝ, IsPot id (fun _ _ => (0 : ℝ)) (fun _ => True) (fun _ => (0 : ℝ)) 0 v ∧
    ∀ p ∈ Omega id 5, v p = 7 :=
  layer_stripping (null := fun _ => True) (c := 1)
    ⟨one_pos, fun _ _ _ v _ _ => ⟨v, ⟨fun _ _ => rfl, trivial⟩, fun _ _ => rfl⟩⟩
    (fun _ _ _ => trivial) (v₁ := fun _ => 7) ⟨fun _ _ => rfl, trivial⟩

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.TensorLayerStripping3D.Omega_anti'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorLayerStripping3D.Omega_anti

/--
info: 'MathlibExt.Analysis.Scattering.TensorLayerStripping3D.IsPot.mono'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorLayerStripping3D.IsPot.mono

/--
info: 'MathlibExt.Analysis.Scattering.TensorLayerStripping3D.layer_stripping'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorLayerStripping3D.layer_stripping

/--
info: 'MathlibExt.Analysis.Scattering.TensorLayerStripping3D.not_stripping_of_shrinking_step'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorLayerStripping3D.not_stripping_of_shrinking_step

/--
info: 'MathlibExt.Analysis.Scattering.TensorLayerStripping3D.not_stripping_without_agreement'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorLayerStripping3D.not_stripping_without_agreement
