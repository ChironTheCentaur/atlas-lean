/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotationGenerate
public import Mathlib

/-!
# Tests for `Scaling.RotationGenerate`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotationGenerate

open StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.AngularInduction.orth_mem_of_generators' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms orth_mem_of_generators

/--
info: 'StatMech.Ising.Scaling.AngularInduction.invUnder_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms invUnder_mul

/--
info: 'StatMech.Ising.Scaling.AngularInduction.invUnder_planeMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms invUnder_planeMat

/--
info: 'StatMech.Ising.Scaling.AngularInduction.invUnder_flipMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms invUnder_flipMat

/--
info: 'StatMech.Ising.Scaling.AngularInduction.invUnder_of_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms invUnder_of_orth

/--
info: 'StatMech.Ising.Scaling.AngularInduction.thm_sep_of_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms thm_sep_of_rot

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotationGenerate
