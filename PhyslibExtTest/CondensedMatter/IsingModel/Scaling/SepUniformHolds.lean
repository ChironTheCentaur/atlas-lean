/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepUniformHolds
public import Mathlib

/-!
# Tests for `Scaling.SepUniformHolds`

Axiom audit (standard axioms only: no named input left) and the pinned conclusion shape.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepUniformHolds

open StatMech.Ising.Scaling.SepUniform StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.SepUniform.sepUniformBound_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sepUniformBound_holds

/--
info: 'StatMech.Ising.Scaling.SepUniform.sepUniformBound_S_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sepUniformBound_S_holds

/--
info: 'StatMech.Ising.Scaling.SepUniform.evenQBounded_S_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQBounded_S_holds

/-- The conclusion is `SepUniformBound` of #1219, with no hypothesis on the canonical density. -/
example [StatMech.Ising.Scaling.MomentScales 3]
    : SepUniformBound (fun n => StatMech.Ising.Scaling.SepDensity.S (by norm_num : 2 < 3) n) :=
  sepUniformBound_S_holds

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepUniformHolds
