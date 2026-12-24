/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppDense
public import Mathlib

/-!
# Tests for `Scaling.LawSuppDense`

Axiom audit of the headlines (standard axioms only), and the refutation pinned by statement.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSuppDense

open StatMech.Ising.Scaling.LawL4 StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Transfer

/--
info: 'StatMech.Ising.Scaling.LawL4.not_isBoxDense_of_supportedIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms not_isBoxDense_of_supportedIn

/--
info: 'StatMech.Ising.Scaling.LawL4.not_isBoxDense_suppFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms not_isBoxDense_suppFamily

/--
info: 'StatMech.Ising.Scaling.LawL4.isSuppDense_suppPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isSuppDense_suppPoly

/--
info: 'StatMech.Ising.Scaling.LawL4.IsSuppDense.of_tests_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsSuppDense.of_tests_subset

/-- The statements, pinned: the polynomial supported family is supported-dense and not box-dense,
for every chart mirror in `d = 3`. -/
example (c : ChartMirror 3) :
    IsSuppDense (suppFamily (suppPolyBase (d := 3))) c.real ∧
      ¬ (suppFamily (suppPolyBase (d := 3))).IsBoxDense c.real :=
  ⟨isSuppDense_suppPoly c, not_isBoxDense_suppFamily _ c⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSuppDense
