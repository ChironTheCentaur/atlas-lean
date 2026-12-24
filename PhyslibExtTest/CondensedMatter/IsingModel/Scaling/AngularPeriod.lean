/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPeriod
public import Mathlib

/-!
# Tests for `Scaling.AngularPeriod` and `Scaling.AngularMirrorRefute`

Axiom audit of the headlines (standard axioms only), and a check that `perOdd_holds` /
`perEven_holds` have exactly the types of the `perOdd` / `perEven` fields of `PinnedInputs`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularPeriod

open StatMech.Ising.Scaling.AngularInduction StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.AngularInduction.perOdd_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms perOdd_holds

/--
info: 'StatMech.Ising.Scaling.AngularInduction.perEven_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms perEven_holds

/--
info: 'StatMech.Ising.Scaling.AngularInduction.IsSepDensity.quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsSepDensity.quarter

/--
info: 'StatMech.Ising.Scaling.AngularInduction.not_mirrorDataBoxed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms not_mirrorDataBoxed

/-- The period proofs fill the `perOdd` and `perEven` fields of the pinned inputs verbatim. -/
theorem pinned_with_periods {d : ℕ} [StatMech.Ising.Scaling.MomentScales d]
    (hd : 2 < d) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j)
    (A : PinnedInputs hd S hij) : PinnedInputs hd S hij :=
  { A with perOdd := perOdd_holds hij hd hS, perEven := perEven_holds hij hd hS }

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularPeriod
