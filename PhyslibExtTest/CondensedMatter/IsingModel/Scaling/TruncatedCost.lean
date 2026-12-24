/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedCost
public import Mathlib

/-!
# Tests for `Scaling.TruncatedCost`

Necessity control (backs the FALSE plant "drop the domination `hb`" of the gate): with `β = β' = 0`
the eq.(polar) hypothesis holds with `M = 0` for every `N ≥ 1`, so without domination the cost
bound would force `Q^N [W] = 0` for every bounded insertion.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedCost

open StatMech.Ising.Scaling.SlabInsertion

/-- Control: the chain of the zero insertion vanishes for `N ≥ 1`. -/
example {Ω : Type*} (τ τ' : Ω → Ω) (N : ℕ) :
    chainProd (0 : Ω → ℂ) (0 : Ω → ℂ) τ τ' (N + 1) = 0 := by
  funext ω
  simp [chainProd]

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.norm_slabAbs_pow_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_slabAbs_pow_sq

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.star_slabK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms star_slabK

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.coeFn_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coeFn_chain

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.cost_of_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cost_of_polar

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedCost
