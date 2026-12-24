/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ProductFourier
public import Mathlib

/-!
# Tests for `Scaling.ProductFourier`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ProductFourier

/--
info: 'StatMech.SchwartzKernel.norm_prodTransform_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.norm_prodTransform_le

/--
info: 'StatMech.SchwartzKernel.growthConst_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.growthConst_le

open StatMech.SchwartzKernel SchwartzMap

/-- In three dimensions the order of the Schwartz norm is `24 k`. -/
example (F : 𝓢(Fin 5 → Fin 3 → ℝ, ℝ)) (ξ : Fin 5 → EuclideanSpace ℝ (Fin 3)) :
    ‖prodTransform F ξ‖ ≤ growthConst 3 5 * schwartzNorm 120 F := norm_prodTransform_le F ξ

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ProductFourier
