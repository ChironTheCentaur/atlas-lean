/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ProductPairing
public import Mathlib

/-!
# Tests for `Scaling.ProductPairing`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ProductPairing

/--
info: 'StatMech.SchwartzKernel.integral_density_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.integral_density_mul

/--
info: 'StatMech.SchwartzKernel.norm_prodPairing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.norm_prodPairing_le

/--
info: 'StatMech.SchwartzKernel.prodPairing_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.prodPairing_prod

open MeasureTheory StatMech.SchwartzKernel SchwartzMap

/-- The pairing vanishes when one of the densities does. -/
example (F : 𝓢(Fin 2 → Fin 3 → ℝ, ℝ))
    (u : Fin 2 → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (h : u 1 = 0) :
    prodPairing F u = 0 := (prodPairing F).map_coord_zero 1 h

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ProductPairing
