/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5`

* At `δ = 0` the `⟨σεσε⟩` and reflection-positive order-`y⁴` data coincide.
* The `Λ = 5` functional is positive on the identity.
* The degree-2 Bernstein criterion on a concrete quadratic.
* The headline exclusion at `(0.51815, 1.045)`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5

open StatMech.Ising.Criticality.Bootstrap3D

example (C : ℝ) (g : Fin 6 → ℝ) : rpTr5 C 0 g = pmTr5 C 0 g := rpTr5_zero C g

example : 0 < mixedPair5 mixedCert5Alpha (mixedIdentityVec5 (51815 / 100000) (209 / 200)) :=
  mixedCert5Alpha_identity_pos

/-- `(C + 1)² ≥ 0` on `[0, 2]` from its Bernstein coefficients `1, 3, 9`. -/
example {C : ℝ} (h0 : 0 ≤ C) (h2 : C ≤ 2) : 0 ≤ (C + 1) ^ 2 := by
  have hq : QuadC fun C : ℝ => (C + 1) ^ 2 := ⟨1, 2, 1, fun C => by ring⟩
  exact hq.nonneg_of_bern h0 h2 (by norm_num) (by norm_num) (by norm_num)

example (S : MixedCorrelator3DSolution5 (51815 / 100000) (209 / 200)) : False :=
  mixedCert5_excludes S

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5
