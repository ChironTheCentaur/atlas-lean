/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldTemperedLaw
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldTemperedLaw`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldTemperedLaw

/--
info: 'StatMech.Ising.Scaling.Field.IsTemperedVersion.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsTemperedVersion.unique

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.exists_temperedVersion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.exists_temperedVersion

/--
info: 'StatMech.Ising.Scaling.Field.exists_tempered_cosh_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_tempered_cosh_le

open MeasureTheory SchwartzMap StatMech.Ising.Scaling.Field

/-- A version sees the tests only: equal compactly supported Schwartz tests give equal values. -/
example {μ : Measure (Test 3 → ℝ)} {T : (Test 3 → ℝ) → 𝓢(Fin 3 → ℝ, ℝ) →L[ℝ] ℝ}
    (h : IsTemperedVersion μ T) (f : 𝓢(Fin 3 → ℝ, ℝ)) (g g' : Test 3) (hg : ∀ x, f x = g x)
    (hg' : ∀ x, f x = g' x) : ∀ᵐ X ∂μ, X g = X g' := by
  filter_upwards [h.ae_eq f g hg, h.ae_eq f g' hg'] with X h1 h2
  exact h1.symm.trans h2

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldTemperedLaw
