/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RandomFunctional
public import Mathlib

/-!
# Tests for `Scaling.RandomFunctional`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RandomFunctional

/--
info: 'StatMech.RandomFunctional.exists_randomVector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.RandomFunctional.exists_randomVector

open MeasureTheory StatMech.RandomFunctional
open scoped InnerProductSpace

/-- For the zero operator the random vector is orthogonal to every `h`, almost surely. -/
example {H E Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace E] [MeasurableSpace Ω] {ν : Measure E}
    {μ : Measure Ω} {κ : E → H} (hm : ∀ h, AEStronglyMeasurable (fun x => ⟪κ x, h⟫_ℝ) ν)
    (hκ : MemLp (fun x => ‖κ x‖) 2 ν) : ∃ a : Ω → H, ∀ h, ∀ᵐ ω ∂μ, ⟪a ω, h⟫_ℝ = 0 := by
  obtain ⟨a, -, ha⟩ := exists_randomVector hm hκ (0 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
  refine ⟨a, fun h => ?_⟩
  filter_upwards [ha h, Lp.coeFn_zero ℝ 2 μ] with ω h1 h2
  exact h1.trans h2

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RandomFunctional
