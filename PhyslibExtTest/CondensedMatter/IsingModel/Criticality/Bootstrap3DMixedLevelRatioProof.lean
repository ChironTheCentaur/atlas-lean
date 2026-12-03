/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLevelRatioProof
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DMixedLevelRatioProof`

* The two level-sum identities hold, so `MixedCasimirRatiosExact` holds at every spin.
* The level-`5` ratio of a spin-`9` block in closed form.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DMixedLevelRatioProof

open StatMech.Ising.Criticality.Bootstrap3D

example : MixedLevelRatioExact4 ∧ MixedLevelRatioExact5 :=
  ⟨mixedLevelRatioExact4, mixedLevelRatioExact5⟩

example (ℓ : ℕ) : MixedCasimirRatiosExact ℓ := mixedCasimirRatiosExact_every ℓ

example : MixedCasimirRatiosExact 9 := mixedCasimirRatiosExact_of_four_le
  mixedLevelRatioExact4 mixedLevelRatioExact5 (by norm_num)

example {Δ δ : ℝ} (hΔ : (10 : ℝ) < Δ) : mcR5 Δ 9 δ = mcRcl5 Δ 9 δ :=
  mcR5_eq_closed (by norm_num) (by norm_num; linarith) δ

end PhyslibExtTest.Criticality.Bootstrap3DMixedLevelRatioProof
