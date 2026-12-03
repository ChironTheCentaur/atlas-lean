/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirAllSpins
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirAllSpins.Level5.Sum

/-!
# The level-4 and level-5 ratio identities, proved

`Bootstrap3DMixedCasimirAllSpins` reduced `MixedCasimirRatiosExact ℓ` for every `ℓ ≥ 4` to the two
named algebraic Props `MixedLevelRatioExact4` and `MixedLevelRatioExact5`. Both are proved here, so
`MixedCasimirRatiosExact ℓ` holds at every spin with no hypothesis.

## Method

The single `ring` step `mcR4 = mcRcl4` runs out of memory, because the recursive coefficients
`mcB4_*`, `mcB5_*` nest about twenty pivot denominators. It is split as for levels `1`–`3`
(`Bootstrap3DMixedCasimirAllSpins.Closed3`), one module per member so that no two large
normalisations share a process:

* `Level4.Defs` / `Level5.Defs` give a closed form `mcBc{n}_d = N / D` (`D` fully factored) for
  every member.
* `mcBracketc{n+1}_d` checks the closed forms against the level-`(n+1)` Casimir bracket with all
  denominators cleared, and `mcB{n}_d_eq_closed` identifies the recursive coefficient with its
  closed form (`Level4.Member_*`, `Level5.Member_*`).
* `mcR4_eq_closed`, `mcR5_eq_closed`: the sum of the closed forms is `mcRcl4`, `mcRcl5`.
* At level `5` a single cleared identity still needs ~35 GB, so it is split by powers of `δ`: the
  numerators are graded (`mcBcN…_graded`), each `δ ^ m` coefficient vanishes by a `ring` in `(Δ, L)`
  alone (`mcBrkE6_*`, `mcRsumE5_*`), and the assembly keeps numerators and denominators as atoms.

At `ℓ = 4` the level-`5` sum enters without its `d = -5` member (`mcR5eff`); the closed
coefficient of that member vanishes there (`mcBc5_m5_four`), so `mcR5eff = mcR5` for every `ℓ ≥ 4`.

## Main results

* `mixedLevelRatioExact4 : MixedLevelRatioExact4`, `mixedLevelRatioExact5 : MixedLevelRatioExact5`.
* `mixedCasimirRatiosExact_every : ∀ ℓ, MixedCasimirRatiosExact ℓ`.
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-- The closed level-`5` coefficient of the spin-`ℓ - 5` member vanishes at `ℓ = 4`. -/
theorem mcBc5_m5_four (Δ δ : ℝ) : mcBc5_m5 Δ 4 δ = 0 := by
  have hN : mcBcN5_m5 Δ 4 δ = 0 := by
    simp only [mcBcN5_m5, mcBcN5_m5_0, mcBcN5_m5_1, mcBcN5_m5_2, mcBcN5_m5_3, mcBcN5_m5_4,
      mcBcN5_m5_5, mcBcN5_m5_6, mcBcN5_m5_7]
    ring
  rw [mcBc5_m5, hN, zero_div]

/-- The level-`5` ratio as it enters the level sum equals the full sum `mcR5`, for `ℓ ≥ 4`. -/
theorem mcR5eff_eq_mcR5 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcR5eff Δ ℓ δ = mcR5 Δ ℓ δ := by
  unfold mcR5eff mcR5
  split_ifs with h4
  · subst h4
    rw [mcB5_m5_eq_closed hℓ hΔ δ]
    have h := mcBc5_m5_four Δ δ
    push_cast at h ⊢
    rw [h, add_zero]
  · rfl

/-- **`MixedLevelRatioExact4` holds.** -/
theorem mixedLevelRatioExact4 : MixedLevelRatioExact4 :=
  fun _ δ _ hℓ hΔ => mcR4_eq_closed hℓ hΔ δ

/-- **`MixedLevelRatioExact5` holds.** -/
theorem mixedLevelRatioExact5 : MixedLevelRatioExact5 := fun _ δ _ hℓ hΔ => by
  rw [mcR5eff_eq_mcR5 hℓ hΔ δ]
  exact mcR5_eq_closed hℓ hΔ δ

/-- **Every spin, no hypothesis:** the exact radial ratios `c_k = b_k^{RP} c_0`, `k = 1, …, 5`, of
the mixed `g^{δ/2, δ/2}` Casimir solution. -/
theorem mixedCasimirRatiosExact_every (ℓ : ℕ) : MixedCasimirRatiosExact ℓ :=
  mixedCasimirRatiosExact_all mixedLevelRatioExact4 mixedLevelRatioExact5 ℓ

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
