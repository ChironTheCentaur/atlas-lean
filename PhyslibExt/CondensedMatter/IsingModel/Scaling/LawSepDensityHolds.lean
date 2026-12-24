/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensity
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensityHolds

/-!
# The `hS` of `sepBlockIdentity_of_sep`, unconditionally in `d = 3`

`isSepDensity_S k`: the separated density `SepDensity.S _ k` of the critical 3D Ising limit (the
`limUnder` density of `SeparatedDensityZero`, the same `S` as `SepAnalytic.analyticOnNhd_S`) is an
`IsSepDensity` for every number `k` of points. From `continuousOn_S`, `sepRep` and
`RawDiffInversion.rawDiffBound_of_hcutDecay (CutDecay.hcutDecay_holds k)` (#1198); no hypotheses.
In `sepBlockIdentity_of_sep` take `S := SepDensity.S _ (k₁ + (1 + k₃))`.
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Law.SepBlock

open StatMech.Ising.Scaling.SepDensity

/-- **The block identity's separated density holds** (`d = 3`, every `k`, no hypotheses). -/
theorem isSepDensity_S [MomentScales 3] (k : ℕ) :
    IsSepDensity (by norm_num : 2 < 3) k (SepDensity.S (by norm_num : 2 < 3) k) := by
  have h := RawDiffInversion.rawDiffBound_of_hcutDecay (CutDecay.hcutDecay_holds k)
  exact ⟨continuousOn_S _ h, fun δ hδ A hA t ht htA => sepRep _ h hδ hA ht htA⟩

/-- The same, at any proof of `2 < 3` (as `sepBlockIdentity_of_sep` takes `hd'.out`). -/
theorem isSepDensity_S' [MomentScales 3]
    (hd : 2 < 3) (k : ℕ) : IsSepDensity hd k (SepDensity.S hd k) :=
  isSepDensity_S k

end StatMech.Ising.Scaling.Law.SepBlock
