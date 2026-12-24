/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensityZero
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutDecay

/-!
# The separated density of the 3D Ising limit, unconditionally

Z. Qiu, arXiv:2612.26587, `sec:regularity` (here via the lattice route of `sec:raw`):
`separatedDensity_zero_holds k : SeparatedDensity _ 0 k` for the critical 3D Ising limit and every
`k`, from `separatedDensity_zero_of_hcutDecay` and the frequency-side decay
`CutDecay.hcutDecay_holds k` (#1167). No hypotheses; no rotation or translation invariance used.
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.SepDensity

/-- **The separated density at order zero holds** for the critical 3D Ising limit, every `k`:
some `S`, continuous on `𝒞_k`, gives `M_k^A(t) = ∫ S ∏ t` on every separated product test. -/
theorem separatedDensity_zero_holds [MomentScales 3]
    (k : ℕ) : SeparatedDensity (by norm_num : 2 < 3) 0 k :=
  separatedDensity_zero_of_hcutDecay (CutDecay.hcutDecay_holds k)

end StatMech.Ising.Scaling.SepDensity
