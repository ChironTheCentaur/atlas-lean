/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepAnalyticLimit
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MixedDiffAnalytic

/-!
# The separated density of the 3D Ising limit is real analytic

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`reflection.tex`, `sec:regularity`: the density `S` of the limit moments on separated
configurations `𝒞_k` (pairwise distinct points of `(ℝ³)^k`) is real analytic.

`SepDensity.S` is the pinned density of `SepDensity.separatedDensity_zero_holds` (continuous on
`𝒞_k`, `M_k^A(t) = ∫ S ∏ t` on separated product tests). Here:

* `analyticOnNhd_S k : AnalyticOnNhd ℝ (SepDensity.S _ k) (SepDensity.sepSet 3 k)`.

Route (no rotation invariance, no `eq.(one)`/`eq.(two)`, no translation invariance): the lattice
cutoff decay is uniform in the decay index (`hcutDecayUnif`), so lattice mixed differences have
factorial bounds (`rawDiffMixed`), which pass to the limit (`mixedDiffFact_S`); continuous functions
with local factorial mixed-difference bounds are analytic (`analyticOnNhd_of_mixedDiff`).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.SepAnalytic

/-- **The separated density of the critical 3D Ising limit is real analytic** on the pairwise
distinct configurations, for every number of points `k`. -/
theorem analyticOnNhd_S [MomentScales 3] (k : ℕ) :
    AnalyticOnNhd ℝ (SepDensity.S (by norm_num : 2 < 3) k) (SepDensity.sepSet 3 k) :=
  analyticOnNhd_of_mixedDiff SepDensity.sepSet_isOpen
    (SepDensity.continuousOn_S _ (CutDecay.rawDiffBound_holds k)) (mixedDiffFact_S k)

end StatMech.Ising.Scaling.SepAnalytic
