/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbbSemPC

/-!
# Tile `b6s2t7_00bbb`: root on the parent continuum (`P46-C2B` switch)

`b6s2t7_00bbb_excluded` keeps its statement; the proof is `b6s2t7_00bbb_excluded_sem` from
`Bootstrap3DBotB6S2T0700bbbSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6s2t7_00bbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20729 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20736 : ℝ) / 40000)
    (he0 : (55830 : ℝ) / 40000 ≤ de) (he1 : de ≤ (55840 : ℝ) / 40000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6s2t7_00bbb_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
