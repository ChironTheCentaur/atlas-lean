/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00SemPC

/-!
# Tile `hr2l_00`: root on the parent continuum (`P46-C2B` switch)

`hr2l_00_excluded` keeps its statement; the proof is `hr2l_00_excluded_sem` from
`Bootstrap3DHiR2L00SemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem hr2l_00_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2057 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2058 : ℝ) / 4000)
    (he0 : (5478 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5483 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  hr2l_00_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
