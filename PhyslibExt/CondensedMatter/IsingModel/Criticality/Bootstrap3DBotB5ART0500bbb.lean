/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbSemPC

/-!
# Tile `b5art5_00bbb`: root on the parent continuum (`P46-C2B` switch)

`b5art5_00bbb_excluded` keeps its statement; the proof is `b5art5_00bbb_excluded_sem` from
`Bootstrap3DBotB5ART0500bbbSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b5art5_00bbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (124332 : ℝ) / 240000 ≤ ds) (hs1 : ds ≤ (124416 : ℝ) / 240000)
    (he0 : (331955 : ℝ) / 240000 ≤ de) (he1 : de ≤ (332040 : ℝ) / 240000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b5art5_00bbb_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
