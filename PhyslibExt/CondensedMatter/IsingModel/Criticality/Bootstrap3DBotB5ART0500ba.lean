/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500baSemPC

/-!
# Tile `b5art5_00ba`: root on the parent continuum (`P46-C2B` switch)

`b5art5_00ba_excluded` keeps its statement; the proof is `b5art5_00ba_excluded_sem` from
`Bootstrap3DBotB5ART0500baSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b5art5_00ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (62124 : ℝ) / 120000 ≤ ds) (hs1 : ds ≤ (62166 : ℝ) / 120000)
    (he0 : (165935 : ℝ) / 120000 ≤ de) (he1 : de ≤ (166020 : ℝ) / 120000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b5art5_00ba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
