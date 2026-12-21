/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaSemPC

/-!
# Tile `m7ba_09bba`: root on the parent continuum (`P46-C2B` switch)

`m7ba_09bba_excluded` keeps its statement; the proof is `m7ba_09bba_excluded_sem` from
`Bootstrap3DLeftM7Ba09bbaSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m7ba_09bba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2057 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2060 : ℝ) / 4000)
    (he0 : (5170 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5175 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7ba_09bba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
