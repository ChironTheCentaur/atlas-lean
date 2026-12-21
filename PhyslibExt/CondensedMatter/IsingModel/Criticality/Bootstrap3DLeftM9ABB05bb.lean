/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05bbSemPC

/-!
# Tile `m9abb_05bb`: root on the parent continuum (`P46-C2B` switch)

`m9abb_05bb_excluded` keeps its statement; the proof is `m9abb_05bb_excluded_sem` from
`Bootstrap3DLeftM9ABB05bbSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9abb_05bb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (16528 : ℝ) / 32000 ≤ ds) (hs1 : ds ≤ (16544 : ℝ) / 32000)
    (he0 : (44195 : ℝ) / 32000 ≤ de) (he1 : de ≤ (44220 : ℝ) / 32000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9abb_05bb_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
