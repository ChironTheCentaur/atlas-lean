/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbSemPC

/-!
# Tile `m5b_35bbbbb`: root on the parent continuum (`P46-C2B` switch)

`m5b_35bbbbb_excluded` keeps its statement; the proof is `m5b_35bbbbb_excluded_sem` from
`Bootstrap3DLeftM5B35bbbbbSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m5b_35bbbbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4093 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4096 : ℝ) / 8000)
    (he0 : (10635 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10640 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m5b_35bbbbb_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
