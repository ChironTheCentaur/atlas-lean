/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00bbbSemPC

/-!
# Tile `m7bbco_00bbb`: root on the parent continuum (`P46-C2B` switch)

`m7bbco_00bbb_excluded` keeps its statement; the proof is `m7bbco_00bbb_excluded_sem` from
`Bootstrap3DLeftM7BbCorner00bbbSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m7bbco_00bbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (8228 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (8240 : ℝ) / 16000)
    (he0 : (21705 : ℝ) / 16000 ≤ de) (he1 : de ≤ (21720 : ℝ) / 16000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7bbco_00bbb_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
