/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB07bbbSemPC

/-!
# Tile `m9aab_07bbb`: root on the parent continuum (`P46-C2B` switch)

`m9aab_07bbb_excluded` keeps its statement; the proof is `m9aab_07bbb_excluded_sem` from
`Bootstrap3DLeftM9AAB07bbbSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9aab_07bbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (16536 : ℝ) / 32000 ≤ ds) (hs1 : ds ≤ (16544 : ℝ) / 32000)
    (he0 : (43895 : ℝ) / 32000 ≤ de) (he1 : de ≤ (43920 : ℝ) / 32000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9aab_07bbb_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
