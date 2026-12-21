/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bababSemPC

/-!
# Tile `b4_10babab`: root on the parent continuum (`P46-C2B` switch)

`b4_10babab_excluded` keeps its statement; the proof is `b4_10babab_excluded_sem` from
`Bootstrap3DBotB410bababSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b4_10babab_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20680 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20694 : ℝ) / 40000)
    (he0 : (54975 : ℝ) / 40000 ≤ de) (he1 : de ≤ (55000 : ℝ) / 40000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b4_10babab_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
