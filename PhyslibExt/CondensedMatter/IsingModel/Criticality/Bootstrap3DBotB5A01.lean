/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01SemPC

/-!
# Tile `b5a_01`: root on the parent continuum (`P46-C2B` switch)

`b5a_01_excluded` keeps its statement; the proof is `b5a_01_excluded_sem` from
`Bootstrap3DBotB5A01SemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b5a_01_excluded.{u, v} {ds de : ℝ}
    (hs0 : (31020 : ℝ) / 60000 ≤ ds) (hs1 : ds ≤ (31062 : ℝ) / 60000)
    (he0 : (82585 : ℝ) / 60000 ≤ de) (he1 : de ≤ (82670 : ℝ) / 60000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b5a_01_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
