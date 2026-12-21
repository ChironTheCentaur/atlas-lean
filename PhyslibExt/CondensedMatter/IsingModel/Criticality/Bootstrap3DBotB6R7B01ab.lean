/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01abSemPC

/-!
# Tile `b6r7b_01ab`: root on the parent continuum (`P46-C2B` switch)

`b6r7b_01ab_excluded` keeps its statement; the proof is `b6r7b_01ab_excluded_sem` from
`Bootstrap3DBotB6R7B01abSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r7b_01ab_excluded.{u, v} {ds de : ℝ}
    (hs0 : (207115 : ℝ) / 400000 ≤ ds) (hs1 : ds ≤ (207150 : ℝ) / 400000)
    (he0 : (559966 : ℝ) / 400000 ≤ de) (he1 : de ≤ (559992 : ℝ) / 400000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r7b_01ab_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
