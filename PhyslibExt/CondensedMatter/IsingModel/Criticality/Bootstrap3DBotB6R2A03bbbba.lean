/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03bbbbaSemPC

/-!
# Tile `b6r2a_03bbbba`: root on the parent continuum (`P46-C2B` switch)

`b6r2a_03bbbba_excluded` keeps its statement; the proof is `b6r2a_03bbbba_excluded_sem` from
`Bootstrap3DBotB6R2A03bbbbaSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r2a_03bbbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82818 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82825 : ℝ) / 160000)
    (he0 : (223740 : ℝ) / 160000 ≤ de) (he1 : de ≤ (223760 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r2a_03bbbba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
