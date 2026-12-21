/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbaSemPC

/-!
# Tile `b6r3a_07bbba`: root on the parent continuum (`P46-C2B` switch)

`b6r3a_07bbba_excluded` keeps its statement; the proof is `b6r3a_07bbba_excluded_sem` from
`Bootstrap3DBotB6R3A07bbbaSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r3a_07bbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82818 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82825 : ℝ) / 160000)
    (he0 : (223820 : ℝ) / 160000 ≤ de) (he1 : de ≤ (223840 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r3a_07bbba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
