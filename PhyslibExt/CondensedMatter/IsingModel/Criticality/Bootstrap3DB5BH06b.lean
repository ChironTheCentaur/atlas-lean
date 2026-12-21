/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH06bSemPC

/-!
# Tile `b5bh_06b`: root on the parent continuum (`P46-C2B` switch)

`b5bh_06b_excluded` keeps its statement; the proof is `b5bh_06b_excluded_sem` from
`Bootstrap3DB5BH06bSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b5bh_06b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (41444 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (41472 : ℝ) / 80000)
    (he0 : (111190 : ℝ) / 80000 ≤ de) (he1 : de ≤ (111255 : ℝ) / 80000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b5bh_06b_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
