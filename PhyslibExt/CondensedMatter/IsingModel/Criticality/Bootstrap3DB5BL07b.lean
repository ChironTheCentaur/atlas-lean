/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL07bSemPC

/-!
# Tile `b5bl_07b`: root on the parent continuum (`P46-C2B` switch)

`b5bl_07b_excluded` keeps its statement; the proof is `b5bl_07b_excluded_sem` from
`Bootstrap3DB5BL07bSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b5bl_07b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (41444 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (41472 : ℝ) / 80000)
    (he0 : (110905 : ℝ) / 80000 ≤ de) (he1 : de ≤ (110980 : ℝ) / 80000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b5bl_07b_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
