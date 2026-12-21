/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04babSemPC

/-!
# Tile `b5bl_04bab`: root on the parent continuum (`P46-C2B` switch)

`b5bl_04bab_excluded` keeps its statement; the proof is `b5bl_04bab_excluded_sem` from
`Bootstrap3DB5BL04babSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b5bl_04bab_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82916 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82944 : ℝ) / 160000)
    (he0 : (221360 : ℝ) / 160000 ≤ de) (he1 : de ≤ (221435 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b5bl_04bab_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
