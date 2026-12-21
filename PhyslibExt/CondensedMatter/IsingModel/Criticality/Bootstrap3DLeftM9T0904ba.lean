/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904baSemPC

/-!
# Tile `m9t09_04ba`: root on the parent continuum (`P46-C2B` switch)

`m9t09_04ba_excluded` keeps its statement; the proof is `m9t09_04ba_excluded_sem` from
`Bootstrap3DLeftM9T0904baSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9t09_04ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2066 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2067 : ℝ) / 4000)
    (he0 : (5600 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5602 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t09_04ba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
