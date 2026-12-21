/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner01baSemPC

/-!
# Tile `m7bbco_01ba`: root on the parent continuum (`P46-C2B` switch)

`m7bbco_01ba_excluded` keeps its statement; the proof is `m7bbco_01ba_excluded_sem` from
`Bootstrap3DLeftM7BbCorner01baSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m7bbco_01ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4108 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4114 : ℝ) / 8000)
    (he0 : (10875 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10890 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7bbco_01ba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
