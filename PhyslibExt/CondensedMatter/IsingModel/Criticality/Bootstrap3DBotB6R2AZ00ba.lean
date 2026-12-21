/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00baSemPC

/-!
# Tile `b6r2az_00ba`: root on the parent continuum (`P46-C2B` switch)

`b6r2az_00ba_excluded` keeps its statement; the proof is `b6r2az_00ba_excluded_sem` from
`Bootstrap3DBotB6R2AZ00baSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r2az_00ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20704 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20708 : ℝ) / 40000)
    (he0 : (55910 : ℝ) / 40000 ≤ de) (he1 : de ≤ (55915 : ℝ) / 40000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r2az_00ba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
