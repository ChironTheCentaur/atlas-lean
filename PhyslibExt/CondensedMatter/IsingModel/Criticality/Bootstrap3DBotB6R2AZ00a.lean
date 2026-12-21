/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00aSemPC

/-!
# Tile `b6r2az_00a`: root on the parent continuum (`P46-C2B` switch)

`b6r2az_00a_excluded` keeps its statement; the proof is `b6r2az_00a_excluded_sem` from
`Bootstrap3DBotB6R2AZ00aSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r2az_00a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (10350 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (10352 : ℝ) / 20000)
    (he0 : (27955 : ℝ) / 20000 ≤ de) (he1 : de ≤ (27960 : ℝ) / 20000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r2az_00a_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
