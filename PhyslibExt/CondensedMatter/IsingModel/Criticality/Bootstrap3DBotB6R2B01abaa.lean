/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01abaaSemPC

/-!
# Tile `b6r2b_01abaa`: root on the parent continuum (`P46-C2B` switch)

`b6r2b_01abaa_excluded` keeps its statement; the proof is `b6r2b_01abaa_excluded_sem` from
`Bootstrap3DBotB6R2B01abaaSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r2b_01abaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (41416 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (41423 : ℝ) / 80000)
    (he0 : (111860 : ℝ) / 80000 ≤ de) (he1 : de ≤ (111870 : ℝ) / 80000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r2b_01abaa_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
