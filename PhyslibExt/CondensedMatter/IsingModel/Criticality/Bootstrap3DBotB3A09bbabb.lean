/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbSemPC

/-!
# Tile `b3a_09bbabb`: root on the parent continuum (`P46-C2B` switch)

`b3a_09bbabb_excluded` keeps its statement; the proof is `b3a_09bbabb_excluded_sem` from
`Bootstrap3DBotB3A09bbabbSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b3a_09bbabb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (10347 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (10354 : ℝ) / 20000)
    (he0 : (25185 : ℝ) / 20000 ≤ de) (he1 : de ≤ (25200 : ℝ) / 20000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b3a_09bbabb_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
