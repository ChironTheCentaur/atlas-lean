/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S105SemPC

/-!
# Tile `b6s1_05`: root on the parent continuum (`P46-C2B` switch)

`b6s1_05_excluded` keeps its statement; the proof is `b6s1_05_excluded_sem` from
`Bootstrap3DBotB6S105SemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6s1_05_excluded.{u, v} {ds de : ℝ}
    (hs0 : (5177 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5184 : ℝ) / 10000)
    (he0 : (13925 : ℝ) / 10000 ≤ de) (he1 : de ≤ (13930 : ℝ) / 10000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6s1_05_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
