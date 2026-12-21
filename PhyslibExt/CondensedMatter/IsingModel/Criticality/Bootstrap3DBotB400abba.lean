/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abbaSemPC

/-!
# Tile `b4_00abba`: root on the parent continuum (`P46-C2B` switch)

`b4_00abba_excluded` keeps its statement; the proof is `b4_00abba_excluded_sem` from
`Bootstrap3DBotB400abbaSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b4_00abba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (10354 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (10361 : ℝ) / 20000)
    (he0 : (26425 : ℝ) / 20000 ≤ de) (he1 : de ≤ (26450 : ℝ) / 20000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b4_00abba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
