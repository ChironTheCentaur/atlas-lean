/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A01bSemPC

/-!
# Tile `b3a_01b`: root on the parent continuum (`P46-C2B` switch)

`b3a_01b_excluded` keeps its statement; the proof is `b3a_01b_excluded_sem` from
`Bootstrap3DBotB3A01bSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b3a_01b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (6045 : ℝ) / 5000 ≤ de) (he1 : de ≤ (6060 : ℝ) / 5000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b3a_01b_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
