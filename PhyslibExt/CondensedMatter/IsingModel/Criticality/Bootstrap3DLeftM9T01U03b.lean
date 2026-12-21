/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bSemPC

/-!
# Tile `m9t01u_03b`: root on the parent continuum (`P46-C2B` switch)

`m9t01u_03b_excluded` keeps its statement; the proof is `m9t01u_03b_excluded_sem` from
`Bootstrap3DLeftM9T01U03bSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9t01u_03b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1033 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1034 : ℝ) / 2000)
    (he0 : (2771 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2772 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t01u_03b_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
