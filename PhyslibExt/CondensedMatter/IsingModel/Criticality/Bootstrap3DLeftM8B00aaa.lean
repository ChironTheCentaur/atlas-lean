/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B00aaaSemPC

/-!
# Tile `m8b_00aaa`: root on the parent continuum (`P46-C2B` switch)

`m8b_00aaa_excluded` keeps its statement; the proof is `m8b_00aaa_excluded_sem` from
`Bootstrap3DLeftM8B00aaaSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m8b_00aaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2060 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2062 : ℝ) / 4000)
    (he0 : (5120 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5125 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m8b_00aaa_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
