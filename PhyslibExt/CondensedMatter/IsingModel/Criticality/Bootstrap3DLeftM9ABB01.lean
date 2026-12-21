/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB01SemPC

/-!
# Tile `m9abb_01`: root on the parent continuum (`P46-C2B` switch)

`m9abb_01_excluded` keeps its statement; the proof is `m9abb_01_excluded_sem` from
`Bootstrap3DLeftM9ABB01SemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9abb_01_excluded.{u, v} {ds de : ℝ}
    (hs0 : (8240 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (8256 : ℝ) / 16000)
    (he0 : (22085 : ℝ) / 16000 ≤ de) (he1 : de ≤ (22110 : ℝ) / 16000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9abb_01_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
