/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR05aSemPC

/-!
# Tile `m7hbbr_05a`: root on the parent continuum (`P46-C2B` switch)

`m7hbbr_05a_excluded` keeps its statement; the proof is `m7hbbr_05a_excluded_sem` from
`Bootstrap3DLeftM7BbHiBbR05aSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m7hbbr_05a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (16456 : ℝ) / 32000 ≤ ds) (hs1 : ds ≤ (16468 : ℝ) / 32000)
    (he0 : (44025 : ℝ) / 32000 ≤ de) (he1 : de ≤ (44070 : ℝ) / 32000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7hbbr_05a_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
