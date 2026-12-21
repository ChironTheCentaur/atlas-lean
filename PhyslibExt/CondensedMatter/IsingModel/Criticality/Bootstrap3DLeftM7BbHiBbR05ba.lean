/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR05baSemPC

/-!
# Tile `m7hbbr_05ba`: root on the parent continuum (`P46-C2B` switch)

`m7hbbr_05ba_excluded` keeps its statement; the proof is `m7hbbr_05ba_excluded_sem` from
`Bootstrap3DLeftM7BbHiBbR05baSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m7hbbr_05ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (32936 : ℝ) / 64000 ≤ ds) (hs1 : ds ≤ (32960 : ℝ) / 64000)
    (he0 : (88050 : ℝ) / 64000 ≤ de) (he1 : de ≤ (88095 : ℝ) / 64000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7hbbr_05ba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
