/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00bSemPC

/-!
# Tile `m7bbsl_00b`: root on the parent continuum (`P46-C2B` switch)

`m7bbsl_00b_excluded` keeps its statement; the proof is `m7bbsl_00b_excluded_sem` from
`Bootstrap3DLeftM7BbStripL00bSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m7bbsl_00b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4096 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4108 : ℝ) / 8000)
    (he0 : (10845 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10860 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7bbsl_00b_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
