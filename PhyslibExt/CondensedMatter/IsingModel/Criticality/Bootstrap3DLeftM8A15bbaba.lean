/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaSemPC

/-!
# Tile `m8a_15bbaba`: root on the parent continuum (`P46-C2B` switch)

`m8a_15bbaba_excluded` keeps its statement; the proof is `m8a_15bbaba_excluded_sem` from
`Bootstrap3DLeftM8A15bbabaSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m8a_15bbaba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4120 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4122 : ℝ) / 8000)
    (he0 : (10235 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10240 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m8a_15bbaba_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
