/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02bSemPC

/-!
# Tile `m9aba_02b`: root on the parent continuum (`P46-C2B` switch)

`m9aba_02b_excluded` keeps its statement; the proof is `m9aba_02b_excluded_sem` from
`Bootstrap3DLeftM9ABA02bSemPC` (parent continuum + tile gap boxes).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9aba_02b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (8248 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (8256 : ℝ) / 16000)
    (he0 : (22010 : ℝ) / 16000 ≤ de) (he1 : de ≤ (22035 : ℝ) / 16000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9aba_02b_excluded_sem hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
