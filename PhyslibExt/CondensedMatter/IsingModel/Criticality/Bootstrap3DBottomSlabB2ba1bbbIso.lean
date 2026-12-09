/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbIso2

/-!
# Mixed Isolated Block (Final) for `[0.5170, 0.5184] x [1.120313, 1.125000]` (`P46-C2b-7`)

Iso cells `(1, 1)..(1, 1)` for `botB2ba1bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bbb_iso_1_1 :
    botB2ba1bbb_isoCellOk 1 1 = true := by decide +kernel

theorem botB2ba1bbb_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      41360 41472 89625 90000 80000 40 1 20 40 2 2 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact botB2ba1bbb_iso_0_0
    | 1 => exact botB2ba1bbb_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact botB2ba1bbb_iso_1_0
    | 1 => exact botB2ba1bbb_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
