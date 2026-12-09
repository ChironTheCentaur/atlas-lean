/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbIso6

/-!
# Mixed Isolated Block (Final) for `[0.5170, 0.5184] x [1.1976563, 1.2000000]` (`P46-C2b-7`)

Iso cells `(1, 3)..(1, 3)` for `botB2bb1bbbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bbbb_iso_1_3 :
    botB2bb1bbbb_isoCellOk 1 3 = true := by decide +kernel

theorem botB2bb1bbbb_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      botB2bb1bbbb_m11 botB2bb1bbbb_m12 botB2bb1bbbb_m22
      botB2bb1bbbb_pPos botB2bb1bbbb_pNeg
      82720 82944 191625 192000 160000 40 1 20 40 2 4 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact botB2bb1bbbb_iso_0_0
    | 1 => exact botB2bb1bbbb_iso_0_1
    | 2 => exact botB2bb1bbbb_iso_0_2
    | 3 => exact botB2bb1bbbb_iso_0_3
    | _ + 4 => omega
  | 1 =>
    match j with
    | 0 => exact botB2bb1bbbb_iso_1_0
    | 1 => exact botB2bb1bbbb_iso_1_1
    | 2 => exact botB2bb1bbbb_iso_1_2
    | 3 => exact botB2bb1bbbb_iso_1_3
    | _ + 4 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
