/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso14

/-!
# Mixed Isolated Block (Final) for `[0.5170, 0.5184] x [1.115625, 1.120313]` (`P46-C2b-7`)

Iso cells `(3, 3)..(3, 3)` for `botB2ba1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bba_iso_3_3 :
    botB2ba1bba_isoCellOk 3 3 = true := by decide +kernel

theorem botB2ba1bba_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      botB2ba1bba_m11 botB2ba1bba_m12 botB2ba1bba_m22
      botB2ba1bba_pPos botB2ba1bba_pNeg
      41360 41472 89250 89625 80000 44 1 22 44 4 4 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact botB2ba1bba_iso_0_0
    | 1 => exact botB2ba1bba_iso_0_1
    | 2 => exact botB2ba1bba_iso_0_2
    | 3 => exact botB2ba1bba_iso_0_3
    | _ + 4 => omega
  | 1 =>
    match j with
    | 0 => exact botB2ba1bba_iso_1_0
    | 1 => exact botB2ba1bba_iso_1_1
    | 2 => exact botB2ba1bba_iso_1_2
    | 3 => exact botB2ba1bba_iso_1_3
    | _ + 4 => omega
  | 2 =>
    match j with
    | 0 => exact botB2ba1bba_iso_2_0
    | 1 => exact botB2ba1bba_iso_2_1
    | 2 => exact botB2ba1bba_iso_2_2
    | 3 => exact botB2ba1bba_iso_2_3
    | _ + 4 => omega
  | 3 =>
    match j with
    | 0 => exact botB2ba1bba_iso_3_0
    | 1 => exact botB2ba1bba_iso_3_1
    | 2 => exact botB2ba1bba_iso_3_2
    | 3 => exact botB2ba1bba_iso_3_3
    | _ + 4 => omega
  | _ + 4 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
