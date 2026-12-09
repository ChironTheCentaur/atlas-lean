/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bIso14

/-!
# Mixed Isolated Block (Final) for `[0.5060, 0.5090] x [0.99375, 1.0250]` (`P46-C2b-7`)

Iso cells `(3, 3)..(3, 3)` for `lm3HiA01b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA01b_iso_3_3 :
    lm3HiA01b_isoCellOk 3 3 = true := by decide +kernel

theorem lm3HiA01b_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm3HiA01b_m11 lm3HiA01b_m12 lm3HiA01b_m22
      lm3HiA01b_pPos lm3HiA01b_pNeg
      2024 2036 3975 4100 4000 36 1 18 36 4 4 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm3HiA01b_iso_0_0
    | 1 => exact lm3HiA01b_iso_0_1
    | 2 => exact lm3HiA01b_iso_0_2
    | 3 => exact lm3HiA01b_iso_0_3
    | _ + 4 => omega
  | 1 =>
    match j with
    | 0 => exact lm3HiA01b_iso_1_0
    | 1 => exact lm3HiA01b_iso_1_1
    | 2 => exact lm3HiA01b_iso_1_2
    | 3 => exact lm3HiA01b_iso_1_3
    | _ + 4 => omega
  | 2 =>
    match j with
    | 0 => exact lm3HiA01b_iso_2_0
    | 1 => exact lm3HiA01b_iso_2_1
    | 2 => exact lm3HiA01b_iso_2_2
    | 3 => exact lm3HiA01b_iso_2_3
    | _ + 4 => omega
  | 3 =>
    match j with
    | 0 => exact lm3HiA01b_iso_3_0
    | 1 => exact lm3HiA01b_iso_3_1
    | 2 => exact lm3HiA01b_iso_3_2
    | 3 => exact lm3HiA01b_iso_3_3
    | _ + 4 => omega
  | _ + 4 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
