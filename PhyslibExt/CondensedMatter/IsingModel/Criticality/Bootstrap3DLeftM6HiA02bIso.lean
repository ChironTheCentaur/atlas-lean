/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso15
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso16
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso17
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso18
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso19
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso20
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso21
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso22
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso23
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso24
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso25
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso26
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso27
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso28
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso29
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bIso30

/-!
# Mixed Isolated Block (Final) for `[0.5120, 0.5145] x [1.0250, 1.0500]` (`P46-C2b-7`)

Iso cells `(3, 7)..(3, 7)` for `lm6HiA02b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA02b_iso_3_7 :
    lm6HiA02b_isoCellOk 3 7 = true := by decide +kernel

theorem lm6HiA02b_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_pPos lm6HiA02b_pNeg
      1024 1029 2050 2100 2000 40 1 20 40 4 8 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm6HiA02b_iso_0_0
    | 1 => exact lm6HiA02b_iso_0_1
    | 2 => exact lm6HiA02b_iso_0_2
    | 3 => exact lm6HiA02b_iso_0_3
    | 4 => exact lm6HiA02b_iso_0_4
    | 5 => exact lm6HiA02b_iso_0_5
    | 6 => exact lm6HiA02b_iso_0_6
    | 7 => exact lm6HiA02b_iso_0_7
    | _ + 8 => omega
  | 1 =>
    match j with
    | 0 => exact lm6HiA02b_iso_1_0
    | 1 => exact lm6HiA02b_iso_1_1
    | 2 => exact lm6HiA02b_iso_1_2
    | 3 => exact lm6HiA02b_iso_1_3
    | 4 => exact lm6HiA02b_iso_1_4
    | 5 => exact lm6HiA02b_iso_1_5
    | 6 => exact lm6HiA02b_iso_1_6
    | 7 => exact lm6HiA02b_iso_1_7
    | _ + 8 => omega
  | 2 =>
    match j with
    | 0 => exact lm6HiA02b_iso_2_0
    | 1 => exact lm6HiA02b_iso_2_1
    | 2 => exact lm6HiA02b_iso_2_2
    | 3 => exact lm6HiA02b_iso_2_3
    | 4 => exact lm6HiA02b_iso_2_4
    | 5 => exact lm6HiA02b_iso_2_5
    | 6 => exact lm6HiA02b_iso_2_6
    | 7 => exact lm6HiA02b_iso_2_7
    | _ + 8 => omega
  | 3 =>
    match j with
    | 0 => exact lm6HiA02b_iso_3_0
    | 1 => exact lm6HiA02b_iso_3_1
    | 2 => exact lm6HiA02b_iso_3_2
    | 3 => exact lm6HiA02b_iso_3_3
    | 4 => exact lm6HiA02b_iso_3_4
    | 5 => exact lm6HiA02b_iso_3_5
    | 6 => exact lm6HiA02b_iso_3_6
    | 7 => exact lm6HiA02b_iso_3_7
    | _ + 8 => omega
  | _ + 4 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
