/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso15
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso16
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso17
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso18
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso19
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso20
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso21
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso22
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso23
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso24
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso25
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso26
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso27
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso28
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso29
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaIso30

/-!
# Mixed Isolated Block (Final) for `[0.5120, 0.5132] x [1.190625, 1.200000]` (`P46-C2b-7`)

Iso cells `(3, 7)..(3, 7)` for `lm6HiB03bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB03bba_iso_3_7 :
    lm6HiB03bba_isoCellOk 3 7 = true := by decide +kernel

theorem lm6HiB03bba_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm6HiB03bba_m11 lm6HiB03bba_m12 lm6HiB03bba_m22
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      4096 4106 9525 9600 8000 40 1 20 40 4 8 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm6HiB03bba_iso_0_0
    | 1 => exact lm6HiB03bba_iso_0_1
    | 2 => exact lm6HiB03bba_iso_0_2
    | 3 => exact lm6HiB03bba_iso_0_3
    | 4 => exact lm6HiB03bba_iso_0_4
    | 5 => exact lm6HiB03bba_iso_0_5
    | 6 => exact lm6HiB03bba_iso_0_6
    | 7 => exact lm6HiB03bba_iso_0_7
    | _ + 8 => omega
  | 1 =>
    match j with
    | 0 => exact lm6HiB03bba_iso_1_0
    | 1 => exact lm6HiB03bba_iso_1_1
    | 2 => exact lm6HiB03bba_iso_1_2
    | 3 => exact lm6HiB03bba_iso_1_3
    | 4 => exact lm6HiB03bba_iso_1_4
    | 5 => exact lm6HiB03bba_iso_1_5
    | 6 => exact lm6HiB03bba_iso_1_6
    | 7 => exact lm6HiB03bba_iso_1_7
    | _ + 8 => omega
  | 2 =>
    match j with
    | 0 => exact lm6HiB03bba_iso_2_0
    | 1 => exact lm6HiB03bba_iso_2_1
    | 2 => exact lm6HiB03bba_iso_2_2
    | 3 => exact lm6HiB03bba_iso_2_3
    | 4 => exact lm6HiB03bba_iso_2_4
    | 5 => exact lm6HiB03bba_iso_2_5
    | 6 => exact lm6HiB03bba_iso_2_6
    | 7 => exact lm6HiB03bba_iso_2_7
    | _ + 8 => omega
  | 3 =>
    match j with
    | 0 => exact lm6HiB03bba_iso_3_0
    | 1 => exact lm6HiB03bba_iso_3_1
    | 2 => exact lm6HiB03bba_iso_3_2
    | 3 => exact lm6HiB03bba_iso_3_3
    | 4 => exact lm6HiB03bba_iso_3_4
    | 5 => exact lm6HiB03bba_iso_3_5
    | 6 => exact lm6HiB03bba_iso_3_6
    | 7 => exact lm6HiB03bba_iso_3_7
    | _ + 8 => omega
  | _ + 4 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
