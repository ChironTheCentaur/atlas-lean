/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso15
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso16
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso17
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso18
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso19
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso20
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso21
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso22
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso23
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso24
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso25
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso26
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso27
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso28
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso29
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bIso30

/-!
# Mixed Isolated Block (Final) for `[0.5030, 0.5060] x [1.0225, 1.0450]` (`P46-C2b-7`)

Iso cells `(3, 7)..(3, 7)` for `lm1Hi12b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi12b_iso_3_7 :
    lm1Hi12b_isoCellOk 3 7 = true := by decide +kernel

theorem lm1Hi12b_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm1Hi12b_m11 lm1Hi12b_m12 lm1Hi12b_m22
      lm1Hi12b_pPos lm1Hi12b_pNeg
      1006 1012 2045 2090 2000 40 1 20 40 4 8 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm1Hi12b_iso_0_0
    | 1 => exact lm1Hi12b_iso_0_1
    | 2 => exact lm1Hi12b_iso_0_2
    | 3 => exact lm1Hi12b_iso_0_3
    | 4 => exact lm1Hi12b_iso_0_4
    | 5 => exact lm1Hi12b_iso_0_5
    | 6 => exact lm1Hi12b_iso_0_6
    | 7 => exact lm1Hi12b_iso_0_7
    | _ + 8 => omega
  | 1 =>
    match j with
    | 0 => exact lm1Hi12b_iso_1_0
    | 1 => exact lm1Hi12b_iso_1_1
    | 2 => exact lm1Hi12b_iso_1_2
    | 3 => exact lm1Hi12b_iso_1_3
    | 4 => exact lm1Hi12b_iso_1_4
    | 5 => exact lm1Hi12b_iso_1_5
    | 6 => exact lm1Hi12b_iso_1_6
    | 7 => exact lm1Hi12b_iso_1_7
    | _ + 8 => omega
  | 2 =>
    match j with
    | 0 => exact lm1Hi12b_iso_2_0
    | 1 => exact lm1Hi12b_iso_2_1
    | 2 => exact lm1Hi12b_iso_2_2
    | 3 => exact lm1Hi12b_iso_2_3
    | 4 => exact lm1Hi12b_iso_2_4
    | 5 => exact lm1Hi12b_iso_2_5
    | 6 => exact lm1Hi12b_iso_2_6
    | 7 => exact lm1Hi12b_iso_2_7
    | _ + 8 => omega
  | 3 =>
    match j with
    | 0 => exact lm1Hi12b_iso_3_0
    | 1 => exact lm1Hi12b_iso_3_1
    | 2 => exact lm1Hi12b_iso_3_2
    | 3 => exact lm1Hi12b_iso_3_3
    | 4 => exact lm1Hi12b_iso_3_4
    | 5 => exact lm1Hi12b_iso_3_5
    | 6 => exact lm1Hi12b_iso_3_6
    | 7 => exact lm1Hi12b_iso_3_7
    | _ + 8 => omega
  | _ + 4 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
