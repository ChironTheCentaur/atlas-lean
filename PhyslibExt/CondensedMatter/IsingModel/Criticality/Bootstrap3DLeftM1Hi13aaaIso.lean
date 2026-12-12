/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaIso14

/-!
# Mixed Isolated Block (Final) for `[0.5030, 0.5045] x [1.0450, 1.0562]` (`P46-C2b-7`)

Iso cells `(3, 3)..(3, 3)` for `lm1Hi13aaa` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13aaa_iso_3_3 :
    lm1Hi13aaa_isoCellOk 3 3 = true := by decide +kernel

theorem lm1Hi13aaa_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm1Hi13aaa_m11 lm1Hi13aaa_m12 lm1Hi13aaa_m22
      lm1Hi13aaa_pPos lm1Hi13aaa_pNeg
      2012 2018 4180 4225 4000 40 1 20 40 4 4 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm1Hi13aaa_iso_0_0
    | 1 => exact lm1Hi13aaa_iso_0_1
    | 2 => exact lm1Hi13aaa_iso_0_2
    | 3 => exact lm1Hi13aaa_iso_0_3
    | _ + 4 => omega
  | 1 =>
    match j with
    | 0 => exact lm1Hi13aaa_iso_1_0
    | 1 => exact lm1Hi13aaa_iso_1_1
    | 2 => exact lm1Hi13aaa_iso_1_2
    | 3 => exact lm1Hi13aaa_iso_1_3
    | _ + 4 => omega
  | 2 =>
    match j with
    | 0 => exact lm1Hi13aaa_iso_2_0
    | 1 => exact lm1Hi13aaa_iso_2_1
    | 2 => exact lm1Hi13aaa_iso_2_2
    | 3 => exact lm1Hi13aaa_iso_2_3
    | _ + 4 => omega
  | 3 =>
    match j with
    | 0 => exact lm1Hi13aaa_iso_3_0
    | 1 => exact lm1Hi13aaa_iso_3_1
    | 2 => exact lm1Hi13aaa_iso_3_2
    | 3 => exact lm1Hi13aaa_iso_3_3
    | _ + 4 => omega
  | _ + 4 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
