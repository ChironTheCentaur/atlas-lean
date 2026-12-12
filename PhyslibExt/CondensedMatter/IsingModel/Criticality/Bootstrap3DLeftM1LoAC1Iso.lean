/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Iso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Iso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Iso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Iso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Iso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Iso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1Iso6

/-!
# Mixed Isolated Block (Final) for `[0.5010, 0.5030] x [0.5000, 0.5050]` (`P46-C2b-7`)

Iso cells `(3, 4)..(3, 7)` for `lm1LoAC1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoAC1_iso_3_4 :
    lm1LoAC1_isoCellOk 3 4 = true := by decide +kernel
private theorem lm1LoAC1_iso_3_5 :
    lm1LoAC1_isoCellOk 3 5 = true := by decide +kernel
private theorem lm1LoAC1_iso_3_6 :
    lm1LoAC1_isoCellOk 3 6 = true := by decide +kernel
private theorem lm1LoAC1_iso_3_7 :
    lm1LoAC1_isoCellOk 3 7 = true := by decide +kernel

theorem lm1LoAC1_iso_ok :
    checkIsoQuad2HalfPoleSubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm1LoAC1_m11 lm1LoAC1_m12 lm1LoAC1_m22
      lm1LoAC1_pPos lm1LoAC1_pNeg
      501 503 500 505 1000 12 1 6 12 4 8
      true false = true := by
  refine checkIsoQuad2HalfPoleSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm1LoAC1_iso_0_0
    | 1 => exact lm1LoAC1_iso_0_1
    | 2 => exact lm1LoAC1_iso_0_2
    | 3 => exact lm1LoAC1_iso_0_3
    | 4 => exact lm1LoAC1_iso_0_4
    | 5 => exact lm1LoAC1_iso_0_5
    | 6 => exact lm1LoAC1_iso_0_6
    | 7 => exact lm1LoAC1_iso_0_7
    | _ + 8 => omega
  | 1 =>
    match j with
    | 0 => exact lm1LoAC1_iso_1_0
    | 1 => exact lm1LoAC1_iso_1_1
    | 2 => exact lm1LoAC1_iso_1_2
    | 3 => exact lm1LoAC1_iso_1_3
    | 4 => exact lm1LoAC1_iso_1_4
    | 5 => exact lm1LoAC1_iso_1_5
    | 6 => exact lm1LoAC1_iso_1_6
    | 7 => exact lm1LoAC1_iso_1_7
    | _ + 8 => omega
  | 2 =>
    match j with
    | 0 => exact lm1LoAC1_iso_2_0
    | 1 => exact lm1LoAC1_iso_2_1
    | 2 => exact lm1LoAC1_iso_2_2
    | 3 => exact lm1LoAC1_iso_2_3
    | 4 => exact lm1LoAC1_iso_2_4
    | 5 => exact lm1LoAC1_iso_2_5
    | 6 => exact lm1LoAC1_iso_2_6
    | 7 => exact lm1LoAC1_iso_2_7
    | _ + 8 => omega
  | 3 =>
    match j with
    | 0 => exact lm1LoAC1_iso_3_0
    | 1 => exact lm1LoAC1_iso_3_1
    | 2 => exact lm1LoAC1_iso_3_2
    | 3 => exact lm1LoAC1_iso_3_3
    | 4 => exact lm1LoAC1_iso_3_4
    | 5 => exact lm1LoAC1_iso_3_5
    | 6 => exact lm1LoAC1_iso_3_6
    | 7 => exact lm1LoAC1_iso_3_7
    | _ + 8 => omega
  | _ + 4 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
