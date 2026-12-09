/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD1Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD1Iso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD1Iso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD1Iso2

/-!
# Mixed Isolated Block (Final) for `[0.5145, 0.5170] x [0.5050, 0.5200]` (`P46-C2b-7`)

Iso cells `(0, 6)..(0, 7)` for `lm6LoAD1` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAD1_iso_0_6 :
    lm6LoAD1_isoCellOk 0 6 = true := by decide +kernel
private theorem lm6LoAD1_iso_0_7 :
    lm6LoAD1_isoCellOk 0 7 = true := by decide +kernel

theorem lm6LoAD1_iso_ok :
    checkIsoQuad2SubGrid s20_scale 9 30 s20_sqrt2I s20_roots
      lm6LoAD1_m11 lm6LoAD1_m12 lm6LoAD1_m22
      lm6LoAD1_pPos lm6LoAD1_pNeg
      1029 1034 1010 1040 2000 20 1 10 20 1 8 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm6LoAD1_iso_0_0
    | 1 => exact lm6LoAD1_iso_0_1
    | 2 => exact lm6LoAD1_iso_0_2
    | 3 => exact lm6LoAD1_iso_0_3
    | 4 => exact lm6LoAD1_iso_0_4
    | 5 => exact lm6LoAD1_iso_0_5
    | 6 => exact lm6LoAD1_iso_0_6
    | 7 => exact lm6LoAD1_iso_0_7
    | _ + 8 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
