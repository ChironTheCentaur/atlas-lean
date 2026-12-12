/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbIso2

/-!
# Mixed Isolated Block (Final) for `[0.5145, 0.5170] x [1.0375, 1.0500]` (`P46-C2b-7`)

Iso cells `(1, 1)..(1, 1)` for `lm6HiA12bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12bb_iso_1_1 :
    lm6HiA12bb_isoCellOk 1 1 = true := by decide +kernel

theorem lm6HiA12bb_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm6HiA12bb_m11 lm6HiA12bb_m12 lm6HiA12bb_m22
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      1029 1034 2075 2100 2000 40 1 20 40 2 2 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm6HiA12bb_iso_0_0
    | 1 => exact lm6HiA12bb_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact lm6HiA12bb_iso_1_0
    | 1 => exact lm6HiA12bb_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
