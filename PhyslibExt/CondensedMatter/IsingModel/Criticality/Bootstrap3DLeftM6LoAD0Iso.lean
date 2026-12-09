/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD0Iso0

/-!
# Mixed Isolated Block (Final) for `[0.5120, 0.5145] x [0.5120, 0.5200]` (`P46-C2b-7`)

Iso cells `(1, 0)..(1, 1)` for `lm6LoAD0` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAD0_iso_1_0 :
    lm6LoAD0_isoCellOk 1 0 = true := by decide +kernel
private theorem lm6LoAD0_iso_1_1 :
    lm6LoAD0_isoCellOk 1 1 = true := by decide +kernel

theorem lm6LoAD0_iso_ok :
    checkIsoQuad2SubGrid s20_scale 9 30 s20_sqrt2I s20_roots
      lm6LoAD0_m11 lm6LoAD0_m12 lm6LoAD0_m22
      lm6LoAD0_pPos lm6LoAD0_pNeg
      1024 1029 1024 1040 2000 20 1 10 20 2 2 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm6LoAD0_iso_0_0
    | 1 => exact lm6LoAD0_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact lm6LoAD0_iso_1_0
    | 1 => exact lm6LoAD0_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
