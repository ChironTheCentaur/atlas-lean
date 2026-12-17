/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAC1Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAC1Iso0

/-!
# Mixed Isolated Block (Final) for `[0.5145, 0.5170] x [0.5000, 0.5050]` (`P46-C2b-7`)

Iso cells `(1, 0)..(1, 1)` for `lm6LoAC1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAC1_iso_1_0 :
    lm6LoAC1_isoCellOk 1 0 = true := by decide +kernel
private theorem lm6LoAC1_iso_1_1 :
    lm6LoAC1_isoCellOk 1 1 = true := by decide +kernel

theorem lm6LoAC1_iso_ok :
    checkIsoQuad2HalfPoleSubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm6LoAC1_m11 lm6LoAC1_m12 lm6LoAC1_m22
      lm6LoAC1_pPos lm6LoAC1_pNeg
      1029 1034 1000 1010 2000 16 1 8 16 2 2
      true false = true := by
  refine checkIsoQuad2HalfPoleSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm6LoAC1_iso_0_0
    | 1 => exact lm6LoAC1_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact lm6LoAC1_iso_1_0
    | 1 => exact lm6LoAC1_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
