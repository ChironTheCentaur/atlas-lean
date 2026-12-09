/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT0aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT0aIso0

/-!
# Mixed Isolated Block (Final) for `[0.5120, 0.5145] x [0.6250, 0.6750]` (`P46-C2b-7`)

Iso cells `(0, 2)..(0, 3)` for `lm6LoAT0a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAT0a_iso_0_2 :
    lm6LoAT0a_isoCellOk 0 2 = true := by decide +kernel
private theorem lm6LoAT0a_iso_0_3 :
    lm6LoAT0a_isoCellOk 0 3 = true := by decide +kernel

theorem lm6LoAT0a_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm6LoAT0a_m11 lm6LoAT0a_m12 lm6LoAT0a_m22
      lm6LoAT0a_pPos lm6LoAT0a_pNeg
      1024 1029 1250 1350 2000 20 1 10 20 1 4 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm6LoAT0a_iso_0_0
    | 1 => exact lm6LoAT0a_iso_0_1
    | 2 => exact lm6LoAT0a_iso_0_2
    | 3 => exact lm6LoAT0a_iso_0_3
    | _ + 4 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
