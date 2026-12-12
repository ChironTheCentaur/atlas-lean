/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA00Iso0

/-!
# Mixed Isolated Block (Final) for `[0.5120, 0.5145] x [0.9000, 0.9500]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `lm6HiA00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA00_iso_0_1 :
    lm6HiA00_isoCellOk 0 1 = true := by decide +kernel

theorem lm6HiA00_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm6HiA00_m11 lm6HiA00_m12 lm6HiA00_m22
      lm6HiA00_pPos lm6HiA00_pNeg
      1024 1029 1800 1900 2000 36 1 18 36 1 2 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm6HiA00_iso_0_0
    | 1 => exact lm6HiA00_iso_0_1
    | _ + 2 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
