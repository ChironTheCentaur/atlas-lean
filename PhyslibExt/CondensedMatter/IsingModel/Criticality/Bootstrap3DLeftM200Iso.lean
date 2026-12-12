/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM200Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM200Iso0

/-!
# Mixed Isolated Block (Final) for `[0.5030, 0.5045] x [1.0900, 1.1025]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `lm200` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm200_iso_0_1 :
    lm200_isoCellOk 0 1 = true := by decide +kernel

theorem lm200_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s25_scale 9 35 s25_sqrt2I s25_roots
      lm200_m11 lm200_m12 lm200_m22
      lm200_pPos lm200_pNeg
      1006 1009 2180 2205 2000 40 1 20 40 1 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm200_iso_0_0
    | 1 => exact lm200_iso_0_1
    | _ + 2 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
