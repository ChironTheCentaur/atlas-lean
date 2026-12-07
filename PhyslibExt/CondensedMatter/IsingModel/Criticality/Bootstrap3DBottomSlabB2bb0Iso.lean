/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Iso0

/-!
# Mixed Isolated Block (Final) for `[0.5170, 0.5184] x [1.125000, 1.162500]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `botB2bb0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb0_iso_0_1 :
    botB2bb0_isoCellOk 0 1 = true := by decide +kernel

theorem botB2bb0_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_pPos botB2bb0_pNeg
      5170 5184 11250 11625 10000 36 1 18 36 1 2 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact botB2bb0_iso_0_0
    | 1 => exact botB2bb0_iso_0_1
    | _ + 2 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
