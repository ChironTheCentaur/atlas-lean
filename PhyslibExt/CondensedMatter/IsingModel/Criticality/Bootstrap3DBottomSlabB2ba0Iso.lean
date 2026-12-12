/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Iso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Iso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Iso2

/-!
# Mixed Isolated Block (Final) for `[0.5170, 0.5184] x [1.0500, 1.0875]` (`P46-C2b-7`)

Iso cells `(0, 3)..(0, 3)` for `botB2ba0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba0_iso_0_3 :
    botB2ba0_isoCellOk 0 3 = true := by decide +kernel

theorem botB2ba0_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_pPos botB2ba0_pNeg
      5170 5184 10500 10875 10000 40 1 20 40 1 4 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact botB2ba0_iso_0_0
    | 1 => exact botB2ba0_iso_0_1
    | 2 => exact botB2ba0_iso_0_2
    | 3 => exact botB2ba0_iso_0_3
    | _ + 4 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
