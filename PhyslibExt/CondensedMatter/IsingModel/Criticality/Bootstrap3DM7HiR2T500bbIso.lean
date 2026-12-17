/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T500bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T500bbIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T500bbIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T500bbIso2

/-!
# Mixed Iso (Final) for `[0.514625,0.515]x[1.371375,1.372]` (`P46-C2b-7`)

Iso cells `(1, 1)..(1, 1)` for `m7hr2t5_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t5_00bb_iso_1_1 :
    m7hr2t5_00bb_isoCellOk 1 1 = true := by decide +kernel

theorem m7hr2t5_00bb_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s35_scale 11 35 s35_sqrt2I s35_roots
      m7hr2t5_00bb_m11 m7hr2t5_00bb_m12 m7hr2t5_00bb_m22
      m7hr2t5_00bb_pPos m7hr2t5_00bb_pNeg
      4117 4120 10971 10976 8000 48 1 24 48 2 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact m7hr2t5_00bb_iso_0_0
    | 1 => exact m7hr2t5_00bb_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact m7hr2t5_00bb_iso_1_0
    | 1 => exact m7hr2t5_00bb_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
