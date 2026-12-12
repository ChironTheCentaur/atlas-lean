/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B34bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B34bbIso0

/-!
# Mixed Iso (Final) for `[0.51125,0.512]x[1.3225,1.325]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `m5b_34bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_34bb_iso_0_1 :
    m5b_34bb_isoCellOk 0 1 = true := by decide +kernel

theorem m5b_34bb_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s35_scale 11 35 s35_sqrt2I s35_roots
      m5b_34bb_m11 m5b_34bb_m12 m5b_34bb_m22
      m5b_34bb_pPos m5b_34bb_pNeg
      2045 2048 5290 5300 4000 48 1 24 48 1 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact m5b_34bb_iso_0_0
    | 1 => exact m5b_34bb_iso_0_1
    | _ + 2 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
