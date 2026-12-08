/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abIso0

/-!
# Mixed Isolated Block (Final) for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13ab_iso_0_1 :
    lm1Hi13ab_isoCellOk 0 1 = true := by decide +kernel

theorem lm1Hi13ab_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      2012 2018 4225 4360 4000 36 1 18 36 1 2 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm1Hi13ab_iso_0_0
    | 1 => exact lm1Hi13ab_iso_0_1
    | _ + 2 => omega
  | _ + 1 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
