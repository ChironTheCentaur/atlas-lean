/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi11Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi11Iso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi11Iso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi11Iso2

/-!
# Mixed Isolated Block (Final) for `[0.5030, 0.5060] x [0.9500, 1.0000]` (`P46-C2b-7`)

Iso cells `(1, 1)..(1, 1)` for `lm1Hi11` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi11_iso_1_1 :
    lm1Hi11_isoCellOk 1 1 = true := by decide +kernel

theorem lm1Hi11_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm1Hi11_m11 lm1Hi11_m12 lm1Hi11_m22
      lm1Hi11_pPos lm1Hi11_pNeg
      503 506 950 1000 1000 36 1 18 36 2 2 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm1Hi11_iso_0_0
    | 1 => exact lm1Hi11_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact lm1Hi11_iso_1_0
    | 1 => exact lm1Hi11_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
