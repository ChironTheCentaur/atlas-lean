/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02Iso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02Iso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02Iso2

/-!
# Mixed Isolated Block (Final) for `[0.5060, 0.5090] x [0.8000, 0.8500]` (`P46-C2b-7`)

Iso cells `(3, 0)..(3, 4)` for `lm3LoB02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB02_iso_3_0 :
    lm3LoB02_isoCellOk 3 0 = true := by decide +kernel
private theorem lm3LoB02_iso_3_1 :
    lm3LoB02_isoCellOk 3 1 = true := by decide +kernel
private theorem lm3LoB02_iso_3_2 :
    lm3LoB02_isoCellOk 3 2 = true := by decide +kernel
private theorem lm3LoB02_iso_3_3 :
    lm3LoB02_isoCellOk 3 3 = true := by decide +kernel
private theorem lm3LoB02_iso_3_4 :
    lm3LoB02_isoCellOk 3 4 = true := by decide +kernel

theorem lm3LoB02_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm3LoB02_m11 lm3LoB02_m12 lm3LoB02_m22
      lm3LoB02_pPos lm3LoB02_pNeg
      506 509 800 850 1000 20 1 10 20 4 5 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm3LoB02_iso_0_0
    | 1 => exact lm3LoB02_iso_0_1
    | 2 => exact lm3LoB02_iso_0_2
    | 3 => exact lm3LoB02_iso_0_3
    | 4 => exact lm3LoB02_iso_0_4
    | _ + 5 => omega
  | 1 =>
    match j with
    | 0 => exact lm3LoB02_iso_1_0
    | 1 => exact lm3LoB02_iso_1_1
    | 2 => exact lm3LoB02_iso_1_2
    | 3 => exact lm3LoB02_iso_1_3
    | 4 => exact lm3LoB02_iso_1_4
    | _ + 5 => omega
  | 2 =>
    match j with
    | 0 => exact lm3LoB02_iso_2_0
    | 1 => exact lm3LoB02_iso_2_1
    | 2 => exact lm3LoB02_iso_2_2
    | 3 => exact lm3LoB02_iso_2_3
    | 4 => exact lm3LoB02_iso_2_4
    | _ + 5 => omega
  | 3 =>
    match j with
    | 0 => exact lm3LoB02_iso_3_0
    | 1 => exact lm3LoB02_iso_3_1
    | 2 => exact lm3LoB02_iso_3_2
    | 3 => exact lm3LoB02_iso_3_3
    | 4 => exact lm3LoB02_iso_3_4
    | _ + 5 => omega
  | _ + 4 => omega

end Bootstrap3D
end Criticality
end Ising
end StatMech
