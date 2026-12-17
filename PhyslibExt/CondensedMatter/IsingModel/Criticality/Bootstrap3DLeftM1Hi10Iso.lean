/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Iso14

/-!
# Mixed Isolated Block (Final) for `[0.5030, 0.5060] x [0.9000, 0.9500]` (`P46-C2b-7`)

Iso cells `(3, 3)..(3, 3)` for `lm1Hi10` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi10_iso_3_3 :
    lm1Hi10_isoCellOk 3 3 = true := by decide +kernel

theorem lm1Hi10_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm1Hi10_m11 lm1Hi10_m12 lm1Hi10_m22
      lm1Hi10_pPos lm1Hi10_pNeg
      503 506 900 950 1000 36 1 18 36 4 4 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm1Hi10_iso_0_0
    | 1 => exact lm1Hi10_iso_0_1
    | 2 => exact lm1Hi10_iso_0_2
    | 3 => exact lm1Hi10_iso_0_3
    | _ + 4 => omega
  | 1 =>
    match j with
    | 0 => exact lm1Hi10_iso_1_0
    | 1 => exact lm1Hi10_iso_1_1
    | 2 => exact lm1Hi10_iso_1_2
    | 3 => exact lm1Hi10_iso_1_3
    | _ + 4 => omega
  | 2 =>
    match j with
    | 0 => exact lm1Hi10_iso_2_0
    | 1 => exact lm1Hi10_iso_2_1
    | 2 => exact lm1Hi10_iso_2_2
    | 3 => exact lm1Hi10_iso_2_3
    | _ + 4 => omega
  | 3 =>
    match j with
    | 0 => exact lm1Hi10_iso_3_0
    | 1 => exact lm1Hi10_iso_3_1
    | 2 => exact lm1Hi10_iso_3_2
    | 3 => exact lm1Hi10_iso_3_3
    | _ + 4 => omega
  | _ + 4 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
