/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Iso14

/-!
# Mixed Isolated Block (Final) for `[0.5145, 0.5170] x [1.05000, 1.08750]` (`P46-C2b-7`)

Iso cells `(1, 7)..(1, 7)` for `lm6HiB10` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB10_iso_1_7 :
    lm6HiB10_isoCellOk 1 7 = true := by decide +kernel

theorem lm6HiB10_iso_ok :
    checkIsoQuad2SubGrid s20_scale 7 30 s20_sqrt2I s20_roots
      lm6HiB10_m11 lm6HiB10_m12 lm6HiB10_m22
      lm6HiB10_pPos lm6HiB10_pNeg
      1029 1034 2100 2175 2000 40 1 20 40 2 8 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact lm6HiB10_iso_0_0
    | 1 => exact lm6HiB10_iso_0_1
    | 2 => exact lm6HiB10_iso_0_2
    | 3 => exact lm6HiB10_iso_0_3
    | 4 => exact lm6HiB10_iso_0_4
    | 5 => exact lm6HiB10_iso_0_5
    | 6 => exact lm6HiB10_iso_0_6
    | 7 => exact lm6HiB10_iso_0_7
    | _ + 8 => omega
  | 1 =>
    match j with
    | 0 => exact lm6HiB10_iso_1_0
    | 1 => exact lm6HiB10_iso_1_1
    | 2 => exact lm6HiB10_iso_1_2
    | 3 => exact lm6HiB10_iso_1_3
    | 4 => exact lm6HiB10_iso_1_4
    | 5 => exact lm6HiB10_iso_1_5
    | 6 => exact lm6HiB10_iso_1_6
    | 7 => exact lm6HiB10_iso_1_7
    | _ + 8 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
