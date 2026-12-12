/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo00Iso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo00Iso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo00Iso2

/-!
# Mixed Iso (Final) for `[0.506,0.507]x[1.15,1.1575]` (`P46-C2b-7`)

Iso cells `(1, 1)..(1, 1)` for `m4lo_00` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_00_iso_1_1 :
    m4lo_00_isoCellOk 1 1 = true := by decide +kernel

theorem m4lo_00_iso_ok :
    checkIsoQuad2SubGrid s25_scale 9 35 s25_sqrt2I s25_roots
      m4lo_00_m11 m4lo_00_m12 m4lo_00_m22
      m4lo_00_pPos m4lo_00_pNeg
      1012 1014 2300 2315 2000 40 1 20 40 2 2 = true := by
  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact m4lo_00_iso_0_0
    | 1 => exact m4lo_00_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact m4lo_00_iso_1_0
    | 1 => exact m4lo_00_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
