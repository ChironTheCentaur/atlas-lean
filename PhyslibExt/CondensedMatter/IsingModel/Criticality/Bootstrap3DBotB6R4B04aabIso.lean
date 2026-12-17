/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aabCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aabIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aabIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aabIso2

/-!
# Mixed Iso (Final) for `[0.5177,0.517787]x[1.3995,1.3996]` (`P46-C2b-7`)

Iso cells `(1, 1)..(1, 1)` for `b6r4b_04aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_04aab_iso_1_1 :
    b6r4b_04aab_isoCellOk 1 1 = true := by decide +kernel

theorem b6r4b_04aab_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s35_scale 11 35 s35_sqrt2I s35_roots
      b6r4b_04aab_m11 b6r4b_04aab_m12 b6r4b_04aab_m22
      b6r4b_04aab_pPos b6r4b_04aab_pNeg
      41416 41423 111960 111968 80000 48 1 24 48 2 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact b6r4b_04aab_iso_0_0
    | 1 => exact b6r4b_04aab_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact b6r4b_04aab_iso_1_0
    | 1 => exact b6r4b_04aab_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
