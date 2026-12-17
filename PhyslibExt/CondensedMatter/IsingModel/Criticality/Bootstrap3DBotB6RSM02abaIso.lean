/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abaIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abaIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abaIso2

/-!
# Mixed Iso (Final) for `[0.5175,0.517531]x[1.3998,1.3999]` (`P46-C2b-7`)

Iso cells `(1, 1)..(1, 1)` for `b6rsm_02aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02aba_iso_1_1 :
    b6rsm_02aba_isoCellOk 1 1 = true := by decide +kernel

theorem b6rsm_02aba_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s35_scale 11 35 s35_sqrt2I s35_roots
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_pPos b6rsm_02aba_pNeg
      82800 82805 223968 223984 160000 48 1 24 48 2 2
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact b6rsm_02aba_iso_0_0
    | 1 => exact b6rsm_02aba_iso_0_1
    | _ + 2 => omega
  | 1 =>
    match j with
    | 0 => exact b6rsm_02aba_iso_1_0
    | 1 => exact b6rsm_02aba_iso_1_1
    | _ + 2 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
