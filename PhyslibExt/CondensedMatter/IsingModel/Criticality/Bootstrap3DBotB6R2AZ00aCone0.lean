/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00aCore

/-!
# Mixed Cone Chunk 0 for `[0.5175,0.5176]x[1.39775,1.398]` (`P46-C2b-7`)

Cone slices `[0..5]` for `b6r2az_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r2az_00a_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_hσI b6r2az_00a_heI
      b6r2az_00a_m11 b6r2az_00a_m12 b6r2az_00a_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_hσI b6r2az_00a_heI
      b6r2az_00a_m11 b6r2az_00a_m12 b6r2az_00a_m22
      (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pPos (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pNeg (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_hσI b6r2az_00a_heI
      b6r2az_00a_m11 b6r2az_00a_m12 b6r2az_00a_m22
      (948) (1018) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pPos (948) (1018) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pNeg (948) (1018) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_hσI b6r2az_00a_heI
      b6r2az_00a_m11 b6r2az_00a_m12 b6r2az_00a_m22
      (1018) (1563) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pPos (1018) (1563) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pNeg (1018) (1563) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_hσI b6r2az_00a_heI
      b6r2az_00a_m11 b6r2az_00a_m12 b6r2az_00a_m22
      (1563) (1972) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pPos (1563) (1972) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pNeg (1563) (1972) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cE_5 :
    allPsdConeSliceC3 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_hσI b6r2az_00a_heI
      b6r2az_00a_m11 b6r2az_00a_m12 b6r2az_00a_m22
      (1972) (2048) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pPos (1972) (2048) 48 3200 1 = true := by
  decide +kernel
theorem b6r2az_00a_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2az_00a_hsI b6r2az_00a_heI
      b6r2az_00a_pNeg (1972) (2048) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
