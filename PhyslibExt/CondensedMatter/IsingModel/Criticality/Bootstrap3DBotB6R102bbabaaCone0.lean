/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaCore

/-!
# Mixed Cone Chunk 0 for `[0.518312,0.518356]x[1.3965,1.396625]` (`P46-C2b-7`)

Cone slices `[0..5]` for `b6r1_02bbabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r1_02bbabaa_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pPos (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pNeg (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      (948) (1511) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pPos (948) (1511) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pNeg (948) (1511) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      (1511) (1933) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pPos (1511) (1933) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pNeg (1511) (1933) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      (1933) (2012) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pPos (1933) (2012) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pNeg (1933) (2012) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cE_5 :
    allPsdConeSliceC3 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      (2012) (2086) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pPos (2012) (2086) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_02bbabaa_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_02bbabaa_hsI b6r1_02bbabaa_heI
      b6r1_02bbabaa_pNeg (2012) (2086) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
