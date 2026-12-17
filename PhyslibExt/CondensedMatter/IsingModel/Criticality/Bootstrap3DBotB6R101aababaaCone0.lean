/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aababaaCore

/-!
# Mixed Cone Chunk 0 for `[0.517,0.517044]x[1.397375,1.397438]` (`P46-C2b-7`)

Cone slices `[0..5]` for `b6r1_01aababaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r1_01aababaa_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_hσI b6r1_01aababaa_heI
      b6r1_01aababaa_m11 b6r1_01aababaa_m12 b6r1_01aababaa_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_hσI b6r1_01aababaa_heI
      b6r1_01aababaa_m11 b6r1_01aababaa_m12 b6r1_01aababaa_m22
      (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pPos (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pNeg (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_hσI b6r1_01aababaa_heI
      b6r1_01aababaa_m11 b6r1_01aababaa_m12 b6r1_01aababaa_m22
      (948) (1511) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pPos (948) (1511) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pNeg (948) (1511) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_hσI b6r1_01aababaa_heI
      b6r1_01aababaa_m11 b6r1_01aababaa_m12 b6r1_01aababaa_m22
      (1511) (1933) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pPos (1511) (1933) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pNeg (1511) (1933) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_hσI b6r1_01aababaa_heI
      b6r1_01aababaa_m11 b6r1_01aababaa_m12 b6r1_01aababaa_m22
      (1933) (2012) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pPos (1933) (2012) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pNeg (1933) (2012) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cE_5 :
    allPsdConeSliceC3 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_hσI b6r1_01aababaa_heI
      b6r1_01aababaa_m11 b6r1_01aababaa_m12 b6r1_01aababaa_m22
      (2012) (2086) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pPos (2012) (2086) 48 3200 1 = true := by
  decide +kernel
theorem b6r1_01aababaa_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_01aababaa_hsI b6r1_01aababaa_heI
      b6r1_01aababaa_pNeg (2012) (2086) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
