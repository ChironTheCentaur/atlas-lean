/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbaaCore

/-!
# Mixed Cone Chunk 0 for `[0.518225,0.518312]x[1.3935,1.39375]` (`P46-C2b-7`)

Cone slices `[0..5]` for `b6p1d_00bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6p1d_00bbaa_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      (798) (1398) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pPos (798) (1398) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pNeg (798) (1398) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      (1398) (1848) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pPos (1398) (1848) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pNeg (1398) (1848) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      (1848) (2017) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pPos (1848) (2017) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pNeg (1848) (2017) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      (2017) (2164) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pPos (2017) (2164) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pNeg (2017) (2164) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cE_5 :
    allPsdConeSliceC3 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_hσI b6p1d_00bbaa_heI
      b6p1d_00bbaa_m11 b6p1d_00bbaa_m12 b6p1d_00bbaa_m22
      (2164) (2682) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pPos (2164) (2682) 48 3200 1 = true := by
  decide +kernel
theorem b6p1d_00bbaa_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1d_00bbaa_hsI b6p1d_00bbaa_heI
      b6p1d_00bbaa_pNeg (2164) (2682) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
