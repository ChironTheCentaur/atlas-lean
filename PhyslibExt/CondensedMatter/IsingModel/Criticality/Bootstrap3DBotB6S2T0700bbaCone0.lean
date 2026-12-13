/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbaCore

/-!
# Mixed Cone Chunk 0 for `[0.518225,0.5184]x[1.3955,1.39575]` (`P46-C2b-7`)

Cone slices `[0..5]` for `b6s2t7_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6s2t7_00bba_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_hσI b6s2t7_00bba_heI
      b6s2t7_00bba_m11 b6s2t7_00bba_m12 b6s2t7_00bba_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_hσI b6s2t7_00bba_heI
      b6s2t7_00bba_m11 b6s2t7_00bba_m12 b6s2t7_00bba_m22
      (798) (1098) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pPos (798) (1098) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pNeg (798) (1098) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_hσI b6s2t7_00bba_heI
      b6s2t7_00bba_m11 b6s2t7_00bba_m12 b6s2t7_00bba_m22
      (1098) (1623) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pPos (1098) (1623) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pNeg (1098) (1623) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_hσI b6s2t7_00bba_heI
      b6s2t7_00bba_m11 b6s2t7_00bba_m12 b6s2t7_00bba_m22
      (1623) (2017) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pPos (1623) (2017) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pNeg (1623) (2017) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_hσI b6s2t7_00bba_heI
      b6s2t7_00bba_m11 b6s2t7_00bba_m12 b6s2t7_00bba_m22
      (2017) (2164) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pPos (2017) (2164) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pNeg (2017) (2164) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cE_5 :
    allPsdConeSliceC3 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_hσI b6s2t7_00bba_heI
      b6s2t7_00bba_m11 b6s2t7_00bba_m12 b6s2t7_00bba_m22
      (2164) (2682) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pPos (2164) (2682) 48 3200 1 = true := by
  decide +kernel
theorem b6s2t7_00bba_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6s2t7_00bba_hsI b6s2t7_00bba_heI
      b6s2t7_00bba_pNeg (2164) (2682) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
