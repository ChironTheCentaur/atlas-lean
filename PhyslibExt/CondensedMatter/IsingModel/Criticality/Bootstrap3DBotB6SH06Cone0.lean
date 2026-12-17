/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH06Core

/-!
# Mixed Cone Chunk 0 for `[0.51735,0.5177]x[1.3975,1.39775]` (`P46-C2b-7`)

Cone slices `[0..5]` for `b6sh_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6sh_06_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      (798) (873) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos (798) (873) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg (798) (873) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      (873) (945) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos (873) (945) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg (873) (945) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      (945) (1508) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos (945) (1508) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg (945) (1508) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      (1508) (1931) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos (1508) (1931) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg (1508) (1931) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cE_5 :
    allPsdConeSliceC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      (1931) (2010) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos (1931) (2010) 48 3200 1 = true := by
  decide +kernel
theorem b6sh_06_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg (1931) (2010) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
