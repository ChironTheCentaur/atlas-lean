/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A06bCore

/-!
# Mixed Cone Chunk 0 for `[0.517525,0.5177]x[1.3985,1.39875]` (`P46-C2b-7`)

Cone slices `[0..5]` for `b6r3a_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6r3a_06b_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pPos (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pNeg (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      (948) (1229) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pPos (948) (1229) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pNeg (948) (1229) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      (1229) (1721) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pPos (1229) (1721) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pNeg (1229) (1721) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      (1721) (1905) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pPos (1721) (1905) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pNeg (1721) (1905) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cE_5 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      (1905) (1985) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pPos (1905) (1985) 48 3200 1 = true := by
  decide +kernel
theorem b6r3a_06b_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_06b_hsI b6r3a_06b_heI
      b6r3a_06b_pNeg (1905) (1985) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
