/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Core

/-!
# Mixed Cone Chunk 1 for `[0.5170, 0.5184] x [1.125000, 1.162500]` (`P46-C2b-7`)

Cone slices `[6..11]` for `botB2bb0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem botB2bb0_cE_6 :
    allPsdConeSliceC3 s20_scale 7 botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      (3124) (3133) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pPos (3124) (3133) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pNeg (3124) (3133) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cE_7 :
    allPsdConeSliceC3 s20_scale 7 botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      (3133) (3141) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pPos (3133) (3141) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pNeg (3133) (3141) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cE_8 :
    allPsdConeSliceC3 s20_scale 7 botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      (3141) (3148) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pPos (3141) (3148) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pNeg (3141) (3148) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cE_9 :
    allPsdConeSliceC3 s20_scale 7 botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      (3148) (3154) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pPos (3148) (3154) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pNeg (3148) (3154) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cE_10 :
    allPsdConeSliceC3 s20_scale 7 botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      (3154) (3159) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cP_10 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pPos (3154) (3159) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cN_10 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pNeg (3154) (3159) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cE_11 :
    allPsdConeSliceC3 s20_scale 7 botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      (3159) (3164) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cP_11 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pPos (3159) (3164) 36 3200 1 = true := by
  decide +kernel
theorem botB2bb0_cN_11 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pNeg (3159) (3164) 36 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
