/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaCore

/-!
# Mixed Cone Chunk 1 for `[0.5170, 0.5184] x [1.1953125, 1.19765625]` (`P46-C2b-7`)

Cone slices `[6..11]` for `botB2bb1bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem botB2bb1bbba_cE_6 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      (3124) (3133) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pPos (3124) (3133) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pNeg (3124) (3133) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cE_7 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      (3133) (3141) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pPos (3133) (3141) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pNeg (3133) (3141) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cE_8 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      (3141) (3148) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pPos (3141) (3148) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pNeg (3141) (3148) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cE_9 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      (3148) (3154) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pPos (3148) (3154) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pNeg (3148) (3154) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cE_10 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      (3154) (3159) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cP_10 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pPos (3154) (3159) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cN_10 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pNeg (3154) (3159) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cE_11 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      (3159) (3164) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cP_11 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pPos (3159) (3164) 40 3200 1 = true := by
  decide +kernel
theorem botB2bb1bbba_cN_11 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pNeg (3159) (3164) 40 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
