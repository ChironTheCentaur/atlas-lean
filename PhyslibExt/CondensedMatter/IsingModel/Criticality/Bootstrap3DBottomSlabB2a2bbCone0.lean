/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2bbCore

/-!
# Mixed Cone Chunk 0 for `[0.5170, 0.5184] x [1.0375, 1.0500]` (`P46-C2b-7`)

Cone slices `[0..5]` for `botB2a2bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem botB2a2bb_cE_0 :
    allPsdConeSliceC3 s20_scale 7 botB2a2bb_hsI botB2a2bb_hσI botB2a2bb_heI
      botB2a2bb_m11 botB2a2bb_m12 botB2a2bb_m22
      (-3) (1598) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cP_0 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pPos (-3) (1598) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cN_0 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pNeg (-3) (1598) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cE_1 :
    allPsdConeSliceC3 s20_scale 7 botB2a2bb_hsI botB2a2bb_hσI botB2a2bb_heI
      botB2a2bb_m11 botB2a2bb_m12 botB2a2bb_m22
      (1598) (2399) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cP_1 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pPos (1598) (2399) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cN_1 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pNeg (1598) (2399) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cE_2 :
    allPsdConeSliceC3 s20_scale 7 botB2a2bb_hsI botB2a2bb_hσI botB2a2bb_heI
      botB2a2bb_m11 botB2a2bb_m12 botB2a2bb_m22
      (2399) (2799) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cP_2 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pPos (2399) (2799) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cN_2 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pNeg (2399) (2799) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cE_3 :
    allPsdConeSliceC3 s20_scale 7 botB2a2bb_hsI botB2a2bb_hσI botB2a2bb_heI
      botB2a2bb_m11 botB2a2bb_m12 botB2a2bb_m22
      (2799) (2999) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cP_3 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pPos (2799) (2999) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cN_3 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pNeg (2799) (2999) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cE_4 :
    allPsdConeSliceC3 s20_scale 7 botB2a2bb_hsI botB2a2bb_hσI botB2a2bb_heI
      botB2a2bb_m11 botB2a2bb_m12 botB2a2bb_m22
      (2999) (3099) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cP_4 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pPos (2999) (3099) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cN_4 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pNeg (2999) (3099) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cE_5 :
    allPsdConeSliceC3 s20_scale 7 botB2a2bb_hsI botB2a2bb_hσI botB2a2bb_heI
      botB2a2bb_m11 botB2a2bb_m12 botB2a2bb_m22
      (3099) (3124) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cP_5 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pPos (3099) (3124) 38 3200 1 = true := by
  decide +kernel
theorem botB2a2bb_cN_5 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2bb_hsI botB2a2bb_heI
      botB2a2bb_pNeg (3099) (3124) 38 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
