/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13bCore

/-!
# Mixed Cone Chunk 0 for `[0.5045, 0.5060] x [1.0450, 1.0900]` (`P46-C2b-7`)

Cone slices `[0..5]` for `lm1Hi13b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1Hi13b_cE_0 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      (-3) (1598) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cP_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pPos (-3) (1598) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cN_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pNeg (-3) (1598) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cE_1 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      (1598) (2399) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cP_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pPos (1598) (2399) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cN_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pNeg (1598) (2399) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cE_2 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      (2399) (2799) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cP_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pPos (2399) (2799) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cN_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pNeg (2399) (2799) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cE_3 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      (2799) (2999) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cP_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pPos (2799) (2999) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cN_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pNeg (2799) (2999) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cE_4 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      (2999) (3099) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cP_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pPos (2999) (3099) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cN_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pNeg (2999) (3099) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cE_5 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      (3099) (3149) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cP_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pPos (3099) (3149) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13b_cN_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13b_hsI lm1Hi13b_heI
      lm1Hi13b_pNeg (3099) (3149) 36 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
