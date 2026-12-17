/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1HiCapGapCore

/-!
# Mixed Cone Chunk 0 for `[0.501828125, 0.501875] x [1.0900, 1.0905]` (`P46-C2b-7`)

Cone slices `[0..5]` for `lm1HiCapGap` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1HiCapGap_cE_0 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (-3) (1598) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cP_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (-3) (1598) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cN_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (-3) (1598) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cE_1 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (1598) (2399) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cP_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (1598) (2399) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cN_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (1598) (2399) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cE_2 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (2399) (2799) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cP_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (2399) (2799) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cN_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (2399) (2799) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cE_3 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (2799) (2999) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cP_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (2799) (2999) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cN_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (2799) (2999) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cE_4 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (2999) (3099) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cP_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (2999) (3099) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cN_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (2999) (3099) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cE_5 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (3099) (3124) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cP_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (3099) (3124) 40 3200 1 = true := by
  decide +kernel
theorem lm1HiCapGap_cN_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (3099) (3124) 40 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
