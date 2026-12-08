/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore

/-!
# Mixed Cone Chunk 0 for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Cone slices `[0..5]` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1Hi13ab_cE_0 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      (-3) (1598) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cP_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos (-3) (1598) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cN_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg (-3) (1598) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cE_1 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      (1598) (2399) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cP_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos (1598) (2399) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cN_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg (1598) (2399) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cE_2 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      (2399) (2799) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cP_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos (2399) (2799) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cN_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg (2399) (2799) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cE_3 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      (2799) (2999) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cP_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos (2799) (2999) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cN_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg (2799) (2999) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cE_4 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      (2999) (3099) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cP_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos (2999) (3099) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cN_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg (2999) (3099) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cE_5 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      (3099) (3149) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cP_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos (3099) (3149) 36 3200 1 = true := by
  decide +kernel
theorem lm1Hi13ab_cN_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg (3099) (3149) 36 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
