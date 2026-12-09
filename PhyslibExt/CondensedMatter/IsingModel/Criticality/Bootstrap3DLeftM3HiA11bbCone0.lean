/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11bbCore

/-!
# Mixed Cone Chunk 0 for `[0.5090, 0.5120] x [1.0094, 1.0250]` (`P46-C2b-7`)

Cone slices `[0..5]` for `lm3HiA11bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm3HiA11bb_cE_0 :
    allPsdConeSliceC3 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_hσI lm3HiA11bb_heI
      lm3HiA11bb_m11 lm3HiA11bb_m12 lm3HiA11bb_m22
      (-3) (1598) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cP_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pPos (-3) (1598) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cN_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pNeg (-3) (1598) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cE_1 :
    allPsdConeSliceC3 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_hσI lm3HiA11bb_heI
      lm3HiA11bb_m11 lm3HiA11bb_m12 lm3HiA11bb_m22
      (1598) (2399) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cP_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pPos (1598) (2399) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cN_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pNeg (1598) (2399) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cE_2 :
    allPsdConeSliceC3 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_hσI lm3HiA11bb_heI
      lm3HiA11bb_m11 lm3HiA11bb_m12 lm3HiA11bb_m22
      (2399) (2799) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cP_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pPos (2399) (2799) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cN_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pNeg (2399) (2799) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cE_3 :
    allPsdConeSliceC3 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_hσI lm3HiA11bb_heI
      lm3HiA11bb_m11 lm3HiA11bb_m12 lm3HiA11bb_m22
      (2799) (2999) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cP_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pPos (2799) (2999) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cN_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pNeg (2799) (2999) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cE_4 :
    allPsdConeSliceC3 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_hσI lm3HiA11bb_heI
      lm3HiA11bb_m11 lm3HiA11bb_m12 lm3HiA11bb_m22
      (2999) (3099) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cP_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pPos (2999) (3099) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cN_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pNeg (2999) (3099) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cE_5 :
    allPsdConeSliceC3 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_hσI lm3HiA11bb_heI
      lm3HiA11bb_m11 lm3HiA11bb_m12 lm3HiA11bb_m22
      (3099) (3124) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cP_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pPos (3099) (3124) 36 3200 1 = true := by
  decide +kernel
theorem lm3HiA11bb_cN_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiA11bb_hsI lm3HiA11bb_heI
      lm3HiA11bb_pNeg (3099) (3124) 36 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
