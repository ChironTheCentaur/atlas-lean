/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB02Core

/-!
# Mixed Cone Chunk 0 for `[0.5120, 0.5145] x [1.12500, 1.16250]` (`P46-C2b-7`)

Cone slices `[0..5]` for `lm6HiB02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm6HiB02_cE_0 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (-3) (1598) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cP_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (-3) (1598) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cN_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (-3) (1598) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cE_1 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (1598) (2399) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cP_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (1598) (2399) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cN_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (1598) (2399) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cE_2 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (2399) (2799) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cP_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (2399) (2799) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cN_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (2399) (2799) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cE_3 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (2799) (2999) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cP_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (2799) (2999) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cN_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (2799) (2999) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cE_4 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (2999) (3099) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cP_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (2999) (3099) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cN_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (2999) (3099) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cE_5 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (3099) (3124) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cP_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (3099) (3124) 40 3200 1 = true := by
  decide +kernel
theorem lm6HiB02_cN_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (3099) (3124) 40 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
