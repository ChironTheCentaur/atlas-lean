/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aCore

/-!
# Mixed Cone Chunk 0 for `[0.5090, 0.5120] x [1.0875, 1.11875]` (`P46-C2b-7`)

Cone slices `[0..5]` for `lm3HiB11a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm3HiB11a_cE_0 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      (-4) (1598) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cP_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pPos (-4) (1598) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cN_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pNeg (-4) (1598) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cE_1 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      (1598) (2399) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cP_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pPos (1598) (2399) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cN_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pNeg (1598) (2399) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cE_2 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      (2399) (2799) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cP_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pPos (2399) (2799) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cN_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pNeg (2399) (2799) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cE_3 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      (2799) (2999) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cP_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pPos (2799) (2999) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cN_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pNeg (2799) (2999) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cE_4 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      (2999) (3099) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cP_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pPos (2999) (3099) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cN_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pNeg (2999) (3099) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cE_5 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      (3099) (3149) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cP_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pPos (3099) (3149) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB11a_cN_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11a_hsI lm3HiB11a_heI
      lm3HiB11a_pNeg (3099) (3149) 32 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
