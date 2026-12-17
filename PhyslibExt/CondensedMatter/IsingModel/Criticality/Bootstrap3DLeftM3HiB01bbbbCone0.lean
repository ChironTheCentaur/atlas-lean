/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbbCore

/-!
# Mixed Cone Chunk 0 for `[0.5075, 0.5090] x [1.1421875, 1.1500]` (`P46-C2b-7`)

Cone slices `[0..5]` for `lm3HiB01bbbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm3HiB01bbbb_cE_0 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      (-4) (1598) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cP_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos (-4) (1598) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cN_0 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg (-4) (1598) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cE_1 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      (1598) (2399) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cP_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos (1598) (2399) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cN_1 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg (1598) (2399) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cE_2 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      (2399) (2799) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cP_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos (2399) (2799) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cN_2 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg (2399) (2799) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cE_3 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      (2799) (2999) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cP_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos (2799) (2999) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cN_3 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg (2799) (2999) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cE_4 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      (2999) (3099) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cP_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos (2999) (3099) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cN_4 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg (2999) (3099) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cE_5 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      (3099) (3149) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cP_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos (3099) (3149) 32 3200 1 = true := by
  decide +kernel
theorem lm3HiB01bbbb_cN_5 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg (3099) (3149) 32 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
