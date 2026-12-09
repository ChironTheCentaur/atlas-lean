/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbCone0

/-!
# Mixed Cone (Final) for `[0.5145, 0.5170] x [1.0375, 1.0500]` (`P46-C2b-7`)

Cone slices `[6..9]` for `lm6HiA12bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12bb_cE_6 :
    allPsdConeSliceC3 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_hσI lm6HiA12bb_heI
      lm6HiA12bb_m11 lm6HiA12bb_m12 lm6HiA12bb_m22
      (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pPos (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pNeg (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cE_7 :
    allPsdConeSliceC3 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_hσI lm6HiA12bb_heI
      lm6HiA12bb_m11 lm6HiA12bb_m12 lm6HiA12bb_m22
      (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pPos (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pNeg (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cE_8 :
    allPsdConeSliceC3 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_hσI lm6HiA12bb_heI
      lm6HiA12bb_m11 lm6HiA12bb_m12 lm6HiA12bb_m22
      (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pPos (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pNeg (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cE_9 :
    allPsdConeSliceC3 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_hσI lm6HiA12bb_heI
      lm6HiA12bb_m11 lm6HiA12bb_m12 lm6HiA12bb_m22
      (3162) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pPos (3162) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiA12bb_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pNeg (3162) (3200) 40 3200 1 = true := by
  decide +kernel

theorem lm6HiA12bb_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_hσI lm6HiA12bb_heI
      lm6HiA12bb_m11 lm6HiA12bb_m12 lm6HiA12bb_m22
      40 3200 1 lm6HiA12bb_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm6HiA12bb_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm6HiA12bb_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm6HiA12bb_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm6HiA12bb_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm6HiA12bb_cE_4 <|
  allPsdConePartitionC3_cons (by decide) lm6HiA12bb_cE_5 <|
  allPsdConePartitionC3_cons (by decide) lm6HiA12bb_cE_6 <|
  allPsdConePartitionC3_cons (by decide) lm6HiA12bb_cE_7 <|
  allPsdConePartitionC3_cons (by decide) lm6HiA12bb_cE_8 <|
  allPsdConePartitionC3_pair (by decide) lm6HiA12bb_cE_9
theorem lm6HiA12bb_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pPos 40 3200 1 lm6HiA12bb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cP_8 <|
  allNonnegConePartitionQ2_pair (by decide) lm6HiA12bb_cP_9
theorem lm6HiA12bb_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm6HiA12bb_hsI lm6HiA12bb_heI
      lm6HiA12bb_pNeg 40 3200 1 lm6HiA12bb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiA12bb_cN_8 <|
  allNonnegConePartitionQ2_pair (by decide) lm6HiA12bb_cN_9

end Bootstrap3D
end Criticality
end Ising
end StatMech
