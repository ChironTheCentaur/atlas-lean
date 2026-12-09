/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB00Cone0

/-!
# Mixed Cone (Final) for `[0.5120, 0.5145] x [1.05000, 1.08750]` (`P46-C2b-7`)

Cone slices `[6..10]` for `lm6HiB00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB00_cE_6 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pPos (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pNeg (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cE_7 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pPos (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pNeg (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cE_8 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pPos (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pNeg (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cE_9 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      (3162) (3171) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pPos (3162) (3171) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pNeg (3162) (3171) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cE_10 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      (3171) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cP_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pPos (3171) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB00_cN_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pNeg (3171) (3200) 40 3200 1 = true := by
  decide +kernel

theorem lm6HiB00_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      40 3200 1 lm6HiB00_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_4 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_5 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_6 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_7 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_8 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB00_cE_9 <|
  allPsdConePartitionC3_pair (by decide) lm6HiB00_cE_10
theorem lm6HiB00_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pPos 40 3200 1 lm6HiB00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cP_9 <|
  allNonnegConePartitionQ2_pair (by decide) lm6HiB00_cP_10
theorem lm6HiB00_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm6HiB00_hsI lm6HiB00_heI
      lm6HiB00_pNeg 40 3200 1 lm6HiB00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB00_cN_9 <|
  allNonnegConePartitionQ2_pair (by decide) lm6HiB00_cN_10

end Bootstrap3D
end Criticality
end Ising
end StatMech
