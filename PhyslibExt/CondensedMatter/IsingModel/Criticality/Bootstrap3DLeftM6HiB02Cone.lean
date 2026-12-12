/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB02Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB02Cone0

/-!
# Mixed Cone (Final) for `[0.5120, 0.5145] x [1.12500, 1.16250]` (`P46-C2b-7`)

Cone slices `[6..11]` for `lm6HiB02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB02_cE_6 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (3124) (3133) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (3124) (3133) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (3124) (3133) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cE_7 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (3133) (3149) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (3133) (3149) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (3133) (3149) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cE_8 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (3149) (3155) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (3149) (3155) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (3149) (3155) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cE_9 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (3155) (3160) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (3155) (3160) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (3155) (3160) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cE_10 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (3160) (3165) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cP_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (3160) (3165) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cN_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (3160) (3165) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cE_11 :
    allPsdConeSliceC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      (3165) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cP_11 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos (3165) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm6HiB02_cN_11 :
    allNonnegConeSliceQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg (3165) (3200) 40 3200 1 = true := by
  decide +kernel

theorem lm6HiB02_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      40 3200 1 lm6HiB02_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_4 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_5 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_6 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_7 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_8 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_9 <|
  allPsdConePartitionC3_cons (by decide) lm6HiB02_cE_10 <|
  allPsdConePartitionC3_pair (by decide) lm6HiB02_cE_11
theorem lm6HiB02_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pPos 40 3200 1 lm6HiB02_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_9 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cP_10 <|
  allNonnegConePartitionQ2_pair (by decide) lm6HiB02_cP_11
theorem lm6HiB02_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm6HiB02_hsI lm6HiB02_heI
      lm6HiB02_pNeg 40 3200 1 lm6HiB02_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_9 <|
  allNonnegConePartitionQ2_cons (by decide) lm6HiB02_cN_10 <|
  allNonnegConePartitionQ2_pair (by decide) lm6HiB02_cN_11

end Bootstrap3D
end Criticality
end Ising
end StatMech
