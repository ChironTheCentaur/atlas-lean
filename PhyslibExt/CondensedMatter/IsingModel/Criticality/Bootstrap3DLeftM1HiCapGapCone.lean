/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1HiCapGapCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1HiCapGapCone0

/-!
# Mixed Cone (Final) for `[0.501828125, 0.501875] x [1.0900, 1.0905]` (`P46-C2b-7`)

Cone slices `[6..10]` for `lm1HiCapGap` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1HiCapGap_cE_6 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cE_7 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cE_8 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cE_9 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (3162) (3166) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (3162) (3166) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (3162) (3166) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cE_10 :
    allPsdConeSliceC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      (3166) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cP_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos (3166) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm1HiCapGap_cN_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg (3166) (3200) 40 3200 1 = true := by
  decide +kernel

theorem lm1HiCapGap_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      40 3200 1 lm1HiCapGap_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_4 <|
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_5 <|
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_6 <|
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_7 <|
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_8 <|
  allPsdConePartitionC3_cons (by decide) lm1HiCapGap_cE_9 <|
  allPsdConePartitionC3_pair (by decide) lm1HiCapGap_cE_10
theorem lm1HiCapGap_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pPos 40 3200 1 lm1HiCapGap_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cP_9 <|
  allNonnegConePartitionQ2_pair (by decide) lm1HiCapGap_cP_10
theorem lm1HiCapGap_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm1HiCapGap_hsI lm1HiCapGap_heI
      lm1HiCapGap_pNeg 40 3200 1 lm1HiCapGap_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm1HiCapGap_cN_9 <|
  allNonnegConePartitionQ2_pair (by decide) lm1HiCapGap_cN_10

end Bootstrap3D
end Criticality
end Ising
end StatMech
