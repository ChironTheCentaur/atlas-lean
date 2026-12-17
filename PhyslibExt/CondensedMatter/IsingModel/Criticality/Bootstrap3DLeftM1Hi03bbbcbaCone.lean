/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbcbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbcbaCone0

/-!
# Mixed Cone (Final) for `[0.5005, 0.5015] x [1.08859375, 1.0895]` (`P46-C2b-7`)

Cone slices `[6..10]` for `lm1Hi03bbbcba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03bbbcba_cE_6 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_hσI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_m11 lm1Hi03bbbcba_m12 lm1Hi03bbbcba_m22
      (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pPos (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pNeg (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cE_7 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_hσI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_m11 lm1Hi03bbbcba_m12 lm1Hi03bbbcba_m22
      (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pPos (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pNeg (3143) (3157) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cE_8 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_hσI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_m11 lm1Hi03bbbcba_m12 lm1Hi03bbbcba_m22
      (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pPos (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pNeg (3157) (3162) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cE_9 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_hσI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_m11 lm1Hi03bbbcba_m12 lm1Hi03bbbcba_m22
      (3162) (3166) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pPos (3162) (3166) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pNeg (3162) (3166) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cE_10 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_hσI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_m11 lm1Hi03bbbcba_m12 lm1Hi03bbbcba_m22
      (3166) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cP_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pPos (3166) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_cN_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pNeg (3166) (3200) 40 3200 1 = true := by
  decide +kernel

theorem lm1Hi03bbbcba_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_hσI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_m11 lm1Hi03bbbcba_m12 lm1Hi03bbbcba_m22
      40 3200 1 lm1Hi03bbbcba_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_7 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_8 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi03bbbcba_cE_9 <|
  allPsdConePartitionC3_pair (by decide) lm1Hi03bbbcba_cE_10
theorem lm1Hi03bbbcba_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pPos 40 3200 1 lm1Hi03bbbcba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cP_9 <|
  allNonnegConePartitionQ2_pair (by decide) lm1Hi03bbbcba_cP_10
theorem lm1Hi03bbbcba_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm1Hi03bbbcba_hsI lm1Hi03bbbcba_heI
      lm1Hi03bbbcba_pNeg 40 3200 1 lm1Hi03bbbcba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi03bbbcba_cN_9 <|
  allNonnegConePartitionQ2_pair (by decide) lm1Hi03bbbcba_cN_10

end Bootstrap3D
end Criticality
end Ising
end StatMech
