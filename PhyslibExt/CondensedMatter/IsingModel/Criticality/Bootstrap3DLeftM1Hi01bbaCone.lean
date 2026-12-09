/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01bbaCone0

/-!
# Mixed Cone (Final) for `[0.5000, 0.5030] x [0.9875, 0.9938]` (`P46-C2b-7`)

Cone slices `[6..10]` for `lm1Hi01bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi01bba_cE_6 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_hσI lm1Hi01bba_heI
      lm1Hi01bba_m11 lm1Hi01bba_m12 lm1Hi01bba_m22
      (3124) (3143) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pPos (3124) (3143) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pNeg (3124) (3143) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cE_7 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_hσI lm1Hi01bba_heI
      lm1Hi01bba_m11 lm1Hi01bba_m12 lm1Hi01bba_m22
      (3143) (3157) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pPos (3143) (3157) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pNeg (3143) (3157) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cE_8 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_hσI lm1Hi01bba_heI
      lm1Hi01bba_m11 lm1Hi01bba_m12 lm1Hi01bba_m22
      (3157) (3162) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pPos (3157) (3162) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pNeg (3157) (3162) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cE_9 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_hσI lm1Hi01bba_heI
      lm1Hi01bba_m11 lm1Hi01bba_m12 lm1Hi01bba_m22
      (3162) (3166) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pPos (3162) (3166) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pNeg (3162) (3166) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cE_10 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_hσI lm1Hi01bba_heI
      lm1Hi01bba_m11 lm1Hi01bba_m12 lm1Hi01bba_m22
      (3166) (3200) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cP_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pPos (3166) (3200) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi01bba_cN_10 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pNeg (3166) (3200) 36 3200 1 = true := by
  decide +kernel

theorem lm1Hi01bba_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_hσI lm1Hi01bba_heI
      lm1Hi01bba_m11 lm1Hi01bba_m12 lm1Hi01bba_m22
      36 3200 1 lm1Hi01bba_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_7 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_8 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi01bba_cE_9 <|
  allPsdConePartitionC3_pair (by decide) lm1Hi01bba_cE_10
theorem lm1Hi01bba_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pPos 36 3200 1 lm1Hi01bba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cP_9 <|
  allNonnegConePartitionQ2_pair (by decide) lm1Hi01bba_cP_10
theorem lm1Hi01bba_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm1Hi01bba_hsI lm1Hi01bba_heI
      lm1Hi01bba_pNeg 36 3200 1 lm1Hi01bba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_8 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi01bba_cN_9 <|
  allNonnegConePartitionQ2_pair (by decide) lm1Hi01bba_cN_10

end Bootstrap3D
end Criticality
end Ising
end StatMech
