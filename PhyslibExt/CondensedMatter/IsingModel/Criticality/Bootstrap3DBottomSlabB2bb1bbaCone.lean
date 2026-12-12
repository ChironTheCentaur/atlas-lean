/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaCone0

/-!
# Mixed Cone (Final) for `[0.5170, 0.5184] x [1.190625, 1.195312]` (`P46-C2b-7`)

Cone slices `[6..11]` for `botB2bb1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bba_cE_6 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      (3124) (3133) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pPos (3124) (3133) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pNeg (3124) (3133) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cE_7 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      (3133) (3137) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pPos (3133) (3137) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pNeg (3133) (3137) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cE_8 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      (3137) (3152) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pPos (3137) (3152) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pNeg (3137) (3152) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cE_9 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      (3152) (3158) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pPos (3152) (3158) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pNeg (3152) (3158) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cE_10 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      (3158) (3163) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cP_10 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pPos (3158) (3163) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cN_10 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pNeg (3158) (3163) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cE_11 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      (3163) (3200) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cP_11 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pPos (3163) (3200) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bba_cN_11 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pNeg (3163) (3200) 36 3200 1 = true := by
  decide +kernel

theorem botB2bb1bba_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      36 3200 1 botB2bb1bba_ws = true :=
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_7 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_8 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_9 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bba_cE_10 <|
  allPsdConePartitionC3_pair (by decide) botB2bb1bba_cE_11
theorem botB2bb1bba_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pPos 36 3200 1 botB2bb1bba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_8 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_9 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cP_10 <|
  allNonnegConePartitionQ2_pair (by decide) botB2bb1bba_cP_11
theorem botB2bb1bba_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2bb1bba_hsI botB2bb1bba_heI
      botB2bb1bba_pNeg 36 3200 1 botB2bb1bba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_8 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_9 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bba_cN_10 <|
  allNonnegConePartitionQ2_pair (by decide) botB2bb1bba_cN_11

end Bootstrap3D
end Criticality
end Ising
end StatMech
