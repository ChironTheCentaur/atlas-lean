/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Cone0

/-!
# Mixed Cone (Final) for `[0.5170, 0.5184] x [1.0500, 1.0875]` (`P46-C2b-7`)

Cone slices `[6..10]` for `botB2ba0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba0_cE_6 :
    allPsdConeSliceC3 s20_scale 7 botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pPos (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pNeg (3124) (3143) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cE_7 :
    allPsdConeSliceC3 s20_scale 7 botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      (3143) (3150) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pPos (3143) (3150) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pNeg (3143) (3150) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cE_8 :
    allPsdConeSliceC3 s20_scale 7 botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      (3150) (3156) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pPos (3150) (3156) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pNeg (3150) (3156) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cE_9 :
    allPsdConeSliceC3 s20_scale 7 botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      (3156) (3161) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pPos (3156) (3161) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pNeg (3156) (3161) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cE_10 :
    allPsdConeSliceC3 s20_scale 7 botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      (3161) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cP_10 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pPos (3161) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem botB2ba0_cN_10 :
    allNonnegConeSliceQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pNeg (3161) (3200) 40 3200 1 = true := by
  decide +kernel

theorem botB2ba0_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      40 3200 1 botB2ba0_ws = true :=
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_0 <|
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_1 <|
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_2 <|
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_3 <|
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_4 <|
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_5 <|
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_6 <|
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_7 <|
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_8 <|
  allPsdConePartitionC3_cons (by decide) botB2ba0_cE_9 <|
  allPsdConePartitionC3_pair (by decide) botB2ba0_cE_10
theorem botB2ba0_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pPos 40 3200 1 botB2ba0_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_8 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cP_9 <|
  allNonnegConePartitionQ2_pair (by decide) botB2ba0_cP_10
theorem botB2ba0_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2ba0_hsI botB2ba0_heI
      botB2ba0_pNeg 40 3200 1 botB2ba0_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_8 <|
  allNonnegConePartitionQ2_cons (by decide) botB2ba0_cN_9 <|
  allNonnegConePartitionQ2_pair (by decide) botB2ba0_cN_10

end Bootstrap3D
end Criticality
end Ising
end StatMech
