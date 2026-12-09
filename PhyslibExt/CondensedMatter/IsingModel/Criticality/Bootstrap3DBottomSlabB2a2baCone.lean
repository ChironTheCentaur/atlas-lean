/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2baCone0

/-!
# Mixed Cone (Final) for `[0.5170, 0.5184] x [1.0250, 1.0375]` (`P46-C2b-7`)

Cone slices `[6..9]` for `botB2a2ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a2ba_cE_6 :
    allPsdConeSliceC3 s20_scale 7 botB2a2ba_hsI botB2a2ba_hσI botB2a2ba_heI
      botB2a2ba_m11 botB2a2ba_m12 botB2a2ba_m22
      (3124) (3143) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pPos (3124) (3143) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pNeg (3124) (3143) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cE_7 :
    allPsdConeSliceC3 s20_scale 7 botB2a2ba_hsI botB2a2ba_hσI botB2a2ba_heI
      botB2a2ba_m11 botB2a2ba_m12 botB2a2ba_m22
      (3143) (3157) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pPos (3143) (3157) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pNeg (3143) (3157) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cE_8 :
    allPsdConeSliceC3 s20_scale 7 botB2a2ba_hsI botB2a2ba_hσI botB2a2ba_heI
      botB2a2ba_m11 botB2a2ba_m12 botB2a2ba_m22
      (3157) (3162) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pPos (3157) (3162) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pNeg (3157) (3162) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cE_9 :
    allPsdConeSliceC3 s20_scale 7 botB2a2ba_hsI botB2a2ba_hσI botB2a2ba_heI
      botB2a2ba_m11 botB2a2ba_m12 botB2a2ba_m22
      (3162) (3200) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pPos (3162) (3200) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a2ba_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pNeg (3162) (3200) 38 3200 1 = true := by
  decide +kernel

theorem botB2a2ba_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 botB2a2ba_hsI botB2a2ba_hσI botB2a2ba_heI
      botB2a2ba_m11 botB2a2ba_m12 botB2a2ba_m22
      38 3200 1 botB2a2ba_ws = true :=
  allPsdConePartitionC3_cons (by decide) botB2a2ba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) botB2a2ba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) botB2a2ba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) botB2a2ba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) botB2a2ba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) botB2a2ba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) botB2a2ba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) botB2a2ba_cE_7 <|
  allPsdConePartitionC3_cons (by decide) botB2a2ba_cE_8 <|
  allPsdConePartitionC3_pair (by decide) botB2a2ba_cE_9
theorem botB2a2ba_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pPos 38 3200 1 botB2a2ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cP_8 <|
  allNonnegConePartitionQ2_pair (by decide) botB2a2ba_cP_9
theorem botB2a2ba_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2a2ba_hsI botB2a2ba_heI
      botB2a2ba_pNeg 38 3200 1 botB2a2ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a2ba_cN_8 <|
  allNonnegConePartitionQ2_pair (by decide) botB2a2ba_cN_9

end Bootstrap3D
end Criticality
end Ising
end StatMech
