/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Cone0

/-!
# Mixed Cone (Final) for `[0.5170, 0.5184] x [0.9000, 0.9500]` (`P46-C2b-7`)

Cone slices `[6..9]` for `botB2a0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a0_cE_6 :
    allPsdConeSliceC3 s20_scale 7 botB2a0_hsI botB2a0_hσI botB2a0_heI
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      (3149) (3155) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pPos (3149) (3155) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pNeg (3149) (3155) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cE_7 :
    allPsdConeSliceC3 s20_scale 7 botB2a0_hsI botB2a0_hσI botB2a0_heI
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      (3155) (3160) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pPos (3155) (3160) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pNeg (3155) (3160) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cE_8 :
    allPsdConeSliceC3 s20_scale 7 botB2a0_hsI botB2a0_hσI botB2a0_heI
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      (3160) (3165) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pPos (3160) (3165) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pNeg (3160) (3165) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cE_9 :
    allPsdConeSliceC3 s20_scale 7 botB2a0_hsI botB2a0_hσI botB2a0_heI
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      (3165) (3200) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cP_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pPos (3165) (3200) 38 3200 1 = true := by
  decide +kernel
private theorem botB2a0_cN_9 :
    allNonnegConeSliceQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pNeg (3165) (3200) 38 3200 1 = true := by
  decide +kernel

theorem botB2a0_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 botB2a0_hsI botB2a0_hσI botB2a0_heI
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      38 3200 1 botB2a0_ws = true :=
  allPsdConePartitionC3_cons (by decide) botB2a0_cE_0 <|
  allPsdConePartitionC3_cons (by decide) botB2a0_cE_1 <|
  allPsdConePartitionC3_cons (by decide) botB2a0_cE_2 <|
  allPsdConePartitionC3_cons (by decide) botB2a0_cE_3 <|
  allPsdConePartitionC3_cons (by decide) botB2a0_cE_4 <|
  allPsdConePartitionC3_cons (by decide) botB2a0_cE_5 <|
  allPsdConePartitionC3_cons (by decide) botB2a0_cE_6 <|
  allPsdConePartitionC3_cons (by decide) botB2a0_cE_7 <|
  allPsdConePartitionC3_cons (by decide) botB2a0_cE_8 <|
  allPsdConePartitionC3_pair (by decide) botB2a0_cE_9
theorem botB2a0_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pPos 38 3200 1 botB2a0_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cP_8 <|
  allNonnegConePartitionQ2_pair (by decide) botB2a0_cP_9
theorem botB2a0_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2a0_hsI botB2a0_heI
      botB2a0_pNeg 38 3200 1 botB2a0_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2a0_cN_8 <|
  allNonnegConePartitionQ2_pair (by decide) botB2a0_cN_9

end Bootstrap3D
end Criticality
end Ising
end StatMech
