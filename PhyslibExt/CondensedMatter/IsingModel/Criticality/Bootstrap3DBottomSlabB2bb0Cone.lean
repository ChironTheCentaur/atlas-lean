/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Cone0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Cone1

/-!
# Mixed Cone (Final) for `[0.5170, 0.5184] x [1.125000, 1.162500]` (`P46-C2b-7`)

Cone slices `[12..12]` for `botB2bb0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb0_cE_12 :
    allPsdConeSliceC3 s20_scale 7 botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      (3164) (3200) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb0_cP_12 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pPos (3164) (3200) 36 3200 1 = true := by
  decide +kernel
private theorem botB2bb0_cN_12 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pNeg (3164) (3200) 36 3200 1 = true := by
  decide +kernel

theorem botB2bb0_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      36 3200 1 botB2bb0_ws = true :=
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_0 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_1 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_2 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_3 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_4 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_5 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_6 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_7 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_8 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_9 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_10 <|
  allPsdConePartitionC3_cons (by decide) botB2bb0_cE_11 <|
  allPsdConePartitionC3_pair (by decide) botB2bb0_cE_12
theorem botB2bb0_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pPos 36 3200 1 botB2bb0_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_8 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_9 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_10 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cP_11 <|
  allNonnegConePartitionQ2_pair (by decide) botB2bb0_cP_12
theorem botB2bb0_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2bb0_hsI botB2bb0_heI
      botB2bb0_pNeg 36 3200 1 botB2bb0_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_8 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_9 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_10 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb0_cN_11 <|
  allNonnegConePartitionQ2_pair (by decide) botB2bb0_cN_12

end Bootstrap3D
end Criticality
end Ising
end StatMech
