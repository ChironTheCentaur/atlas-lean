/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaCone0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaCone1

/-!
# Mixed Cone (Final) for `[0.5170, 0.5184] x [1.1953125, 1.19765625]` (`P46-C2b-7`)

Cone slices `[12..12]` for `botB2bb1bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bbba_cE_12 :
    allPsdConeSliceC3 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      (3164) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bbba_cP_12 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pPos (3164) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem botB2bb1bbba_cN_12 :
    allNonnegConeSliceQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pNeg (3164) (3200) 40 3200 1 = true := by
  decide +kernel

theorem botB2bb1bbba_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      40 3200 1 botB2bb1bbba_ws = true :=
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_7 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_8 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_9 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_10 <|
  allPsdConePartitionC3_cons (by decide) botB2bb1bbba_cE_11 <|
  allPsdConePartitionC3_pair (by decide) botB2bb1bbba_cE_12
theorem botB2bb1bbba_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pPos 40 3200 1 botB2bb1bbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_8 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_9 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_10 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cP_11 <|
  allNonnegConePartitionQ2_pair (by decide) botB2bb1bbba_cP_12
theorem botB2bb1bbba_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 botB2bb1bbba_hsI botB2bb1bbba_heI
      botB2bb1bbba_pNeg 40 3200 1 botB2bb1bbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_8 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_9 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_10 <|
  allNonnegConePartitionQ2_cons (by decide) botB2bb1bbba_cN_11 <|
  allNonnegConePartitionQ2_pair (by decide) botB2bb1bbba_cN_12

end Bootstrap3D
end Criticality
end Ising
end StatMech
