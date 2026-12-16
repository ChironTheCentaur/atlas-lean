/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01abCone0

/-!
# Mixed Cone (Final) for `[0.517787,0.517875]x[1.399915,1.39998]` (`P46-C2b-7`)

Cone slices `[6..6]` for `b6r7b_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_01ab_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6r7b_01ab_hsI b6r7b_01ab_hσI b6r7b_01ab_heI
      b6r7b_01ab_m11 b6r7b_01ab_m12 b6r7b_01ab_m22
      (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r7b_01ab_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r7b_01ab_hsI b6r7b_01ab_heI
      b6r7b_01ab_pPos (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r7b_01ab_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r7b_01ab_hsI b6r7b_01ab_heI
      b6r7b_01ab_pNeg (2682) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6r7b_01ab_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6r7b_01ab_hsI b6r7b_01ab_hσI b6r7b_01ab_heI
      b6r7b_01ab_m11 b6r7b_01ab_m12 b6r7b_01ab_m22
      48 3200 1 b6r7b_01ab_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6r7b_01ab_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01ab_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01ab_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01ab_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01ab_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01ab_cE_5 <|
  allPsdConePartitionC3_pair (by decide) b6r7b_01ab_cE_6
theorem b6r7b_01ab_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r7b_01ab_hsI b6r7b_01ab_heI
      b6r7b_01ab_pPos 48 3200 1 b6r7b_01ab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cP_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6r7b_01ab_cP_6
theorem b6r7b_01ab_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r7b_01ab_hsI b6r7b_01ab_heI
      b6r7b_01ab_pNeg 48 3200 1 b6r7b_01ab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01ab_cN_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6r7b_01ab_cN_6

end Bootstrap3D
end Criticality
end Ising
end StatMech
