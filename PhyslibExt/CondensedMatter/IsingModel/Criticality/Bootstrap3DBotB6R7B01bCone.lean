/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01bCone0

/-!
# Mixed Cone (Final) for `[0.517875,0.51805]x[1.399915,1.39998]` (`P46-C2b-7`)

Cone slices `[6..6]` for `b6r7b_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_01b_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6r7b_01b_hsI b6r7b_01b_hσI b6r7b_01b_heI
      b6r7b_01b_m11 b6r7b_01b_m12 b6r7b_01b_m22
      (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r7b_01b_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r7b_01b_hsI b6r7b_01b_heI
      b6r7b_01b_pPos (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r7b_01b_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r7b_01b_hsI b6r7b_01b_heI
      b6r7b_01b_pNeg (2682) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6r7b_01b_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6r7b_01b_hsI b6r7b_01b_hσI b6r7b_01b_heI
      b6r7b_01b_m11 b6r7b_01b_m12 b6r7b_01b_m22
      48 3200 1 b6r7b_01b_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6r7b_01b_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01b_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01b_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01b_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01b_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6r7b_01b_cE_5 <|
  allPsdConePartitionC3_pair (by decide) b6r7b_01b_cE_6
theorem b6r7b_01b_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r7b_01b_hsI b6r7b_01b_heI
      b6r7b_01b_pPos 48 3200 1 b6r7b_01b_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cP_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6r7b_01b_cP_6
theorem b6r7b_01b_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r7b_01b_hsI b6r7b_01b_heI
      b6r7b_01b_pNeg 48 3200 1 b6r7b_01b_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r7b_01b_cN_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6r7b_01b_cN_6

end Bootstrap3D
end Criticality
end Ising
end StatMech
