/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103bbCone0

/-!
# Mixed Cone (Final) for `[0.518225,0.5184]x[1.394,1.3945]` (`P46-C2b-7`)

Cone slices `[6..6]` for `b6p1_03bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1_03bb_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6p1_03bb_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1_03bb_hsI b6p1_03bb_heI
      b6p1_03bb_pPos (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6p1_03bb_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6p1_03bb_hsI b6p1_03bb_heI
      b6p1_03bb_pNeg (2682) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6p1_03bb_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      48 3200 1 b6p1_03bb_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6p1_03bb_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6p1_03bb_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6p1_03bb_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6p1_03bb_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6p1_03bb_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6p1_03bb_cE_5 <|
  allPsdConePartitionC3_pair (by decide) b6p1_03bb_cE_6
theorem b6p1_03bb_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6p1_03bb_hsI b6p1_03bb_heI
      b6p1_03bb_pPos 48 3200 1 b6p1_03bb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cP_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6p1_03bb_cP_6
theorem b6p1_03bb_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6p1_03bb_hsI b6p1_03bb_heI
      b6p1_03bb_pNeg 48 3200 1 b6p1_03bb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6p1_03bb_cN_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6p1_03bb_cN_6

end Bootstrap3D
end Criticality
end Ising
end StatMech
