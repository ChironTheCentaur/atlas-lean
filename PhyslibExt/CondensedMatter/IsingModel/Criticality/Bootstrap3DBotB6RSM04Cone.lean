/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM04Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM04Cone0

/-!
# Mixed Cone (Final) for `[0.517625,0.51775]x[1.3995,1.3997]` (`P46-C2b-7`)

Cone slices `[6..6]` for `b6rsm_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_04_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6rsm_04_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6rsm_04_hsI b6rsm_04_heI
      b6rsm_04_pPos (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6rsm_04_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6rsm_04_hsI b6rsm_04_heI
      b6rsm_04_pNeg (2682) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6rsm_04_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      48 3200 1 b6rsm_04_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6rsm_04_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6rsm_04_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6rsm_04_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6rsm_04_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6rsm_04_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6rsm_04_cE_5 <|
  allPsdConePartitionC3_pair (by decide) b6rsm_04_cE_6
theorem b6rsm_04_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6rsm_04_hsI b6rsm_04_heI
      b6rsm_04_pPos 48 3200 1 b6rsm_04_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cP_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6rsm_04_cP_6
theorem b6rsm_04_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6rsm_04_hsI b6rsm_04_heI
      b6rsm_04_pNeg 48 3200 1 b6rsm_04_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6rsm_04_cN_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6rsm_04_cN_6

end Bootstrap3D
end Criticality
end Ising
end StatMech
