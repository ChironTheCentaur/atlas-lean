/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C01aaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C01aaaCone0

/-!
# Mixed Cone (Final) for `[0.517,0.517088]x[1.3992,1.3993]` (`P46-C2b-7`)

Cone slices `[6..7]` for `b6r5c_01aaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_01aaa_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6r5c_01aaa_hsI b6r5c_01aaa_hσI b6r5c_01aaa_heI
      b6r5c_01aaa_m11 b6r5c_01aaa_m12 b6r5c_01aaa_m22
      (2086) (2225) 48 3200 1 = true := by
  decide +kernel
private theorem b6r5c_01aaa_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r5c_01aaa_hsI b6r5c_01aaa_heI
      b6r5c_01aaa_pPos (2086) (2225) 48 3200 1 = true := by
  decide +kernel
private theorem b6r5c_01aaa_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r5c_01aaa_hsI b6r5c_01aaa_heI
      b6r5c_01aaa_pNeg (2086) (2225) 48 3200 1 = true := by
  decide +kernel
private theorem b6r5c_01aaa_cE_7 :
    allPsdConeSliceC3 s35_scale 11 b6r5c_01aaa_hsI b6r5c_01aaa_hσI b6r5c_01aaa_heI
      b6r5c_01aaa_m11 b6r5c_01aaa_m12 b6r5c_01aaa_m22
      (2225) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r5c_01aaa_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r5c_01aaa_hsI b6r5c_01aaa_heI
      b6r5c_01aaa_pPos (2225) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r5c_01aaa_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r5c_01aaa_hsI b6r5c_01aaa_heI
      b6r5c_01aaa_pNeg (2225) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6r5c_01aaa_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6r5c_01aaa_hsI b6r5c_01aaa_hσI b6r5c_01aaa_heI
      b6r5c_01aaa_m11 b6r5c_01aaa_m12 b6r5c_01aaa_m22
      48 3200 1 b6r5c_01aaa_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6r5c_01aaa_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6r5c_01aaa_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6r5c_01aaa_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6r5c_01aaa_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6r5c_01aaa_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6r5c_01aaa_cE_5 <|
  allPsdConePartitionC3_cons (by decide) b6r5c_01aaa_cE_6 <|
  allPsdConePartitionC3_pair (by decide) b6r5c_01aaa_cE_7
theorem b6r5c_01aaa_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r5c_01aaa_hsI b6r5c_01aaa_heI
      b6r5c_01aaa_pPos 48 3200 1 b6r5c_01aaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cP_6 <|
  allNonnegConePartitionQ2_pair (by decide) b6r5c_01aaa_cP_7
theorem b6r5c_01aaa_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r5c_01aaa_hsI b6r5c_01aaa_heI
      b6r5c_01aaa_pNeg 48 3200 1 b6r5c_01aaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r5c_01aaa_cN_6 <|
  allNonnegConePartitionQ2_pair (by decide) b6r5c_01aaa_cN_7

end Bootstrap3D
end Criticality
end Ising
end StatMech
