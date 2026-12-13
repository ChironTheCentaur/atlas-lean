/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbbaCone0

/-!
# Mixed Cone (Final) for `[0.518312,0.5184]x[1.39725,1.397375]` (`P46-C2b-7`)

Cone slices `[6..9]` for `b6r1_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bbbba_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      (2086) (2225) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pPos (2086) (2225) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pNeg (2086) (2225) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cE_7 :
    allPsdConeSliceC3 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      (2225) (2712) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pPos (2225) (2712) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pNeg (2225) (2712) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cE_8 :
    allPsdConeSliceC3 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      (2712) (2956) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cP_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pPos (2712) (2956) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cN_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pNeg (2712) (2956) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cE_9 :
    allPsdConeSliceC3 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      (2956) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cP_9 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pPos (2956) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r1_03bbbba_cN_9 :
    allNonnegConeSliceQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pNeg (2956) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6r1_03bbbba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      48 3200 1 b6r1_03bbbba_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6r1_03bbbba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6r1_03bbbba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6r1_03bbbba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6r1_03bbbba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6r1_03bbbba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6r1_03bbbba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) b6r1_03bbbba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) b6r1_03bbbba_cE_7 <|
  allPsdConePartitionC3_cons (by decide) b6r1_03bbbba_cE_8 <|
  allPsdConePartitionC3_pair (by decide) b6r1_03bbbba_cE_9
theorem b6r1_03bbbba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pPos 48 3200 1 b6r1_03bbbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cP_8 <|
  allNonnegConePartitionQ2_pair (by decide) b6r1_03bbbba_cP_9
theorem b6r1_03bbbba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r1_03bbbba_hsI b6r1_03bbbba_heI
      b6r1_03bbbba_pNeg 48 3200 1 b6r1_03bbbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) b6r1_03bbbba_cN_8 <|
  allNonnegConePartitionQ2_pair (by decide) b6r1_03bbbba_cN_9

end Bootstrap3D
end Criticality
end Ising
end StatMech
