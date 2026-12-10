/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107baCore

/-!
# Mixed Cone (Final) for `[0.51805,0.518225]x[1.3935,1.394]` (`P46-C2b-7`)

Cone slices `[0..5]` for `b6s1_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_07ba_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_hσI b6s1_07ba_heI
      b6s1_07ba_m11 b6s1_07ba_m12 b6s1_07ba_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_hσI b6s1_07ba_heI
      b6s1_07ba_m11 b6s1_07ba_m12 b6s1_07ba_m22
      (798) (1398) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pPos (798) (1398) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pNeg (798) (1398) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_hσI b6s1_07ba_heI
      b6s1_07ba_m11 b6s1_07ba_m12 b6s1_07ba_m22
      (1398) (1848) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pPos (1398) (1848) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pNeg (1398) (1848) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_hσI b6s1_07ba_heI
      b6s1_07ba_m11 b6s1_07ba_m12 b6s1_07ba_m22
      (1848) (2186) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pPos (1848) (2186) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pNeg (1848) (2186) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_hσI b6s1_07ba_heI
      b6s1_07ba_m11 b6s1_07ba_m12 b6s1_07ba_m22
      (2186) (2693) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pPos (2186) (2693) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pNeg (2186) (2693) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cE_5 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_hσI b6s1_07ba_heI
      b6s1_07ba_m11 b6s1_07ba_m12 b6s1_07ba_m22
      (2693) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pPos (2693) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07ba_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pNeg (2693) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6s1_07ba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_hσI b6s1_07ba_heI
      b6s1_07ba_m11 b6s1_07ba_m12 b6s1_07ba_m22
      48 3200 1 b6s1_07ba_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6s1_07ba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6s1_07ba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6s1_07ba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6s1_07ba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6s1_07ba_cE_4 <|
  allPsdConePartitionC3_pair (by decide) b6s1_07ba_cE_5
theorem b6s1_07ba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pPos 48 3200 1 b6s1_07ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cP_4 <|
  allNonnegConePartitionQ2_pair (by decide) b6s1_07ba_cP_5
theorem b6s1_07ba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6s1_07ba_hsI b6s1_07ba_heI
      b6s1_07ba_pNeg 48 3200 1 b6s1_07ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07ba_cN_4 <|
  allNonnegConePartitionQ2_pair (by decide) b6s1_07ba_cN_5

end Bootstrap3D
end Criticality
end Ising
end StatMech
