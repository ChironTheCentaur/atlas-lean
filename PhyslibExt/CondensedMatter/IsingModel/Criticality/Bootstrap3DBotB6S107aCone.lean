/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107aCore

/-!
# Mixed Cone (Final) for `[0.5177,0.51805]x[1.3935,1.394]` (`P46-C2b-7`)

Cone slices `[0..5]` for `b6s1_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_07a_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07a_hsI b6s1_07a_hσI b6s1_07a_heI
      b6s1_07a_m11 b6s1_07a_m12 b6s1_07a_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07a_hsI b6s1_07a_hσI b6s1_07a_heI
      b6s1_07a_m11 b6s1_07a_m12 b6s1_07a_m22
      (798) (1398) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pPos (798) (1398) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pNeg (798) (1398) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07a_hsI b6s1_07a_hσI b6s1_07a_heI
      b6s1_07a_m11 b6s1_07a_m12 b6s1_07a_m22
      (1398) (1848) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pPos (1398) (1848) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pNeg (1398) (1848) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07a_hsI b6s1_07a_hσI b6s1_07a_heI
      b6s1_07a_m11 b6s1_07a_m12 b6s1_07a_m22
      (1848) (2186) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pPos (1848) (2186) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pNeg (1848) (2186) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07a_hsI b6s1_07a_hσI b6s1_07a_heI
      b6s1_07a_m11 b6s1_07a_m12 b6s1_07a_m22
      (2186) (2693) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pPos (2186) (2693) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pNeg (2186) (2693) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cE_5 :
    allPsdConeSliceC3 s35_scale 11 b6s1_07a_hsI b6s1_07a_hσI b6s1_07a_heI
      b6s1_07a_m11 b6s1_07a_m12 b6s1_07a_m22
      (2693) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pPos (2693) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6s1_07a_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pNeg (2693) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6s1_07a_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6s1_07a_hsI b6s1_07a_hσI b6s1_07a_heI
      b6s1_07a_m11 b6s1_07a_m12 b6s1_07a_m22
      48 3200 1 b6s1_07a_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6s1_07a_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6s1_07a_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6s1_07a_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6s1_07a_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6s1_07a_cE_4 <|
  allPsdConePartitionC3_pair (by decide) b6s1_07a_cE_5
theorem b6s1_07a_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pPos 48 3200 1 b6s1_07a_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cP_4 <|
  allNonnegConePartitionQ2_pair (by decide) b6s1_07a_cP_5
theorem b6s1_07a_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6s1_07a_hsI b6s1_07a_heI
      b6s1_07a_pNeg 48 3200 1 b6s1_07a_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6s1_07a_cN_4 <|
  allNonnegConePartitionQ2_pair (by decide) b6s1_07a_cN_5

end Bootstrap3D
end Criticality
end Ising
end StatMech
