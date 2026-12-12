/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401aabCore

/-!
# Mixed Cone (Final) for `[0.517,0.5177]x[1.32625,1.3275]` (`P46-C2b-7`)

Cone slices `[0..3]` for `b4_01aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_01aab_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b4_01aab_hsI b4_01aab_hσI b4_01aab_heI
      b4_01aab_m11 b4_01aab_m12 b4_01aab_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b4_01aab_hsI b4_01aab_hσI b4_01aab_heI
      b4_01aab_m11 b4_01aab_m12 b4_01aab_m22
      (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pPos (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pNeg (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b4_01aab_hsI b4_01aab_hσI b4_01aab_heI
      b4_01aab_m11 b4_01aab_m12 b4_01aab_m22
      (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pPos (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pNeg (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b4_01aab_hsI b4_01aab_hσI b4_01aab_heI
      b4_01aab_m11 b4_01aab_m12 b4_01aab_m22
      (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pPos (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b4_01aab_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pNeg (2599) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b4_01aab_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b4_01aab_hsI b4_01aab_hσI b4_01aab_heI
      b4_01aab_m11 b4_01aab_m12 b4_01aab_m22
      48 3200 1 b4_01aab_ws = true :=
  allPsdConePartitionC3_cons (by decide) b4_01aab_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b4_01aab_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b4_01aab_cE_2 <|
  allPsdConePartitionC3_pair (by decide) b4_01aab_cE_3
theorem b4_01aab_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pPos 48 3200 1 b4_01aab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b4_01aab_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b4_01aab_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b4_01aab_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) b4_01aab_cP_3
theorem b4_01aab_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b4_01aab_hsI b4_01aab_heI
      b4_01aab_pNeg 48 3200 1 b4_01aab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b4_01aab_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b4_01aab_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b4_01aab_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) b4_01aab_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
