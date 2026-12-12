/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bababCore

/-!
# Mixed Cone (Final) for `[0.517,0.51735]x[1.374375,1.375]` (`P46-C2b-7`)

Cone slices `[0..4]` for `b4_10babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babab_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b4_10babab_hsI b4_10babab_hσI b4_10babab_heI
      b4_10babab_m11 b4_10babab_m12 b4_10babab_m22
      (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pPos (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pNeg (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b4_10babab_hsI b4_10babab_hσI b4_10babab_heI
      b4_10babab_m11 b4_10babab_m12 b4_10babab_m22
      (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pPos (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pNeg (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b4_10babab_hsI b4_10babab_hσI b4_10babab_heI
      b4_10babab_m11 b4_10babab_m12 b4_10babab_m22
      (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pPos (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pNeg (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b4_10babab_hsI b4_10babab_hσI b4_10babab_heI
      b4_10babab_m11 b4_10babab_m12 b4_10babab_m22
      (2599) (2899) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pPos (2599) (2899) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pNeg (2599) (2899) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b4_10babab_hsI b4_10babab_hσI b4_10babab_heI
      b4_10babab_m11 b4_10babab_m12 b4_10babab_m22
      (2899) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pPos (2899) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b4_10babab_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pNeg (2899) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b4_10babab_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b4_10babab_hsI b4_10babab_hσI b4_10babab_heI
      b4_10babab_m11 b4_10babab_m12 b4_10babab_m22
      48 3200 1 b4_10babab_ws = true :=
  allPsdConePartitionC3_cons (by decide) b4_10babab_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b4_10babab_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b4_10babab_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b4_10babab_cE_3 <|
  allPsdConePartitionC3_pair (by decide) b4_10babab_cE_4
theorem b4_10babab_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pPos 48 3200 1 b4_10babab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b4_10babab_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b4_10babab_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b4_10babab_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b4_10babab_cP_3 <|
  allNonnegConePartitionQ2_pair (by decide) b4_10babab_cP_4
theorem b4_10babab_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b4_10babab_hsI b4_10babab_heI
      b4_10babab_pNeg 48 3200 1 b4_10babab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b4_10babab_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b4_10babab_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b4_10babab_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b4_10babab_cN_3 <|
  allNonnegConePartitionQ2_pair (by decide) b4_10babab_cN_4

end Bootstrap3D
end Criticality
end Ising
end StatMech
