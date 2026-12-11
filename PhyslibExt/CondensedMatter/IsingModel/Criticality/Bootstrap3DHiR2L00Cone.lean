/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Cone (Final) for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Cone slices `[0..3]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_cE_0 :
    allPsdConeSliceC3 s35_scale 11 hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pPos (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pNeg (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cE_1 :
    allPsdConeSliceC3 s35_scale 11 hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pPos (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pNeg (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cE_2 :
    allPsdConeSliceC3 s35_scale 11 hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pPos (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pNeg (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cE_3 :
    allPsdConeSliceC3 s35_scale 11 hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pPos (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem hr2l_00_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pNeg (2299) (3200) 48 3200 1 = true := by
  decide +kernel

theorem hr2l_00_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      48 3200 1 hr2l_00_ws = true :=
  allPsdConePartitionC3_cons (by decide) hr2l_00_cE_0 <|
  allPsdConePartitionC3_cons (by decide) hr2l_00_cE_1 <|
  allPsdConePartitionC3_cons (by decide) hr2l_00_cE_2 <|
  allPsdConePartitionC3_pair (by decide) hr2l_00_cE_3
theorem hr2l_00_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pPos 48 3200 1 hr2l_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) hr2l_00_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) hr2l_00_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) hr2l_00_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) hr2l_00_cP_3
theorem hr2l_00_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 hr2l_00_hsI hr2l_00_heI
      hr2l_00_pNeg 48 3200 1 hr2l_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) hr2l_00_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) hr2l_00_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) hr2l_00_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) hr2l_00_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
