/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopCor00bCore

/-!
# Mixed Cone (Final) for `[0.517044,0.517088]x[1.399938,1.4]` (`P46-C2b-7`)

Cone slices `[0..3]` for `b6tc_00b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tc_00b_cE_0 :
    allPsdConeSliceC3 s35_scale 15 b6tc_00b_hsI b6tc_00b_hσI b6tc_00b_heI
      b6tc_00b_m11 b6tc_00b_m12 b6tc_00b_m22
      (-1) (1599) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cP_0 :
    allNonnegConeSliceQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pPos (-1) (1599) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cN_0 :
    allNonnegConeSliceQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pNeg (-1) (1599) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cE_1 :
    allPsdConeSliceC3 s35_scale 15 b6tc_00b_hsI b6tc_00b_hσI b6tc_00b_heI
      b6tc_00b_m11 b6tc_00b_m12 b6tc_00b_m22
      (1599) (1999) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cP_1 :
    allNonnegConeSliceQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pPos (1599) (1999) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cN_1 :
    allNonnegConeSliceQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pNeg (1599) (1999) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cE_2 :
    allPsdConeSliceC3 s35_scale 15 b6tc_00b_hsI b6tc_00b_hσI b6tc_00b_heI
      b6tc_00b_m11 b6tc_00b_m12 b6tc_00b_m22
      (1999) (2599) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cP_2 :
    allNonnegConeSliceQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pPos (1999) (2599) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cN_2 :
    allNonnegConeSliceQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pNeg (1999) (2599) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cE_3 :
    allPsdConeSliceC3 s35_scale 15 b6tc_00b_hsI b6tc_00b_hσI b6tc_00b_heI
      b6tc_00b_m11 b6tc_00b_m12 b6tc_00b_m22
      (2599) (3200) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cP_3 :
    allNonnegConeSliceQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pPos (2599) (3200) 60 3200 1 = true := by
  decide +kernel
private theorem b6tc_00b_cN_3 :
    allNonnegConeSliceQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pNeg (2599) (3200) 60 3200 1 = true := by
  decide +kernel

theorem b6tc_00b_coneE_ok :
    allPsdConePartitionC3 s35_scale 15 b6tc_00b_hsI b6tc_00b_hσI b6tc_00b_heI
      b6tc_00b_m11 b6tc_00b_m12 b6tc_00b_m22
      60 3200 1 b6tc_00b_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6tc_00b_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6tc_00b_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6tc_00b_cE_2 <|
  allPsdConePartitionC3_pair (by decide) b6tc_00b_cE_3
theorem b6tc_00b_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pPos 60 3200 1 b6tc_00b_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6tc_00b_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6tc_00b_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6tc_00b_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) b6tc_00b_cP_3
theorem b6tc_00b_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 15 b6tc_00b_hsI b6tc_00b_heI
      b6tc_00b_pNeg 60 3200 1 b6tc_00b_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6tc_00b_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6tc_00b_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6tc_00b_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) b6tc_00b_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
