/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbCore

/-!
# Mixed Cone (Final) for `[0.51805,0.5184]x[1.383146,1.3835]` (`P46-C2b-7`)

Cone slices `[0..3]` for `b5art5_00bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bbb_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pPos (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pNeg (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pPos (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pNeg (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pPos (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b5art5_00bbb_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pNeg (2599) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b5art5_00bbb_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      48 3200 1 b5art5_00bbb_ws = true :=
  allPsdConePartitionC3_cons (by decide) b5art5_00bbb_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b5art5_00bbb_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b5art5_00bbb_cE_2 <|
  allPsdConePartitionC3_pair (by decide) b5art5_00bbb_cE_3
theorem b5art5_00bbb_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pPos 48 3200 1 b5art5_00bbb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b5art5_00bbb_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b5art5_00bbb_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b5art5_00bbb_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) b5art5_00bbb_cP_3
theorem b5art5_00bbb_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b5art5_00bbb_hsI b5art5_00bbb_heI
      b5art5_00bbb_pNeg 48 3200 1 b5art5_00bbb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b5art5_00bbb_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b5art5_00bbb_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b5art5_00bbb_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) b5art5_00bbb_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
