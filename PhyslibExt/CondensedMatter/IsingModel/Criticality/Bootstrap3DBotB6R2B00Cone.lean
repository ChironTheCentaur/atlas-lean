/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B00Core

/-!
# Mixed Cone (Final) for `[0.5177,0.51805]x[1.3975,1.398]` (`P46-C2b-7`)

Cone slices `[0..4]` for `b6r2b_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_00_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6r2b_00_hsI b6r2b_00_hσI b6r2b_00_heI
      b6r2b_00_m11 b6r2b_00_m12 b6r2b_00_m22
      (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pPos (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pNeg (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6r2b_00_hsI b6r2b_00_hσI b6r2b_00_heI
      b6r2b_00_m11 b6r2b_00_m12 b6r2b_00_m22
      (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pPos (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pNeg (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6r2b_00_hsI b6r2b_00_hσI b6r2b_00_heI
      b6r2b_00_m11 b6r2b_00_m12 b6r2b_00_m22
      (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pPos (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pNeg (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6r2b_00_hsI b6r2b_00_hσI b6r2b_00_heI
      b6r2b_00_m11 b6r2b_00_m12 b6r2b_00_m22
      (2299) (2749) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pPos (2299) (2749) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pNeg (2299) (2749) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6r2b_00_hsI b6r2b_00_hσI b6r2b_00_heI
      b6r2b_00_m11 b6r2b_00_m12 b6r2b_00_m22
      (2749) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pPos (2749) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r2b_00_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pNeg (2749) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6r2b_00_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6r2b_00_hsI b6r2b_00_hσI b6r2b_00_heI
      b6r2b_00_m11 b6r2b_00_m12 b6r2b_00_m22
      48 3200 1 b6r2b_00_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6r2b_00_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6r2b_00_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6r2b_00_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6r2b_00_cE_3 <|
  allPsdConePartitionC3_pair (by decide) b6r2b_00_cE_4
theorem b6r2b_00_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pPos 48 3200 1 b6r2b_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r2b_00_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2b_00_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2b_00_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2b_00_cP_3 <|
  allNonnegConePartitionQ2_pair (by decide) b6r2b_00_cP_4
theorem b6r2b_00_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r2b_00_hsI b6r2b_00_heI
      b6r2b_00_pNeg 48 3200 1 b6r2b_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r2b_00_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2b_00_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2b_00_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r2b_00_cN_3 <|
  allNonnegConePartitionQ2_pair (by decide) b6r2b_00_cN_4

end Bootstrap3D
end Criticality
end Ising
end StatMech
