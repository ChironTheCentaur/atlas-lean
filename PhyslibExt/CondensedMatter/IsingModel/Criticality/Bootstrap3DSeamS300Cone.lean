/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Cone (Final) for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Cone slices `[0..3]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_cE_0 :
    allPsdConeSliceC3 s35_scale 11 sms3_00_hsI sms3_00_hσI sms3_00_heI
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cE_1 :
    allPsdConeSliceC3 s35_scale 11 sms3_00_hsI sms3_00_hσI sms3_00_heI
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pPos (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pNeg (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cE_2 :
    allPsdConeSliceC3 s35_scale 11 sms3_00_hsI sms3_00_hσI sms3_00_heI
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pPos (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pNeg (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cE_3 :
    allPsdConeSliceC3 s35_scale 11 sms3_00_hsI sms3_00_hσI sms3_00_heI
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pPos (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem sms3_00_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pNeg (2599) (3200) 48 3200 1 = true := by
  decide +kernel

theorem sms3_00_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 sms3_00_hsI sms3_00_hσI sms3_00_heI
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      48 3200 1 sms3_00_ws = true :=
  allPsdConePartitionC3_cons (by decide) sms3_00_cE_0 <|
  allPsdConePartitionC3_cons (by decide) sms3_00_cE_1 <|
  allPsdConePartitionC3_cons (by decide) sms3_00_cE_2 <|
  allPsdConePartitionC3_pair (by decide) sms3_00_cE_3
theorem sms3_00_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pPos 48 3200 1 sms3_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) sms3_00_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) sms3_00_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) sms3_00_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) sms3_00_cP_3
theorem sms3_00_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 sms3_00_hsI sms3_00_heI
      sms3_00_pNeg 48 3200 1 sms3_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) sms3_00_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) sms3_00_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) sms3_00_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) sms3_00_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
