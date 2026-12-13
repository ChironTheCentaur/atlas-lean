/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabaCore

/-!
# Mixed Cone (Final) for `[0.5177,0.517744]x[1.396875,1.397]` (`P46-C2b-7`)

Cone slices `[0..3]` for `b6sl_01aaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_01aaba_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_hσI b6sl_01aaba_heI
      b6sl_01aaba_m11 b6sl_01aaba_m12 b6sl_01aaba_m22
      (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pPos (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pNeg (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_hσI b6sl_01aaba_heI
      b6sl_01aaba_m11 b6sl_01aaba_m12 b6sl_01aaba_m22
      (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pPos (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pNeg (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_hσI b6sl_01aaba_heI
      b6sl_01aaba_m11 b6sl_01aaba_m12 b6sl_01aaba_m22
      (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pPos (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pNeg (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_hσI b6sl_01aaba_heI
      b6sl_01aaba_m11 b6sl_01aaba_m12 b6sl_01aaba_m22
      (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pPos (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6sl_01aaba_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pNeg (2299) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6sl_01aaba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_hσI b6sl_01aaba_heI
      b6sl_01aaba_m11 b6sl_01aaba_m12 b6sl_01aaba_m22
      48 3200 1 b6sl_01aaba_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6sl_01aaba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6sl_01aaba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6sl_01aaba_cE_2 <|
  allPsdConePartitionC3_pair (by decide) b6sl_01aaba_cE_3
theorem b6sl_01aaba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pPos 48 3200 1 b6sl_01aaba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6sl_01aaba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6sl_01aaba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6sl_01aaba_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) b6sl_01aaba_cP_3
theorem b6sl_01aaba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6sl_01aaba_hsI b6sl_01aaba_heI
      b6sl_01aaba_pNeg 48 3200 1 b6sl_01aaba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6sl_01aaba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6sl_01aaba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6sl_01aaba_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) b6sl_01aaba_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
