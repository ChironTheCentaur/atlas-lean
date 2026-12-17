/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04baaCore

/-!
# Mixed Cone (Final) for `[0.51805,0.518225]x[1.3835,1.383969]` (`P46-C2b-7`)

Cone slices `[0..3]` for `b5bl_04baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04baa_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_hσI b5bl_04baa_heI
      b5bl_04baa_m11 b5bl_04baa_m12 b5bl_04baa_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_hσI b5bl_04baa_heI
      b5bl_04baa_m11 b5bl_04baa_m12 b5bl_04baa_m22
      (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pPos (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pNeg (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_hσI b5bl_04baa_heI
      b5bl_04baa_m11 b5bl_04baa_m12 b5bl_04baa_m22
      (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pPos (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pNeg (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_hσI b5bl_04baa_heI
      b5bl_04baa_m11 b5bl_04baa_m12 b5bl_04baa_m22
      (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pPos (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b5bl_04baa_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pNeg (2299) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b5bl_04baa_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_hσI b5bl_04baa_heI
      b5bl_04baa_m11 b5bl_04baa_m12 b5bl_04baa_m22
      48 3200 1 b5bl_04baa_ws = true :=
  allPsdConePartitionC3_cons (by decide) b5bl_04baa_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b5bl_04baa_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b5bl_04baa_cE_2 <|
  allPsdConePartitionC3_pair (by decide) b5bl_04baa_cE_3
theorem b5bl_04baa_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pPos 48 3200 1 b5bl_04baa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b5bl_04baa_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b5bl_04baa_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b5bl_04baa_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) b5bl_04baa_cP_3
theorem b5bl_04baa_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b5bl_04baa_hsI b5bl_04baa_heI
      b5bl_04baa_pNeg 48 3200 1 b5bl_04baa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b5bl_04baa_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b5bl_04baa_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b5bl_04baa_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) b5bl_04baa_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
