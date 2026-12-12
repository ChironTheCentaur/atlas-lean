/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0905Core

/-!
# Mixed Cone (Final) for `[0.516,0.517]x[1.4005,1.401]` (`P46-C2b-7`)

Cone slices `[0..4]` for `m9t09_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_05_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t09_05_hsI m9t09_05_hσI m9t09_05_heI
      m9t09_05_m11 m9t09_05_m12 m9t09_05_m22
      (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pPos (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pNeg (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t09_05_hsI m9t09_05_hσI m9t09_05_heI
      m9t09_05_m11 m9t09_05_m12 m9t09_05_m22
      (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pPos (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pNeg (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t09_05_hsI m9t09_05_hσI m9t09_05_heI
      m9t09_05_m11 m9t09_05_m12 m9t09_05_m22
      (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pPos (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pNeg (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t09_05_hsI m9t09_05_hσI m9t09_05_heI
      m9t09_05_m11 m9t09_05_m12 m9t09_05_m22
      (2299) (2749) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pPos (2299) (2749) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pNeg (2299) (2749) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t09_05_hsI m9t09_05_hσI m9t09_05_heI
      m9t09_05_m11 m9t09_05_m12 m9t09_05_m22
      (2749) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pPos (2749) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t09_05_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pNeg (2749) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9t09_05_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t09_05_hsI m9t09_05_hσI m9t09_05_heI
      m9t09_05_m11 m9t09_05_m12 m9t09_05_m22
      48 3200 1 m9t09_05_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t09_05_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t09_05_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t09_05_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t09_05_cE_3 <|
  allPsdConePartitionC3_pair (by decide) m9t09_05_cE_4
theorem m9t09_05_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pPos 48 3200 1 m9t09_05_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t09_05_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t09_05_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t09_05_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t09_05_cP_3 <|
  allNonnegConePartitionQ2_pair (by decide) m9t09_05_cP_4
theorem m9t09_05_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t09_05_hsI m9t09_05_heI
      m9t09_05_pNeg 48 3200 1 m9t09_05_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t09_05_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t09_05_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t09_05_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t09_05_cN_3 <|
  allNonnegConePartitionQ2_pair (by decide) m9t09_05_cN_4

end Bootstrap3D
end Criticality
end Ising
end StatMech
