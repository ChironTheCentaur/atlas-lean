/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB05babCore

/-!
# Mixed Cone (Final) for `[0.51675,0.517]x[1.367813,1.368594]` (`P46-C2b-7`)

Cone slices `[0..3]` for `m9aab_05bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_05bab_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_hσI m9aab_05bab_heI
      m9aab_05bab_m11 m9aab_05bab_m12 m9aab_05bab_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_hσI m9aab_05bab_heI
      m9aab_05bab_m11 m9aab_05bab_m12 m9aab_05bab_m22
      (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pPos (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pNeg (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_hσI m9aab_05bab_heI
      m9aab_05bab_m11 m9aab_05bab_m12 m9aab_05bab_m22
      (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pPos (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pNeg (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_hσI m9aab_05bab_heI
      m9aab_05bab_m11 m9aab_05bab_m12 m9aab_05bab_m22
      (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pPos (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9aab_05bab_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pNeg (2299) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9aab_05bab_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_hσI m9aab_05bab_heI
      m9aab_05bab_m11 m9aab_05bab_m12 m9aab_05bab_m22
      48 3200 1 m9aab_05bab_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9aab_05bab_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9aab_05bab_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9aab_05bab_cE_2 <|
  allPsdConePartitionC3_pair (by decide) m9aab_05bab_cE_3
theorem m9aab_05bab_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pPos 48 3200 1 m9aab_05bab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9aab_05bab_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9aab_05bab_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9aab_05bab_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) m9aab_05bab_cP_3
theorem m9aab_05bab_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9aab_05bab_hsI m9aab_05bab_heI
      m9aab_05bab_pNeg 48 3200 1 m9aab_05bab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9aab_05bab_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9aab_05bab_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9aab_05bab_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) m9aab_05bab_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
