/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL06Core

/-!
# Mixed Cone (Final) for `[0.51675,0.517]x[1.378906,1.379609]` (`P46-C2b-7`)

Cone slices `[0..3]` for `m9b5sl_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_06_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_hσI m9b5sl_06_heI
      m9b5sl_06_m11 m9b5sl_06_m12 m9b5sl_06_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_hσI m9b5sl_06_heI
      m9b5sl_06_m11 m9b5sl_06_m12 m9b5sl_06_m22
      (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pPos (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pNeg (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_hσI m9b5sl_06_heI
      m9b5sl_06_m11 m9b5sl_06_m12 m9b5sl_06_m22
      (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pPos (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pNeg (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_hσI m9b5sl_06_heI
      m9b5sl_06_m11 m9b5sl_06_m12 m9b5sl_06_m22
      (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pPos (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9b5sl_06_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pNeg (2599) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9b5sl_06_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_hσI m9b5sl_06_heI
      m9b5sl_06_m11 m9b5sl_06_m12 m9b5sl_06_m22
      48 3200 1 m9b5sl_06_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9b5sl_06_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9b5sl_06_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9b5sl_06_cE_2 <|
  allPsdConePartitionC3_pair (by decide) m9b5sl_06_cE_3
theorem m9b5sl_06_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pPos 48 3200 1 m9b5sl_06_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9b5sl_06_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9b5sl_06_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9b5sl_06_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) m9b5sl_06_cP_3
theorem m9b5sl_06_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9b5sl_06_hsI m9b5sl_06_heI
      m9b5sl_06_pNeg 48 3200 1 m9b5sl_06_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9b5sl_06_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9b5sl_06_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9b5sl_06_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) m9b5sl_06_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
