/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05baCore

/-!
# Mixed Cone (Final) for `[0.5165,0.517]x[1.380313,1.381094]` (`P46-C2b-7`)

Cone slices `[0..5]` for `m9abb_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_05ba_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_hσI m9abb_05ba_heI
      m9abb_05ba_m11 m9abb_05ba_m12 m9abb_05ba_m22
      (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pPos (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pNeg (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_hσI m9abb_05ba_heI
      m9abb_05ba_m11 m9abb_05ba_m12 m9abb_05ba_m22
      (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pPos (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pNeg (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_hσI m9abb_05ba_heI
      m9abb_05ba_m11 m9abb_05ba_m12 m9abb_05ba_m22
      (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pPos (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pNeg (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_hσI m9abb_05ba_heI
      m9abb_05ba_m11 m9abb_05ba_m12 m9abb_05ba_m22
      (2149) (2280) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pPos (2149) (2280) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pNeg (2149) (2280) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_hσI m9abb_05ba_heI
      m9abb_05ba_m11 m9abb_05ba_m12 m9abb_05ba_m22
      (2280) (2740) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pPos (2280) (2740) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pNeg (2280) (2740) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cE_5 :
    allPsdConeSliceC3 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_hσI m9abb_05ba_heI
      m9abb_05ba_m11 m9abb_05ba_m12 m9abb_05ba_m22
      (2740) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pPos (2740) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_05ba_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pNeg (2740) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9abb_05ba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_hσI m9abb_05ba_heI
      m9abb_05ba_m11 m9abb_05ba_m12 m9abb_05ba_m22
      48 3200 1 m9abb_05ba_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9abb_05ba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9abb_05ba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9abb_05ba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9abb_05ba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9abb_05ba_cE_4 <|
  allPsdConePartitionC3_pair (by decide) m9abb_05ba_cE_5
theorem m9abb_05ba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pPos 48 3200 1 m9abb_05ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cP_4 <|
  allNonnegConePartitionQ2_pair (by decide) m9abb_05ba_cP_5
theorem m9abb_05ba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9abb_05ba_hsI m9abb_05ba_heI
      m9abb_05ba_pNeg 48 3200 1 m9abb_05ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_05ba_cN_4 <|
  allNonnegConePartitionQ2_pair (by decide) m9abb_05ba_cN_5

end Bootstrap3D
end Criticality
end Ising
end StatMech
