/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06bbCore

/-!
# Mixed Cone (Final) for `[0.5165,0.517]x[1.382656,1.383438]` (`P46-C2b-7`)

Cone slices `[0..5]` for `m9abb_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06bb_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_hσI m9abb_06bb_heI
      m9abb_06bb_m11 m9abb_06bb_m12 m9abb_06bb_m22
      (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pPos (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pNeg (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_hσI m9abb_06bb_heI
      m9abb_06bb_m11 m9abb_06bb_m12 m9abb_06bb_m22
      (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pPos (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pNeg (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_hσI m9abb_06bb_heI
      m9abb_06bb_m11 m9abb_06bb_m12 m9abb_06bb_m22
      (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pPos (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pNeg (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_hσI m9abb_06bb_heI
      m9abb_06bb_m11 m9abb_06bb_m12 m9abb_06bb_m22
      (2149) (2280) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pPos (2149) (2280) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pNeg (2149) (2280) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_hσI m9abb_06bb_heI
      m9abb_06bb_m11 m9abb_06bb_m12 m9abb_06bb_m22
      (2280) (2740) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pPos (2280) (2740) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pNeg (2280) (2740) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cE_5 :
    allPsdConeSliceC3 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_hσI m9abb_06bb_heI
      m9abb_06bb_m11 m9abb_06bb_m12 m9abb_06bb_m22
      (2740) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pPos (2740) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9abb_06bb_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pNeg (2740) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9abb_06bb_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_hσI m9abb_06bb_heI
      m9abb_06bb_m11 m9abb_06bb_m12 m9abb_06bb_m22
      48 3200 1 m9abb_06bb_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9abb_06bb_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9abb_06bb_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9abb_06bb_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9abb_06bb_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9abb_06bb_cE_4 <|
  allPsdConePartitionC3_pair (by decide) m9abb_06bb_cE_5
theorem m9abb_06bb_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pPos 48 3200 1 m9abb_06bb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cP_4 <|
  allNonnegConePartitionQ2_pair (by decide) m9abb_06bb_cP_5
theorem m9abb_06bb_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9abb_06bb_hsI m9abb_06bb_heI
      m9abb_06bb_pNeg 48 3200 1 m9abb_06bb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9abb_06bb_cN_4 <|
  allNonnegConePartitionQ2_pair (by decide) m9abb_06bb_cN_5

end Bootstrap3D
end Criticality
end Ising
end StatMech
