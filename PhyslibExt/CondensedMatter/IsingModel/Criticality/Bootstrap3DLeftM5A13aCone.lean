/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A13aCore

/-!
# Mixed Cone (Final) for `[0.5105,0.512]x[1.19,1.195]` (`P46-C2b-7`)

Cone slices `[0..3]` for `m5a_13a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_13a_cE_0 :
    allPsdConeSliceC3 s25_scale 9 m5a_13a_hsI m5a_13a_hσI m5a_13a_heI
      m5a_13a_m11 m5a_13a_m12 m5a_13a_m22
      (-3) (1598) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cP_0 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pPos (-3) (1598) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cN_0 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pNeg (-3) (1598) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cE_1 :
    allPsdConeSliceC3 s25_scale 9 m5a_13a_hsI m5a_13a_hσI m5a_13a_heI
      m5a_13a_m11 m5a_13a_m12 m5a_13a_m22
      (1598) (2399) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cP_1 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pPos (1598) (2399) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cN_1 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pNeg (1598) (2399) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cE_2 :
    allPsdConeSliceC3 s25_scale 9 m5a_13a_hsI m5a_13a_hσI m5a_13a_heI
      m5a_13a_m11 m5a_13a_m12 m5a_13a_m22
      (2399) (2799) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cP_2 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pPos (2399) (2799) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cN_2 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pNeg (2399) (2799) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cE_3 :
    allPsdConeSliceC3 s25_scale 9 m5a_13a_hsI m5a_13a_hσI m5a_13a_heI
      m5a_13a_m11 m5a_13a_m12 m5a_13a_m22
      (2799) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cP_3 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pPos (2799) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_13a_cN_3 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pNeg (2799) (3200) 40 3200 1 = true := by
  decide +kernel

theorem m5a_13a_coneE_ok :
    allPsdConePartitionC3 s25_scale 9 m5a_13a_hsI m5a_13a_hσI m5a_13a_heI
      m5a_13a_m11 m5a_13a_m12 m5a_13a_m22
      40 3200 1 m5a_13a_ws = true :=
  allPsdConePartitionC3_cons (by decide) m5a_13a_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m5a_13a_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m5a_13a_cE_2 <|
  allPsdConePartitionC3_pair (by decide) m5a_13a_cE_3
theorem m5a_13a_coneP_ok :
    allNonnegConePartitionQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pPos 40 3200 1 m5a_13a_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m5a_13a_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m5a_13a_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m5a_13a_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) m5a_13a_cP_3
theorem m5a_13a_coneN_ok :
    allNonnegConePartitionQ2 s25_scale 9 m5a_13a_hsI m5a_13a_heI
      m5a_13a_pNeg 40 3200 1 m5a_13a_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m5a_13a_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m5a_13a_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m5a_13a_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) m5a_13a_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
