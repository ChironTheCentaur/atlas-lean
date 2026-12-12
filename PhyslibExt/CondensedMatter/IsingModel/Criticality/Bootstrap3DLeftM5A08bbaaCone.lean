/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaCore

/-!
# Mixed Cone (Final) for `[0.509,0.50975]x[1.2375,1.23875]` (`P46-C2b-7`)

Cone slices `[0..3]` for `m5a_08bbaa` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_08bbaa_cE_0 :
    allPsdConeSliceC3 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_hσI m5a_08bbaa_heI
      m5a_08bbaa_m11 m5a_08bbaa_m12 m5a_08bbaa_m22
      (-3) (1598) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cP_0 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pPos (-3) (1598) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cN_0 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pNeg (-3) (1598) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cE_1 :
    allPsdConeSliceC3 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_hσI m5a_08bbaa_heI
      m5a_08bbaa_m11 m5a_08bbaa_m12 m5a_08bbaa_m22
      (1598) (2399) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cP_1 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pPos (1598) (2399) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cN_1 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pNeg (1598) (2399) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cE_2 :
    allPsdConeSliceC3 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_hσI m5a_08bbaa_heI
      m5a_08bbaa_m11 m5a_08bbaa_m12 m5a_08bbaa_m22
      (2399) (2799) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cP_2 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pPos (2399) (2799) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cN_2 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pNeg (2399) (2799) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cE_3 :
    allPsdConeSliceC3 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_hσI m5a_08bbaa_heI
      m5a_08bbaa_m11 m5a_08bbaa_m12 m5a_08bbaa_m22
      (2799) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cP_3 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pPos (2799) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem m5a_08bbaa_cN_3 :
    allNonnegConeSliceQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pNeg (2799) (3200) 40 3200 1 = true := by
  decide +kernel

theorem m5a_08bbaa_coneE_ok :
    allPsdConePartitionC3 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_hσI m5a_08bbaa_heI
      m5a_08bbaa_m11 m5a_08bbaa_m12 m5a_08bbaa_m22
      40 3200 1 m5a_08bbaa_ws = true :=
  allPsdConePartitionC3_cons (by decide) m5a_08bbaa_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m5a_08bbaa_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m5a_08bbaa_cE_2 <|
  allPsdConePartitionC3_pair (by decide) m5a_08bbaa_cE_3
theorem m5a_08bbaa_coneP_ok :
    allNonnegConePartitionQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pPos 40 3200 1 m5a_08bbaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m5a_08bbaa_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m5a_08bbaa_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m5a_08bbaa_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) m5a_08bbaa_cP_3
theorem m5a_08bbaa_coneN_ok :
    allNonnegConePartitionQ2 s25_scale 9 m5a_08bbaa_hsI m5a_08bbaa_heI
      m5a_08bbaa_pNeg 40 3200 1 m5a_08bbaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m5a_08bbaa_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m5a_08bbaa_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m5a_08bbaa_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) m5a_08bbaa_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
