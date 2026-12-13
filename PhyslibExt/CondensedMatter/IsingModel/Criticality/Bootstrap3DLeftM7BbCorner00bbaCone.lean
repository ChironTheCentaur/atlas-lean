/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00bbaCore

/-!
# Mixed Cone (Final) for `[0.51425,0.515]x[1.355625,1.356562]` (`P46-C2b-7`)

Cone slices `[0..3]` for `m7bbco_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00bba_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_hσI m7bbco_00bba_heI
      m7bbco_00bba_m11 m7bbco_00bba_m12 m7bbco_00bba_m22
      (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pPos (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pNeg (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_hσI m7bbco_00bba_heI
      m7bbco_00bba_m11 m7bbco_00bba_m12 m7bbco_00bba_m22
      (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pPos (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pNeg (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_hσI m7bbco_00bba_heI
      m7bbco_00bba_m11 m7bbco_00bba_m12 m7bbco_00bba_m22
      (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pPos (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pNeg (1999) (2599) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_hσI m7bbco_00bba_heI
      m7bbco_00bba_m11 m7bbco_00bba_m12 m7bbco_00bba_m22
      (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pPos (2599) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbco_00bba_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pNeg (2599) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m7bbco_00bba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_hσI m7bbco_00bba_heI
      m7bbco_00bba_m11 m7bbco_00bba_m12 m7bbco_00bba_m22
      48 3200 1 m7bbco_00bba_ws = true :=
  allPsdConePartitionC3_cons (by decide) m7bbco_00bba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m7bbco_00bba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m7bbco_00bba_cE_2 <|
  allPsdConePartitionC3_pair (by decide) m7bbco_00bba_cE_3
theorem m7bbco_00bba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pPos 48 3200 1 m7bbco_00bba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m7bbco_00bba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m7bbco_00bba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m7bbco_00bba_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) m7bbco_00bba_cP_3
theorem m7bbco_00bba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m7bbco_00bba_hsI m7bbco_00bba_heI
      m7bbco_00bba_pNeg 48 3200 1 m7bbco_00bba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m7bbco_00bba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m7bbco_00bba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m7bbco_00bba_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) m7bbco_00bba_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
