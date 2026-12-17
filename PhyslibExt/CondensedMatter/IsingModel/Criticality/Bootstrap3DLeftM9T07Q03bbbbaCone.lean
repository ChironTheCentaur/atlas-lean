/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbbbaCore

/-!
# Mixed Cone (Final) for `[0.516875,0.517]x[1.39825,1.398375]` (`P46-C2b-7`)

Cone slices `[0..5]` for `m9t07q_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bbbba_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_hσI m9t07q_03bbbba_heI
      m9t07q_03bbbba_m11 m9t07q_03bbbba_m12 m9t07q_03bbbba_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_hσI m9t07q_03bbbba_heI
      m9t07q_03bbbba_m11 m9t07q_03bbbba_m12 m9t07q_03bbbba_m22
      (798) (1098) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pPos (798) (1098) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pNeg (798) (1098) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_hσI m9t07q_03bbbba_heI
      m9t07q_03bbbba_m11 m9t07q_03bbbba_m12 m9t07q_03bbbba_m22
      (1098) (1623) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pPos (1098) (1623) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pNeg (1098) (1623) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_hσI m9t07q_03bbbba_heI
      m9t07q_03bbbba_m11 m9t07q_03bbbba_m12 m9t07q_03bbbba_m22
      (1623) (2017) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pPos (1623) (2017) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pNeg (1623) (2017) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_hσI m9t07q_03bbbba_heI
      m9t07q_03bbbba_m11 m9t07q_03bbbba_m12 m9t07q_03bbbba_m22
      (2017) (2164) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pPos (2017) (2164) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pNeg (2017) (2164) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cE_5 :
    allPsdConeSliceC3 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_hσI m9t07q_03bbbba_heI
      m9t07q_03bbbba_m11 m9t07q_03bbbba_m12 m9t07q_03bbbba_m22
      (2164) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pPos (2164) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07q_03bbbba_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pNeg (2164) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9t07q_03bbbba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_hσI m9t07q_03bbbba_heI
      m9t07q_03bbbba_m11 m9t07q_03bbbba_m12 m9t07q_03bbbba_m22
      48 3200 1 m9t07q_03bbbba_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t07q_03bbbba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t07q_03bbbba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t07q_03bbbba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t07q_03bbbba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9t07q_03bbbba_cE_4 <|
  allPsdConePartitionC3_pair (by decide) m9t07q_03bbbba_cE_5
theorem m9t07q_03bbbba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pPos 48 3200 1 m9t07q_03bbbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cP_4 <|
  allNonnegConePartitionQ2_pair (by decide) m9t07q_03bbbba_cP_5
theorem m9t07q_03bbbba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t07q_03bbbba_hsI m9t07q_03bbbba_heI
      m9t07q_03bbbba_pNeg 48 3200 1 m9t07q_03bbbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07q_03bbbba_cN_4 <|
  allNonnegConePartitionQ2_pair (by decide) m9t07q_03bbbba_cN_5

end Bootstrap3D
end Criticality
end Ising
end StatMech
