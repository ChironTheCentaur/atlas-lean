/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbaCone0

/-!
# Mixed Cone (Final) for `[0.517613,0.517656]x[1.398875,1.399]` (`P46-C2b-7`)

Cone slices `[6..9]` for `b6r3a_07bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_07bbba_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_hσI b6r3a_07bbba_heI
      b6r3a_07bbba_m11 b6r3a_07bbba_m12 b6r3a_07bbba_m22
      (1985) (2060) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pPos (1985) (2060) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pNeg (1985) (2060) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cE_7 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_hσI b6r3a_07bbba_heI
      b6r3a_07bbba_m11 b6r3a_07bbba_m12 b6r3a_07bbba_m22
      (2060) (2202) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pPos (2060) (2202) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pNeg (2060) (2202) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cE_8 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_hσI b6r3a_07bbba_heI
      b6r3a_07bbba_m11 b6r3a_07bbba_m12 b6r3a_07bbba_m22
      (2202) (2701) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cP_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pPos (2202) (2701) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cN_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pNeg (2202) (2701) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cE_9 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_hσI b6r3a_07bbba_heI
      b6r3a_07bbba_m11 b6r3a_07bbba_m12 b6r3a_07bbba_m22
      (2701) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cP_9 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pPos (2701) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbba_cN_9 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pNeg (2701) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6r3a_07bbba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_hσI b6r3a_07bbba_heI
      b6r3a_07bbba_m11 b6r3a_07bbba_m12 b6r3a_07bbba_m22
      48 3200 1 b6r3a_07bbba_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbba_cE_7 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbba_cE_8 <|
  allPsdConePartitionC3_pair (by decide) b6r3a_07bbba_cE_9
theorem b6r3a_07bbba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pPos 48 3200 1 b6r3a_07bbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cP_8 <|
  allNonnegConePartitionQ2_pair (by decide) b6r3a_07bbba_cP_9
theorem b6r3a_07bbba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r3a_07bbba_hsI b6r3a_07bbba_heI
      b6r3a_07bbba_pNeg 48 3200 1 b6r3a_07bbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbba_cN_8 <|
  allNonnegConePartitionQ2_pair (by decide) b6r3a_07bbba_cN_9

end Bootstrap3D
end Criticality
end Ising
end StatMech
