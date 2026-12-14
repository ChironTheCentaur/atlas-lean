/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbbaCone0

/-!
# Mixed Cone (Final) for `[0.517656,0.5177]x[1.398875,1.398937]` (`P46-C2b-7`)

Cone slices `[6..9]` for `b6r3a_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_07bbbba_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_hσI b6r3a_07bbbba_heI
      b6r3a_07bbbba_m11 b6r3a_07bbbba_m12 b6r3a_07bbbba_m22
      (1985) (2060) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pPos (1985) (2060) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pNeg (1985) (2060) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cE_7 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_hσI b6r3a_07bbbba_heI
      b6r3a_07bbbba_m11 b6r3a_07bbbba_m12 b6r3a_07bbbba_m22
      (2060) (2202) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pPos (2060) (2202) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pNeg (2060) (2202) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cE_8 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_hσI b6r3a_07bbbba_heI
      b6r3a_07bbbba_m11 b6r3a_07bbbba_m12 b6r3a_07bbbba_m22
      (2202) (2701) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cP_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pPos (2202) (2701) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cN_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pNeg (2202) (2701) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cE_9 :
    allPsdConeSliceC3 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_hσI b6r3a_07bbbba_heI
      b6r3a_07bbbba_m11 b6r3a_07bbbba_m12 b6r3a_07bbbba_m22
      (2701) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cP_9 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pPos (2701) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r3a_07bbbba_cN_9 :
    allNonnegConeSliceQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pNeg (2701) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6r3a_07bbbba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_hσI b6r3a_07bbbba_heI
      b6r3a_07bbbba_m11 b6r3a_07bbbba_m12 b6r3a_07bbbba_m22
      48 3200 1 b6r3a_07bbbba_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbbba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbbba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbbba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbbba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbbba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbbba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbbba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbbba_cE_7 <|
  allPsdConePartitionC3_cons (by decide) b6r3a_07bbbba_cE_8 <|
  allPsdConePartitionC3_pair (by decide) b6r3a_07bbbba_cE_9
theorem b6r3a_07bbbba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pPos 48 3200 1 b6r3a_07bbbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cP_7 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cP_8 <|
  allNonnegConePartitionQ2_pair (by decide) b6r3a_07bbbba_cP_9
theorem b6r3a_07bbbba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r3a_07bbbba_hsI b6r3a_07bbbba_heI
      b6r3a_07bbbba_pNeg 48 3200 1 b6r3a_07bbbba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cN_7 <|
  allNonnegConePartitionQ2_cons (by decide) b6r3a_07bbbba_cN_8 <|
  allNonnegConePartitionQ2_pair (by decide) b6r3a_07bbbba_cN_9

end Bootstrap3D
end Criticality
end Ising
end StatMech
