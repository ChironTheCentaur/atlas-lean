/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B07Core

/-!
# Mixed Cone (Final) for `[0.51805,0.5184]x[1.399,1.3992]` (`P46-C2b-7`)

Cone slices `[0..4]` for `b6r4b_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_07_cE_0 :
    allPsdConeSliceC3 s35_scale 11 b6r4b_07_hsI b6r4b_07_hσI b6r4b_07_heI
      b6r4b_07_m11 b6r4b_07_m12 b6r4b_07_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cE_1 :
    allPsdConeSliceC3 s35_scale 11 b6r4b_07_hsI b6r4b_07_hσI b6r4b_07_heI
      b6r4b_07_m11 b6r4b_07_m12 b6r4b_07_m22
      (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pPos (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pNeg (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cE_2 :
    allPsdConeSliceC3 s35_scale 11 b6r4b_07_hsI b6r4b_07_hσI b6r4b_07_heI
      b6r4b_07_m11 b6r4b_07_m12 b6r4b_07_m22
      (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pPos (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pNeg (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cE_3 :
    allPsdConeSliceC3 s35_scale 11 b6r4b_07_hsI b6r4b_07_hσI b6r4b_07_heI
      b6r4b_07_m11 b6r4b_07_m12 b6r4b_07_m22
      (2149) (2674) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pPos (2149) (2674) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pNeg (2149) (2674) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cE_4 :
    allPsdConeSliceC3 s35_scale 11 b6r4b_07_hsI b6r4b_07_hσI b6r4b_07_heI
      b6r4b_07_m11 b6r4b_07_m12 b6r4b_07_m22
      (2674) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pPos (2674) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6r4b_07_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pNeg (2674) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6r4b_07_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6r4b_07_hsI b6r4b_07_hσI b6r4b_07_heI
      b6r4b_07_m11 b6r4b_07_m12 b6r4b_07_m22
      48 3200 1 b6r4b_07_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6r4b_07_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6r4b_07_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6r4b_07_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6r4b_07_cE_3 <|
  allPsdConePartitionC3_pair (by decide) b6r4b_07_cE_4
theorem b6r4b_07_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pPos 48 3200 1 b6r4b_07_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r4b_07_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r4b_07_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r4b_07_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r4b_07_cP_3 <|
  allNonnegConePartitionQ2_pair (by decide) b6r4b_07_cP_4
theorem b6r4b_07_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6r4b_07_hsI b6r4b_07_heI
      b6r4b_07_pNeg 48 3200 1 b6r4b_07_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6r4b_07_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6r4b_07_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6r4b_07_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6r4b_07_cN_3 <|
  allNonnegConePartitionQ2_pair (by decide) b6r4b_07_cN_4

end Bootstrap3D
end Criticality
end Ising
end StatMech
