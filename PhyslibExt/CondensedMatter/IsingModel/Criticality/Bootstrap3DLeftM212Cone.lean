/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM212Core

/-!
# Mixed Cone (Final) for `[0.5045, 0.5060] x [1.1150, 1.1275]` (`P46-C2b-7`)

Cone slices `[0..5]` for `lm212` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm212_cE_0 :
    allPsdConeSliceC3 s25_scale 9 lm212_hsI lm212_hσI lm212_heI
      lm212_m11 lm212_m12 lm212_m22
      (-3) (797) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cP_0 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pPos (-3) (797) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cN_0 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pNeg (-3) (797) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cE_1 :
    allPsdConeSliceC3 s25_scale 9 lm212_hsI lm212_hσI lm212_heI
      lm212_m11 lm212_m12 lm212_m22
      (797) (1397) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cP_1 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pPos (797) (1397) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cN_1 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pNeg (797) (1397) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cE_2 :
    allPsdConeSliceC3 s25_scale 9 lm212_hsI lm212_hσI lm212_heI
      lm212_m11 lm212_m12 lm212_m22
      (1397) (2298) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cP_2 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pPos (1397) (2298) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cN_2 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pNeg (1397) (2298) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cE_3 :
    allPsdConeSliceC3 s25_scale 9 lm212_hsI lm212_hσI lm212_heI
      lm212_m11 lm212_m12 lm212_m22
      (2298) (2523) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cP_3 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pPos (2298) (2523) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cN_3 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pNeg (2298) (2523) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cE_4 :
    allPsdConeSliceC3 s25_scale 9 lm212_hsI lm212_hσI lm212_heI
      lm212_m11 lm212_m12 lm212_m22
      (2523) (2861) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cP_4 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pPos (2523) (2861) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cN_4 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pNeg (2523) (2861) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cE_5 :
    allPsdConeSliceC3 s25_scale 9 lm212_hsI lm212_hσI lm212_heI
      lm212_m11 lm212_m12 lm212_m22
      (2861) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cP_5 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pPos (2861) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem lm212_cN_5 :
    allNonnegConeSliceQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pNeg (2861) (3200) 40 3200 1 = true := by
  decide +kernel

theorem lm212_coneE_ok :
    allPsdConePartitionC3 s25_scale 9 lm212_hsI lm212_hσI lm212_heI
      lm212_m11 lm212_m12 lm212_m22
      40 3200 1 lm212_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm212_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm212_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm212_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm212_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm212_cE_4 <|
  allPsdConePartitionC3_pair (by decide) lm212_cE_5
theorem lm212_coneP_ok :
    allNonnegConePartitionQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pPos 40 3200 1 lm212_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm212_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm212_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm212_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm212_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm212_cP_4 <|
  allNonnegConePartitionQ2_pair (by decide) lm212_cP_5
theorem lm212_coneN_ok :
    allNonnegConePartitionQ2 s25_scale 9 lm212_hsI lm212_heI
      lm212_pNeg 40 3200 1 lm212_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm212_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm212_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm212_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm212_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm212_cN_4 <|
  allNonnegConePartitionQ2_pair (by decide) lm212_cN_5

end Bootstrap3D
end Criticality
end Ising
end StatMech
