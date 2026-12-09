/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCone0

/-!
# Mixed Cone (Final) for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Cone slices `[6..8]` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13ab_cE_6 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      (3149) (3155) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi13ab_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos (3149) (3155) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi13ab_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg (3149) (3155) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi13ab_cE_7 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      (3155) (3166) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi13ab_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos (3155) (3166) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi13ab_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg (3155) (3166) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi13ab_cE_8 :
    allPsdConeSliceC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      (3166) (3200) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi13ab_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos (3166) (3200) 36 3200 1 = true := by
  decide +kernel
private theorem lm1Hi13ab_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg (3166) (3200) 36 3200 1 = true := by
  decide +kernel

theorem lm1Hi13ab_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      36 3200 1 lm1Hi13ab_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm1Hi13ab_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi13ab_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi13ab_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi13ab_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi13ab_cE_4 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi13ab_cE_5 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi13ab_cE_6 <|
  allPsdConePartitionC3_cons (by decide) lm1Hi13ab_cE_7 <|
  allPsdConePartitionC3_pair (by decide) lm1Hi13ab_cE_8
theorem lm1Hi13ab_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pPos 36 3200 1 lm1Hi13ab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cP_7 <|
  allNonnegConePartitionQ2_pair (by decide) lm1Hi13ab_cP_8
theorem lm1Hi13ab_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm1Hi13ab_hsI lm1Hi13ab_heI
      lm1Hi13ab_pNeg 36 3200 1 lm1Hi13ab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm1Hi13ab_cN_7 <|
  allNonnegConePartitionQ2_pair (by decide) lm1Hi13ab_cN_8

end Bootstrap3D
end Criticality
end Ising
end StatMech
