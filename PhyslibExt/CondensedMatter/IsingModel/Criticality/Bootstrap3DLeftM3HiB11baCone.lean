/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baCone0

/-!
# Mixed Cone (Final) for `[0.5090, 0.5120] x [1.11875, 1.134375]` (`P46-C2b-7`)

Cone slices `[6..8]` for `lm3HiB11ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11ba_cE_6 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      (3149) (3155) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB11ba_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_heI
      lm3HiB11ba_pPos (3149) (3155) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB11ba_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_heI
      lm3HiB11ba_pNeg (3149) (3155) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB11ba_cE_7 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      (3155) (3166) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB11ba_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_heI
      lm3HiB11ba_pPos (3155) (3166) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB11ba_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_heI
      lm3HiB11ba_pNeg (3155) (3166) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB11ba_cE_8 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      (3166) (3200) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB11ba_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_heI
      lm3HiB11ba_pPos (3166) (3200) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB11ba_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_heI
      lm3HiB11ba_pNeg (3166) (3200) 32 3200 1 = true := by
  decide +kernel

theorem lm3HiB11ba_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      32 3200 1 lm3HiB11ba_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm3HiB11ba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB11ba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB11ba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB11ba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB11ba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB11ba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB11ba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB11ba_cE_7 <|
  allPsdConePartitionC3_pair (by decide) lm3HiB11ba_cE_8
theorem lm3HiB11ba_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_heI
      lm3HiB11ba_pPos 32 3200 1 lm3HiB11ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cP_7 <|
  allNonnegConePartitionQ2_pair (by decide) lm3HiB11ba_cP_8
theorem lm3HiB11ba_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm3HiB11ba_hsI lm3HiB11ba_heI
      lm3HiB11ba_pNeg 32 3200 1 lm3HiB11ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB11ba_cN_7 <|
  allNonnegConePartitionQ2_pair (by decide) lm3HiB11ba_cN_8

end Bootstrap3D
end Criticality
end Ising
end StatMech
