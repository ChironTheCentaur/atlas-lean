/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbbCone0

/-!
# Mixed Cone (Final) for `[0.5075, 0.5090] x [1.1421875, 1.1500]` (`P46-C2b-7`)

Cone slices `[6..8]` for `lm3HiB01bbbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB01bbbb_cE_6 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      (3149) (3152) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB01bbbb_cP_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos (3149) (3152) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB01bbbb_cN_6 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg (3149) (3152) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB01bbbb_cE_7 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      (3152) (3164) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB01bbbb_cP_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos (3152) (3164) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB01bbbb_cN_7 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg (3152) (3164) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB01bbbb_cE_8 :
    allPsdConeSliceC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      (3164) (3200) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB01bbbb_cP_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos (3164) (3200) 32 3200 1 = true := by
  decide +kernel
private theorem lm3HiB01bbbb_cN_8 :
    allNonnegConeSliceQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg (3164) (3200) 32 3200 1 = true := by
  decide +kernel

theorem lm3HiB01bbbb_coneE_ok :
    allPsdConePartitionC3 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_hσI lm3HiB01bbbb_heI
      lm3HiB01bbbb_m11 lm3HiB01bbbb_m12 lm3HiB01bbbb_m22
      32 3200 1 lm3HiB01bbbb_ws = true :=
  allPsdConePartitionC3_cons (by decide) lm3HiB01bbbb_cE_0 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB01bbbb_cE_1 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB01bbbb_cE_2 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB01bbbb_cE_3 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB01bbbb_cE_4 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB01bbbb_cE_5 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB01bbbb_cE_6 <|
  allPsdConePartitionC3_cons (by decide) lm3HiB01bbbb_cE_7 <|
  allPsdConePartitionC3_pair (by decide) lm3HiB01bbbb_cE_8
theorem lm3HiB01bbbb_coneP_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pPos 32 3200 1 lm3HiB01bbbb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cP_7 <|
  allNonnegConePartitionQ2_pair (by decide) lm3HiB01bbbb_cP_8
theorem lm3HiB01bbbb_coneN_ok :
    allNonnegConePartitionQ2 s20_scale 7 lm3HiB01bbbb_hsI lm3HiB01bbbb_heI
      lm3HiB01bbbb_pNeg 32 3200 1 lm3HiB01bbbb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) lm3HiB01bbbb_cN_7 <|
  allNonnegConePartitionQ2_pair (by decide) lm3HiB01bbbb_cN_8

end Bootstrap3D
end Criticality
end Ising
end StatMech
