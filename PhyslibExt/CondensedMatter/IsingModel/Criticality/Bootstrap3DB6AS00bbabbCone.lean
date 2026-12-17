/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbCone0

/-!
# Mixed Cone (Final) for `[0.518312,0.5184]x[1.392125,1.39225]` (`P46-C2b-7`)

Cone slices `[6..6]` for `b6as_00bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00bbabb_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6as_00bbabb_hsI b6as_00bbabb_hσI b6as_00bbabb_heI
      b6as_00bbabb_m11 b6as_00bbabb_m12 b6as_00bbabb_m22
      (2423) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6as_00bbabb_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6as_00bbabb_hsI b6as_00bbabb_heI
      b6as_00bbabb_pPos (2423) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6as_00bbabb_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6as_00bbabb_hsI b6as_00bbabb_heI
      b6as_00bbabb_pNeg (2423) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6as_00bbabb_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6as_00bbabb_hsI b6as_00bbabb_hσI b6as_00bbabb_heI
      b6as_00bbabb_m11 b6as_00bbabb_m12 b6as_00bbabb_m22
      48 3200 1 b6as_00bbabb_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6as_00bbabb_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6as_00bbabb_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6as_00bbabb_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6as_00bbabb_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6as_00bbabb_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6as_00bbabb_cE_5 <|
  allPsdConePartitionC3_pair (by decide) b6as_00bbabb_cE_6
theorem b6as_00bbabb_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6as_00bbabb_hsI b6as_00bbabb_heI
      b6as_00bbabb_pPos 48 3200 1 b6as_00bbabb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cP_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6as_00bbabb_cP_6
theorem b6as_00bbabb_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6as_00bbabb_hsI b6as_00bbabb_heI
      b6as_00bbabb_pNeg 48 3200 1 b6as_00bbabb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6as_00bbabb_cN_5 <|
  allNonnegConePartitionQ2_pair (by decide) b6as_00bbabb_cN_6

end Bootstrap3D
end Criticality
end Ising
end StatMech
