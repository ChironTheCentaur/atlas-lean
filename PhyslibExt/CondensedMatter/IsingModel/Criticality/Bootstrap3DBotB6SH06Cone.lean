/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH06Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH06Cone0

/-!
# Mixed Cone (Final) for `[0.51735,0.5177]x[1.3975,1.39775]` (`P46-C2b-7`)

Cone slices `[6..8]` for `b6sh_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_06_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      (2010) (2084) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_06_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos (2010) (2084) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_06_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg (2010) (2084) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_06_cE_7 :
    allPsdConeSliceC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      (2084) (2363) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_06_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos (2084) (2363) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_06_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg (2084) (2363) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_06_cE_8 :
    allPsdConeSliceC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      (2363) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_06_cP_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos (2363) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_06_cN_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg (2363) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6sh_06_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6sh_06_hsI b6sh_06_hσI b6sh_06_heI
      b6sh_06_m11 b6sh_06_m12 b6sh_06_m22
      48 3200 1 b6sh_06_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6sh_06_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6sh_06_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6sh_06_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6sh_06_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6sh_06_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6sh_06_cE_5 <|
  allPsdConePartitionC3_cons (by decide) b6sh_06_cE_6 <|
  allPsdConePartitionC3_cons (by decide) b6sh_06_cE_7 <|
  allPsdConePartitionC3_pair (by decide) b6sh_06_cE_8
theorem b6sh_06_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pPos 48 3200 1 b6sh_06_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cP_7 <|
  allNonnegConePartitionQ2_pair (by decide) b6sh_06_cP_8
theorem b6sh_06_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6sh_06_hsI b6sh_06_heI
      b6sh_06_pNeg 48 3200 1 b6sh_06_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_06_cN_7 <|
  allNonnegConePartitionQ2_pair (by decide) b6sh_06_cN_8

end Bootstrap3D
end Criticality
end Ising
end StatMech
