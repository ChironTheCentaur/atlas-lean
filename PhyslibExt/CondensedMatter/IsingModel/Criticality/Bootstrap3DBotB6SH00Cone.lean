/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH00Cone0

/-!
# Mixed Cone (Final) for `[0.517,0.51735]x[1.397,1.39725]` (`P46-C2b-7`)

Cone slices `[6..8]` for `b6sh_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_00_cE_6 :
    allPsdConeSliceC3 s35_scale 11 b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      (2010) (2084) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_00_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_00_hsI b6sh_00_heI
      b6sh_00_pPos (2010) (2084) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_00_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_00_hsI b6sh_00_heI
      b6sh_00_pNeg (2010) (2084) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_00_cE_7 :
    allPsdConeSliceC3 s35_scale 11 b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      (2084) (2363) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_00_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_00_hsI b6sh_00_heI
      b6sh_00_pPos (2084) (2363) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_00_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_00_hsI b6sh_00_heI
      b6sh_00_pNeg (2084) (2363) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_00_cE_8 :
    allPsdConeSliceC3 s35_scale 11 b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      (2363) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_00_cP_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_00_hsI b6sh_00_heI
      b6sh_00_pPos (2363) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem b6sh_00_cN_8 :
    allNonnegConeSliceQ2 s35_scale 11 b6sh_00_hsI b6sh_00_heI
      b6sh_00_pNeg (2363) (3200) 48 3200 1 = true := by
  decide +kernel

theorem b6sh_00_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      48 3200 1 b6sh_00_ws = true :=
  allPsdConePartitionC3_cons (by decide) b6sh_00_cE_0 <|
  allPsdConePartitionC3_cons (by decide) b6sh_00_cE_1 <|
  allPsdConePartitionC3_cons (by decide) b6sh_00_cE_2 <|
  allPsdConePartitionC3_cons (by decide) b6sh_00_cE_3 <|
  allPsdConePartitionC3_cons (by decide) b6sh_00_cE_4 <|
  allPsdConePartitionC3_cons (by decide) b6sh_00_cE_5 <|
  allPsdConePartitionC3_cons (by decide) b6sh_00_cE_6 <|
  allPsdConePartitionC3_cons (by decide) b6sh_00_cE_7 <|
  allPsdConePartitionC3_pair (by decide) b6sh_00_cE_8
theorem b6sh_00_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6sh_00_hsI b6sh_00_heI
      b6sh_00_pPos 48 3200 1 b6sh_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cP_7 <|
  allNonnegConePartitionQ2_pair (by decide) b6sh_00_cP_8
theorem b6sh_00_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 b6sh_00_hsI b6sh_00_heI
      b6sh_00_pNeg 48 3200 1 b6sh_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) b6sh_00_cN_7 <|
  allNonnegConePartitionQ2_pair (by decide) b6sh_00_cN_8

end Bootstrap3D
end Criticality
end Ising
end StatMech
