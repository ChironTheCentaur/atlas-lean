/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0600aaabCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0600aaabCone0

/-!
# Mixed Cone (Final) for `[0.515125,0.51525]x[1.394,1.39425]` (`P46-C2b-7`)

Cone slices `[6..7]` for `m9t06_00aaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_00aaab_cE_6 :
    allPsdConeSliceC3 s35_scale 11 m9t06_00aaab_hsI m9t06_00aaab_hσI m9t06_00aaab_heI
      m9t06_00aaab_m11 m9t06_00aaab_m12 m9t06_00aaab_m22
      (2066) (2349) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_00aaab_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06_00aaab_hsI m9t06_00aaab_heI
      m9t06_00aaab_pPos (2066) (2349) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_00aaab_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06_00aaab_hsI m9t06_00aaab_heI
      m9t06_00aaab_pNeg (2066) (2349) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_00aaab_cE_7 :
    allPsdConeSliceC3 s35_scale 11 m9t06_00aaab_hsI m9t06_00aaab_hσI m9t06_00aaab_heI
      m9t06_00aaab_m11 m9t06_00aaab_m12 m9t06_00aaab_m22
      (2349) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_00aaab_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06_00aaab_hsI m9t06_00aaab_heI
      m9t06_00aaab_pPos (2349) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_00aaab_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06_00aaab_hsI m9t06_00aaab_heI
      m9t06_00aaab_pNeg (2349) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9t06_00aaab_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t06_00aaab_hsI m9t06_00aaab_hσI m9t06_00aaab_heI
      m9t06_00aaab_m11 m9t06_00aaab_m12 m9t06_00aaab_m22
      48 3200 1 m9t06_00aaab_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t06_00aaab_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t06_00aaab_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t06_00aaab_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t06_00aaab_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9t06_00aaab_cE_4 <|
  allPsdConePartitionC3_cons (by decide) m9t06_00aaab_cE_5 <|
  allPsdConePartitionC3_cons (by decide) m9t06_00aaab_cE_6 <|
  allPsdConePartitionC3_pair (by decide) m9t06_00aaab_cE_7
theorem m9t06_00aaab_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t06_00aaab_hsI m9t06_00aaab_heI
      m9t06_00aaab_pPos 48 3200 1 m9t06_00aaab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cP_6 <|
  allNonnegConePartitionQ2_pair (by decide) m9t06_00aaab_cP_7
theorem m9t06_00aaab_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t06_00aaab_hsI m9t06_00aaab_heI
      m9t06_00aaab_pNeg 48 3200 1 m9t06_00aaab_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_00aaab_cN_6 <|
  allNonnegConePartitionQ2_pair (by decide) m9t06_00aaab_cN_7

end Bootstrap3D
end Criticality
end Ising
end StatMech
