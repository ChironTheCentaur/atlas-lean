/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06C03aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06C03aCone0

/-!
# Mixed Cone (Final) for `[0.516938,0.516969]x[1.396437,1.3965]` (`P46-C2b-7`)

Cone slices `[6..7]` for `m9t06c_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06c_03a_cE_6 :
    allPsdConeSliceC3 s35_scale 11 m9t06c_03a_hsI m9t06c_03a_hσI m9t06c_03a_heI
      m9t06c_03a_m11 m9t06c_03a_m12 m9t06c_03a_m22
      (2066) (2349) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06c_03a_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06c_03a_hsI m9t06c_03a_heI
      m9t06c_03a_pPos (2066) (2349) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06c_03a_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06c_03a_hsI m9t06c_03a_heI
      m9t06c_03a_pNeg (2066) (2349) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06c_03a_cE_7 :
    allPsdConeSliceC3 s35_scale 11 m9t06c_03a_hsI m9t06c_03a_hσI m9t06c_03a_heI
      m9t06c_03a_m11 m9t06c_03a_m12 m9t06c_03a_m22
      (2349) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06c_03a_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06c_03a_hsI m9t06c_03a_heI
      m9t06c_03a_pPos (2349) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06c_03a_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06c_03a_hsI m9t06c_03a_heI
      m9t06c_03a_pNeg (2349) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9t06c_03a_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t06c_03a_hsI m9t06c_03a_hσI m9t06c_03a_heI
      m9t06c_03a_m11 m9t06c_03a_m12 m9t06c_03a_m22
      48 3200 1 m9t06c_03a_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t06c_03a_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t06c_03a_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t06c_03a_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t06c_03a_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9t06c_03a_cE_4 <|
  allPsdConePartitionC3_cons (by decide) m9t06c_03a_cE_5 <|
  allPsdConePartitionC3_cons (by decide) m9t06c_03a_cE_6 <|
  allPsdConePartitionC3_pair (by decide) m9t06c_03a_cE_7
theorem m9t06c_03a_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t06c_03a_hsI m9t06c_03a_heI
      m9t06c_03a_pPos 48 3200 1 m9t06c_03a_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cP_6 <|
  allNonnegConePartitionQ2_pair (by decide) m9t06c_03a_cP_7
theorem m9t06c_03a_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t06c_03a_hsI m9t06c_03a_heI
      m9t06c_03a_pNeg 48 3200 1 m9t06c_03a_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06c_03a_cN_6 <|
  allNonnegConePartitionQ2_pair (by decide) m9t06c_03a_cN_7

end Bootstrap3D
end Criticality
end Ising
end StatMech
