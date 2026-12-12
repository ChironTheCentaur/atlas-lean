/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0606bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0606bbbCone0

/-!
# Mixed Cone (Final) for `[0.51675,0.517]x[1.39525,1.3955]` (`P46-C2b-7`)

Cone slices `[6..7]` for `m9t06_06bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_06bbb_cE_6 :
    allPsdConeSliceC3 s35_scale 11 m9t06_06bbb_hsI m9t06_06bbb_hσI m9t06_06bbb_heI
      m9t06_06bbb_m11 m9t06_06bbb_m12 m9t06_06bbb_m22
      (2066) (2349) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_06bbb_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06_06bbb_hsI m9t06_06bbb_heI
      m9t06_06bbb_pPos (2066) (2349) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_06bbb_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06_06bbb_hsI m9t06_06bbb_heI
      m9t06_06bbb_pNeg (2066) (2349) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_06bbb_cE_7 :
    allPsdConeSliceC3 s35_scale 11 m9t06_06bbb_hsI m9t06_06bbb_hσI m9t06_06bbb_heI
      m9t06_06bbb_m11 m9t06_06bbb_m12 m9t06_06bbb_m22
      (2349) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_06bbb_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06_06bbb_hsI m9t06_06bbb_heI
      m9t06_06bbb_pPos (2349) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t06_06bbb_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06_06bbb_hsI m9t06_06bbb_heI
      m9t06_06bbb_pNeg (2349) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9t06_06bbb_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t06_06bbb_hsI m9t06_06bbb_hσI m9t06_06bbb_heI
      m9t06_06bbb_m11 m9t06_06bbb_m12 m9t06_06bbb_m22
      48 3200 1 m9t06_06bbb_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t06_06bbb_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t06_06bbb_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t06_06bbb_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t06_06bbb_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9t06_06bbb_cE_4 <|
  allPsdConePartitionC3_cons (by decide) m9t06_06bbb_cE_5 <|
  allPsdConePartitionC3_cons (by decide) m9t06_06bbb_cE_6 <|
  allPsdConePartitionC3_pair (by decide) m9t06_06bbb_cE_7
theorem m9t06_06bbb_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t06_06bbb_hsI m9t06_06bbb_heI
      m9t06_06bbb_pPos 48 3200 1 m9t06_06bbb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cP_6 <|
  allNonnegConePartitionQ2_pair (by decide) m9t06_06bbb_cP_7
theorem m9t06_06bbb_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t06_06bbb_hsI m9t06_06bbb_heI
      m9t06_06bbb_pNeg 48 3200 1 m9t06_06bbb_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t06_06bbb_cN_6 <|
  allNonnegConePartitionQ2_pair (by decide) m9t06_06bbb_cN_7

end Bootstrap3D
end Criticality
end Ising
end StatMech
