/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0206Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0206Cone0

/-!
# Mixed Cone (Final) for `[0.516,0.517]x[1.387,1.3875]` (`P46-C2b-7`)

Cone slices `[6..6]` for `m9t02_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_06_cE_6 :
    allPsdConeSliceC3 s35_scale 11 m9t02_06_hsI m9t02_06_hσI m9t02_06_heI
      m9t02_06_m11 m9t02_06_m12 m9t02_06_m22
      (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t02_06_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_06_hsI m9t02_06_heI
      m9t02_06_pPos (2682) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t02_06_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_06_hsI m9t02_06_heI
      m9t02_06_pNeg (2682) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9t02_06_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t02_06_hsI m9t02_06_hσI m9t02_06_heI
      m9t02_06_m11 m9t02_06_m12 m9t02_06_m22
      48 3200 1 m9t02_06_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t02_06_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t02_06_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t02_06_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t02_06_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9t02_06_cE_4 <|
  allPsdConePartitionC3_cons (by decide) m9t02_06_cE_5 <|
  allPsdConePartitionC3_pair (by decide) m9t02_06_cE_6
theorem m9t02_06_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t02_06_hsI m9t02_06_heI
      m9t02_06_pPos 48 3200 1 m9t02_06_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cP_5 <|
  allNonnegConePartitionQ2_pair (by decide) m9t02_06_cP_6
theorem m9t02_06_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t02_06_hsI m9t02_06_heI
      m9t02_06_pNeg 48 3200 1 m9t02_06_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t02_06_cN_5 <|
  allNonnegConePartitionQ2_pair (by decide) m9t02_06_cN_6

end Bootstrap3D
end Criticality
end Ising
end StatMech
