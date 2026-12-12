/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T04U00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T04U00Cone0

/-!
# Mixed Cone (Final) for `[0.516,0.5165]x[1.392,1.39225]` (`P46-C2b-7`)

Cone slices `[6..7]` for `m9t04u_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04u_00_cE_6 :
    allPsdConeSliceC3 s35_scale 11 m9t04u_00_hsI m9t04u_00_hσI m9t04u_00_heI
      m9t04u_00_m11 m9t04u_00_m12 m9t04u_00_m22
      (2367) (2783) 48 3200 1 = true := by
  decide +kernel
private theorem m9t04u_00_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pPos (2367) (2783) 48 3200 1 = true := by
  decide +kernel
private theorem m9t04u_00_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pNeg (2367) (2783) 48 3200 1 = true := by
  decide +kernel
private theorem m9t04u_00_cE_7 :
    allPsdConeSliceC3 s35_scale 11 m9t04u_00_hsI m9t04u_00_hσI m9t04u_00_heI
      m9t04u_00_m11 m9t04u_00_m12 m9t04u_00_m22
      (2783) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t04u_00_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pPos (2783) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t04u_00_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pNeg (2783) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9t04u_00_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t04u_00_hsI m9t04u_00_hσI m9t04u_00_heI
      m9t04u_00_m11 m9t04u_00_m12 m9t04u_00_m22
      48 3200 1 m9t04u_00_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t04u_00_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t04u_00_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t04u_00_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t04u_00_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9t04u_00_cE_4 <|
  allPsdConePartitionC3_cons (by decide) m9t04u_00_cE_5 <|
  allPsdConePartitionC3_cons (by decide) m9t04u_00_cE_6 <|
  allPsdConePartitionC3_pair (by decide) m9t04u_00_cE_7
theorem m9t04u_00_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pPos 48 3200 1 m9t04u_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cP_6 <|
  allNonnegConePartitionQ2_pair (by decide) m9t04u_00_cP_7
theorem m9t04u_00_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pNeg 48 3200 1 m9t04u_00_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t04u_00_cN_6 <|
  allNonnegConePartitionQ2_pair (by decide) m9t04u_00_cN_7

end Bootstrap3D
end Criticality
end Ising
end StatMech
