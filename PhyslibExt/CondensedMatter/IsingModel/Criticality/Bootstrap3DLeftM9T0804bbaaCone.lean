/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCone0

/-!
# Mixed Cone (Final) for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Cone slices `[6..8]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_cE_6 :
    allPsdConeSliceC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      (2160) (2680) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_04bbaa_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos (2160) (2680) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_04bbaa_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg (2160) (2680) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_04bbaa_cE_7 :
    allPsdConeSliceC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      (2680) (2940) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_04bbaa_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos (2680) (2940) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_04bbaa_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg (2680) (2940) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_04bbaa_cE_8 :
    allPsdConeSliceC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      (2940) (3200) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_04bbaa_cP_8 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos (2940) (3200) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_04bbaa_cN_8 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg (2940) (3200) 60 3200 1 = true := by
  decide +kernel

theorem m9t08_04bbaa_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      60 3200 1 m9t08_04bbaa_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t08_04bbaa_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t08_04bbaa_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t08_04bbaa_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t08_04bbaa_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9t08_04bbaa_cE_4 <|
  allPsdConePartitionC3_cons (by decide) m9t08_04bbaa_cE_5 <|
  allPsdConePartitionC3_cons (by decide) m9t08_04bbaa_cE_6 <|
  allPsdConePartitionC3_cons (by decide) m9t08_04bbaa_cE_7 <|
  allPsdConePartitionC3_pair (by decide) m9t08_04bbaa_cE_8
theorem m9t08_04bbaa_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos 60 3200 1 m9t08_04bbaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cP_7 <|
  allNonnegConePartitionQ2_pair (by decide) m9t08_04bbaa_cP_8
theorem m9t08_04bbaa_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg 60 3200 1 m9t08_04bbaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_04bbaa_cN_7 <|
  allNonnegConePartitionQ2_pair (by decide) m9t08_04bbaa_cN_8

end Bootstrap3D
end Criticality
end Ising
end StatMech
