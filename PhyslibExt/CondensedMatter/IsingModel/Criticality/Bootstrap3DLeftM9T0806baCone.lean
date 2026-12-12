/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806baCone0

/-!
# Mixed Cone (Final) for `[0.5165,0.51675]x[1.399,1.3995]` (`P46-C2b-7`)

Cone slices `[6..8]` for `m9t08_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06ba_cE_6 :
    allPsdConeSliceC3 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      (2160) (2680) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_06ba_cP_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_heI
      m9t08_06ba_pPos (2160) (2680) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_06ba_cN_6 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_heI
      m9t08_06ba_pNeg (2160) (2680) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_06ba_cE_7 :
    allPsdConeSliceC3 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      (2680) (2940) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_06ba_cP_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_heI
      m9t08_06ba_pPos (2680) (2940) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_06ba_cN_7 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_heI
      m9t08_06ba_pNeg (2680) (2940) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_06ba_cE_8 :
    allPsdConeSliceC3 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      (2940) (3200) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_06ba_cP_8 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_heI
      m9t08_06ba_pPos (2940) (3200) 60 3200 1 = true := by
  decide +kernel
private theorem m9t08_06ba_cN_8 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_heI
      m9t08_06ba_pNeg (2940) (3200) 60 3200 1 = true := by
  decide +kernel

theorem m9t08_06ba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      60 3200 1 m9t08_06ba_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t08_06ba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t08_06ba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t08_06ba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t08_06ba_cE_3 <|
  allPsdConePartitionC3_cons (by decide) m9t08_06ba_cE_4 <|
  allPsdConePartitionC3_cons (by decide) m9t08_06ba_cE_5 <|
  allPsdConePartitionC3_cons (by decide) m9t08_06ba_cE_6 <|
  allPsdConePartitionC3_cons (by decide) m9t08_06ba_cE_7 <|
  allPsdConePartitionC3_pair (by decide) m9t08_06ba_cE_8
theorem m9t08_06ba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_heI
      m9t08_06ba_pPos 60 3200 1 m9t08_06ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cP_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cP_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cP_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cP_6 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cP_7 <|
  allNonnegConePartitionQ2_pair (by decide) m9t08_06ba_cP_8
theorem m9t08_06ba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t08_06ba_hsI m9t08_06ba_heI
      m9t08_06ba_pNeg 60 3200 1 m9t08_06ba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cN_3 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cN_4 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cN_5 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cN_6 <|
  allNonnegConePartitionQ2_cons (by decide) m9t08_06ba_cN_7 <|
  allNonnegConePartitionQ2_pair (by decide) m9t08_06ba_cN_8

end Bootstrap3D
end Criticality
end Ising
end StatMech
