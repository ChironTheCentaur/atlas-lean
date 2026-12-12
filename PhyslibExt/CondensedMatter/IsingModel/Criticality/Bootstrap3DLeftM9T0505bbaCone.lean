/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0505bbaCore

/-!
# Mixed Cone (Final) for `[0.51675,0.517]x[1.3925,1.39275]` (`P46-C2b-7`)

Cone slices `[0..4]` for `m9t05_05bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_05bba_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_hσI m9t05_05bba_heI
      m9t05_05bba_m11 m9t05_05bba_m12 m9t05_05bba_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_hσI m9t05_05bba_heI
      m9t05_05bba_m11 m9t05_05bba_m12 m9t05_05bba_m22
      (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pPos (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pNeg (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_hσI m9t05_05bba_heI
      m9t05_05bba_m11 m9t05_05bba_m12 m9t05_05bba_m22
      (1999) (2074) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pPos (1999) (2074) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pNeg (1999) (2074) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_hσI m9t05_05bba_heI
      m9t05_05bba_m11 m9t05_05bba_m12 m9t05_05bba_m22
      (2074) (2355) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pPos (2074) (2355) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pNeg (2074) (2355) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_hσI m9t05_05bba_heI
      m9t05_05bba_m11 m9t05_05bba_m12 m9t05_05bba_m22
      (2355) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pPos (2355) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t05_05bba_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pNeg (2355) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9t05_05bba_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_hσI m9t05_05bba_heI
      m9t05_05bba_m11 m9t05_05bba_m12 m9t05_05bba_m22
      48 3200 1 m9t05_05bba_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t05_05bba_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t05_05bba_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t05_05bba_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t05_05bba_cE_3 <|
  allPsdConePartitionC3_pair (by decide) m9t05_05bba_cE_4
theorem m9t05_05bba_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pPos 48 3200 1 m9t05_05bba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t05_05bba_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t05_05bba_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t05_05bba_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t05_05bba_cP_3 <|
  allNonnegConePartitionQ2_pair (by decide) m9t05_05bba_cP_4
theorem m9t05_05bba_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t05_05bba_hsI m9t05_05bba_heI
      m9t05_05bba_pNeg 48 3200 1 m9t05_05bba_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t05_05bba_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t05_05bba_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t05_05bba_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t05_05bba_cN_3 <|
  allNonnegConePartitionQ2_pair (by decide) m9t05_05bba_cN_4

end Bootstrap3D
end Criticality
end Ising
end StatMech
