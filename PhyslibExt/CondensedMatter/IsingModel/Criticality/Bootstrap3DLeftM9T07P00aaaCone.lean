/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaCore

/-!
# Mixed Cone (Final) for `[0.515,0.51525]x[1.3965,1.39675]` (`P46-C2b-7`)

Cone slices `[0..4]` for `m9t07p_00aaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_00aaa_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pPos (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pNeg (798) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pPos (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pNeg (1999) (2149) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      (2149) (2674) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pPos (2149) (2674) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pNeg (2149) (2674) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      (2674) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pPos (2674) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m9t07p_00aaa_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pNeg (2674) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m9t07p_00aaa_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      48 3200 1 m9t07p_00aaa_ws = true :=
  allPsdConePartitionC3_cons (by decide) m9t07p_00aaa_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m9t07p_00aaa_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m9t07p_00aaa_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m9t07p_00aaa_cE_3 <|
  allPsdConePartitionC3_pair (by decide) m9t07p_00aaa_cE_4
theorem m9t07p_00aaa_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pPos 48 3200 1 m9t07p_00aaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t07p_00aaa_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07p_00aaa_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07p_00aaa_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07p_00aaa_cP_3 <|
  allNonnegConePartitionQ2_pair (by decide) m9t07p_00aaa_cP_4
theorem m9t07p_00aaa_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m9t07p_00aaa_hsI m9t07p_00aaa_heI
      m9t07p_00aaa_pNeg 48 3200 1 m9t07p_00aaa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m9t07p_00aaa_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07p_00aaa_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07p_00aaa_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m9t07p_00aaa_cN_3 <|
  allNonnegConePartitionQ2_pair (by decide) m9t07p_00aaa_cN_4

end Bootstrap3D
end Criticality
end Ising
end StatMech
