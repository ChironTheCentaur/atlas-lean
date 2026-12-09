/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00baaCore

/-!
# Mixed Cone (Final) for `[0.512,0.51275]x[1.366875,1.367813]` (`P46-C2b-7`)

Cone slices `[0..3]` for `m7bbhab_00baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00baa_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_hσI m7bbhab_00baa_heI
      m7bbhab_00baa_m11 m7bbhab_00baa_m12 m7bbhab_00baa_m22
      (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pPos (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pNeg (-2) (1599) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_hσI m7bbhab_00baa_heI
      m7bbhab_00baa_m11 m7bbhab_00baa_m12 m7bbhab_00baa_m22
      (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pPos (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pNeg (1599) (1999) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_hσI m7bbhab_00baa_heI
      m7bbhab_00baa_m11 m7bbhab_00baa_m12 m7bbhab_00baa_m22
      (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pPos (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pNeg (1999) (2299) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_hσI m7bbhab_00baa_heI
      m7bbhab_00baa_m11 m7bbhab_00baa_m12 m7bbhab_00baa_m22
      (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pPos (2299) (3200) 48 3200 1 = true := by
  decide +kernel
private theorem m7bbhab_00baa_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pNeg (2299) (3200) 48 3200 1 = true := by
  decide +kernel

theorem m7bbhab_00baa_coneE_ok :
    allPsdConePartitionC3 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_hσI m7bbhab_00baa_heI
      m7bbhab_00baa_m11 m7bbhab_00baa_m12 m7bbhab_00baa_m22
      48 3200 1 m7bbhab_00baa_ws = true :=
  allPsdConePartitionC3_cons (by decide) m7bbhab_00baa_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m7bbhab_00baa_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m7bbhab_00baa_cE_2 <|
  allPsdConePartitionC3_pair (by decide) m7bbhab_00baa_cE_3
theorem m7bbhab_00baa_coneP_ok :
    allNonnegConePartitionQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pPos 48 3200 1 m7bbhab_00baa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m7bbhab_00baa_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m7bbhab_00baa_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m7bbhab_00baa_cP_2 <|
  allNonnegConePartitionQ2_pair (by decide) m7bbhab_00baa_cP_3
theorem m7bbhab_00baa_coneN_ok :
    allNonnegConePartitionQ2 s35_scale 11 m7bbhab_00baa_hsI m7bbhab_00baa_heI
      m7bbhab_00baa_pNeg 48 3200 1 m7bbhab_00baa_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m7bbhab_00baa_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m7bbhab_00baa_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m7bbhab_00baa_cN_2 <|
  allNonnegConePartitionQ2_pair (by decide) m7bbhab_00baa_cN_3

end Bootstrap3D
end Criticality
end Ising
end StatMech
