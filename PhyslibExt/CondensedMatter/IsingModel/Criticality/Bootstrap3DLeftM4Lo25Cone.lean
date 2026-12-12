/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo25Core

/-!
# Mixed Cone (Final) for `[0.507,0.508]x[1.2325,1.24]` (`P46-C2b-7`)

Cone slices `[0..4]` for `m4lo_25` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_25_cE_0 :
    allPsdConeSliceC3 s25_scale 9 m4lo_25_hsI m4lo_25_hσI m4lo_25_heI
      m4lo_25_m11 m4lo_25_m12 m4lo_25_m22
      (-3) (797) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cP_0 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pPos (-3) (797) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cN_0 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pNeg (-3) (797) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cE_1 :
    allPsdConeSliceC3 s25_scale 9 m4lo_25_hsI m4lo_25_hσI m4lo_25_heI
      m4lo_25_m11 m4lo_25_m12 m4lo_25_m22
      (797) (1397) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cP_1 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pPos (797) (1397) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cN_1 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pNeg (797) (1397) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cE_2 :
    allPsdConeSliceC3 s25_scale 9 m4lo_25_hsI m4lo_25_hσI m4lo_25_heI
      m4lo_25_m11 m4lo_25_m12 m4lo_25_m22
      (1397) (2298) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cP_2 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pPos (1397) (2298) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cN_2 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pNeg (1397) (2298) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cE_3 :
    allPsdConeSliceC3 s25_scale 9 m4lo_25_hsI m4lo_25_hσI m4lo_25_heI
      m4lo_25_m11 m4lo_25_m12 m4lo_25_m22
      (2298) (2749) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cP_3 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pPos (2298) (2749) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cN_3 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pNeg (2298) (2749) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cE_4 :
    allPsdConeSliceC3 s25_scale 9 m4lo_25_hsI m4lo_25_hσI m4lo_25_heI
      m4lo_25_m11 m4lo_25_m12 m4lo_25_m22
      (2749) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cP_4 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pPos (2749) (3200) 40 3200 1 = true := by
  decide +kernel
private theorem m4lo_25_cN_4 :
    allNonnegConeSliceQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pNeg (2749) (3200) 40 3200 1 = true := by
  decide +kernel

theorem m4lo_25_coneE_ok :
    allPsdConePartitionC3 s25_scale 9 m4lo_25_hsI m4lo_25_hσI m4lo_25_heI
      m4lo_25_m11 m4lo_25_m12 m4lo_25_m22
      40 3200 1 m4lo_25_ws = true :=
  allPsdConePartitionC3_cons (by decide) m4lo_25_cE_0 <|
  allPsdConePartitionC3_cons (by decide) m4lo_25_cE_1 <|
  allPsdConePartitionC3_cons (by decide) m4lo_25_cE_2 <|
  allPsdConePartitionC3_cons (by decide) m4lo_25_cE_3 <|
  allPsdConePartitionC3_pair (by decide) m4lo_25_cE_4
theorem m4lo_25_coneP_ok :
    allNonnegConePartitionQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pPos 40 3200 1 m4lo_25_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m4lo_25_cP_0 <|
  allNonnegConePartitionQ2_cons (by decide) m4lo_25_cP_1 <|
  allNonnegConePartitionQ2_cons (by decide) m4lo_25_cP_2 <|
  allNonnegConePartitionQ2_cons (by decide) m4lo_25_cP_3 <|
  allNonnegConePartitionQ2_pair (by decide) m4lo_25_cP_4
theorem m4lo_25_coneN_ok :
    allNonnegConePartitionQ2 s25_scale 9 m4lo_25_hsI m4lo_25_heI
      m4lo_25_pNeg 40 3200 1 m4lo_25_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) m4lo_25_cN_0 <|
  allNonnegConePartitionQ2_cons (by decide) m4lo_25_cN_1 <|
  allNonnegConePartitionQ2_cons (by decide) m4lo_25_cN_2 <|
  allNonnegConePartitionQ2_cons (by decide) m4lo_25_cN_3 <|
  allNonnegConePartitionQ2_pair (by decide) m4lo_25_cN_4

end Bootstrap3D
end Criticality
end Ising
end StatMech
