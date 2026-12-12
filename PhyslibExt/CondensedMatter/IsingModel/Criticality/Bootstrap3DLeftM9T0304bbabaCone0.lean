/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbabaCore

/-!
# Mixed Cone Chunk 0 for `[0.516875,0.517]x[1.388,1.388125]` (`P46-C2b-7`)

Cone slices `[0..5]` for `m9t03_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9t03_04bbaba_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_hσI m9t03_04bbaba_heI
      m9t03_04bbaba_m11 m9t03_04bbaba_m12 m9t03_04bbaba_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_hσI m9t03_04bbaba_heI
      m9t03_04bbaba_m11 m9t03_04bbaba_m12 m9t03_04bbaba_m22
      (798) (1398) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pPos (798) (1398) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pNeg (798) (1398) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_hσI m9t03_04bbaba_heI
      m9t03_04bbaba_m11 m9t03_04bbaba_m12 m9t03_04bbaba_m22
      (1398) (1848) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pPos (1398) (1848) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pNeg (1398) (1848) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_hσI m9t03_04bbaba_heI
      m9t03_04bbaba_m11 m9t03_04bbaba_m12 m9t03_04bbaba_m22
      (1848) (2017) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pPos (1848) (2017) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pNeg (1848) (2017) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_hσI m9t03_04bbaba_heI
      m9t03_04bbaba_m11 m9t03_04bbaba_m12 m9t03_04bbaba_m22
      (2017) (2090) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pPos (2017) (2090) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pNeg (2017) (2090) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cE_5 :
    allPsdConeSliceC3 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_hσI m9t03_04bbaba_heI
      m9t03_04bbaba_m11 m9t03_04bbaba_m12 m9t03_04bbaba_m22
      (2090) (2228) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pPos (2090) (2228) 48 3200 1 = true := by
  decide +kernel
theorem m9t03_04bbaba_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t03_04bbaba_hsI m9t03_04bbaba_heI
      m9t03_04bbaba_pNeg (2090) (2228) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
