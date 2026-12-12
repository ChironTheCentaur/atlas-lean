/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbabbCore

/-!
# Mixed Cone Chunk 0 for `[0.516875,0.517]x[1.386125,1.38625]` (`P46-C2b-7`)

Cone slices `[0..5]` for `m9t02_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9t02_04bbabb_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_hσI m9t02_04bbabb_heI
      m9t02_04bbabb_m11 m9t02_04bbabb_m12 m9t02_04bbabb_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_hσI m9t02_04bbabb_heI
      m9t02_04bbabb_m11 m9t02_04bbabb_m12 m9t02_04bbabb_m22
      (798) (1398) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pPos (798) (1398) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pNeg (798) (1398) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_hσI m9t02_04bbabb_heI
      m9t02_04bbabb_m11 m9t02_04bbabb_m12 m9t02_04bbabb_m22
      (1398) (1848) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pPos (1398) (1848) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pNeg (1398) (1848) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_hσI m9t02_04bbabb_heI
      m9t02_04bbabb_m11 m9t02_04bbabb_m12 m9t02_04bbabb_m22
      (1848) (2017) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pPos (1848) (2017) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pNeg (1848) (2017) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_hσI m9t02_04bbabb_heI
      m9t02_04bbabb_m11 m9t02_04bbabb_m12 m9t02_04bbabb_m22
      (2017) (2164) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pPos (2017) (2164) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pNeg (2017) (2164) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cE_5 :
    allPsdConeSliceC3 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_hσI m9t02_04bbabb_heI
      m9t02_04bbabb_m11 m9t02_04bbabb_m12 m9t02_04bbabb_m22
      (2164) (2682) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pPos (2164) (2682) 48 3200 1 = true := by
  decide +kernel
theorem m9t02_04bbabb_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t02_04bbabb_hsI m9t02_04bbabb_heI
      m9t02_04bbabb_pNeg (2164) (2682) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
