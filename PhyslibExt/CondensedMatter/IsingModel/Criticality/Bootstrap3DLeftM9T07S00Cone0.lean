/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S00Core

/-!
# Mixed Cone Chunk 0 for `[0.516,0.5165]x[1.3975,1.39775]` (`P46-C2b-7`)

Cone slices `[0..5]` for `m9t07s_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9t07s_00_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pPos (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pNeg (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      (948) (1511) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pPos (948) (1511) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pNeg (948) (1511) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      (1511) (1933) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pPos (1511) (1933) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pNeg (1511) (1933) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      (1933) (2012) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pPos (1933) (2012) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pNeg (1933) (2012) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cE_5 :
    allPsdConeSliceC3 s35_scale 11 m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      (2012) (2160) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pPos (2012) (2160) 48 3200 1 = true := by
  decide +kernel
theorem m9t07s_00_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t07s_00_hsI m9t07s_00_heI
      m9t07s_00_pNeg (2012) (2160) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
