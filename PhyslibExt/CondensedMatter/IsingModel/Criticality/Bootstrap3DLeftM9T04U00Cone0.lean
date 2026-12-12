/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T04U00Core

/-!
# Mixed Cone Chunk 0 for `[0.516,0.5165]x[1.392,1.39225]` (`P46-C2b-7`)

Cone slices `[0..5]` for `m9t04u_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9t04u_00_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t04u_00_hsI m9t04u_00_hσI m9t04u_00_heI
      m9t04u_00_m11 m9t04u_00_m12 m9t04u_00_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t04u_00_hsI m9t04u_00_hσI m9t04u_00_heI
      m9t04u_00_m11 m9t04u_00_m12 m9t04u_00_m22
      (798) (1098) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pPos (798) (1098) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pNeg (798) (1098) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t04u_00_hsI m9t04u_00_hσI m9t04u_00_heI
      m9t04u_00_m11 m9t04u_00_m12 m9t04u_00_m22
      (1098) (1623) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pPos (1098) (1623) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pNeg (1098) (1623) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t04u_00_hsI m9t04u_00_hσI m9t04u_00_heI
      m9t04u_00_m11 m9t04u_00_m12 m9t04u_00_m22
      (1623) (2017) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pPos (1623) (2017) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pNeg (1623) (2017) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t04u_00_hsI m9t04u_00_hσI m9t04u_00_heI
      m9t04u_00_m11 m9t04u_00_m12 m9t04u_00_m22
      (2017) (2090) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pPos (2017) (2090) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pNeg (2017) (2090) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cE_5 :
    allPsdConeSliceC3 s35_scale 11 m9t04u_00_hsI m9t04u_00_hσI m9t04u_00_heI
      m9t04u_00_m11 m9t04u_00_m12 m9t04u_00_m22
      (2090) (2367) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pPos (2090) (2367) 48 3200 1 = true := by
  decide +kernel
theorem m9t04u_00_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t04u_00_hsI m9t04u_00_heI
      m9t04u_00_pNeg (2090) (2367) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
