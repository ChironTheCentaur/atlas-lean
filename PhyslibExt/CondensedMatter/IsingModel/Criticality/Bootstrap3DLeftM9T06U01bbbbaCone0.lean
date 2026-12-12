/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbbbaCore

/-!
# Mixed Cone Chunk 0 for `[0.516875,0.517]x[1.39625,1.396375]` (`P46-C2b-7`)

Cone slices `[0..5]` for `m9t06u_01bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9t06u_01bbbba_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_hσI m9t06u_01bbbba_heI
      m9t06u_01bbbba_m11 m9t06u_01bbbba_m12 m9t06u_01bbbba_m22
      (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pPos (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pNeg (-2) (798) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_hσI m9t06u_01bbbba_heI
      m9t06u_01bbbba_m11 m9t06u_01bbbba_m12 m9t06u_01bbbba_m22
      (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pPos (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pNeg (798) (948) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_hσI m9t06u_01bbbba_heI
      m9t06u_01bbbba_m11 m9t06u_01bbbba_m12 m9t06u_01bbbba_m22
      (948) (1229) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pPos (948) (1229) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pNeg (948) (1229) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_hσI m9t06u_01bbbba_heI
      m9t06u_01bbbba_m11 m9t06u_01bbbba_m12 m9t06u_01bbbba_m22
      (1229) (1721) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pPos (1229) (1721) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pNeg (1229) (1721) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_hσI m9t06u_01bbbba_heI
      m9t06u_01bbbba_m11 m9t06u_01bbbba_m12 m9t06u_01bbbba_m22
      (1721) (1905) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pPos (1721) (1905) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pNeg (1721) (1905) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cE_5 :
    allPsdConeSliceC3 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_hσI m9t06u_01bbbba_heI
      m9t06u_01bbbba_m11 m9t06u_01bbbba_m12 m9t06u_01bbbba_m22
      (1905) (2066) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pPos (1905) (2066) 48 3200 1 = true := by
  decide +kernel
theorem m9t06u_01bbbba_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t06u_01bbbba_hsI m9t06u_01bbbba_heI
      m9t06u_01bbbba_pNeg (1905) (2066) 48 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
