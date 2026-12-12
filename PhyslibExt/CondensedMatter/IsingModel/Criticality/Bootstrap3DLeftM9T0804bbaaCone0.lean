/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Cone Chunk 0 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Cone slices `[0..5]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m9t08_04bbaa_cE_0 :
    allPsdConeSliceC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      (-1) (799) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cP_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos (-1) (799) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cN_0 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg (-1) (799) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cE_1 :
    allPsdConeSliceC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      (799) (949) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cP_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos (799) (949) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cN_1 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg (799) (949) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cE_2 :
    allPsdConeSliceC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      (949) (1089) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cP_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos (949) (1089) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cN_2 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg (949) (1089) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cE_3 :
    allPsdConeSliceC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      (1089) (1616) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cP_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos (1089) (1616) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cN_3 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg (1089) (1616) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cE_4 :
    allPsdConeSliceC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      (1616) (2012) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cP_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos (1616) (2012) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cN_4 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg (1616) (2012) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cE_5 :
    allPsdConeSliceC3 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      (2012) (2160) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cP_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pPos (2012) (2160) 60 3200 1 = true := by
  decide +kernel
theorem m9t08_04bbaa_cN_5 :
    allNonnegConeSliceQ2 s35_scale 11 m9t08_04bbaa_hsI m9t08_04bbaa_heI
      m9t08_04bbaa_pNeg (2012) (2160) 60 3200 1 = true := by
  decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
