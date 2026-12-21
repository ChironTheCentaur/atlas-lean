/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP020Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[127/100,32/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp020_od8_s0_0 :
    pcp020_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_1 :
    pcp020_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_2 :
    pcp020_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_3 :
    pcp020_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_4 :
    pcp020_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_5 :
    pcp020_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_6 :
    pcp020_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_7 :
    pcp020_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_8 :
    pcp020_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_9 :
    pcp020_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_10 :
    pcp020_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_11 :
    pcp020_odBoxOk 8
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_12 :
    pcp020_odBoxOk 8
      ⟨159, 160, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_13 :
    pcp020_odBoxOk 8
      ⟨160, 161, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_14 :
    pcp020_odBoxOk 8
      ⟨161, 162, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_15 :
    pcp020_odBoxOk 8
      ⟨81, 82, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_16 :
    pcp020_odBoxOk 8
      ⟨82, 83, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_17 :
    pcp020_odBoxOk 8
      ⟨83, 84, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_18 :
    pcp020_odBoxOk 8
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_19 :
    pcp020_odBoxOk 8
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_20 :
    pcp020_odBoxOk 8
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_21 :
    pcp020_odBoxOk 8
      ⟨87, 89, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_22 :
    pcp020_odBoxOk 8
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_23 :
    pcp020_odBoxOk 8
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_24 :
    pcp020_odBoxOk 8
      ⟨93, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_25 :
    pcp020_odBoxOk 8
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_26 :
    pcp020_odBoxOk 8
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_27 :
    pcp020_odBoxOk 8
      ⟨99, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_28 :
    pcp020_odBoxOk 8
      ⟨103, 107, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_29 :
    pcp020_odBoxOk 8
      ⟨107, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_30 :
    pcp020_odBoxOk 8
      ⟨111, 115, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_31 :
    pcp020_odBoxOk 8
      ⟨115, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_32 :
    pcp020_odBoxOk 8
      ⟨119, 123, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_33 :
    pcp020_odBoxOk 8
      ⟨123, 131, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_34 :
    pcp020_odBoxOk 8
      ⟨131, 139, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_35 :
    pcp020_odBoxOk 8
      ⟨139, 147, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_36 :
    pcp020_odBoxOk 8
      ⟨147, 155, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_37 :
    pcp020_odBoxOk 8
      ⟨155, 163, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_38 :
    pcp020_odBoxOk 8
      ⟨163, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_39 :
    pcp020_odBoxOk 8
      ⟨171, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_40 :
    pcp020_odBoxOk 8
      ⟨179, 195, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_41 :
    pcp020_odBoxOk 8
      ⟨195, 211, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_42 :
    pcp020_odBoxOk 8
      ⟨211, 227, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_43 :
    pcp020_odBoxOk 8
      ⟨227, 243, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_44 :
    pcp020_odBoxOk 8
      ⟨243, 259, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_45 :
    pcp020_odBoxOk 8
      ⟨259, 275, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_46 :
    pcp020_odBoxOk 8
      ⟨275, 291, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_47 :
    pcp020_odBoxOk 8
      ⟨291, 323, 8, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_48 :
    pcp020_odBoxOk 8
      ⟨323, 355, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od8_s0_49 :
    pcp020_odBoxOk 8
      ⟨355, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp020_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 1, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 10, 1, true⟩,
   ⟨150, 151, 16, 39, 8, 1, true⟩, ⟨151, 152, 16, 39, 9, 1, true⟩,
   ⟨152, 153, 16, 39, 9, 1, false⟩, ⟨153, 154, 16, 39, 9, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 9, 1, false⟩,
   ⟨158, 159, 16, 39, 9, 1, false⟩, ⟨159, 160, 16, 39, 9, 1, false⟩,
   ⟨160, 161, 16, 38, 9, 1, false⟩, ⟨161, 162, 16, 38, 8, 1, false⟩,
   ⟨81, 82, 8, 38, 10, 1, false⟩, ⟨82, 83, 8, 38, 9, 1, false⟩, ⟨83, 84, 8, 38, 8, 1, false⟩,
   ⟨84, 85, 8, 38, 7, 1, false⟩, ⟨85, 86, 8, 38, 7, 1, false⟩, ⟨86, 87, 8, 38, 7, 1, false⟩,
   ⟨87, 89, 8, 38, 8, 1, false⟩, ⟨89, 91, 8, 37, 7, 1, false⟩, ⟨91, 93, 8, 37, 7, 1, false⟩,
   ⟨93, 95, 8, 37, 7, 1, false⟩, ⟨95, 97, 8, 37, 6, 1, false⟩, ⟨97, 99, 8, 36, 6, 1, false⟩,
   ⟨99, 103, 8, 36, 8, 1, false⟩, ⟨103, 107, 8, 36, 7, 1, false⟩, ⟨107, 111, 8, 35, 6, 1, false⟩,
   ⟨111, 115, 8, 35, 6, 1, false⟩, ⟨115, 119, 8, 34, 6, 1, false⟩, ⟨119, 123, 8, 34, 5, 1, false⟩,
   ⟨123, 131, 8, 33, 8, 1, false⟩, ⟨131, 139, 8, 32, 6, 1, false⟩, ⟨139, 147, 8, 31, 6, 1, false⟩,
   ⟨147, 155, 8, 30, 5, 1, false⟩, ⟨155, 163, 8, 29, 5, 1, false⟩, ⟨163, 171, 8, 28, 6, 0, false⟩,
   ⟨171, 179, 8, 27, 5, 0, false⟩, ⟨179, 195, 8, 26, 7, 1, false⟩, ⟨195, 211, 8, 24, 6, 0, false⟩,
   ⟨211, 227, 8, 22, 6, 0, false⟩, ⟨227, 243, 8, 20, 5, 0, false⟩, ⟨243, 259, 8, 18, 5, 0, false⟩,
   ⟨259, 275, 8, 16, 5, 0, false⟩, ⟨275, 291, 8, 14, 5, 0, false⟩, ⟨291, 323, 8, 12, 7, 0, false⟩,
   ⟨323, 355, 8, 8, 6, 0, false⟩, ⟨355, 384, 8, 4, 4, 0, false⟩]
theorem pcp020_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 8 48 1 384 8 72 8 pcp020_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od8_s0_49 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od8_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 8
        72 8 384 8) :=
  pcp020_oddSeg 8 72 8 (by decide) 384 8 (by decide)
    pcp020_od8_s0_boxes rfl pcp020_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
