/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP028Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[541/400,34/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp028_od8_s0_0 :
    pcp028_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_1 :
    pcp028_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_2 :
    pcp028_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_3 :
    pcp028_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_4 :
    pcp028_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_5 :
    pcp028_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_6 :
    pcp028_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_7 :
    pcp028_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_8 :
    pcp028_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_9 :
    pcp028_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_10 :
    pcp028_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_11 :
    pcp028_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_12 :
    pcp028_odBoxOk 8
      ⟨317, 318, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_13 :
    pcp028_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_14 :
    pcp028_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_15 :
    pcp028_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_16 :
    pcp028_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_17 :
    pcp028_odBoxOk 8
      ⟨322, 323, 32, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_18 :
    pcp028_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_19 :
    pcp028_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_20 :
    pcp028_odBoxOk 8
      ⟨648, 649, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_21 :
    pcp028_odBoxOk 8
      ⟨1298, 1299, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_22 :
    pcp028_odBoxOk 8
      ⟨2598, 2599, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s0_23 :
    pcp028_odBoxOk 8
      ⟨5198, 5199, 512, 44, 15, 2, false⟩ = true := by
  decide +kernel
def pcp028_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 4, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨150, 151, 16, 39, 7, 1, true⟩, ⟨151, 152, 16, 39, 7, 1, true⟩,
   ⟨152, 153, 16, 39, 7, 1, false⟩, ⟨153, 154, 16, 39, 7, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 8, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 9, 1, false⟩,
   ⟨316, 317, 32, 39, 8, 1, false⟩, ⟨317, 318, 32, 39, 8, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 9, 1, false⟩,
   ⟨320, 321, 32, 38, 9, 1, false⟩, ⟨321, 322, 32, 38, 10, 1, false⟩,
   ⟨322, 323, 32, 38, 14, 1, false⟩, ⟨646, 647, 64, 38, 10, 1, false⟩,
   ⟨647, 648, 64, 38, 11, 1, false⟩, ⟨648, 649, 64, 38, 13, 1, false⟩,
   ⟨1298, 1299, 128, 38, 12, 1, false⟩, ⟨2598, 2599, 256, 44, 13, 1, false⟩,
   ⟨5198, 5199, 512, 44, 15, 2, false⟩]
theorem pcp028_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 8 48 1 5199 512 72 8 pcp028_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp028_od8_s0 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 8
        72 8 5199 512) :=
  pcp028_oddSeg 8 72 8 (by decide) 5199 512 (by decide)
    pcp028_od8_s0_boxes rfl pcp028_od8_s0_ok

theorem pcp028_od8_s1_0 :
    pcp028_odBoxOk 8
      ⟨5255, 5257, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_1 :
    pcp028_odBoxOk 8
      ⟨5257, 5261, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_2 :
    pcp028_odBoxOk 8
      ⟨5261, 5269, 512, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_3 :
    pcp028_odBoxOk 8
      ⟨5269, 5277, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_4 :
    pcp028_odBoxOk 8
      ⟨5277, 5285, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_5 :
    pcp028_odBoxOk 8
      ⟨5285, 5301, 512, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_6 :
    pcp028_odBoxOk 8
      ⟨5301, 5317, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_7 :
    pcp028_odBoxOk 8
      ⟨5317, 5333, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_8 :
    pcp028_odBoxOk 8
      ⟨5333, 5349, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_9 :
    pcp028_odBoxOk 8
      ⟨5349, 5365, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_10 :
    pcp028_odBoxOk 8
      ⟨5365, 5381, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_11 :
    pcp028_odBoxOk 8
      ⟨5381, 5413, 512, 38, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_12 :
    pcp028_odBoxOk 8
      ⟨5413, 5445, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_13 :
    pcp028_odBoxOk 8
      ⟨5445, 5477, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_14 :
    pcp028_odBoxOk 8
      ⟨5477, 5509, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_15 :
    pcp028_odBoxOk 8
      ⟨5509, 5541, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_16 :
    pcp028_odBoxOk 8
      ⟨5541, 5573, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_17 :
    pcp028_odBoxOk 8
      ⟨5573, 5605, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_18 :
    pcp028_odBoxOk 8
      ⟨5605, 5637, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_19 :
    pcp028_odBoxOk 8
      ⟨5637, 5669, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_20 :
    pcp028_odBoxOk 8
      ⟨5669, 5701, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_21 :
    pcp028_odBoxOk 8
      ⟨5701, 5733, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_22 :
    pcp028_odBoxOk 8
      ⟨5733, 5797, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_23 :
    pcp028_odBoxOk 8
      ⟨5797, 5861, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_24 :
    pcp028_odBoxOk 8
      ⟨5861, 5925, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_25 :
    pcp028_odBoxOk 8
      ⟨5925, 5989, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_26 :
    pcp028_odBoxOk 8
      ⟨5989, 6053, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_27 :
    pcp028_odBoxOk 8
      ⟨6053, 6117, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_28 :
    pcp028_odBoxOk 8
      ⟨6117, 6181, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_29 :
    pcp028_odBoxOk 8
      ⟨6181, 6245, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_30 :
    pcp028_odBoxOk 8
      ⟨6245, 6309, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_31 :
    pcp028_odBoxOk 8
      ⟨6309, 6373, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_32 :
    pcp028_odBoxOk 8
      ⟨6373, 6437, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_33 :
    pcp028_odBoxOk 8
      ⟨6437, 6501, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_34 :
    pcp028_odBoxOk 8
      ⟨6501, 6565, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_35 :
    pcp028_odBoxOk 8
      ⟨6565, 6629, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_36 :
    pcp028_odBoxOk 8
      ⟨6629, 6693, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_37 :
    pcp028_odBoxOk 8
      ⟨6693, 6757, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_38 :
    pcp028_odBoxOk 8
      ⟨6757, 6821, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_39 :
    pcp028_odBoxOk 8
      ⟨6821, 6885, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_40 :
    pcp028_odBoxOk 8
      ⟨6885, 6949, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_41 :
    pcp028_odBoxOk 8
      ⟨6949, 7013, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_42 :
    pcp028_odBoxOk 8
      ⟨7013, 7077, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_43 :
    pcp028_odBoxOk 8
      ⟨7077, 7205, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_44 :
    pcp028_odBoxOk 8
      ⟨7205, 7333, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_45 :
    pcp028_odBoxOk 8
      ⟨7333, 7461, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_46 :
    pcp028_odBoxOk 8
      ⟨7461, 7589, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_47 :
    pcp028_odBoxOk 8
      ⟨7589, 7717, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_48 :
    pcp028_odBoxOk 8
      ⟨7717, 7845, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_49 :
    pcp028_odBoxOk 8
      ⟨7845, 7973, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_50 :
    pcp028_odBoxOk 8
      ⟨7973, 8101, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_51 :
    pcp028_odBoxOk 8
      ⟨8101, 8229, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_52 :
    pcp028_odBoxOk 8
      ⟨8229, 8357, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_53 :
    pcp028_odBoxOk 8
      ⟨8357, 8485, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_54 :
    pcp028_odBoxOk 8
      ⟨8485, 8613, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_55 :
    pcp028_odBoxOk 8
      ⟨8613, 8741, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_56 :
    pcp028_odBoxOk 8
      ⟨8741, 8869, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_57 :
    pcp028_odBoxOk 8
      ⟨8869, 8997, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_58 :
    pcp028_odBoxOk 8
      ⟨8997, 9125, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_59 :
    pcp028_odBoxOk 8
      ⟨9125, 9253, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_60 :
    pcp028_odBoxOk 8
      ⟨9253, 9381, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_61 :
    pcp028_odBoxOk 8
      ⟨9381, 9509, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_62 :
    pcp028_odBoxOk 8
      ⟨9509, 9637, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_63 :
    pcp028_odBoxOk 8
      ⟨9637, 9765, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_64 :
    pcp028_odBoxOk 8
      ⟨9765, 10021, 512, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_65 :
    pcp028_odBoxOk 8
      ⟨10021, 10277, 512, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_66 :
    pcp028_odBoxOk 8
      ⟨10277, 10533, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_67 :
    pcp028_odBoxOk 8
      ⟨10533, 10789, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_68 :
    pcp028_odBoxOk 8
      ⟨10789, 11045, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_69 :
    pcp028_odBoxOk 8
      ⟨11045, 11301, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_70 :
    pcp028_odBoxOk 8
      ⟨11301, 11557, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_71 :
    pcp028_odBoxOk 8
      ⟨11557, 11813, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_72 :
    pcp028_odBoxOk 8
      ⟨11813, 12069, 512, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_73 :
    pcp028_odBoxOk 8
      ⟨12069, 12325, 512, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_74 :
    pcp028_odBoxOk 8
      ⟨12325, 12581, 512, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_75 :
    pcp028_odBoxOk 8
      ⟨12581, 12837, 512, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_76 :
    pcp028_odBoxOk 8
      ⟨12837, 13093, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_77 :
    pcp028_odBoxOk 8
      ⟨13093, 13349, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_78 :
    pcp028_odBoxOk 8
      ⟨13349, 13605, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_79 :
    pcp028_odBoxOk 8
      ⟨13605, 14117, 512, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_80 :
    pcp028_odBoxOk 8
      ⟨14117, 14629, 512, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_81 :
    pcp028_odBoxOk 8
      ⟨14629, 15141, 512, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_82 :
    pcp028_odBoxOk 8
      ⟨15141, 15653, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_83 :
    pcp028_odBoxOk 8
      ⟨15653, 16165, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_84 :
    pcp028_odBoxOk 8
      ⟨16165, 16677, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_85 :
    pcp028_odBoxOk 8
      ⟨16677, 17189, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_86 :
    pcp028_odBoxOk 8
      ⟨17189, 17701, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_87 :
    pcp028_odBoxOk 8
      ⟨17701, 18213, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_88 :
    pcp028_odBoxOk 8
      ⟨18213, 18725, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_89 :
    pcp028_odBoxOk 8
      ⟨18725, 19237, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_90 :
    pcp028_odBoxOk 8
      ⟨19237, 19749, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_91 :
    pcp028_odBoxOk 8
      ⟨19749, 20261, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_92 :
    pcp028_odBoxOk 8
      ⟨20261, 20773, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_93 :
    pcp028_odBoxOk 8
      ⟨20773, 21797, 512, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_94 :
    pcp028_odBoxOk 8
      ⟨21797, 22821, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_95 :
    pcp028_odBoxOk 8
      ⟨45642, 47397, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od8_s1_96 :
    pcp028_odBoxOk 8
      ⟨47397, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp028_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨5255, 5257, 512, 44, 12, 1, false⟩, ⟨5257, 5261, 512, 38, 11, 1, false⟩,
   ⟨5261, 5269, 512, 38, 12, 1, false⟩, ⟨5269, 5277, 512, 38, 11, 1, false⟩,
   ⟨5277, 5285, 512, 38, 10, 1, false⟩, ⟨5285, 5301, 512, 38, 14, 1, false⟩,
   ⟨5301, 5317, 512, 38, 10, 1, false⟩, ⟨5317, 5333, 512, 38, 9, 1, false⟩,
   ⟨5333, 5349, 512, 38, 9, 1, false⟩, ⟨5349, 5365, 512, 38, 9, 1, false⟩,
   ⟨5365, 5381, 512, 38, 8, 1, false⟩, ⟨5381, 5413, 512, 38, 13, 2, false⟩,
   ⟨5413, 5445, 512, 38, 9, 1, false⟩, ⟨5445, 5477, 512, 38, 8, 1, false⟩,
   ⟨5477, 5509, 512, 38, 8, 1, false⟩, ⟨5509, 5541, 512, 38, 7, 1, false⟩,
   ⟨5541, 5573, 512, 38, 7, 1, false⟩, ⟨5573, 5605, 512, 38, 7, 1, false⟩,
   ⟨5605, 5637, 512, 38, 7, 1, false⟩, ⟨5637, 5669, 512, 37, 7, 1, false⟩,
   ⟨5669, 5701, 512, 37, 7, 1, false⟩, ⟨5701, 5733, 512, 37, 7, 1, false⟩,
   ⟨5733, 5797, 512, 37, 9, 1, false⟩, ⟨5797, 5861, 512, 37, 8, 1, false⟩,
   ⟨5861, 5925, 512, 37, 7, 1, false⟩, ⟨5925, 5989, 512, 37, 7, 1, false⟩,
   ⟨5989, 6053, 512, 37, 7, 1, false⟩, ⟨6053, 6117, 512, 37, 7, 1, false⟩,
   ⟨6117, 6181, 512, 37, 7, 1, false⟩, ⟨6181, 6245, 512, 36, 7, 1, false⟩,
   ⟨6245, 6309, 512, 36, 7, 1, false⟩, ⟨6309, 6373, 512, 36, 6, 1, false⟩,
   ⟨6373, 6437, 512, 36, 6, 1, false⟩, ⟨6437, 6501, 512, 36, 6, 1, false⟩,
   ⟨6501, 6565, 512, 36, 6, 1, false⟩, ⟨6565, 6629, 512, 36, 6, 1, false⟩,
   ⟨6629, 6693, 512, 36, 5, 1, false⟩, ⟨6693, 6757, 512, 35, 5, 1, false⟩,
   ⟨6757, 6821, 512, 35, 5, 1, false⟩, ⟨6821, 6885, 512, 35, 5, 1, false⟩,
   ⟨6885, 6949, 512, 35, 5, 1, false⟩, ⟨6949, 7013, 512, 35, 5, 1, false⟩,
   ⟨7013, 7077, 512, 35, 5, 1, false⟩, ⟨7077, 7205, 512, 35, 9, 1, false⟩,
   ⟨7205, 7333, 512, 34, 7, 1, false⟩, ⟨7333, 7461, 512, 34, 7, 1, false⟩,
   ⟨7461, 7589, 512, 34, 7, 1, false⟩, ⟨7589, 7717, 512, 34, 7, 1, false⟩,
   ⟨7717, 7845, 512, 33, 6, 1, false⟩, ⟨7845, 7973, 512, 33, 6, 1, false⟩,
   ⟨7973, 8101, 512, 33, 6, 1, false⟩, ⟨8101, 8229, 512, 33, 5, 1, false⟩,
   ⟨8229, 8357, 512, 32, 5, 1, false⟩, ⟨8357, 8485, 512, 32, 5, 1, false⟩,
   ⟨8485, 8613, 512, 32, 5, 1, false⟩, ⟨8613, 8741, 512, 32, 5, 1, false⟩,
   ⟨8741, 8869, 512, 31, 5, 1, false⟩, ⟨8869, 8997, 512, 31, 5, 1, false⟩,
   ⟨8997, 9125, 512, 31, 5, 1, false⟩, ⟨9125, 9253, 512, 31, 5, 1, false⟩]
def pcp028_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨9253, 9381, 512, 30, 5, 1, false⟩, ⟨9381, 9509, 512, 30, 5, 1, false⟩,
   ⟨9509, 9637, 512, 30, 5, 1, false⟩, ⟨9637, 9765, 512, 30, 5, 1, false⟩,
   ⟨9765, 10021, 512, 29, 7, 1, false⟩, ⟨10021, 10277, 512, 29, 6, 1, false⟩,
   ⟨10277, 10533, 512, 28, 5, 1, false⟩, ⟨10533, 10789, 512, 28, 5, 1, false⟩,
   ⟨10789, 11045, 512, 27, 5, 1, false⟩, ⟨11045, 11301, 512, 27, 5, 1, false⟩,
   ⟨11301, 11557, 512, 26, 5, 1, false⟩, ⟨11557, 11813, 512, 26, 5, 1, false⟩,
   ⟨11813, 12069, 512, 25, 5, 1, false⟩, ⟨12069, 12325, 512, 25, 5, 1, false⟩,
   ⟨12325, 12581, 512, 24, 5, 1, false⟩, ⟨12581, 12837, 512, 24, 5, 1, false⟩,
   ⟨12837, 13093, 512, 23, 6, 0, false⟩, ⟨13093, 13349, 512, 23, 5, 0, false⟩,
   ⟨13349, 13605, 512, 22, 5, 0, false⟩, ⟨13605, 14117, 512, 22, 7, 1, false⟩,
   ⟨14117, 14629, 512, 21, 5, 1, false⟩, ⟨14629, 15141, 512, 20, 5, 1, false⟩,
   ⟨15141, 15653, 512, 19, 6, 0, false⟩, ⟨15653, 16165, 512, 18, 5, 0, false⟩,
   ⟨16165, 16677, 512, 17, 5, 0, false⟩, ⟨16677, 17189, 512, 16, 5, 0, false⟩,
   ⟨17189, 17701, 512, 15, 5, 0, false⟩, ⟨17701, 18213, 512, 14, 5, 0, false⟩,
   ⟨18213, 18725, 512, 13, 5, 0, false⟩, ⟨18725, 19237, 512, 12, 4, 0, false⟩,
   ⟨19237, 19749, 512, 11, 4, 0, false⟩, ⟨19749, 20261, 512, 10, 4, 0, false⟩,
   ⟨20261, 20773, 512, 9, 4, 0, false⟩, ⟨20773, 21797, 512, 8, 7, 1, false⟩,
   ⟨21797, 22821, 512, 6, 5, 0, false⟩, ⟨45642, 47397, 1024, 4, 4, 0, false⟩,
   ⟨47397, 49152, 1024, 2, 2, 0, false⟩]
def pcp028_od8_s1_boxes : List OddFastBox :=
  pcp028_od8_s1_boxes_c0 ++ pcp028_od8_s1_boxes_c1
private theorem pcp028_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 8 48 1 49152 1024
      9253 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 8 48 1 49152 1024
      5255 512 (pcp028_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_59 <|
  hr
private theorem pcp028_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 8 48 1 49152 1024
      9253 512 pcp028_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od8_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp028_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 8 48 1 49152 1024
      5255 512 pcp028_od8_s1_boxes = true :=
  pcp028_od8_s1_ok_s0 <|
  pcp028_od8_s1_ok_last

theorem pcp028_od8_s1 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 8
        5255 512 49152 1024) :=
  pcp028_oddSeg 8 5255 512 (by decide) 49152 1024 (by decide)
    pcp028_od8_s1_boxes rfl pcp028_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
