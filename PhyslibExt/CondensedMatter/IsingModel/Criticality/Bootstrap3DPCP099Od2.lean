/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP099Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[51/40,257/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp099_od2_s0_0 :
    pcp099_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od2_s0_1 :
    pcp099_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od2_s0_2 :
    pcp099_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp099_od2_s0_3 :
    pcp099_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od2_s0_4 :
    pcp099_odBoxOk 2
      ⟨103, 104, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp099_od2_s0_5 :
    pcp099_odBoxOk 2
      ⟨832, 833, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp099_od2_s0_6 :
    pcp099_odBoxOk 2
      ⟨833, 834, 256, 51, 21, 5, true⟩ = true := by
  decide +kernel
def pcp099_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 12, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨103, 104, 32, 45, 15, 4, true⟩,
   ⟨832, 833, 256, 51, 14, 4, true⟩, ⟨833, 834, 256, 51, 21, 5, true⟩]
theorem pcp099_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 2 48 1 834 256 48 16 pcp099_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp099_od2_s0 :
    OnRect 1024 1027 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp099_alpha 48 1 2
        48 16 834 256) :=
  pcp099_oddSeg 2 48 16 (by decide) 834 256 (by decide)
    pcp099_od2_s0_boxes rfl pcp099_od2_s0_ok

theorem pcp099_od2_s1_0 :
    pcp099_odBoxOk 2
      ⟨627, 628, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_1 :
    pcp099_odBoxOk 2
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_2 :
    pcp099_odBoxOk 2
      ⟨315, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_3 :
    pcp099_odBoxOk 2
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_4 :
    pcp099_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_5 :
    pcp099_odBoxOk 2
      ⟨321, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_6 :
    pcp099_odBoxOk 2
      ⟨325, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_7 :
    pcp099_odBoxOk 2
      ⟨329, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_8 :
    pcp099_odBoxOk 2
      ⟨333, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_9 :
    pcp099_odBoxOk 2
      ⟨337, 341, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_10 :
    pcp099_odBoxOk 2
      ⟨341, 345, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_11 :
    pcp099_odBoxOk 2
      ⟨345, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_12 :
    pcp099_odBoxOk 2
      ⟨353, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_13 :
    pcp099_odBoxOk 2
      ⟨361, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_14 :
    pcp099_odBoxOk 2
      ⟨369, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_15 :
    pcp099_odBoxOk 2
      ⟨377, 385, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_16 :
    pcp099_odBoxOk 2
      ⟨385, 393, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_17 :
    pcp099_odBoxOk 2
      ⟨393, 401, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_18 :
    pcp099_odBoxOk 2
      ⟨401, 409, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_19 :
    pcp099_odBoxOk 2
      ⟨409, 417, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_20 :
    pcp099_odBoxOk 2
      ⟨417, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_21 :
    pcp099_odBoxOk 2
      ⟨433, 449, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_22 :
    pcp099_odBoxOk 2
      ⟨449, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_23 :
    pcp099_odBoxOk 2
      ⟨465, 481, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_24 :
    pcp099_odBoxOk 2
      ⟨481, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_25 :
    pcp099_odBoxOk 2
      ⟨497, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_26 :
    pcp099_odBoxOk 2
      ⟨513, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_27 :
    pcp099_odBoxOk 2
      ⟨529, 545, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_28 :
    pcp099_odBoxOk 2
      ⟨545, 561, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_29 :
    pcp099_odBoxOk 2
      ⟨561, 577, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_30 :
    pcp099_odBoxOk 2
      ⟨577, 593, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_31 :
    pcp099_odBoxOk 2
      ⟨593, 609, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_32 :
    pcp099_odBoxOk 2
      ⟨609, 625, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_33 :
    pcp099_odBoxOk 2
      ⟨625, 641, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_34 :
    pcp099_odBoxOk 2
      ⟨641, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_35 :
    pcp099_odBoxOk 2
      ⟨673, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_36 :
    pcp099_odBoxOk 2
      ⟨705, 737, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_37 :
    pcp099_odBoxOk 2
      ⟨737, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_38 :
    pcp099_odBoxOk 2
      ⟨769, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_39 :
    pcp099_odBoxOk 2
      ⟨801, 833, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_40 :
    pcp099_odBoxOk 2
      ⟨833, 865, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_41 :
    pcp099_odBoxOk 2
      ⟨865, 897, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_42 :
    pcp099_odBoxOk 2
      ⟨897, 929, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_43 :
    pcp099_odBoxOk 2
      ⟨929, 961, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_44 :
    pcp099_odBoxOk 2
      ⟨961, 993, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_45 :
    pcp099_odBoxOk 2
      ⟨993, 1025, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_46 :
    pcp099_odBoxOk 2
      ⟨1025, 1057, 64, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_47 :
    pcp099_odBoxOk 2
      ⟨1057, 1121, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_48 :
    pcp099_odBoxOk 2
      ⟨1121, 1185, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_49 :
    pcp099_odBoxOk 2
      ⟨1185, 1249, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_50 :
    pcp099_odBoxOk 2
      ⟨1249, 1313, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_51 :
    pcp099_odBoxOk 2
      ⟨1313, 1377, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_52 :
    pcp099_odBoxOk 2
      ⟨1377, 1441, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_53 :
    pcp099_odBoxOk 2
      ⟨1441, 1505, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_54 :
    pcp099_odBoxOk 2
      ⟨1505, 1569, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_55 :
    pcp099_odBoxOk 2
      ⟨1569, 1633, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_56 :
    pcp099_odBoxOk 2
      ⟨1633, 1697, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_57 :
    pcp099_odBoxOk 2
      ⟨1697, 1761, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_58 :
    pcp099_odBoxOk 2
      ⟨1761, 1889, 64, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_59 :
    pcp099_odBoxOk 2
      ⟨1889, 2017, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_60 :
    pcp099_odBoxOk 2
      ⟨2017, 2145, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_61 :
    pcp099_odBoxOk 2
      ⟨2145, 2273, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_62 :
    pcp099_odBoxOk 2
      ⟨2273, 2401, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_63 :
    pcp099_odBoxOk 2
      ⟨2401, 2529, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_64 :
    pcp099_odBoxOk 2
      ⟨2529, 2657, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_65 :
    pcp099_odBoxOk 2
      ⟨2657, 2785, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_66 :
    pcp099_odBoxOk 2
      ⟨2785, 2913, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od2_s1_67 :
    pcp099_odBoxOk 2
      ⟨2913, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp099_od2_s1_boxes : List OddFastBox :=
  [⟨627, 628, 128, 44, 15, 1, false⟩, ⟨314, 315, 64, 44, 13, 1, false⟩,
   ⟨315, 317, 64, 44, 13, 1, false⟩, ⟨317, 319, 64, 44, 12, 1, false⟩,
   ⟨319, 321, 64, 44, 11, 1, false⟩, ⟨321, 325, 64, 43, 13, 1, false⟩,
   ⟨325, 329, 64, 43, 11, 1, false⟩, ⟨329, 333, 64, 43, 11, 1, false⟩,
   ⟨333, 337, 64, 43, 10, 1, false⟩, ⟨337, 341, 64, 43, 9, 1, false⟩,
   ⟨341, 345, 64, 43, 9, 1, false⟩, ⟨345, 353, 64, 43, 12, 1, false⟩,
   ⟨353, 361, 64, 43, 10, 1, false⟩, ⟨361, 369, 64, 43, 9, 1, false⟩,
   ⟨369, 377, 64, 43, 9, 1, false⟩, ⟨377, 385, 64, 43, 8, 1, false⟩,
   ⟨385, 393, 64, 42, 8, 1, false⟩, ⟨393, 401, 64, 42, 8, 1, false⟩,
   ⟨401, 409, 64, 42, 7, 1, false⟩, ⟨409, 417, 64, 42, 7, 1, false⟩,
   ⟨417, 433, 64, 42, 10, 1, false⟩, ⟨433, 449, 64, 42, 8, 1, false⟩,
   ⟨449, 465, 64, 41, 8, 1, false⟩, ⟨465, 481, 64, 41, 7, 1, false⟩,
   ⟨481, 497, 64, 41, 7, 1, false⟩, ⟨497, 513, 64, 41, 7, 1, false⟩,
   ⟨513, 529, 64, 40, 7, 1, false⟩, ⟨529, 545, 64, 40, 6, 1, false⟩,
   ⟨545, 561, 64, 40, 6, 1, false⟩, ⟨561, 577, 64, 40, 6, 1, false⟩,
   ⟨577, 593, 64, 39, 6, 1, false⟩, ⟨593, 609, 64, 39, 5, 1, false⟩,
   ⟨609, 625, 64, 39, 5, 1, false⟩, ⟨625, 641, 64, 39, 5, 1, false⟩,
   ⟨641, 673, 64, 38, 8, 1, false⟩, ⟨673, 705, 64, 38, 7, 1, false⟩,
   ⟨705, 737, 64, 37, 6, 1, false⟩, ⟨737, 769, 64, 37, 6, 1, false⟩,
   ⟨769, 801, 64, 36, 6, 1, false⟩, ⟨801, 833, 64, 36, 5, 1, false⟩,
   ⟨833, 865, 64, 35, 5, 1, false⟩, ⟨865, 897, 64, 35, 5, 1, false⟩,
   ⟨897, 929, 64, 34, 5, 1, false⟩, ⟨929, 961, 64, 34, 5, 1, false⟩,
   ⟨961, 993, 64, 33, 5, 1, false⟩, ⟨993, 1025, 64, 33, 5, 1, false⟩,
   ⟨1025, 1057, 64, 32, 4, 1, false⟩, ⟨1057, 1121, 64, 32, 7, 1, false⟩,
   ⟨1121, 1185, 64, 31, 6, 1, false⟩, ⟨1185, 1249, 64, 30, 5, 1, false⟩,
   ⟨1249, 1313, 64, 29, 7, 0, false⟩, ⟨1313, 1377, 64, 28, 6, 0, false⟩,
   ⟨1377, 1441, 64, 27, 5, 0, false⟩, ⟨1441, 1505, 64, 26, 5, 0, false⟩,
   ⟨1505, 1569, 64, 25, 5, 0, false⟩, ⟨1569, 1633, 64, 24, 4, 0, false⟩,
   ⟨1633, 1697, 64, 23, 4, 0, false⟩, ⟨1697, 1761, 64, 22, 4, 0, false⟩,
   ⟨1761, 1889, 64, 21, 6, 1, false⟩, ⟨1889, 2017, 64, 19, 6, 0, false⟩,
   ⟨2017, 2145, 64, 17, 5, 0, false⟩, ⟨2145, 2273, 64, 15, 5, 0, false⟩,
   ⟨2273, 2401, 64, 13, 5, 0, false⟩, ⟨2401, 2529, 64, 11, 5, 0, false⟩,
   ⟨2529, 2657, 64, 9, 4, 0, false⟩, ⟨2657, 2785, 64, 7, 4, 0, false⟩,
   ⟨2785, 2913, 64, 5, 4, 0, false⟩, ⟨2913, 3072, 64, 3, 3, 0, false⟩]
theorem pcp099_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 2 48 1 3072 64 627 128 pcp099_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od2_s1_67 <|
  checkOddSegFast_nil (by decide)

theorem pcp099_od2_s1 :
    OnRect 1024 1027 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp099_alpha 48 1 2
        627 128 3072 64) :=
  pcp099_oddSeg 2 627 128 (by decide) 3072 64 (by decide)
    pcp099_od2_s1_boxes rfl pcp099_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
