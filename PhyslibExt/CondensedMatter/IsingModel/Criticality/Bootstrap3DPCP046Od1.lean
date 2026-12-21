/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP046Core

/-!
# Parent Odd Continuum Chunk 1 for `[103/200,517/1000]x[351/250,703/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp046_od1_s0_0 :
    pcp046_odBoxOk 1
      ⟨16, 17, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_1 :
    pcp046_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_2 :
    pcp046_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_3 :
    pcp046_odBoxOk 1
      ⟨19, 20, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_4 :
    pcp046_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_5 :
    pcp046_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_6 :
    pcp046_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_7 :
    pcp046_odBoxOk 1
      ⟨43, 44, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_8 :
    pcp046_odBoxOk 1
      ⟨44, 45, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_9 :
    pcp046_odBoxOk 1
      ⟨45, 46, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_10 :
    pcp046_odBoxOk 1
      ⟨46, 47, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_11 :
    pcp046_odBoxOk 1
      ⟨94, 95, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_12 :
    pcp046_odBoxOk 1
      ⟨95, 96, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_13 :
    pcp046_odBoxOk 1
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_14 :
    pcp046_odBoxOk 1
      ⟨97, 98, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_15 :
    pcp046_odBoxOk 1
      ⟨98, 99, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_16 :
    pcp046_odBoxOk 1
      ⟨99, 100, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_17 :
    pcp046_odBoxOk 1
      ⟨100, 101, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_18 :
    pcp046_odBoxOk 1
      ⟨101, 102, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_19 :
    pcp046_odBoxOk 1
      ⟨204, 205, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_20 :
    pcp046_odBoxOk 1
      ⟨205, 206, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_21 :
    pcp046_odBoxOk 1
      ⟨412, 413, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_22 :
    pcp046_odBoxOk 1
      ⟨413, 414, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_23 :
    pcp046_odBoxOk 1
      ⟨828, 829, 256, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_24 :
    pcp046_odBoxOk 1
      ⟨1658, 1659, 512, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s0_25 :
    pcp046_odBoxOk 1
      ⟨1659, 1660, 512, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp046_od1_s0_boxes : List OddFastBox :=
  [⟨16, 17, 8, 46, 9, 1, true⟩, ⟨17, 18, 8, 46, 9, 1, true⟩, ⟨18, 19, 8, 46, 10, 1, true⟩,
   ⟨19, 20, 8, 46, 10, 1, true⟩, ⟨40, 41, 16, 46, 10, 1, false⟩, ⟨41, 42, 16, 46, 10, 1, false⟩,
   ⟨42, 43, 16, 46, 10, 1, false⟩, ⟨43, 44, 16, 46, 10, 1, false⟩, ⟨44, 45, 16, 46, 11, 1, false⟩,
   ⟨45, 46, 16, 46, 11, 1, false⟩, ⟨46, 47, 16, 46, 12, 1, false⟩, ⟨94, 95, 32, 46, 10, 1, false⟩,
   ⟨95, 96, 32, 46, 10, 1, false⟩, ⟨96, 97, 32, 45, 11, 1, false⟩, ⟨97, 98, 32, 45, 11, 1, false⟩,
   ⟨98, 99, 32, 45, 12, 1, false⟩, ⟨99, 100, 32, 45, 12, 1, false⟩,
   ⟨100, 101, 32, 45, 12, 1, false⟩, ⟨101, 102, 32, 45, 14, 1, false⟩,
   ⟨204, 205, 64, 45, 12, 1, false⟩, ⟨205, 206, 64, 45, 13, 1, false⟩,
   ⟨412, 413, 128, 45, 13, 1, false⟩, ⟨413, 414, 128, 45, 14, 1, false⟩,
   ⟨828, 829, 256, 51, 14, 1, false⟩, ⟨1658, 1659, 512, 51, 15, 1, false⟩,
   ⟨1659, 1660, 512, 51, 18, 2, false⟩]
theorem pcp046_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 1 48 1 1660 512 16 8 pcp046_od1_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od1_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 1
        16 8 1660 512) :=
  pcp046_oddSeg 1 16 8 (by decide) 1660 512 (by decide)
    pcp046_od1_s0_boxes rfl pcp046_od1_s0_ok

theorem pcp046_od1_s1_0 :
    pcp046_odBoxOk 1
      ⟨862, 863, 256, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_1 :
    pcp046_odBoxOk 1
      ⟨863, 865, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_2 :
    pcp046_odBoxOk 1
      ⟨865, 869, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_3 :
    pcp046_odBoxOk 1
      ⟨869, 873, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_4 :
    pcp046_odBoxOk 1
      ⟨873, 881, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_5 :
    pcp046_odBoxOk 1
      ⟨881, 889, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_6 :
    pcp046_odBoxOk 1
      ⟨889, 897, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_7 :
    pcp046_odBoxOk 1
      ⟨897, 905, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_8 :
    pcp046_odBoxOk 1
      ⟨905, 913, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_9 :
    pcp046_odBoxOk 1
      ⟨913, 929, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_10 :
    pcp046_odBoxOk 1
      ⟨929, 945, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_11 :
    pcp046_odBoxOk 1
      ⟨945, 961, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_12 :
    pcp046_odBoxOk 1
      ⟨961, 977, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_13 :
    pcp046_odBoxOk 1
      ⟨977, 993, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_14 :
    pcp046_odBoxOk 1
      ⟨993, 1009, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_15 :
    pcp046_odBoxOk 1
      ⟨1009, 1025, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_16 :
    pcp046_odBoxOk 1
      ⟨1025, 1057, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_17 :
    pcp046_odBoxOk 1
      ⟨1057, 1089, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_18 :
    pcp046_odBoxOk 1
      ⟨1089, 1121, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_19 :
    pcp046_odBoxOk 1
      ⟨1121, 1153, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_20 :
    pcp046_odBoxOk 1
      ⟨1153, 1185, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_21 :
    pcp046_odBoxOk 1
      ⟨1185, 1217, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_22 :
    pcp046_odBoxOk 1
      ⟨1217, 1249, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_23 :
    pcp046_odBoxOk 1
      ⟨1249, 1281, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_24 :
    pcp046_odBoxOk 1
      ⟨1281, 1313, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_25 :
    pcp046_odBoxOk 1
      ⟨1313, 1377, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_26 :
    pcp046_odBoxOk 1
      ⟨1377, 1441, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_27 :
    pcp046_odBoxOk 1
      ⟨1441, 1505, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_28 :
    pcp046_odBoxOk 1
      ⟨1505, 1569, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_29 :
    pcp046_odBoxOk 1
      ⟨1569, 1633, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_30 :
    pcp046_odBoxOk 1
      ⟨1633, 1697, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_31 :
    pcp046_odBoxOk 1
      ⟨1697, 1761, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_32 :
    pcp046_odBoxOk 1
      ⟨1761, 1825, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_33 :
    pcp046_odBoxOk 1
      ⟨1825, 1889, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_34 :
    pcp046_odBoxOk 1
      ⟨1889, 1953, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_35 :
    pcp046_odBoxOk 1
      ⟨1953, 2017, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_36 :
    pcp046_odBoxOk 1
      ⟨2017, 2081, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_37 :
    pcp046_odBoxOk 1
      ⟨2081, 2145, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_38 :
    pcp046_odBoxOk 1
      ⟨2145, 2209, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_39 :
    pcp046_odBoxOk 1
      ⟨2209, 2337, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_40 :
    pcp046_odBoxOk 1
      ⟨2337, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_41 :
    pcp046_odBoxOk 1
      ⟨2465, 2593, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_42 :
    pcp046_odBoxOk 1
      ⟨2593, 2721, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_43 :
    pcp046_odBoxOk 1
      ⟨2721, 2849, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_44 :
    pcp046_odBoxOk 1
      ⟨2849, 2977, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_45 :
    pcp046_odBoxOk 1
      ⟨2977, 3105, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_46 :
    pcp046_odBoxOk 1
      ⟨3105, 3233, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_47 :
    pcp046_odBoxOk 1
      ⟨3233, 3361, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_48 :
    pcp046_odBoxOk 1
      ⟨3361, 3489, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_49 :
    pcp046_odBoxOk 1
      ⟨3489, 3617, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_50 :
    pcp046_odBoxOk 1
      ⟨3617, 3873, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_51 :
    pcp046_odBoxOk 1
      ⟨3873, 4129, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_52 :
    pcp046_odBoxOk 1
      ⟨4129, 4385, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_53 :
    pcp046_odBoxOk 1
      ⟨4385, 4641, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_54 :
    pcp046_odBoxOk 1
      ⟨4641, 4897, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_55 :
    pcp046_odBoxOk 1
      ⟨4897, 5153, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_56 :
    pcp046_odBoxOk 1
      ⟨5153, 5409, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_57 :
    pcp046_odBoxOk 1
      ⟨5409, 5665, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_58 :
    pcp046_odBoxOk 1
      ⟨5665, 6177, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_59 :
    pcp046_odBoxOk 1
      ⟨6177, 6689, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_60 :
    pcp046_odBoxOk 1
      ⟨6689, 7201, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_61 :
    pcp046_odBoxOk 1
      ⟨7201, 7713, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_62 :
    pcp046_odBoxOk 1
      ⟨7713, 8225, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_63 :
    pcp046_odBoxOk 1
      ⟨8225, 8737, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_64 :
    pcp046_odBoxOk 1
      ⟨8737, 9249, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_65 :
    pcp046_odBoxOk 1
      ⟨9249, 9761, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_66 :
    pcp046_odBoxOk 1
      ⟨9761, 10785, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_67 :
    pcp046_odBoxOk 1
      ⟨10785, 11809, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od1_s1_68 :
    pcp046_odBoxOk 1
      ⟨11809, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp046_od1_s1_boxes : List OddFastBox :=
  [⟨862, 863, 256, 51, 14, 1, false⟩, ⟨863, 865, 256, 45, 14, 1, false⟩,
   ⟨865, 869, 256, 45, 14, 1, false⟩, ⟨869, 873, 256, 45, 13, 1, false⟩,
   ⟨873, 881, 256, 45, 14, 1, false⟩, ⟨881, 889, 256, 45, 12, 1, false⟩,
   ⟨889, 897, 256, 45, 12, 1, false⟩, ⟨897, 905, 256, 45, 11, 1, false⟩,
   ⟨905, 913, 256, 45, 11, 1, false⟩, ⟨913, 929, 256, 45, 12, 1, false⟩,
   ⟨929, 945, 256, 45, 11, 1, false⟩, ⟨945, 961, 256, 45, 11, 1, false⟩,
   ⟨961, 977, 256, 45, 10, 1, false⟩, ⟨977, 993, 256, 45, 10, 1, false⟩,
   ⟨993, 1009, 256, 45, 10, 1, false⟩, ⟨1009, 1025, 256, 45, 10, 1, false⟩,
   ⟨1025, 1057, 256, 44, 11, 1, false⟩, ⟨1057, 1089, 256, 44, 10, 1, false⟩,
   ⟨1089, 1121, 256, 44, 10, 1, false⟩, ⟨1121, 1153, 256, 44, 9, 1, false⟩,
   ⟨1153, 1185, 256, 44, 9, 1, false⟩, ⟨1185, 1217, 256, 44, 8, 1, false⟩,
   ⟨1217, 1249, 256, 44, 8, 1, false⟩, ⟨1249, 1281, 256, 44, 8, 1, false⟩,
   ⟨1281, 1313, 256, 43, 8, 1, false⟩, ⟨1313, 1377, 256, 43, 10, 1, false⟩,
   ⟨1377, 1441, 256, 43, 9, 1, false⟩, ⟨1441, 1505, 256, 43, 8, 1, false⟩,
   ⟨1505, 1569, 256, 43, 8, 1, false⟩, ⟨1569, 1633, 256, 42, 8, 1, false⟩,
   ⟨1633, 1697, 256, 42, 7, 1, false⟩, ⟨1697, 1761, 256, 42, 7, 1, false⟩,
   ⟨1761, 1825, 256, 42, 7, 1, false⟩, ⟨1825, 1889, 256, 41, 6, 1, false⟩,
   ⟨1889, 1953, 256, 41, 6, 1, false⟩, ⟨1953, 2017, 256, 41, 6, 1, false⟩,
   ⟨2017, 2081, 256, 41, 6, 1, false⟩, ⟨2081, 2145, 256, 40, 6, 1, false⟩,
   ⟨2145, 2209, 256, 40, 6, 1, false⟩, ⟨2209, 2337, 256, 40, 9, 1, false⟩,
   ⟨2337, 2465, 256, 39, 7, 1, false⟩, ⟨2465, 2593, 256, 39, 7, 1, false⟩,
   ⟨2593, 2721, 256, 38, 6, 1, false⟩, ⟨2721, 2849, 256, 38, 7, 0, false⟩,
   ⟨2849, 2977, 256, 37, 6, 0, false⟩, ⟨2977, 3105, 256, 37, 6, 0, false⟩,
   ⟨3105, 3233, 256, 36, 5, 0, false⟩, ⟨3233, 3361, 256, 36, 5, 0, false⟩,
   ⟨3361, 3489, 256, 35, 5, 0, false⟩, ⟨3489, 3617, 256, 35, 5, 0, false⟩,
   ⟨3617, 3873, 256, 34, 7, 1, false⟩, ⟨3873, 4129, 256, 33, 6, 0, false⟩,
   ⟨4129, 4385, 256, 32, 6, 0, false⟩, ⟨4385, 4641, 256, 31, 5, 0, false⟩,
   ⟨4641, 4897, 256, 30, 5, 0, false⟩, ⟨4897, 5153, 256, 29, 5, 0, false⟩,
   ⟨5153, 5409, 256, 28, 4, 0, false⟩, ⟨5409, 5665, 256, 27, 4, 0, false⟩,
   ⟨5665, 6177, 256, 26, 7, 0, false⟩, ⟨6177, 6689, 256, 24, 6, 0, false⟩,
   ⟨6689, 7201, 256, 22, 5, 0, false⟩, ⟨7201, 7713, 256, 20, 5, 0, false⟩,
   ⟨7713, 8225, 256, 18, 5, 0, false⟩, ⟨8225, 8737, 256, 16, 4, 0, false⟩,
   ⟨8737, 9249, 256, 14, 4, 0, false⟩, ⟨9249, 9761, 256, 12, 4, 0, false⟩,
   ⟨9761, 10785, 256, 10, 6, 0, false⟩, ⟨10785, 11809, 256, 6, 5, 0, false⟩,
   ⟨11809, 12288, 256, 2, 2, 0, false⟩]
theorem pcp046_od1_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 1 48 1 12288 256 862 256 pcp046_od1_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od1_s1_68 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od1_s1 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 1
        862 256 12288 256) :=
  pcp046_oddSeg 1 862 256 (by decide) 12288 256 (by decide)
    pcp046_od1_s1_boxes rfl pcp046_od1_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
