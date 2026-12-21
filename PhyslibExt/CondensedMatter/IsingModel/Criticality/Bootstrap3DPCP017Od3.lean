/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_od3_s0_0 :
    pcp017_odBoxOk 3
      ⟨257, 258, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_1 :
    pcp017_odBoxOk 3
      ⟨258, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_2 :
    pcp017_odBoxOk 3
      ⟨259, 261, 64, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_3 :
    pcp017_odBoxOk 3
      ⟨261, 263, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_4 :
    pcp017_odBoxOk 3
      ⟨263, 265, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_5 :
    pcp017_odBoxOk 3
      ⟨265, 267, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_6 :
    pcp017_odBoxOk 3
      ⟨267, 268, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_7 :
    pcp017_odBoxOk 3
      ⟨268, 269, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_8 :
    pcp017_odBoxOk 3
      ⟨269, 270, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_9 :
    pcp017_odBoxOk 3
      ⟨270, 271, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_10 :
    pcp017_odBoxOk 3
      ⟨271, 272, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_11 :
    pcp017_odBoxOk 3
      ⟨544, 545, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_12 :
    pcp017_odBoxOk 3
      ⟨545, 546, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
theorem pcp017_od3_s0_13 :
    pcp017_odBoxOk 3
      ⟨4368, 4369, 1024, 50, 16, 4, true⟩ = true := by
  decide +kernel
def pcp017_od3_s0_boxes : List OddFastBox :=
  [⟨257, 258, 64, 44, 14, 4, true⟩, ⟨258, 259, 64, 44, 14, 1, true⟩,
   ⟨259, 261, 64, 44, 15, 5, true⟩, ⟨261, 263, 64, 44, 14, 4, true⟩,
   ⟨263, 265, 64, 44, 14, 4, true⟩, ⟨265, 267, 64, 44, 16, 4, true⟩,
   ⟨267, 268, 64, 44, 13, 1, true⟩, ⟨268, 269, 64, 44, 14, 1, true⟩,
   ⟨269, 270, 64, 44, 14, 1, true⟩, ⟨270, 271, 64, 44, 15, 1, true⟩,
   ⟨271, 272, 64, 44, 15, 4, true⟩, ⟨544, 545, 128, 44, 14, 4, true⟩,
   ⟨545, 546, 128, 44, 17, 5, true⟩, ⟨4368, 4369, 1024, 50, 16, 4, true⟩]
theorem pcp017_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 3 48 1 4369 1024 257 64 pcp017_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od3_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 3
        257 64 4369 1024) :=
  pcp017_oddSeg 3 257 64 (by decide) 4369 1024 (by decide)
    pcp017_od3_s0_boxes rfl pcp017_od3_s0_ok

theorem pcp017_od3_s1_0 :
    pcp017_odBoxOk 3
      ⟨5313, 5315, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_1 :
    pcp017_odBoxOk 3
      ⟨5315, 5319, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_2 :
    pcp017_odBoxOk 3
      ⟨5319, 5327, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_3 :
    pcp017_odBoxOk 3
      ⟨5327, 5335, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_4 :
    pcp017_odBoxOk 3
      ⟨5335, 5351, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_5 :
    pcp017_odBoxOk 3
      ⟨5351, 5367, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_6 :
    pcp017_odBoxOk 3
      ⟨5367, 5383, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_7 :
    pcp017_odBoxOk 3
      ⟨5383, 5399, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_8 :
    pcp017_odBoxOk 3
      ⟨5399, 5415, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_9 :
    pcp017_odBoxOk 3
      ⟨5415, 5431, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_10 :
    pcp017_odBoxOk 3
      ⟨5431, 5463, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_11 :
    pcp017_odBoxOk 3
      ⟨5463, 5495, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_12 :
    pcp017_odBoxOk 3
      ⟨5495, 5527, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_13 :
    pcp017_odBoxOk 3
      ⟨5527, 5559, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_14 :
    pcp017_odBoxOk 3
      ⟨5559, 5591, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_15 :
    pcp017_odBoxOk 3
      ⟨5591, 5623, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_16 :
    pcp017_odBoxOk 3
      ⟨5623, 5655, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_17 :
    pcp017_odBoxOk 3
      ⟨5655, 5687, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_18 :
    pcp017_odBoxOk 3
      ⟨5687, 5719, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_19 :
    pcp017_odBoxOk 3
      ⟨5719, 5783, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_20 :
    pcp017_odBoxOk 3
      ⟨5783, 5847, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_21 :
    pcp017_odBoxOk 3
      ⟨5847, 5911, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_22 :
    pcp017_odBoxOk 3
      ⟨5911, 5975, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_23 :
    pcp017_odBoxOk 3
      ⟨5975, 6039, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_24 :
    pcp017_odBoxOk 3
      ⟨6039, 6103, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_25 :
    pcp017_odBoxOk 3
      ⟨6103, 6167, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_26 :
    pcp017_odBoxOk 3
      ⟨6167, 6231, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_27 :
    pcp017_odBoxOk 3
      ⟨6231, 6295, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_28 :
    pcp017_odBoxOk 3
      ⟨6295, 6359, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_29 :
    pcp017_odBoxOk 3
      ⟨6359, 6423, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_30 :
    pcp017_odBoxOk 3
      ⟨6423, 6551, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_31 :
    pcp017_odBoxOk 3
      ⟨6551, 6679, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_32 :
    pcp017_odBoxOk 3
      ⟨6679, 6807, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_33 :
    pcp017_odBoxOk 3
      ⟨6807, 6935, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_34 :
    pcp017_odBoxOk 3
      ⟨6935, 7063, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_35 :
    pcp017_odBoxOk 3
      ⟨7063, 7191, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_36 :
    pcp017_odBoxOk 3
      ⟨7191, 7319, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_37 :
    pcp017_odBoxOk 3
      ⟨7319, 7447, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_38 :
    pcp017_odBoxOk 3
      ⟨7447, 7575, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_39 :
    pcp017_odBoxOk 3
      ⟨7575, 7703, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_40 :
    pcp017_odBoxOk 3
      ⟨7703, 7831, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_41 :
    pcp017_odBoxOk 3
      ⟨7831, 7959, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_42 :
    pcp017_odBoxOk 3
      ⟨7959, 8087, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_43 :
    pcp017_odBoxOk 3
      ⟨8087, 8215, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_44 :
    pcp017_odBoxOk 3
      ⟨8215, 8471, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_45 :
    pcp017_odBoxOk 3
      ⟨8471, 8727, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_46 :
    pcp017_odBoxOk 3
      ⟨8727, 8983, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_47 :
    pcp017_odBoxOk 3
      ⟨8983, 9239, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_48 :
    pcp017_odBoxOk 3
      ⟨9239, 9495, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_49 :
    pcp017_odBoxOk 3
      ⟨9495, 9751, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_50 :
    pcp017_odBoxOk 3
      ⟨9751, 10007, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_51 :
    pcp017_odBoxOk 3
      ⟨10007, 10263, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_52 :
    pcp017_odBoxOk 3
      ⟨10263, 10519, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_53 :
    pcp017_odBoxOk 3
      ⟨10519, 10775, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_54 :
    pcp017_odBoxOk 3
      ⟨10775, 11031, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_55 :
    pcp017_odBoxOk 3
      ⟨11031, 11287, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_56 :
    pcp017_odBoxOk 3
      ⟨11287, 11543, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_57 :
    pcp017_odBoxOk 3
      ⟨11543, 11799, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_58 :
    pcp017_odBoxOk 3
      ⟨11799, 12055, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_59 :
    pcp017_odBoxOk 3
      ⟨12055, 12311, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_60 :
    pcp017_odBoxOk 3
      ⟨12311, 12567, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_61 :
    pcp017_odBoxOk 3
      ⟨12567, 12823, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_62 :
    pcp017_odBoxOk 3
      ⟨12823, 13079, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_63 :
    pcp017_odBoxOk 3
      ⟨13079, 13335, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_64 :
    pcp017_odBoxOk 3
      ⟨13335, 13591, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_65 :
    pcp017_odBoxOk 3
      ⟨13591, 13847, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_66 :
    pcp017_odBoxOk 3
      ⟨13847, 14103, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_67 :
    pcp017_odBoxOk 3
      ⟨14103, 14359, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_68 :
    pcp017_odBoxOk 3
      ⟨14359, 14615, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_69 :
    pcp017_odBoxOk 3
      ⟨14615, 14871, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_70 :
    pcp017_odBoxOk 3
      ⟨14871, 15383, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_71 :
    pcp017_odBoxOk 3
      ⟨15383, 15895, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_72 :
    pcp017_odBoxOk 3
      ⟨15895, 16407, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_73 :
    pcp017_odBoxOk 3
      ⟨16407, 16919, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_74 :
    pcp017_odBoxOk 3
      ⟨16919, 17431, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_75 :
    pcp017_odBoxOk 3
      ⟨17431, 17943, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_76 :
    pcp017_odBoxOk 3
      ⟨17943, 18455, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_77 :
    pcp017_odBoxOk 3
      ⟨18455, 18967, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_78 :
    pcp017_odBoxOk 3
      ⟨18967, 19479, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_79 :
    pcp017_odBoxOk 3
      ⟨19479, 19991, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_80 :
    pcp017_odBoxOk 3
      ⟨19991, 20503, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_81 :
    pcp017_odBoxOk 3
      ⟨20503, 21015, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_82 :
    pcp017_odBoxOk 3
      ⟨21015, 22039, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_83 :
    pcp017_odBoxOk 3
      ⟨22039, 23063, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_84 :
    pcp017_odBoxOk 3
      ⟨23063, 24087, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_85 :
    pcp017_odBoxOk 3
      ⟨24087, 25111, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_86 :
    pcp017_odBoxOk 3
      ⟨25111, 26135, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_87 :
    pcp017_odBoxOk 3
      ⟨26135, 27159, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_88 :
    pcp017_odBoxOk 3
      ⟨27159, 28183, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_89 :
    pcp017_odBoxOk 3
      ⟨28183, 29207, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_90 :
    pcp017_odBoxOk 3
      ⟨29207, 30231, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_91 :
    pcp017_odBoxOk 3
      ⟨30231, 31255, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_92 :
    pcp017_odBoxOk 3
      ⟨31255, 33303, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_93 :
    pcp017_odBoxOk 3
      ⟨33303, 35351, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_94 :
    pcp017_odBoxOk 3
      ⟨35351, 37399, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_95 :
    pcp017_odBoxOk 3
      ⟨37399, 39447, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_96 :
    pcp017_odBoxOk 3
      ⟨39447, 41495, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_97 :
    pcp017_odBoxOk 3
      ⟨41495, 43543, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_98 :
    pcp017_odBoxOk 3
      ⟨43543, 45591, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od3_s1_99 :
    pcp017_odBoxOk 3
      ⟨45591, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp017_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5313, 5315, 1024, 49, 17, 1, false⟩, ⟨5315, 5319, 1024, 49, 15, 1, false⟩,
   ⟨5319, 5327, 1024, 43, 15, 1, false⟩, ⟨5327, 5335, 1024, 43, 14, 1, false⟩,
   ⟨5335, 5351, 1024, 43, 15, 1, false⟩, ⟨5351, 5367, 1024, 43, 13, 1, false⟩,
   ⟨5367, 5383, 1024, 43, 13, 1, false⟩, ⟨5383, 5399, 1024, 43, 12, 1, false⟩,
   ⟨5399, 5415, 1024, 43, 12, 1, false⟩, ⟨5415, 5431, 1024, 43, 12, 1, false⟩,
   ⟨5431, 5463, 1024, 43, 14, 1, false⟩, ⟨5463, 5495, 1024, 43, 12, 1, false⟩,
   ⟨5495, 5527, 1024, 43, 12, 1, false⟩, ⟨5527, 5559, 1024, 43, 11, 1, false⟩,
   ⟨5559, 5591, 1024, 43, 11, 1, false⟩, ⟨5591, 5623, 1024, 43, 11, 1, false⟩,
   ⟨5623, 5655, 1024, 43, 11, 1, false⟩, ⟨5655, 5687, 1024, 43, 10, 1, false⟩,
   ⟨5687, 5719, 1024, 43, 10, 1, false⟩, ⟨5719, 5783, 1024, 43, 13, 1, false⟩,
   ⟨5783, 5847, 1024, 43, 11, 1, false⟩, ⟨5847, 5911, 1024, 43, 10, 1, false⟩,
   ⟨5911, 5975, 1024, 43, 10, 1, false⟩, ⟨5975, 6039, 1024, 43, 10, 1, false⟩,
   ⟨6039, 6103, 1024, 43, 9, 1, false⟩, ⟨6103, 6167, 1024, 43, 9, 1, false⟩,
   ⟨6167, 6231, 1024, 42, 9, 1, false⟩, ⟨6231, 6295, 1024, 42, 9, 1, false⟩,
   ⟨6295, 6359, 1024, 42, 8, 1, false⟩, ⟨6359, 6423, 1024, 42, 8, 1, false⟩,
   ⟨6423, 6551, 1024, 42, 11, 1, false⟩, ⟨6551, 6679, 1024, 42, 9, 1, false⟩,
   ⟨6679, 6807, 1024, 42, 9, 1, false⟩, ⟨6807, 6935, 1024, 42, 8, 1, false⟩,
   ⟨6935, 7063, 1024, 42, 8, 1, false⟩, ⟨7063, 7191, 1024, 42, 8, 1, false⟩,
   ⟨7191, 7319, 1024, 41, 8, 1, false⟩, ⟨7319, 7447, 1024, 41, 7, 1, false⟩,
   ⟨7447, 7575, 1024, 41, 7, 1, false⟩, ⟨7575, 7703, 1024, 41, 7, 1, false⟩,
   ⟨7703, 7831, 1024, 41, 7, 1, false⟩, ⟨7831, 7959, 1024, 41, 7, 1, false⟩,
   ⟨7959, 8087, 1024, 41, 7, 1, false⟩, ⟨8087, 8215, 1024, 41, 6, 1, false⟩,
   ⟨8215, 8471, 1024, 40, 9, 1, false⟩, ⟨8471, 8727, 1024, 40, 8, 1, false⟩,
   ⟨8727, 8983, 1024, 40, 8, 1, false⟩, ⟨8983, 9239, 1024, 40, 7, 1, false⟩,
   ⟨9239, 9495, 1024, 39, 7, 1, false⟩, ⟨9495, 9751, 1024, 39, 7, 1, false⟩,
   ⟨9751, 10007, 1024, 39, 7, 1, false⟩, ⟨10007, 10263, 1024, 39, 7, 1, false⟩,
   ⟨10263, 10519, 1024, 38, 7, 1, false⟩, ⟨10519, 10775, 1024, 38, 6, 1, false⟩,
   ⟨10775, 11031, 1024, 38, 6, 1, false⟩, ⟨11031, 11287, 1024, 38, 6, 1, false⟩,
   ⟨11287, 11543, 1024, 37, 6, 1, false⟩, ⟨11543, 11799, 1024, 37, 6, 1, false⟩,
   ⟨11799, 12055, 1024, 37, 6, 1, false⟩, ⟨12055, 12311, 1024, 37, 6, 1, false⟩]
def pcp017_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨12311, 12567, 1024, 36, 6, 1, false⟩, ⟨12567, 12823, 1024, 36, 6, 1, false⟩,
   ⟨12823, 13079, 1024, 36, 6, 1, false⟩, ⟨13079, 13335, 1024, 36, 6, 1, false⟩,
   ⟨13335, 13591, 1024, 35, 6, 1, false⟩, ⟨13591, 13847, 1024, 35, 5, 1, false⟩,
   ⟨13847, 14103, 1024, 35, 5, 1, false⟩, ⟨14103, 14359, 1024, 35, 5, 1, false⟩,
   ⟨14359, 14615, 1024, 34, 5, 1, false⟩, ⟨14615, 14871, 1024, 34, 5, 1, false⟩,
   ⟨14871, 15383, 1024, 34, 9, 1, false⟩, ⟨15383, 15895, 1024, 33, 7, 1, false⟩,
   ⟨15895, 16407, 1024, 33, 6, 1, false⟩, ⟨16407, 16919, 1024, 32, 6, 1, false⟩,
   ⟨16919, 17431, 1024, 32, 6, 1, false⟩, ⟨17431, 17943, 1024, 31, 5, 1, false⟩,
   ⟨17943, 18455, 1024, 31, 7, 0, false⟩, ⟨18455, 18967, 1024, 30, 6, 0, false⟩,
   ⟨18967, 19479, 1024, 30, 5, 0, false⟩, ⟨19479, 19991, 1024, 29, 5, 0, false⟩,
   ⟨19991, 20503, 1024, 29, 5, 0, false⟩, ⟨20503, 21015, 1024, 28, 5, 0, false⟩,
   ⟨21015, 22039, 1024, 28, 6, 1, false⟩, ⟨22039, 23063, 1024, 27, 6, 0, false⟩,
   ⟨23063, 24087, 1024, 26, 6, 0, false⟩, ⟨24087, 25111, 1024, 25, 5, 0, false⟩,
   ⟨25111, 26135, 1024, 24, 5, 0, false⟩, ⟨26135, 27159, 1024, 23, 5, 0, false⟩,
   ⟨27159, 28183, 1024, 22, 4, 0, false⟩, ⟨28183, 29207, 1024, 21, 4, 0, false⟩,
   ⟨29207, 30231, 1024, 20, 4, 0, false⟩, ⟨30231, 31255, 1024, 19, 4, 0, false⟩,
   ⟨31255, 33303, 1024, 18, 6, 0, false⟩, ⟨33303, 35351, 1024, 16, 6, 0, false⟩,
   ⟨35351, 37399, 1024, 14, 5, 0, false⟩, ⟨37399, 39447, 1024, 12, 5, 0, false⟩,
   ⟨39447, 41495, 1024, 10, 5, 0, false⟩, ⟨41495, 43543, 1024, 8, 4, 0, false⟩,
   ⟨43543, 45591, 1024, 6, 4, 0, false⟩, ⟨45591, 49152, 1024, 4, 4, 0, false⟩]
def pcp017_od3_s1_boxes : List OddFastBox :=
  pcp017_od3_s1_boxes_c0 ++ pcp017_od3_s1_boxes_c1
private theorem pcp017_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 3 48 1 49152 1024
      12311 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 3 48 1 49152 1024
      5313 1024 (pcp017_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_59 <|
  hr
private theorem pcp017_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 3 48 1 49152 1024
      12311 1024 pcp017_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od3_s1_99 <|
  checkOddSegFast_nil (by decide)
theorem pcp017_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 3 48 1 49152 1024
      5313 1024 pcp017_od3_s1_boxes = true :=
  pcp017_od3_s1_ok_s0 <|
  pcp017_od3_s1_ok_last

theorem pcp017_od3_s1 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 3
        5313 1024 49152 1024) :=
  pcp017_oddSeg 3 5313 1024 (by decide) 49152 1024 (by decide)
    pcp017_od3_s1_boxes rfl pcp017_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
