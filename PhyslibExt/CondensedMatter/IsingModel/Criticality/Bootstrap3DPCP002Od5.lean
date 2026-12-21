/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od5_s0_0 :
    pcp002_odBoxOk 5
      ⟨96, 97, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_1 :
    pcp002_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_2 :
    pcp002_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_3 :
    pcp002_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_4 :
    pcp002_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_5 :
    pcp002_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_6 :
    pcp002_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_7 :
    pcp002_odBoxOk 5
      ⟨202, 203, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_8 :
    pcp002_odBoxOk 5
      ⟨203, 204, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_9 :
    pcp002_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_10 :
    pcp002_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_11 :
    pcp002_odBoxOk 5
      ⟨410, 411, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_12 :
    pcp002_odBoxOk 5
      ⟨411, 412, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_13 :
    pcp002_odBoxOk 5
      ⟨412, 413, 64, 42, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_14 :
    pcp002_odBoxOk 5
      ⟨826, 827, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_15 :
    pcp002_odBoxOk 5
      ⟨827, 828, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_16 :
    pcp002_odBoxOk 5
      ⟨828, 829, 128, 42, 18, 5, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_17 :
    pcp002_odBoxOk 5
      ⟨3316, 3317, 512, 48, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od5_s0_18 :
    pcp002_odBoxOk 5
      ⟨6634, 6635, 1024, 48, 16, 4, true⟩ = true := by
  decide +kernel
def pcp002_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 11, 1, true⟩, ⟨97, 98, 16, 42, 11, 1, true⟩, ⟨98, 99, 16, 42, 12, 1, true⟩,
   ⟨198, 199, 32, 42, 11, 1, true⟩, ⟨199, 200, 32, 42, 12, 1, true⟩,
   ⟨200, 201, 32, 42, 12, 1, true⟩, ⟨201, 202, 32, 42, 12, 1, true⟩,
   ⟨202, 203, 32, 42, 13, 1, true⟩, ⟨203, 204, 32, 42, 15, 1, true⟩,
   ⟨408, 409, 64, 42, 13, 1, true⟩, ⟨409, 410, 64, 42, 13, 1, true⟩,
   ⟨410, 411, 64, 42, 14, 1, true⟩, ⟨411, 412, 64, 42, 15, 1, true⟩,
   ⟨412, 413, 64, 42, 15, 4, true⟩, ⟨826, 827, 128, 42, 16, 1, true⟩,
   ⟨827, 828, 128, 42, 14, 4, true⟩, ⟨828, 829, 128, 42, 18, 5, true⟩,
   ⟨3316, 3317, 512, 48, 16, 4, true⟩, ⟨6634, 6635, 1024, 48, 16, 4, true⟩]
theorem pcp002_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 5 48 1 6635 1024 96 16 pcp002_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od5_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 5
        96 16 6635 1024) :=
  pcp002_oddSeg 5 96 16 (by decide) 6635 1024 (by decide)
    pcp002_od5_s0_boxes rfl pcp002_od5_s0_ok

theorem pcp002_od5_s1_0 :
    pcp002_odBoxOk 5
      ⟨7243, 7245, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_1 :
    pcp002_odBoxOk 5
      ⟨7245, 7249, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_2 :
    pcp002_odBoxOk 5
      ⟨7249, 7257, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_3 :
    pcp002_odBoxOk 5
      ⟨7257, 7265, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_4 :
    pcp002_odBoxOk 5
      ⟨7265, 7273, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_5 :
    pcp002_odBoxOk 5
      ⟨7273, 7281, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_6 :
    pcp002_odBoxOk 5
      ⟨7281, 7297, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_7 :
    pcp002_odBoxOk 5
      ⟨7297, 7313, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_8 :
    pcp002_odBoxOk 5
      ⟨7313, 7329, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_9 :
    pcp002_odBoxOk 5
      ⟨7329, 7345, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_10 :
    pcp002_odBoxOk 5
      ⟨7345, 7361, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_11 :
    pcp002_odBoxOk 5
      ⟨7361, 7377, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_12 :
    pcp002_odBoxOk 5
      ⟨7377, 7393, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_13 :
    pcp002_odBoxOk 5
      ⟨7393, 7409, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_14 :
    pcp002_odBoxOk 5
      ⟨7409, 7441, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_15 :
    pcp002_odBoxOk 5
      ⟨7441, 7473, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_16 :
    pcp002_odBoxOk 5
      ⟨7473, 7505, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_17 :
    pcp002_odBoxOk 5
      ⟨7505, 7537, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_18 :
    pcp002_odBoxOk 5
      ⟨7537, 7569, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_19 :
    pcp002_odBoxOk 5
      ⟨7569, 7601, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_20 :
    pcp002_odBoxOk 5
      ⟨7601, 7633, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_21 :
    pcp002_odBoxOk 5
      ⟨7633, 7665, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_22 :
    pcp002_odBoxOk 5
      ⟨7665, 7697, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_23 :
    pcp002_odBoxOk 5
      ⟨7697, 7729, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_24 :
    pcp002_odBoxOk 5
      ⟨7729, 7793, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_25 :
    pcp002_odBoxOk 5
      ⟨7793, 7857, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_26 :
    pcp002_odBoxOk 5
      ⟨7857, 7921, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_27 :
    pcp002_odBoxOk 5
      ⟨7921, 7985, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_28 :
    pcp002_odBoxOk 5
      ⟨7985, 8049, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_29 :
    pcp002_odBoxOk 5
      ⟨8049, 8113, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_30 :
    pcp002_odBoxOk 5
      ⟨8113, 8177, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_31 :
    pcp002_odBoxOk 5
      ⟨8177, 8241, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_32 :
    pcp002_odBoxOk 5
      ⟨8241, 8305, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_33 :
    pcp002_odBoxOk 5
      ⟨8305, 8369, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_34 :
    pcp002_odBoxOk 5
      ⟨8369, 8433, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_35 :
    pcp002_odBoxOk 5
      ⟨8433, 8561, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_36 :
    pcp002_odBoxOk 5
      ⟨8561, 8689, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_37 :
    pcp002_odBoxOk 5
      ⟨8689, 8817, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_38 :
    pcp002_odBoxOk 5
      ⟨8817, 8945, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_39 :
    pcp002_odBoxOk 5
      ⟨8945, 9073, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_40 :
    pcp002_odBoxOk 5
      ⟨9073, 9201, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_41 :
    pcp002_odBoxOk 5
      ⟨9201, 9329, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_42 :
    pcp002_odBoxOk 5
      ⟨9329, 9457, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_43 :
    pcp002_odBoxOk 5
      ⟨9457, 9585, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_44 :
    pcp002_odBoxOk 5
      ⟨9585, 9713, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_45 :
    pcp002_odBoxOk 5
      ⟨9713, 9841, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_46 :
    pcp002_odBoxOk 5
      ⟨9841, 9969, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_47 :
    pcp002_odBoxOk 5
      ⟨9969, 10097, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_48 :
    pcp002_odBoxOk 5
      ⟨10097, 10225, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_49 :
    pcp002_odBoxOk 5
      ⟨10225, 10353, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_50 :
    pcp002_odBoxOk 5
      ⟨10353, 10609, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_51 :
    pcp002_odBoxOk 5
      ⟨10609, 10865, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_52 :
    pcp002_odBoxOk 5
      ⟨10865, 11121, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_53 :
    pcp002_odBoxOk 5
      ⟨11121, 11377, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_54 :
    pcp002_odBoxOk 5
      ⟨11377, 11633, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_55 :
    pcp002_odBoxOk 5
      ⟨11633, 11889, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_56 :
    pcp002_odBoxOk 5
      ⟨11889, 12145, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_57 :
    pcp002_odBoxOk 5
      ⟨12145, 12401, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_58 :
    pcp002_odBoxOk 5
      ⟨12401, 12657, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_59 :
    pcp002_odBoxOk 5
      ⟨12657, 12913, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_60 :
    pcp002_odBoxOk 5
      ⟨12913, 13169, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_61 :
    pcp002_odBoxOk 5
      ⟨13169, 13425, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_62 :
    pcp002_odBoxOk 5
      ⟨13425, 13681, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_63 :
    pcp002_odBoxOk 5
      ⟨13681, 13937, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_64 :
    pcp002_odBoxOk 5
      ⟨13937, 14193, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_65 :
    pcp002_odBoxOk 5
      ⟨14193, 14449, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_66 :
    pcp002_odBoxOk 5
      ⟨14449, 14705, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_67 :
    pcp002_odBoxOk 5
      ⟨14705, 14961, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_68 :
    pcp002_odBoxOk 5
      ⟨14961, 15217, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_69 :
    pcp002_odBoxOk 5
      ⟨15217, 15729, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_70 :
    pcp002_odBoxOk 5
      ⟨15729, 16241, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_71 :
    pcp002_odBoxOk 5
      ⟨16241, 16753, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_72 :
    pcp002_odBoxOk 5
      ⟨16753, 17265, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_73 :
    pcp002_odBoxOk 5
      ⟨17265, 17777, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_74 :
    pcp002_odBoxOk 5
      ⟨17777, 18289, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_75 :
    pcp002_odBoxOk 5
      ⟨18289, 18801, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_76 :
    pcp002_odBoxOk 5
      ⟨18801, 19313, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_77 :
    pcp002_odBoxOk 5
      ⟨19313, 19825, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_78 :
    pcp002_odBoxOk 5
      ⟨19825, 20337, 1024, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_79 :
    pcp002_odBoxOk 5
      ⟨20337, 20849, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_80 :
    pcp002_odBoxOk 5
      ⟨20849, 21361, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_81 :
    pcp002_odBoxOk 5
      ⟨21361, 21873, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_82 :
    pcp002_odBoxOk 5
      ⟨21873, 22385, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_83 :
    pcp002_odBoxOk 5
      ⟨22385, 22897, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_84 :
    pcp002_odBoxOk 5
      ⟨22897, 23409, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_85 :
    pcp002_odBoxOk 5
      ⟨23409, 24433, 1024, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_86 :
    pcp002_odBoxOk 5
      ⟨24433, 25457, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_87 :
    pcp002_odBoxOk 5
      ⟨25457, 26481, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_88 :
    pcp002_odBoxOk 5
      ⟨26481, 27505, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_89 :
    pcp002_odBoxOk 5
      ⟨27505, 28529, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_90 :
    pcp002_odBoxOk 5
      ⟨28529, 29553, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_91 :
    pcp002_odBoxOk 5
      ⟨29553, 30577, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_92 :
    pcp002_odBoxOk 5
      ⟨30577, 31601, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_93 :
    pcp002_odBoxOk 5
      ⟨31601, 32625, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_94 :
    pcp002_odBoxOk 5
      ⟨32625, 33649, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_95 :
    pcp002_odBoxOk 5
      ⟨33649, 34673, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_96 :
    pcp002_odBoxOk 5
      ⟨34673, 35697, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_97 :
    pcp002_odBoxOk 5
      ⟨35697, 36721, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_98 :
    pcp002_odBoxOk 5
      ⟨36721, 37745, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_99 :
    pcp002_odBoxOk 5
      ⟨37745, 39793, 1024, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_100 :
    pcp002_odBoxOk 5
      ⟨39793, 41841, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_101 :
    pcp002_odBoxOk 5
      ⟨41841, 43889, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_102 :
    pcp002_odBoxOk 5
      ⟨43889, 45937, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_103 :
    pcp002_odBoxOk 5
      ⟨91874, 95089, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od5_s1_104 :
    pcp002_odBoxOk 5
      ⟨95089, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7243, 7245, 1024, 47, 14, 1, false⟩, ⟨7245, 7249, 1024, 47, 14, 1, false⟩,
   ⟨7249, 7257, 1024, 41, 15, 1, false⟩, ⟨7257, 7265, 1024, 41, 14, 1, false⟩,
   ⟨7265, 7273, 1024, 41, 14, 1, false⟩, ⟨7273, 7281, 1024, 41, 13, 1, false⟩,
   ⟨7281, 7297, 1024, 41, 15, 1, false⟩, ⟨7297, 7313, 1024, 41, 14, 1, false⟩,
   ⟨7313, 7329, 1024, 41, 13, 1, false⟩, ⟨7329, 7345, 1024, 41, 13, 1, false⟩,
   ⟨7345, 7361, 1024, 41, 12, 1, false⟩, ⟨7361, 7377, 1024, 41, 12, 1, false⟩,
   ⟨7377, 7393, 1024, 41, 12, 1, false⟩, ⟨7393, 7409, 1024, 41, 12, 1, false⟩,
   ⟨7409, 7441, 1024, 41, 14, 1, false⟩, ⟨7441, 7473, 1024, 41, 12, 1, false⟩,
   ⟨7473, 7505, 1024, 41, 12, 1, false⟩, ⟨7505, 7537, 1024, 41, 12, 1, false⟩,
   ⟨7537, 7569, 1024, 41, 11, 1, false⟩, ⟨7569, 7601, 1024, 41, 11, 1, false⟩,
   ⟨7601, 7633, 1024, 41, 11, 1, false⟩, ⟨7633, 7665, 1024, 41, 10, 1, false⟩,
   ⟨7665, 7697, 1024, 41, 10, 1, false⟩, ⟨7697, 7729, 1024, 41, 10, 1, false⟩,
   ⟨7729, 7793, 1024, 41, 13, 1, false⟩, ⟨7793, 7857, 1024, 41, 11, 1, false⟩,
   ⟨7857, 7921, 1024, 41, 10, 1, false⟩, ⟨7921, 7985, 1024, 41, 10, 1, false⟩,
   ⟨7985, 8049, 1024, 41, 10, 1, false⟩, ⟨8049, 8113, 1024, 41, 9, 1, false⟩,
   ⟨8113, 8177, 1024, 41, 9, 1, false⟩, ⟨8177, 8241, 1024, 41, 9, 1, false⟩,
   ⟨8241, 8305, 1024, 40, 9, 1, false⟩, ⟨8305, 8369, 1024, 40, 8, 1, false⟩,
   ⟨8369, 8433, 1024, 40, 8, 1, false⟩, ⟨8433, 8561, 1024, 40, 12, 1, false⟩,
   ⟨8561, 8689, 1024, 40, 10, 1, false⟩, ⟨8689, 8817, 1024, 40, 9, 1, false⟩,
   ⟨8817, 8945, 1024, 40, 8, 1, false⟩, ⟨8945, 9073, 1024, 40, 8, 1, false⟩,
   ⟨9073, 9201, 1024, 40, 8, 1, false⟩, ⟨9201, 9329, 1024, 40, 7, 1, false⟩,
   ⟨9329, 9457, 1024, 39, 7, 1, false⟩, ⟨9457, 9585, 1024, 39, 7, 1, false⟩,
   ⟨9585, 9713, 1024, 39, 7, 1, false⟩, ⟨9713, 9841, 1024, 39, 7, 1, false⟩,
   ⟨9841, 9969, 1024, 39, 7, 1, false⟩, ⟨9969, 10097, 1024, 39, 7, 1, false⟩,
   ⟨10097, 10225, 1024, 39, 6, 1, false⟩, ⟨10225, 10353, 1024, 39, 6, 1, false⟩,
   ⟨10353, 10609, 1024, 38, 9, 1, false⟩, ⟨10609, 10865, 1024, 38, 8, 1, false⟩,
   ⟨10865, 11121, 1024, 38, 7, 1, false⟩, ⟨11121, 11377, 1024, 38, 7, 1, false⟩,
   ⟨11377, 11633, 1024, 37, 7, 1, false⟩, ⟨11633, 11889, 1024, 37, 7, 1, false⟩,
   ⟨11889, 12145, 1024, 37, 6, 1, false⟩, ⟨12145, 12401, 1024, 37, 6, 1, false⟩,
   ⟨12401, 12657, 1024, 36, 6, 1, false⟩, ⟨12657, 12913, 1024, 36, 6, 1, false⟩]
def pcp002_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨12913, 13169, 1024, 36, 6, 1, false⟩, ⟨13169, 13425, 1024, 36, 6, 1, false⟩,
   ⟨13425, 13681, 1024, 35, 5, 1, false⟩, ⟨13681, 13937, 1024, 35, 5, 1, false⟩,
   ⟨13937, 14193, 1024, 35, 5, 1, false⟩, ⟨14193, 14449, 1024, 35, 5, 1, false⟩,
   ⟨14449, 14705, 1024, 34, 5, 1, false⟩, ⟨14705, 14961, 1024, 34, 5, 1, false⟩,
   ⟨14961, 15217, 1024, 34, 5, 1, false⟩, ⟨15217, 15729, 1024, 34, 8, 1, false⟩,
   ⟨15729, 16241, 1024, 33, 7, 1, false⟩, ⟨16241, 16753, 1024, 33, 6, 1, false⟩,
   ⟨16753, 17265, 1024, 32, 6, 1, false⟩, ⟨17265, 17777, 1024, 32, 6, 1, false⟩,
   ⟨17777, 18289, 1024, 31, 6, 1, false⟩, ⟨18289, 18801, 1024, 31, 5, 1, false⟩,
   ⟨18801, 19313, 1024, 30, 5, 1, false⟩, ⟨19313, 19825, 1024, 30, 5, 1, false⟩,
   ⟨19825, 20337, 1024, 29, 7, 0, false⟩, ⟨20337, 20849, 1024, 29, 6, 0, false⟩,
   ⟨20849, 21361, 1024, 28, 6, 0, false⟩, ⟨21361, 21873, 1024, 28, 5, 0, false⟩,
   ⟨21873, 22385, 1024, 27, 5, 0, false⟩, ⟨22385, 22897, 1024, 27, 5, 0, false⟩,
   ⟨22897, 23409, 1024, 26, 5, 0, false⟩, ⟨23409, 24433, 1024, 26, 7, 1, false⟩,
   ⟨24433, 25457, 1024, 25, 6, 1, false⟩, ⟨25457, 26481, 1024, 24, 6, 0, false⟩,
   ⟨26481, 27505, 1024, 23, 6, 0, false⟩, ⟨27505, 28529, 1024, 22, 6, 0, false⟩,
   ⟨28529, 29553, 1024, 21, 5, 0, false⟩, ⟨29553, 30577, 1024, 20, 5, 0, false⟩,
   ⟨30577, 31601, 1024, 19, 5, 0, false⟩, ⟨31601, 32625, 1024, 18, 5, 0, false⟩,
   ⟨32625, 33649, 1024, 17, 5, 0, false⟩, ⟨33649, 34673, 1024, 16, 5, 0, false⟩,
   ⟨34673, 35697, 1024, 15, 5, 0, false⟩, ⟨35697, 36721, 1024, 14, 4, 0, false⟩,
   ⟨36721, 37745, 1024, 13, 4, 0, false⟩, ⟨37745, 39793, 1024, 12, 8, 0, false⟩,
   ⟨39793, 41841, 1024, 10, 6, 0, false⟩, ⟨41841, 43889, 1024, 8, 6, 0, false⟩,
   ⟨43889, 45937, 1024, 6, 5, 0, false⟩, ⟨91874, 95089, 2048, 4, 4, 0, false⟩,
   ⟨95089, 98304, 2048, 2, 2, 0, false⟩]
def pcp002_od5_s1_boxes : List OddFastBox :=
  pcp002_od5_s1_boxes_c0 ++ pcp002_od5_s1_boxes_c1
private theorem pcp002_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 5 48 1 98304 2048
      12913 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 5 48 1 98304 2048
      7243 1024 (pcp002_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_59 <|
  hr
private theorem pcp002_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 5 48 1 98304 2048
      12913 1024 pcp002_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od5_s1_104 <|
  checkOddSegFast_nil (by decide)
theorem pcp002_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 5 48 1 98304 2048
      7243 1024 pcp002_od5_s1_boxes = true :=
  pcp002_od5_s1_ok_s0 <|
  pcp002_od5_s1_ok_last

theorem pcp002_od5_s1 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 5
        7243 1024 98304 2048) :=
  pcp002_oddSeg 5 7243 1024 (by decide) 98304 2048 (by decide)
    pcp002_od5_s1_boxes rfl pcp002_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
