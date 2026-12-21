/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP044Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[537/400,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp044_od5_s0_0 :
    pcp044_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od5_s0_1 :
    pcp044_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od5_s0_2 :
    pcp044_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od5_s0_3 :
    pcp044_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od5_s0_4 :
    pcp044_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od5_s0_5 :
    pcp044_odBoxOk 5
      ⟨199, 200, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od5_s0_6 :
    pcp044_odBoxOk 5
      ⟨400, 401, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od5_s0_7 :
    pcp044_odBoxOk 5
      ⟨401, 402, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od5_s0_8 :
    pcp044_odBoxOk 5
      ⟨804, 805, 128, 42, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp044_od5_s0_9 :
    pcp044_odBoxOk 5
      ⟨6440, 6441, 1024, 48, 17, 4, true⟩ = true := by
  decide +kernel
def pcp044_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨199, 200, 32, 42, 13, 1, true⟩, ⟨400, 401, 64, 42, 12, 1, true⟩,
   ⟨401, 402, 64, 42, 14, 1, true⟩, ⟨804, 805, 128, 42, 15, 4, true⟩,
   ⟨6440, 6441, 1024, 48, 17, 4, true⟩]
theorem pcp044_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 5 48 1 6441 1024 96 16 pcp044_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od5_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 5
        96 16 6441 1024) :=
  pcp044_oddSeg 5 96 16 (by decide) 6441 1024 (by decide)
    pcp044_od5_s0_boxes rfl pcp044_od5_s0_ok

theorem pcp044_od5_s1_0 :
    pcp044_odBoxOk 5
      ⟨7641, 7643, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_1 :
    pcp044_odBoxOk 5
      ⟨7643, 7647, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_2 :
    pcp044_odBoxOk 5
      ⟨7647, 7655, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_3 :
    pcp044_odBoxOk 5
      ⟨7655, 7671, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_4 :
    pcp044_odBoxOk 5
      ⟨7671, 7687, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_5 :
    pcp044_odBoxOk 5
      ⟨7687, 7703, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_6 :
    pcp044_odBoxOk 5
      ⟨7703, 7735, 1024, 41, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_7 :
    pcp044_odBoxOk 5
      ⟨7735, 7767, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_8 :
    pcp044_odBoxOk 5
      ⟨7767, 7799, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_9 :
    pcp044_odBoxOk 5
      ⟨7799, 7831, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_10 :
    pcp044_odBoxOk 5
      ⟨7831, 7863, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_11 :
    pcp044_odBoxOk 5
      ⟨7863, 7895, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_12 :
    pcp044_odBoxOk 5
      ⟨7895, 7927, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_13 :
    pcp044_odBoxOk 5
      ⟨7927, 7959, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_14 :
    pcp044_odBoxOk 5
      ⟨7959, 7991, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_15 :
    pcp044_odBoxOk 5
      ⟨7991, 8023, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_16 :
    pcp044_odBoxOk 5
      ⟨8023, 8087, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_17 :
    pcp044_odBoxOk 5
      ⟨8087, 8151, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_18 :
    pcp044_odBoxOk 5
      ⟨8151, 8215, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_19 :
    pcp044_odBoxOk 5
      ⟨8215, 8279, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_20 :
    pcp044_odBoxOk 5
      ⟨8279, 8343, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_21 :
    pcp044_odBoxOk 5
      ⟨8343, 8407, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_22 :
    pcp044_odBoxOk 5
      ⟨8407, 8471, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_23 :
    pcp044_odBoxOk 5
      ⟨8471, 8535, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_24 :
    pcp044_odBoxOk 5
      ⟨8535, 8599, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_25 :
    pcp044_odBoxOk 5
      ⟨8599, 8663, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_26 :
    pcp044_odBoxOk 5
      ⟨8663, 8727, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_27 :
    pcp044_odBoxOk 5
      ⟨8727, 8791, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_28 :
    pcp044_odBoxOk 5
      ⟨8791, 8855, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_29 :
    pcp044_odBoxOk 5
      ⟨8855, 8919, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_30 :
    pcp044_odBoxOk 5
      ⟨8919, 8983, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_31 :
    pcp044_odBoxOk 5
      ⟨8983, 9111, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_32 :
    pcp044_odBoxOk 5
      ⟨9111, 9239, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_33 :
    pcp044_odBoxOk 5
      ⟨9239, 9367, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_34 :
    pcp044_odBoxOk 5
      ⟨9367, 9495, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_35 :
    pcp044_odBoxOk 5
      ⟨9495, 9623, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_36 :
    pcp044_odBoxOk 5
      ⟨9623, 9751, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_37 :
    pcp044_odBoxOk 5
      ⟨9751, 9879, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_38 :
    pcp044_odBoxOk 5
      ⟨9879, 10007, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_39 :
    pcp044_odBoxOk 5
      ⟨10007, 10135, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_40 :
    pcp044_odBoxOk 5
      ⟨10135, 10263, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_41 :
    pcp044_odBoxOk 5
      ⟨10263, 10391, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_42 :
    pcp044_odBoxOk 5
      ⟨10391, 10519, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_43 :
    pcp044_odBoxOk 5
      ⟨10519, 10647, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_44 :
    pcp044_odBoxOk 5
      ⟨10647, 10775, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_45 :
    pcp044_odBoxOk 5
      ⟨10775, 10903, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_46 :
    pcp044_odBoxOk 5
      ⟨10903, 11031, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_47 :
    pcp044_odBoxOk 5
      ⟨11031, 11287, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_48 :
    pcp044_odBoxOk 5
      ⟨11287, 11543, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_49 :
    pcp044_odBoxOk 5
      ⟨11543, 11799, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_50 :
    pcp044_odBoxOk 5
      ⟨11799, 12055, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_51 :
    pcp044_odBoxOk 5
      ⟨12055, 12311, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_52 :
    pcp044_odBoxOk 5
      ⟨12311, 12567, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_53 :
    pcp044_odBoxOk 5
      ⟨12567, 12823, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_54 :
    pcp044_odBoxOk 5
      ⟨12823, 13079, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_55 :
    pcp044_odBoxOk 5
      ⟨13079, 13335, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_56 :
    pcp044_odBoxOk 5
      ⟨13335, 13591, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_57 :
    pcp044_odBoxOk 5
      ⟨13591, 13847, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_58 :
    pcp044_odBoxOk 5
      ⟨13847, 14103, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_59 :
    pcp044_odBoxOk 5
      ⟨14103, 14359, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_60 :
    pcp044_odBoxOk 5
      ⟨14359, 14871, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_61 :
    pcp044_odBoxOk 5
      ⟨14871, 15383, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_62 :
    pcp044_odBoxOk 5
      ⟨15383, 15895, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_63 :
    pcp044_odBoxOk 5
      ⟨15895, 16407, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_64 :
    pcp044_odBoxOk 5
      ⟨16407, 16919, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_65 :
    pcp044_odBoxOk 5
      ⟨16919, 17431, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_66 :
    pcp044_odBoxOk 5
      ⟨17431, 17943, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_67 :
    pcp044_odBoxOk 5
      ⟨17943, 18455, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_68 :
    pcp044_odBoxOk 5
      ⟨18455, 18967, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_69 :
    pcp044_odBoxOk 5
      ⟨18967, 19479, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_70 :
    pcp044_odBoxOk 5
      ⟨19479, 20503, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_71 :
    pcp044_odBoxOk 5
      ⟨20503, 21527, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_72 :
    pcp044_odBoxOk 5
      ⟨21527, 22551, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_73 :
    pcp044_odBoxOk 5
      ⟨22551, 23575, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_74 :
    pcp044_odBoxOk 5
      ⟨23575, 24599, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_75 :
    pcp044_odBoxOk 5
      ⟨24599, 25623, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_76 :
    pcp044_odBoxOk 5
      ⟨25623, 26647, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_77 :
    pcp044_odBoxOk 5
      ⟨26647, 27671, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_78 :
    pcp044_odBoxOk 5
      ⟨27671, 28695, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_79 :
    pcp044_odBoxOk 5
      ⟨28695, 29719, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_80 :
    pcp044_odBoxOk 5
      ⟨29719, 31767, 1024, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_81 :
    pcp044_odBoxOk 5
      ⟨31767, 33815, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_82 :
    pcp044_odBoxOk 5
      ⟨33815, 35863, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_83 :
    pcp044_odBoxOk 5
      ⟨35863, 37911, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_84 :
    pcp044_odBoxOk 5
      ⟨37911, 39959, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_85 :
    pcp044_odBoxOk 5
      ⟨39959, 42007, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_86 :
    pcp044_odBoxOk 5
      ⟨42007, 44055, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_87 :
    pcp044_odBoxOk 5
      ⟨44055, 46103, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od5_s1_88 :
    pcp044_odBoxOk 5
      ⟨46103, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp044_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7641, 7643, 1024, 47, 14, 1, false⟩, ⟨7643, 7647, 1024, 47, 13, 1, false⟩,
   ⟨7647, 7655, 1024, 41, 13, 1, false⟩, ⟨7655, 7671, 1024, 41, 14, 1, false⟩,
   ⟨7671, 7687, 1024, 41, 12, 1, false⟩, ⟨7687, 7703, 1024, 41, 12, 1, false⟩,
   ⟨7703, 7735, 1024, 41, 14, 2, false⟩, ⟨7735, 7767, 1024, 41, 12, 1, false⟩,
   ⟨7767, 7799, 1024, 41, 11, 1, false⟩, ⟨7799, 7831, 1024, 41, 11, 1, false⟩,
   ⟨7831, 7863, 1024, 41, 10, 1, false⟩, ⟨7863, 7895, 1024, 41, 10, 1, false⟩,
   ⟨7895, 7927, 1024, 41, 10, 1, false⟩, ⟨7927, 7959, 1024, 41, 10, 1, false⟩,
   ⟨7959, 7991, 1024, 41, 10, 1, false⟩, ⟨7991, 8023, 1024, 41, 9, 1, false⟩,
   ⟨8023, 8087, 1024, 41, 12, 1, false⟩, ⟨8087, 8151, 1024, 41, 11, 1, false⟩,
   ⟨8151, 8215, 1024, 41, 10, 1, false⟩, ⟨8215, 8279, 1024, 40, 10, 1, false⟩,
   ⟨8279, 8343, 1024, 40, 9, 1, false⟩, ⟨8343, 8407, 1024, 40, 9, 1, false⟩,
   ⟨8407, 8471, 1024, 40, 9, 1, false⟩, ⟨8471, 8535, 1024, 40, 9, 1, false⟩,
   ⟨8535, 8599, 1024, 40, 8, 1, false⟩, ⟨8599, 8663, 1024, 40, 8, 1, false⟩,
   ⟨8663, 8727, 1024, 40, 8, 1, false⟩, ⟨8727, 8791, 1024, 40, 8, 1, false⟩,
   ⟨8791, 8855, 1024, 40, 8, 1, false⟩, ⟨8855, 8919, 1024, 40, 8, 1, false⟩,
   ⟨8919, 8983, 1024, 40, 8, 1, false⟩, ⟨8983, 9111, 1024, 40, 11, 1, false⟩,
   ⟨9111, 9239, 1024, 40, 9, 1, false⟩, ⟨9239, 9367, 1024, 39, 9, 1, false⟩,
   ⟨9367, 9495, 1024, 39, 8, 1, false⟩, ⟨9495, 9623, 1024, 39, 8, 1, false⟩,
   ⟨9623, 9751, 1024, 39, 8, 1, false⟩, ⟨9751, 9879, 1024, 39, 8, 1, false⟩,
   ⟨9879, 10007, 1024, 39, 8, 1, false⟩, ⟨10007, 10135, 1024, 39, 7, 1, false⟩,
   ⟨10135, 10263, 1024, 39, 7, 1, false⟩, ⟨10263, 10391, 1024, 38, 7, 1, false⟩,
   ⟨10391, 10519, 1024, 38, 7, 1, false⟩, ⟨10519, 10647, 1024, 38, 7, 1, false⟩,
   ⟨10647, 10775, 1024, 38, 6, 1, false⟩, ⟨10775, 10903, 1024, 38, 6, 1, false⟩,
   ⟨10903, 11031, 1024, 38, 6, 1, false⟩, ⟨11031, 11287, 1024, 38, 10, 1, false⟩,
   ⟨11287, 11543, 1024, 37, 8, 1, false⟩, ⟨11543, 11799, 1024, 37, 7, 1, false⟩,
   ⟨11799, 12055, 1024, 37, 7, 1, false⟩, ⟨12055, 12311, 1024, 37, 7, 1, false⟩,
   ⟨12311, 12567, 1024, 36, 6, 1, false⟩, ⟨12567, 12823, 1024, 36, 6, 1, false⟩,
   ⟨12823, 13079, 1024, 36, 6, 1, false⟩, ⟨13079, 13335, 1024, 36, 6, 1, false⟩,
   ⟨13335, 13591, 1024, 35, 6, 1, false⟩, ⟨13591, 13847, 1024, 35, 6, 1, false⟩,
   ⟨13847, 14103, 1024, 35, 5, 1, false⟩, ⟨14103, 14359, 1024, 35, 5, 1, false⟩]
def pcp044_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨14359, 14871, 1024, 34, 8, 1, false⟩, ⟨14871, 15383, 1024, 34, 6, 1, false⟩,
   ⟨15383, 15895, 1024, 33, 6, 1, false⟩, ⟨15895, 16407, 1024, 33, 6, 1, false⟩,
   ⟨16407, 16919, 1024, 32, 6, 1, false⟩, ⟨16919, 17431, 1024, 32, 5, 1, false⟩,
   ⟨17431, 17943, 1024, 31, 5, 1, false⟩, ⟨17943, 18455, 1024, 31, 5, 1, false⟩,
   ⟨18455, 18967, 1024, 30, 5, 1, false⟩, ⟨18967, 19479, 1024, 30, 5, 1, false⟩,
   ⟨19479, 20503, 1024, 29, 8, 1, false⟩, ⟨20503, 21527, 1024, 28, 6, 1, false⟩,
   ⟨21527, 22551, 1024, 27, 6, 1, false⟩, ⟨22551, 23575, 1024, 26, 6, 0, false⟩,
   ⟨23575, 24599, 1024, 25, 6, 0, false⟩, ⟨24599, 25623, 1024, 24, 5, 0, false⟩,
   ⟨25623, 26647, 1024, 23, 5, 0, false⟩, ⟨26647, 27671, 1024, 22, 5, 0, false⟩,
   ⟨27671, 28695, 1024, 21, 4, 0, false⟩, ⟨28695, 29719, 1024, 20, 4, 0, false⟩,
   ⟨29719, 31767, 1024, 19, 7, 1, false⟩, ⟨31767, 33815, 1024, 17, 6, 0, false⟩,
   ⟨33815, 35863, 1024, 15, 6, 0, false⟩, ⟨35863, 37911, 1024, 13, 5, 0, false⟩,
   ⟨37911, 39959, 1024, 11, 5, 0, false⟩, ⟨39959, 42007, 1024, 9, 5, 0, false⟩,
   ⟨42007, 44055, 1024, 7, 4, 0, false⟩, ⟨44055, 46103, 1024, 5, 4, 0, false⟩,
   ⟨46103, 49152, 1024, 3, 3, 0, false⟩]
def pcp044_od5_s1_boxes : List OddFastBox :=
  pcp044_od5_s1_boxes_c0 ++ pcp044_od5_s1_boxes_c1
private theorem pcp044_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 5 48 1 49152 1024
      14359 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 5 48 1 49152 1024
      7641 1024 (pcp044_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_59 <|
  hr
private theorem pcp044_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 5 48 1 49152 1024
      14359 1024 pcp044_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od5_s1_88 <|
  checkOddSegFast_nil (by decide)
theorem pcp044_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 5 48 1 49152 1024
      7641 1024 pcp044_od5_s1_boxes = true :=
  pcp044_od5_s1_ok_s0 <|
  pcp044_od5_s1_ok_last

theorem pcp044_od5_s1 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 5
        7641 1024 49152 1024) :=
  pcp044_oddSeg 5 7641 1024 (by decide) 49152 1024 (by decide)
    pcp044_od5_s1_boxes rfl pcp044_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
