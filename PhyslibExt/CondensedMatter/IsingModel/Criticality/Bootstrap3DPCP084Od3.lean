/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP084Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[251/200,253/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp084_od3_s0_0 :
    pcp084_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp084_od3_s0_1 :
    pcp084_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp084_od3_s0_2 :
    pcp084_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp084_od3_s0_3 :
    pcp084_odBoxOk 3
      ⟨131, 132, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp084_od3_s0_4 :
    pcp084_odBoxOk 3
      ⟨132, 133, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp084_od3_s0_5 :
    pcp084_odBoxOk 3
      ⟨266, 267, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp084_od3_s0_6 :
    pcp084_odBoxOk 3
      ⟨534, 535, 128, 44, 18, 4, true⟩ = true := by
  decide +kernel
theorem pcp084_od3_s0_7 :
    pcp084_odBoxOk 3
      ⟨4280, 4281, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp084_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 15, 1, true⟩,
   ⟨132, 133, 32, 44, 14, 4, true⟩, ⟨266, 267, 64, 44, 14, 4, true⟩,
   ⟨534, 535, 128, 44, 18, 4, true⟩, ⟨4280, 4281, 1024, 50, 16, 5, true⟩]
theorem pcp084_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp084_pPos pcp084_pNeg pcp084_pPosCol pcp084_pNegCol
      1024 1027 2510 2530 2000 3 48 1 4281 1024 128 32 pcp084_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp084_od3_s0 :
    OnRect 1024 1027 2510 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp084_alpha 48 1 3
        128 32 4281 1024) :=
  pcp084_oddSeg 3 128 32 (by decide) 4281 1024 (by decide)
    pcp084_od3_s0_boxes rfl pcp084_od3_s0_ok

theorem pcp084_od3_s1_0 :
    pcp084_odBoxOk 3
      ⟨5049, 5051, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_1 :
    pcp084_odBoxOk 3
      ⟨5051, 5055, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_2 :
    pcp084_odBoxOk 3
      ⟨5055, 5063, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_3 :
    pcp084_odBoxOk 3
      ⟨5063, 5079, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_4 :
    pcp084_odBoxOk 3
      ⟨5079, 5095, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_5 :
    pcp084_odBoxOk 3
      ⟨5095, 5127, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_6 :
    pcp084_odBoxOk 3
      ⟨5127, 5159, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_7 :
    pcp084_odBoxOk 3
      ⟨5159, 5191, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_8 :
    pcp084_odBoxOk 3
      ⟨5191, 5223, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_9 :
    pcp084_odBoxOk 3
      ⟨5223, 5255, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_10 :
    pcp084_odBoxOk 3
      ⟨5255, 5287, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_11 :
    pcp084_odBoxOk 3
      ⟨5287, 5319, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_12 :
    pcp084_odBoxOk 3
      ⟨5319, 5351, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_13 :
    pcp084_odBoxOk 3
      ⟨5351, 5415, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_14 :
    pcp084_odBoxOk 3
      ⟨5415, 5479, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_15 :
    pcp084_odBoxOk 3
      ⟨5479, 5543, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_16 :
    pcp084_odBoxOk 3
      ⟨5543, 5607, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_17 :
    pcp084_odBoxOk 3
      ⟨5607, 5671, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_18 :
    pcp084_odBoxOk 3
      ⟨5671, 5735, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_19 :
    pcp084_odBoxOk 3
      ⟨5735, 5799, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_20 :
    pcp084_odBoxOk 3
      ⟨5799, 5863, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_21 :
    pcp084_odBoxOk 3
      ⟨5863, 5927, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_22 :
    pcp084_odBoxOk 3
      ⟨5927, 5991, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_23 :
    pcp084_odBoxOk 3
      ⟨5991, 6055, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_24 :
    pcp084_odBoxOk 3
      ⟨6055, 6119, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_25 :
    pcp084_odBoxOk 3
      ⟨6119, 6183, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_26 :
    pcp084_odBoxOk 3
      ⟨6183, 6247, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_27 :
    pcp084_odBoxOk 3
      ⟨6247, 6311, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_28 :
    pcp084_odBoxOk 3
      ⟨6311, 6375, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_29 :
    pcp084_odBoxOk 3
      ⟨6375, 6439, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_30 :
    pcp084_odBoxOk 3
      ⟨6439, 6503, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_31 :
    pcp084_odBoxOk 3
      ⟨6503, 6567, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_32 :
    pcp084_odBoxOk 3
      ⟨6567, 6631, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_33 :
    pcp084_odBoxOk 3
      ⟨6631, 6695, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_34 :
    pcp084_odBoxOk 3
      ⟨6695, 6759, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_35 :
    pcp084_odBoxOk 3
      ⟨6759, 6823, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_36 :
    pcp084_odBoxOk 3
      ⟨6823, 6887, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_37 :
    pcp084_odBoxOk 3
      ⟨6887, 6951, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_38 :
    pcp084_odBoxOk 3
      ⟨6951, 7015, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_39 :
    pcp084_odBoxOk 3
      ⟨7015, 7079, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_40 :
    pcp084_odBoxOk 3
      ⟨7079, 7143, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_41 :
    pcp084_odBoxOk 3
      ⟨7143, 7207, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_42 :
    pcp084_odBoxOk 3
      ⟨7207, 7271, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_43 :
    pcp084_odBoxOk 3
      ⟨7271, 7335, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_44 :
    pcp084_odBoxOk 3
      ⟨7335, 7399, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_45 :
    pcp084_odBoxOk 3
      ⟨7399, 7463, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_46 :
    pcp084_odBoxOk 3
      ⟨7463, 7527, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_47 :
    pcp084_odBoxOk 3
      ⟨7527, 7591, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_48 :
    pcp084_odBoxOk 3
      ⟨7591, 7655, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_49 :
    pcp084_odBoxOk 3
      ⟨7655, 7719, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_50 :
    pcp084_odBoxOk 3
      ⟨7719, 7783, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_51 :
    pcp084_odBoxOk 3
      ⟨7783, 7847, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_52 :
    pcp084_odBoxOk 3
      ⟨7847, 7911, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_53 :
    pcp084_odBoxOk 3
      ⟨7911, 7975, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_54 :
    pcp084_odBoxOk 3
      ⟨7975, 8039, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_55 :
    pcp084_odBoxOk 3
      ⟨8039, 8103, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_56 :
    pcp084_odBoxOk 3
      ⟨8103, 8167, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_57 :
    pcp084_odBoxOk 3
      ⟨8167, 8231, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_58 :
    pcp084_odBoxOk 3
      ⟨8231, 8295, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_59 :
    pcp084_odBoxOk 3
      ⟨8295, 8359, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_60 :
    pcp084_odBoxOk 3
      ⟨8359, 8423, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_61 :
    pcp084_odBoxOk 3
      ⟨8423, 8487, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_62 :
    pcp084_odBoxOk 3
      ⟨8487, 8551, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_63 :
    pcp084_odBoxOk 3
      ⟨8551, 8615, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_64 :
    pcp084_odBoxOk 3
      ⟨8615, 8679, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_65 :
    pcp084_odBoxOk 3
      ⟨8679, 8743, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_66 :
    pcp084_odBoxOk 3
      ⟨8743, 8807, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_67 :
    pcp084_odBoxOk 3
      ⟨8807, 8935, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_68 :
    pcp084_odBoxOk 3
      ⟨8935, 9063, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_69 :
    pcp084_odBoxOk 3
      ⟨9063, 9191, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_70 :
    pcp084_odBoxOk 3
      ⟨9191, 9319, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_71 :
    pcp084_odBoxOk 3
      ⟨9319, 9447, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_72 :
    pcp084_odBoxOk 3
      ⟨9447, 9575, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_73 :
    pcp084_odBoxOk 3
      ⟨9575, 9703, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_74 :
    pcp084_odBoxOk 3
      ⟨9703, 9831, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_75 :
    pcp084_odBoxOk 3
      ⟨9831, 9959, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_76 :
    pcp084_odBoxOk 3
      ⟨9959, 10087, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_77 :
    pcp084_odBoxOk 3
      ⟨10087, 10215, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_78 :
    pcp084_odBoxOk 3
      ⟨10215, 10343, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_79 :
    pcp084_odBoxOk 3
      ⟨10343, 10471, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_80 :
    pcp084_odBoxOk 3
      ⟨10471, 10599, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_81 :
    pcp084_odBoxOk 3
      ⟨10599, 10727, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_82 :
    pcp084_odBoxOk 3
      ⟨10727, 10983, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_83 :
    pcp084_odBoxOk 3
      ⟨10983, 11239, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_84 :
    pcp084_odBoxOk 3
      ⟨11239, 11495, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_85 :
    pcp084_odBoxOk 3
      ⟨11495, 11751, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_86 :
    pcp084_odBoxOk 3
      ⟨11751, 12007, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_87 :
    pcp084_odBoxOk 3
      ⟨12007, 12263, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_88 :
    pcp084_odBoxOk 3
      ⟨12263, 12519, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_89 :
    pcp084_odBoxOk 3
      ⟨12519, 12775, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_90 :
    pcp084_odBoxOk 3
      ⟨12775, 13031, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_91 :
    pcp084_odBoxOk 3
      ⟨13031, 13287, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_92 :
    pcp084_odBoxOk 3
      ⟨13287, 13543, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_93 :
    pcp084_odBoxOk 3
      ⟨13543, 13799, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_94 :
    pcp084_odBoxOk 3
      ⟨13799, 14055, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_95 :
    pcp084_odBoxOk 3
      ⟨14055, 14567, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_96 :
    pcp084_odBoxOk 3
      ⟨14567, 15079, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_97 :
    pcp084_odBoxOk 3
      ⟨15079, 15591, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_98 :
    pcp084_odBoxOk 3
      ⟨15591, 16103, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_99 :
    pcp084_odBoxOk 3
      ⟨16103, 16615, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_100 :
    pcp084_odBoxOk 3
      ⟨16615, 17127, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_101 :
    pcp084_odBoxOk 3
      ⟨17127, 17639, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_102 :
    pcp084_odBoxOk 3
      ⟨17639, 18151, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_103 :
    pcp084_odBoxOk 3
      ⟨18151, 18663, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_104 :
    pcp084_odBoxOk 3
      ⟨18663, 19175, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_105 :
    pcp084_odBoxOk 3
      ⟨19175, 19687, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_106 :
    pcp084_odBoxOk 3
      ⟨19687, 20199, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_107 :
    pcp084_odBoxOk 3
      ⟨20199, 21223, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_108 :
    pcp084_odBoxOk 3
      ⟨21223, 22247, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_109 :
    pcp084_odBoxOk 3
      ⟨22247, 23271, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_110 :
    pcp084_odBoxOk 3
      ⟨23271, 24295, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_111 :
    pcp084_odBoxOk 3
      ⟨24295, 25319, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_112 :
    pcp084_odBoxOk 3
      ⟨25319, 26343, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_113 :
    pcp084_odBoxOk 3
      ⟨26343, 27367, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_114 :
    pcp084_odBoxOk 3
      ⟨27367, 28391, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_115 :
    pcp084_odBoxOk 3
      ⟨28391, 29415, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_116 :
    pcp084_odBoxOk 3
      ⟨29415, 30439, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_117 :
    pcp084_odBoxOk 3
      ⟨30439, 31463, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_118 :
    pcp084_odBoxOk 3
      ⟨31463, 32487, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_119 :
    pcp084_odBoxOk 3
      ⟨32487, 33511, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_120 :
    pcp084_odBoxOk 3
      ⟨33511, 35559, 1024, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_121 :
    pcp084_odBoxOk 3
      ⟨35559, 37607, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_122 :
    pcp084_odBoxOk 3
      ⟨37607, 39655, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_123 :
    pcp084_odBoxOk 3
      ⟨39655, 41703, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_124 :
    pcp084_odBoxOk 3
      ⟨41703, 43751, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_125 :
    pcp084_odBoxOk 3
      ⟨43751, 45799, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_126 :
    pcp084_odBoxOk 3
      ⟨91598, 94951, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp084_od3_s1_127 :
    pcp084_odBoxOk 3
      ⟨94951, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp084_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5049, 5051, 1024, 50, 14, 1, false⟩, ⟨5051, 5055, 1024, 50, 14, 1, false⟩,
   ⟨5055, 5063, 1024, 44, 14, 1, false⟩, ⟨5063, 5079, 1024, 44, 14, 1, false⟩,
   ⟨5079, 5095, 1024, 44, 13, 1, false⟩, ⟨5095, 5127, 1024, 44, 15, 1, false⟩,
   ⟨5127, 5159, 1024, 43, 13, 1, false⟩, ⟨5159, 5191, 1024, 43, 12, 1, false⟩,
   ⟨5191, 5223, 1024, 43, 12, 1, false⟩, ⟨5223, 5255, 1024, 43, 11, 1, false⟩,
   ⟨5255, 5287, 1024, 43, 11, 1, false⟩, ⟨5287, 5319, 1024, 43, 11, 1, false⟩,
   ⟨5319, 5351, 1024, 43, 11, 1, false⟩, ⟨5351, 5415, 1024, 43, 13, 1, false⟩,
   ⟨5415, 5479, 1024, 43, 12, 1, false⟩, ⟨5479, 5543, 1024, 43, 11, 1, false⟩,
   ⟨5543, 5607, 1024, 43, 11, 1, false⟩, ⟨5607, 5671, 1024, 43, 11, 1, false⟩,
   ⟨5671, 5735, 1024, 43, 10, 1, false⟩, ⟨5735, 5799, 1024, 43, 10, 1, false⟩,
   ⟨5799, 5863, 1024, 43, 10, 1, false⟩, ⟨5863, 5927, 1024, 43, 10, 1, false⟩,
   ⟨5927, 5991, 1024, 43, 10, 1, false⟩, ⟨5991, 6055, 1024, 43, 10, 1, false⟩,
   ⟨6055, 6119, 1024, 43, 10, 1, false⟩, ⟨6119, 6183, 1024, 43, 10, 1, false⟩,
   ⟨6183, 6247, 1024, 42, 9, 1, false⟩, ⟨6247, 6311, 1024, 42, 9, 1, false⟩,
   ⟨6311, 6375, 1024, 42, 9, 1, false⟩, ⟨6375, 6439, 1024, 42, 9, 1, false⟩,
   ⟨6439, 6503, 1024, 42, 9, 1, false⟩, ⟨6503, 6567, 1024, 42, 9, 1, false⟩,
   ⟨6567, 6631, 1024, 42, 9, 1, false⟩, ⟨6631, 6695, 1024, 42, 9, 1, false⟩,
   ⟨6695, 6759, 1024, 42, 9, 1, false⟩, ⟨6759, 6823, 1024, 42, 9, 1, false⟩,
   ⟨6823, 6887, 1024, 42, 9, 1, false⟩, ⟨6887, 6951, 1024, 42, 9, 1, false⟩,
   ⟨6951, 7015, 1024, 42, 9, 1, false⟩, ⟨7015, 7079, 1024, 42, 9, 1, false⟩,
   ⟨7079, 7143, 1024, 42, 9, 1, false⟩, ⟨7143, 7207, 1024, 42, 9, 1, false⟩,
   ⟨7207, 7271, 1024, 41, 9, 1, false⟩, ⟨7271, 7335, 1024, 41, 9, 1, false⟩,
   ⟨7335, 7399, 1024, 41, 9, 1, false⟩, ⟨7399, 7463, 1024, 41, 9, 1, false⟩,
   ⟨7463, 7527, 1024, 41, 9, 1, false⟩, ⟨7527, 7591, 1024, 41, 9, 1, false⟩,
   ⟨7591, 7655, 1024, 41, 9, 1, false⟩, ⟨7655, 7719, 1024, 41, 9, 1, false⟩,
   ⟨7719, 7783, 1024, 41, 9, 1, false⟩, ⟨7783, 7847, 1024, 41, 9, 1, false⟩,
   ⟨7847, 7911, 1024, 41, 9, 1, false⟩, ⟨7911, 7975, 1024, 41, 9, 1, false⟩,
   ⟨7975, 8039, 1024, 41, 9, 1, false⟩, ⟨8039, 8103, 1024, 41, 9, 1, false⟩,
   ⟨8103, 8167, 1024, 41, 9, 1, false⟩, ⟨8167, 8231, 1024, 41, 9, 1, false⟩,
   ⟨8231, 8295, 1024, 40, 8, 1, false⟩, ⟨8295, 8359, 1024, 40, 8, 1, false⟩]
def pcp084_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8359, 8423, 1024, 40, 8, 1, false⟩, ⟨8423, 8487, 1024, 40, 8, 1, false⟩,
   ⟨8487, 8551, 1024, 40, 8, 1, false⟩, ⟨8551, 8615, 1024, 40, 8, 1, false⟩,
   ⟨8615, 8679, 1024, 40, 8, 1, false⟩, ⟨8679, 8743, 1024, 40, 8, 1, false⟩,
   ⟨8743, 8807, 1024, 40, 8, 1, false⟩, ⟨8807, 8935, 1024, 40, 12, 1, false⟩,
   ⟨8935, 9063, 1024, 40, 9, 1, false⟩, ⟨9063, 9191, 1024, 40, 9, 1, false⟩,
   ⟨9191, 9319, 1024, 40, 8, 1, false⟩, ⟨9319, 9447, 1024, 39, 8, 1, false⟩,
   ⟨9447, 9575, 1024, 39, 8, 1, false⟩, ⟨9575, 9703, 1024, 39, 7, 1, false⟩,
   ⟨9703, 9831, 1024, 39, 7, 1, false⟩, ⟨9831, 9959, 1024, 39, 7, 1, false⟩,
   ⟨9959, 10087, 1024, 39, 7, 1, false⟩, ⟨10087, 10215, 1024, 39, 7, 1, false⟩,
   ⟨10215, 10343, 1024, 39, 7, 1, false⟩, ⟨10343, 10471, 1024, 38, 6, 1, false⟩,
   ⟨10471, 10599, 1024, 38, 6, 1, false⟩, ⟨10599, 10727, 1024, 38, 6, 1, false⟩,
   ⟨10727, 10983, 1024, 38, 9, 1, false⟩, ⟨10983, 11239, 1024, 38, 7, 1, false⟩,
   ⟨11239, 11495, 1024, 38, 7, 1, false⟩, ⟨11495, 11751, 1024, 37, 7, 1, false⟩,
   ⟨11751, 12007, 1024, 37, 6, 1, false⟩, ⟨12007, 12263, 1024, 37, 6, 1, false⟩,
   ⟨12263, 12519, 1024, 37, 6, 1, false⟩, ⟨12519, 12775, 1024, 36, 6, 1, false⟩,
   ⟨12775, 13031, 1024, 36, 5, 1, false⟩, ⟨13031, 13287, 1024, 36, 5, 1, false⟩,
   ⟨13287, 13543, 1024, 36, 5, 1, false⟩, ⟨13543, 13799, 1024, 35, 5, 1, false⟩,
   ⟨13799, 14055, 1024, 35, 5, 1, false⟩, ⟨14055, 14567, 1024, 35, 7, 1, false⟩,
   ⟨14567, 15079, 1024, 34, 6, 1, false⟩, ⟨15079, 15591, 1024, 34, 6, 1, false⟩,
   ⟨15591, 16103, 1024, 33, 6, 1, false⟩, ⟨16103, 16615, 1024, 33, 5, 1, false⟩,
   ⟨16615, 17127, 1024, 32, 5, 1, false⟩, ⟨17127, 17639, 1024, 32, 5, 1, false⟩,
   ⟨17639, 18151, 1024, 31, 5, 1, false⟩, ⟨18151, 18663, 1024, 31, 5, 1, false⟩,
   ⟨18663, 19175, 1024, 30, 8, 0, false⟩, ⟨19175, 19687, 1024, 30, 6, 0, false⟩,
   ⟨19687, 20199, 1024, 29, 5, 0, false⟩, ⟨20199, 21223, 1024, 29, 7, 1, false⟩,
   ⟨21223, 22247, 1024, 28, 6, 1, false⟩, ⟨22247, 23271, 1024, 27, 6, 1, false⟩,
   ⟨23271, 24295, 1024, 26, 6, 0, false⟩, ⟨24295, 25319, 1024, 25, 5, 0, false⟩,
   ⟨25319, 26343, 1024, 24, 5, 0, false⟩, ⟨26343, 27367, 1024, 23, 5, 0, false⟩,
   ⟨27367, 28391, 1024, 22, 5, 0, false⟩, ⟨28391, 29415, 1024, 21, 4, 0, false⟩,
   ⟨29415, 30439, 1024, 20, 4, 0, false⟩, ⟨30439, 31463, 1024, 19, 4, 0, false⟩,
   ⟨31463, 32487, 1024, 18, 4, 0, false⟩, ⟨32487, 33511, 1024, 17, 4, 0, false⟩]
def pcp084_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨33511, 35559, 1024, 16, 6, 1, false⟩, ⟨35559, 37607, 1024, 14, 6, 0, false⟩,
   ⟨37607, 39655, 1024, 12, 5, 0, false⟩, ⟨39655, 41703, 1024, 10, 5, 0, false⟩,
   ⟨41703, 43751, 1024, 8, 5, 0, false⟩, ⟨43751, 45799, 1024, 6, 4, 0, false⟩,
   ⟨91598, 94951, 2048, 4, 4, 0, false⟩, ⟨94951, 98304, 2048, 2, 2, 0, false⟩]
def pcp084_od3_s1_boxes : List OddFastBox :=
  pcp084_od3_s1_boxes_c0 ++ pcp084_od3_s1_boxes_c1 ++ pcp084_od3_s1_boxes_c2
private theorem pcp084_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp084_pPos pcp084_pNeg pcp084_pPosCol pcp084_pNegCol
      1024 1027 2510 2530 2000 3 48 1 98304 2048
      8359 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp084_pPos pcp084_pNeg pcp084_pPosCol pcp084_pNegCol
      1024 1027 2510 2530 2000 3 48 1 98304 2048
      5049 1024 (pcp084_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_59 <|
  hr
private theorem pcp084_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp084_pPos pcp084_pNeg pcp084_pPosCol pcp084_pNegCol
      1024 1027 2510 2530 2000 3 48 1 98304 2048
      33511 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp084_pPos pcp084_pNeg pcp084_pPosCol pcp084_pNegCol
      1024 1027 2510 2530 2000 3 48 1 98304 2048
      8359 1024 (pcp084_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_119 <|
  hr
private theorem pcp084_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp084_pPos pcp084_pNeg pcp084_pPosCol pcp084_pNegCol
      1024 1027 2510 2530 2000 3 48 1 98304 2048
      33511 1024 pcp084_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp084_od3_s1_127 <|
  checkOddSegFast_nil (by decide)
theorem pcp084_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp084_pPos pcp084_pNeg pcp084_pPosCol pcp084_pNegCol
      1024 1027 2510 2530 2000 3 48 1 98304 2048
      5049 1024 pcp084_od3_s1_boxes = true :=
  pcp084_od3_s1_ok_s0 <|
  pcp084_od3_s1_ok_s1 <|
  pcp084_od3_s1_ok_last

theorem pcp084_od3_s1 :
    OnRect 1024 1027 2510 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp084_alpha 48 1 3
        5049 1024 98304 2048) :=
  pcp084_oddSeg 3 5049 1024 (by decide) 98304 2048 (by decide)
    pcp084_od3_s1_boxes rfl pcp084_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
