/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP033Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp033_od3_s0_0 :
    pcp033_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 5, true⟩ = true := by
  decide +kernel
theorem pcp033_od3_s0_1 :
    pcp033_odBoxOk 3
      ⟨129, 130, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od3_s0_2 :
    pcp033_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od3_s0_3 :
    pcp033_odBoxOk 3
      ⟨131, 132, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od3_s0_4 :
    pcp033_odBoxOk 3
      ⟨132, 133, 32, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp033_od3_s0_5 :
    pcp033_odBoxOk 3
      ⟨266, 267, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od3_s0_6 :
    pcp033_odBoxOk 3
      ⟨534, 535, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp033_od3_s0_7 :
    pcp033_odBoxOk 3
      ⟨4280, 4281, 1024, 50, 19, 5, true⟩ = true := by
  decide +kernel
def pcp033_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 5, true⟩, ⟨129, 130, 32, 44, 16, 4, true⟩,
   ⟨130, 131, 32, 44, 14, 4, true⟩, ⟨131, 132, 32, 44, 15, 4, true⟩,
   ⟨132, 133, 32, 44, 15, 5, true⟩, ⟨266, 267, 64, 44, 16, 4, true⟩,
   ⟨534, 535, 128, 44, 16, 5, true⟩, ⟨4280, 4281, 1024, 50, 19, 5, true⟩]
theorem pcp033_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 3 48 1 4281 1024 128 32 pcp033_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp033_od3_s0 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 3
        128 32 4281 1024) :=
  pcp033_oddSeg 3 128 32 (by decide) 4281 1024 (by decide)
    pcp033_od3_s0_boxes rfl pcp033_od3_s0_ok

theorem pcp033_od3_s1_0 :
    pcp033_odBoxOk 3
      ⟨5065, 5067, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_1 :
    pcp033_odBoxOk 3
      ⟨5067, 5071, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_2 :
    pcp033_odBoxOk 3
      ⟨5071, 5079, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_3 :
    pcp033_odBoxOk 3
      ⟨5079, 5095, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_4 :
    pcp033_odBoxOk 3
      ⟨5095, 5127, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_5 :
    pcp033_odBoxOk 3
      ⟨5127, 5159, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_6 :
    pcp033_odBoxOk 3
      ⟨5159, 5191, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_7 :
    pcp033_odBoxOk 3
      ⟨5191, 5223, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_8 :
    pcp033_odBoxOk 3
      ⟨5223, 5287, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_9 :
    pcp033_odBoxOk 3
      ⟨5287, 5351, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_10 :
    pcp033_odBoxOk 3
      ⟨5351, 5415, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_11 :
    pcp033_odBoxOk 3
      ⟨5415, 5479, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_12 :
    pcp033_odBoxOk 3
      ⟨5479, 5543, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_13 :
    pcp033_odBoxOk 3
      ⟨5543, 5607, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_14 :
    pcp033_odBoxOk 3
      ⟨5607, 5671, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_15 :
    pcp033_odBoxOk 3
      ⟨5671, 5735, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_16 :
    pcp033_odBoxOk 3
      ⟨5735, 5799, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_17 :
    pcp033_odBoxOk 3
      ⟨5799, 5863, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_18 :
    pcp033_odBoxOk 3
      ⟨5863, 5927, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_19 :
    pcp033_odBoxOk 3
      ⟨5927, 5991, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_20 :
    pcp033_odBoxOk 3
      ⟨5991, 6055, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_21 :
    pcp033_odBoxOk 3
      ⟨6055, 6119, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_22 :
    pcp033_odBoxOk 3
      ⟨6119, 6247, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_23 :
    pcp033_odBoxOk 3
      ⟨6247, 6375, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_24 :
    pcp033_odBoxOk 3
      ⟨6375, 6503, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_25 :
    pcp033_odBoxOk 3
      ⟨6503, 6631, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_26 :
    pcp033_odBoxOk 3
      ⟨6631, 6759, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_27 :
    pcp033_odBoxOk 3
      ⟨6759, 6887, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_28 :
    pcp033_odBoxOk 3
      ⟨6887, 7015, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_29 :
    pcp033_odBoxOk 3
      ⟨7015, 7143, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_30 :
    pcp033_odBoxOk 3
      ⟨7143, 7271, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_31 :
    pcp033_odBoxOk 3
      ⟨7271, 7399, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_32 :
    pcp033_odBoxOk 3
      ⟨7399, 7463, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_33 :
    pcp033_odBoxOk 3
      ⟨7463, 7527, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_34 :
    pcp033_odBoxOk 3
      ⟨7527, 7591, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_35 :
    pcp033_odBoxOk 3
      ⟨7591, 7655, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_36 :
    pcp033_odBoxOk 3
      ⟨7655, 7719, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_37 :
    pcp033_odBoxOk 3
      ⟨7719, 7783, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_38 :
    pcp033_odBoxOk 3
      ⟨7783, 7847, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_39 :
    pcp033_odBoxOk 3
      ⟨7847, 7911, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_40 :
    pcp033_odBoxOk 3
      ⟨7911, 7975, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_41 :
    pcp033_odBoxOk 3
      ⟨7975, 8039, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_42 :
    pcp033_odBoxOk 3
      ⟨8039, 8103, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_43 :
    pcp033_odBoxOk 3
      ⟨8103, 8167, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_44 :
    pcp033_odBoxOk 3
      ⟨8167, 8231, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_45 :
    pcp033_odBoxOk 3
      ⟨8231, 8295, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_46 :
    pcp033_odBoxOk 3
      ⟨8295, 8359, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_47 :
    pcp033_odBoxOk 3
      ⟨8359, 8423, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_48 :
    pcp033_odBoxOk 3
      ⟨8423, 8487, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_49 :
    pcp033_odBoxOk 3
      ⟨8487, 8551, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_50 :
    pcp033_odBoxOk 3
      ⟨8551, 8615, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_51 :
    pcp033_odBoxOk 3
      ⟨8615, 8679, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_52 :
    pcp033_odBoxOk 3
      ⟨8679, 8743, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_53 :
    pcp033_odBoxOk 3
      ⟨8743, 8807, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_54 :
    pcp033_odBoxOk 3
      ⟨8807, 8871, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_55 :
    pcp033_odBoxOk 3
      ⟨8871, 8999, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_56 :
    pcp033_odBoxOk 3
      ⟨8999, 9127, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_57 :
    pcp033_odBoxOk 3
      ⟨9127, 9255, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_58 :
    pcp033_odBoxOk 3
      ⟨9255, 9383, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_59 :
    pcp033_odBoxOk 3
      ⟨9383, 9511, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_60 :
    pcp033_odBoxOk 3
      ⟨9511, 9639, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_61 :
    pcp033_odBoxOk 3
      ⟨9639, 9767, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_62 :
    pcp033_odBoxOk 3
      ⟨9767, 9895, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_63 :
    pcp033_odBoxOk 3
      ⟨9895, 10023, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_64 :
    pcp033_odBoxOk 3
      ⟨10023, 10151, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_65 :
    pcp033_odBoxOk 3
      ⟨10151, 10279, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_66 :
    pcp033_odBoxOk 3
      ⟨10279, 10407, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_67 :
    pcp033_odBoxOk 3
      ⟨10407, 10535, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_68 :
    pcp033_odBoxOk 3
      ⟨10535, 10663, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_69 :
    pcp033_odBoxOk 3
      ⟨10663, 10919, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_70 :
    pcp033_odBoxOk 3
      ⟨10919, 11175, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_71 :
    pcp033_odBoxOk 3
      ⟨11175, 11431, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_72 :
    pcp033_odBoxOk 3
      ⟨11431, 11687, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_73 :
    pcp033_odBoxOk 3
      ⟨11687, 11943, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_74 :
    pcp033_odBoxOk 3
      ⟨11943, 12199, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_75 :
    pcp033_odBoxOk 3
      ⟨12199, 12455, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_76 :
    pcp033_odBoxOk 3
      ⟨12455, 12711, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_77 :
    pcp033_odBoxOk 3
      ⟨12711, 12967, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_78 :
    pcp033_odBoxOk 3
      ⟨12967, 13223, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_79 :
    pcp033_odBoxOk 3
      ⟨13223, 13479, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_80 :
    pcp033_odBoxOk 3
      ⟨13479, 13735, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_81 :
    pcp033_odBoxOk 3
      ⟨13735, 13991, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_82 :
    pcp033_odBoxOk 3
      ⟨13991, 14503, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_83 :
    pcp033_odBoxOk 3
      ⟨14503, 15015, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_84 :
    pcp033_odBoxOk 3
      ⟨15015, 15527, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_85 :
    pcp033_odBoxOk 3
      ⟨15527, 16039, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_86 :
    pcp033_odBoxOk 3
      ⟨16039, 16551, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_87 :
    pcp033_odBoxOk 3
      ⟨16551, 17063, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_88 :
    pcp033_odBoxOk 3
      ⟨17063, 17575, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_89 :
    pcp033_odBoxOk 3
      ⟨17575, 18087, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_90 :
    pcp033_odBoxOk 3
      ⟨18087, 18599, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_91 :
    pcp033_odBoxOk 3
      ⟨18599, 19111, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_92 :
    pcp033_odBoxOk 3
      ⟨19111, 19623, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_93 :
    pcp033_odBoxOk 3
      ⟨19623, 20135, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_94 :
    pcp033_odBoxOk 3
      ⟨20135, 20647, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_95 :
    pcp033_odBoxOk 3
      ⟨20647, 21159, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_96 :
    pcp033_odBoxOk 3
      ⟨21159, 22183, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_97 :
    pcp033_odBoxOk 3
      ⟨22183, 23207, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_98 :
    pcp033_odBoxOk 3
      ⟨23207, 24231, 1024, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_99 :
    pcp033_odBoxOk 3
      ⟨24231, 25255, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_100 :
    pcp033_odBoxOk 3
      ⟨25255, 26279, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_101 :
    pcp033_odBoxOk 3
      ⟨26279, 27303, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_102 :
    pcp033_odBoxOk 3
      ⟨27303, 28327, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_103 :
    pcp033_odBoxOk 3
      ⟨28327, 29351, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_104 :
    pcp033_odBoxOk 3
      ⟨29351, 30375, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_105 :
    pcp033_odBoxOk 3
      ⟨30375, 31399, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_106 :
    pcp033_odBoxOk 3
      ⟨31399, 32423, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_107 :
    pcp033_odBoxOk 3
      ⟨32423, 33447, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_108 :
    pcp033_odBoxOk 3
      ⟨33447, 34471, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_109 :
    pcp033_odBoxOk 3
      ⟨34471, 35495, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_110 :
    pcp033_odBoxOk 3
      ⟨35495, 37543, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_111 :
    pcp033_odBoxOk 3
      ⟨37543, 39591, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_112 :
    pcp033_odBoxOk 3
      ⟨39591, 41639, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_113 :
    pcp033_odBoxOk 3
      ⟨41639, 43687, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_114 :
    pcp033_odBoxOk 3
      ⟨43687, 45735, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_115 :
    pcp033_odBoxOk 3
      ⟨91470, 94887, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od3_s1_116 :
    pcp033_odBoxOk 3
      ⟨94887, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp033_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5065, 5067, 1024, 50, 12, 1, false⟩, ⟨5067, 5071, 1024, 50, 12, 1, false⟩,
   ⟨5071, 5079, 1024, 44, 12, 1, false⟩, ⟨5079, 5095, 1024, 44, 12, 1, false⟩,
   ⟨5095, 5127, 1024, 44, 12, 1, false⟩, ⟨5127, 5159, 1024, 43, 12, 1, false⟩,
   ⟨5159, 5191, 1024, 43, 11, 1, false⟩, ⟨5191, 5223, 1024, 43, 11, 1, false⟩,
   ⟨5223, 5287, 1024, 43, 13, 1, false⟩, ⟨5287, 5351, 1024, 43, 11, 1, false⟩,
   ⟨5351, 5415, 1024, 43, 10, 1, false⟩, ⟨5415, 5479, 1024, 43, 10, 1, false⟩,
   ⟨5479, 5543, 1024, 43, 10, 1, false⟩, ⟨5543, 5607, 1024, 43, 9, 1, false⟩,
   ⟨5607, 5671, 1024, 43, 9, 1, false⟩, ⟨5671, 5735, 1024, 43, 9, 1, false⟩,
   ⟨5735, 5799, 1024, 43, 9, 1, false⟩, ⟨5799, 5863, 1024, 43, 9, 1, false⟩,
   ⟨5863, 5927, 1024, 43, 9, 1, false⟩, ⟨5927, 5991, 1024, 43, 9, 1, false⟩,
   ⟨5991, 6055, 1024, 43, 9, 1, false⟩, ⟨6055, 6119, 1024, 43, 8, 1, false⟩,
   ⟨6119, 6247, 1024, 43, 12, 1, false⟩, ⟨6247, 6375, 1024, 42, 11, 1, false⟩,
   ⟨6375, 6503, 1024, 42, 10, 1, false⟩, ⟨6503, 6631, 1024, 42, 10, 1, false⟩,
   ⟨6631, 6759, 1024, 42, 10, 1, false⟩, ⟨6759, 6887, 1024, 42, 10, 1, false⟩,
   ⟨6887, 7015, 1024, 42, 10, 1, false⟩, ⟨7015, 7143, 1024, 42, 10, 1, false⟩,
   ⟨7143, 7271, 1024, 42, 10, 1, false⟩, ⟨7271, 7399, 1024, 41, 11, 1, false⟩,
   ⟨7399, 7463, 1024, 41, 8, 1, false⟩, ⟨7463, 7527, 1024, 41, 8, 1, false⟩,
   ⟨7527, 7591, 1024, 41, 8, 1, false⟩, ⟨7591, 7655, 1024, 41, 8, 1, false⟩,
   ⟨7655, 7719, 1024, 41, 8, 1, false⟩, ⟨7719, 7783, 1024, 41, 8, 1, false⟩,
   ⟨7783, 7847, 1024, 41, 8, 1, false⟩, ⟨7847, 7911, 1024, 41, 8, 1, false⟩,
   ⟨7911, 7975, 1024, 41, 8, 1, false⟩, ⟨7975, 8039, 1024, 41, 8, 1, false⟩,
   ⟨8039, 8103, 1024, 41, 8, 1, false⟩, ⟨8103, 8167, 1024, 41, 8, 1, false⟩,
   ⟨8167, 8231, 1024, 41, 8, 1, false⟩, ⟨8231, 8295, 1024, 40, 8, 1, false⟩,
   ⟨8295, 8359, 1024, 40, 8, 1, false⟩, ⟨8359, 8423, 1024, 40, 8, 1, false⟩,
   ⟨8423, 8487, 1024, 40, 8, 1, false⟩, ⟨8487, 8551, 1024, 40, 8, 1, false⟩,
   ⟨8551, 8615, 1024, 40, 8, 1, false⟩, ⟨8615, 8679, 1024, 40, 7, 1, false⟩,
   ⟨8679, 8743, 1024, 40, 7, 1, false⟩, ⟨8743, 8807, 1024, 40, 7, 1, false⟩,
   ⟨8807, 8871, 1024, 40, 7, 1, false⟩, ⟨8871, 8999, 1024, 40, 10, 1, false⟩,
   ⟨8999, 9127, 1024, 40, 9, 1, false⟩, ⟨9127, 9255, 1024, 40, 8, 1, false⟩,
   ⟨9255, 9383, 1024, 39, 8, 1, false⟩, ⟨9383, 9511, 1024, 39, 7, 1, false⟩]
def pcp033_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨9511, 9639, 1024, 39, 7, 1, false⟩, ⟨9639, 9767, 1024, 39, 7, 1, false⟩,
   ⟨9767, 9895, 1024, 39, 7, 1, false⟩, ⟨9895, 10023, 1024, 39, 7, 1, false⟩,
   ⟨10023, 10151, 1024, 39, 7, 1, false⟩, ⟨10151, 10279, 1024, 39, 6, 1, false⟩,
   ⟨10279, 10407, 1024, 38, 6, 1, false⟩, ⟨10407, 10535, 1024, 38, 6, 1, false⟩,
   ⟨10535, 10663, 1024, 38, 6, 1, false⟩, ⟨10663, 10919, 1024, 38, 9, 1, false⟩,
   ⟨10919, 11175, 1024, 38, 7, 1, false⟩, ⟨11175, 11431, 1024, 38, 7, 1, false⟩,
   ⟨11431, 11687, 1024, 37, 7, 1, false⟩, ⟨11687, 11943, 1024, 37, 6, 1, false⟩,
   ⟨11943, 12199, 1024, 37, 6, 1, false⟩, ⟨12199, 12455, 1024, 37, 5, 1, false⟩,
   ⟨12455, 12711, 1024, 36, 5, 1, false⟩, ⟨12711, 12967, 1024, 36, 5, 1, false⟩,
   ⟨12967, 13223, 1024, 36, 5, 1, false⟩, ⟨13223, 13479, 1024, 36, 5, 1, false⟩,
   ⟨13479, 13735, 1024, 35, 5, 1, false⟩, ⟨13735, 13991, 1024, 35, 5, 1, false⟩,
   ⟨13991, 14503, 1024, 35, 8, 1, false⟩, ⟨14503, 15015, 1024, 34, 6, 1, false⟩,
   ⟨15015, 15527, 1024, 34, 6, 1, false⟩, ⟨15527, 16039, 1024, 33, 5, 1, false⟩,
   ⟨16039, 16551, 1024, 33, 5, 1, false⟩, ⟨16551, 17063, 1024, 32, 5, 1, false⟩,
   ⟨17063, 17575, 1024, 32, 5, 1, false⟩, ⟨17575, 18087, 1024, 31, 5, 1, false⟩,
   ⟨18087, 18599, 1024, 31, 5, 1, false⟩, ⟨18599, 19111, 1024, 30, 4, 1, false⟩,
   ⟨19111, 19623, 1024, 30, 6, 0, false⟩, ⟨19623, 20135, 1024, 29, 5, 0, false⟩,
   ⟨20135, 20647, 1024, 29, 5, 0, false⟩, ⟨20647, 21159, 1024, 28, 5, 0, false⟩,
   ⟨21159, 22183, 1024, 28, 6, 1, false⟩, ⟨22183, 23207, 1024, 27, 5, 1, false⟩,
   ⟨23207, 24231, 1024, 26, 7, 0, false⟩, ⟨24231, 25255, 1024, 25, 5, 0, false⟩,
   ⟨25255, 26279, 1024, 24, 5, 0, false⟩, ⟨26279, 27303, 1024, 23, 5, 0, false⟩,
   ⟨27303, 28327, 1024, 22, 5, 0, false⟩, ⟨28327, 29351, 1024, 21, 5, 0, false⟩,
   ⟨29351, 30375, 1024, 20, 4, 0, false⟩, ⟨30375, 31399, 1024, 19, 4, 0, false⟩,
   ⟨31399, 32423, 1024, 18, 4, 0, false⟩, ⟨32423, 33447, 1024, 17, 4, 0, false⟩,
   ⟨33447, 34471, 1024, 16, 4, 0, false⟩, ⟨34471, 35495, 1024, 15, 4, 0, false⟩,
   ⟨35495, 37543, 1024, 14, 6, 1, false⟩, ⟨37543, 39591, 1024, 12, 6, 0, false⟩,
   ⟨39591, 41639, 1024, 10, 5, 0, false⟩, ⟨41639, 43687, 1024, 8, 5, 0, false⟩,
   ⟨43687, 45735, 1024, 6, 4, 0, false⟩, ⟨91470, 94887, 2048, 4, 3, 0, false⟩,
   ⟨94887, 98304, 2048, 2, 2, 0, false⟩]
def pcp033_od3_s1_boxes : List OddFastBox :=
  pcp033_od3_s1_boxes_c0 ++ pcp033_od3_s1_boxes_c1
private theorem pcp033_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 3 48 1 98304 2048
      9511 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 3 48 1 98304 2048
      5065 1024 (pcp033_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_59 <|
  hr
private theorem pcp033_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 3 48 1 98304 2048
      9511 1024 pcp033_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od3_s1_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp033_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 3 48 1 98304 2048
      5065 1024 pcp033_od3_s1_boxes = true :=
  pcp033_od3_s1_ok_s0 <|
  pcp033_od3_s1_ok_last

theorem pcp033_od3_s1 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 3
        5065 1024 98304 2048) :=
  pcp033_oddSeg 3 5065 1024 (by decide) 98304 2048 (by decide)
    pcp033_od3_s1_boxes rfl pcp033_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
