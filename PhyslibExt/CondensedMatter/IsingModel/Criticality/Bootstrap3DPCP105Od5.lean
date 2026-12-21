/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP105Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[123/100,31/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp105_od5_s0_0 :
    pcp105_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_1 :
    pcp105_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_2 :
    pcp105_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_3 :
    pcp105_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_4 :
    pcp105_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_5 :
    pcp105_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_6 :
    pcp105_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_7 :
    pcp105_odBoxOk 5
      ⟨810, 811, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_8 :
    pcp105_odBoxOk 5
      ⟨1622, 1623, 256, 48, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_9 :
    pcp105_odBoxOk 5
      ⟨3246, 3247, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp105_od5_s0_10 :
    pcp105_odBoxOk 5
      ⟨6494, 6495, 1024, 48, 16, 5, true⟩ = true := by
  decide +kernel
def pcp105_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 12, 1, true⟩, ⟨200, 201, 32, 42, 11, 1, true⟩,
   ⟨201, 202, 32, 42, 12, 1, true⟩, ⟨404, 405, 64, 42, 12, 1, true⟩,
   ⟨810, 811, 128, 42, 14, 1, true⟩, ⟨1622, 1623, 256, 48, 13, 4, true⟩,
   ⟨3246, 3247, 512, 48, 14, 4, true⟩, ⟨6494, 6495, 1024, 48, 16, 5, true⟩]
theorem pcp105_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 5 48 1 6495 1024 96 16 pcp105_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp105_od5_s0 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 5
        96 16 6495 1024) :=
  pcp105_oddSeg 5 96 16 (by decide) 6495 1024 (by decide)
    pcp105_od5_s0_boxes rfl pcp105_od5_s0_ok

theorem pcp105_od5_s1_0 :
    pcp105_odBoxOk 5
      ⟨6751, 6753, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_1 :
    pcp105_odBoxOk 5
      ⟨6753, 6757, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_2 :
    pcp105_odBoxOk 5
      ⟨6757, 6765, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_3 :
    pcp105_odBoxOk 5
      ⟨6765, 6781, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_4 :
    pcp105_odBoxOk 5
      ⟨6781, 6797, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_5 :
    pcp105_odBoxOk 5
      ⟨6797, 6829, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_6 :
    pcp105_odBoxOk 5
      ⟨6829, 6861, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_7 :
    pcp105_odBoxOk 5
      ⟨6861, 6893, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_8 :
    pcp105_odBoxOk 5
      ⟨6893, 6925, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_9 :
    pcp105_odBoxOk 5
      ⟨6925, 6957, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_10 :
    pcp105_odBoxOk 5
      ⟨6957, 6989, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_11 :
    pcp105_odBoxOk 5
      ⟨6989, 7053, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_12 :
    pcp105_odBoxOk 5
      ⟨7053, 7117, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_13 :
    pcp105_odBoxOk 5
      ⟨7117, 7181, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_14 :
    pcp105_odBoxOk 5
      ⟨7181, 7245, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_15 :
    pcp105_odBoxOk 5
      ⟨7245, 7309, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_16 :
    pcp105_odBoxOk 5
      ⟨7309, 7373, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_17 :
    pcp105_odBoxOk 5
      ⟨7373, 7437, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_18 :
    pcp105_odBoxOk 5
      ⟨7437, 7501, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_19 :
    pcp105_odBoxOk 5
      ⟨7501, 7565, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_20 :
    pcp105_odBoxOk 5
      ⟨7565, 7629, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_21 :
    pcp105_odBoxOk 5
      ⟨7629, 7693, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_22 :
    pcp105_odBoxOk 5
      ⟨7693, 7757, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_23 :
    pcp105_odBoxOk 5
      ⟨7757, 7821, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_24 :
    pcp105_odBoxOk 5
      ⟨7821, 7885, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_25 :
    pcp105_odBoxOk 5
      ⟨7885, 7949, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_26 :
    pcp105_odBoxOk 5
      ⟨7949, 8013, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_27 :
    pcp105_odBoxOk 5
      ⟨8013, 8077, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_28 :
    pcp105_odBoxOk 5
      ⟨8077, 8141, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_29 :
    pcp105_odBoxOk 5
      ⟨8141, 8205, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_30 :
    pcp105_odBoxOk 5
      ⟨8205, 8269, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_31 :
    pcp105_odBoxOk 5
      ⟨8269, 8333, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_32 :
    pcp105_odBoxOk 5
      ⟨8333, 8397, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_33 :
    pcp105_odBoxOk 5
      ⟨8397, 8461, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_34 :
    pcp105_odBoxOk 5
      ⟨8461, 8525, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_35 :
    pcp105_odBoxOk 5
      ⟨8525, 8589, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_36 :
    pcp105_odBoxOk 5
      ⟨8589, 8653, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_37 :
    pcp105_odBoxOk 5
      ⟨8653, 8717, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_38 :
    pcp105_odBoxOk 5
      ⟨8717, 8781, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_39 :
    pcp105_odBoxOk 5
      ⟨8781, 8845, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_40 :
    pcp105_odBoxOk 5
      ⟨8845, 8909, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_41 :
    pcp105_odBoxOk 5
      ⟨8909, 8973, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_42 :
    pcp105_odBoxOk 5
      ⟨8973, 9037, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_43 :
    pcp105_odBoxOk 5
      ⟨9037, 9101, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_44 :
    pcp105_odBoxOk 5
      ⟨9101, 9165, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_45 :
    pcp105_odBoxOk 5
      ⟨9165, 9229, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_46 :
    pcp105_odBoxOk 5
      ⟨9229, 9293, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_47 :
    pcp105_odBoxOk 5
      ⟨9293, 9357, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_48 :
    pcp105_odBoxOk 5
      ⟨9357, 9421, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_49 :
    pcp105_odBoxOk 5
      ⟨9421, 9485, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_50 :
    pcp105_odBoxOk 5
      ⟨9485, 9549, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_51 :
    pcp105_odBoxOk 5
      ⟨9549, 9613, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_52 :
    pcp105_odBoxOk 5
      ⟨9613, 9741, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_53 :
    pcp105_odBoxOk 5
      ⟨9741, 9869, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_54 :
    pcp105_odBoxOk 5
      ⟨9869, 9997, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_55 :
    pcp105_odBoxOk 5
      ⟨9997, 10125, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_56 :
    pcp105_odBoxOk 5
      ⟨10125, 10253, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_57 :
    pcp105_odBoxOk 5
      ⟨10253, 10381, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_58 :
    pcp105_odBoxOk 5
      ⟨10381, 10509, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_59 :
    pcp105_odBoxOk 5
      ⟨10509, 10637, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_60 :
    pcp105_odBoxOk 5
      ⟨10637, 10765, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_61 :
    pcp105_odBoxOk 5
      ⟨10765, 10893, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_62 :
    pcp105_odBoxOk 5
      ⟨10893, 11021, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_63 :
    pcp105_odBoxOk 5
      ⟨11021, 11149, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_64 :
    pcp105_odBoxOk 5
      ⟨11149, 11277, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_65 :
    pcp105_odBoxOk 5
      ⟨11277, 11405, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_66 :
    pcp105_odBoxOk 5
      ⟨11405, 11661, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_67 :
    pcp105_odBoxOk 5
      ⟨11661, 11917, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_68 :
    pcp105_odBoxOk 5
      ⟨11917, 12173, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_69 :
    pcp105_odBoxOk 5
      ⟨12173, 12429, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_70 :
    pcp105_odBoxOk 5
      ⟨12429, 12685, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_71 :
    pcp105_odBoxOk 5
      ⟨12685, 12941, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_72 :
    pcp105_odBoxOk 5
      ⟨12941, 13197, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_73 :
    pcp105_odBoxOk 5
      ⟨13197, 13453, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_74 :
    pcp105_odBoxOk 5
      ⟨13453, 13709, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_75 :
    pcp105_odBoxOk 5
      ⟨13709, 13965, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_76 :
    pcp105_odBoxOk 5
      ⟨13965, 14221, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_77 :
    pcp105_odBoxOk 5
      ⟨14221, 14477, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_78 :
    pcp105_odBoxOk 5
      ⟨14477, 14733, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_79 :
    pcp105_odBoxOk 5
      ⟨14733, 15245, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_80 :
    pcp105_odBoxOk 5
      ⟨15245, 15757, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_81 :
    pcp105_odBoxOk 5
      ⟨15757, 16269, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_82 :
    pcp105_odBoxOk 5
      ⟨16269, 16781, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_83 :
    pcp105_odBoxOk 5
      ⟨16781, 17293, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_84 :
    pcp105_odBoxOk 5
      ⟨17293, 17805, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_85 :
    pcp105_odBoxOk 5
      ⟨17805, 18317, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_86 :
    pcp105_odBoxOk 5
      ⟨18317, 18829, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_87 :
    pcp105_odBoxOk 5
      ⟨18829, 19341, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_88 :
    pcp105_odBoxOk 5
      ⟨19341, 19853, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_89 :
    pcp105_odBoxOk 5
      ⟨19853, 20365, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_90 :
    pcp105_odBoxOk 5
      ⟨20365, 20877, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_91 :
    pcp105_odBoxOk 5
      ⟨20877, 21389, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_92 :
    pcp105_odBoxOk 5
      ⟨21389, 22413, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_93 :
    pcp105_odBoxOk 5
      ⟨22413, 23437, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_94 :
    pcp105_odBoxOk 5
      ⟨23437, 24461, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_95 :
    pcp105_odBoxOk 5
      ⟨24461, 25485, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_96 :
    pcp105_odBoxOk 5
      ⟨25485, 26509, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_97 :
    pcp105_odBoxOk 5
      ⟨26509, 27533, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_98 :
    pcp105_odBoxOk 5
      ⟨27533, 28557, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_99 :
    pcp105_odBoxOk 5
      ⟨28557, 29581, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_100 :
    pcp105_odBoxOk 5
      ⟨29581, 30605, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_101 :
    pcp105_odBoxOk 5
      ⟨30605, 31629, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_102 :
    pcp105_odBoxOk 5
      ⟨31629, 32653, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_103 :
    pcp105_odBoxOk 5
      ⟨32653, 33677, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_104 :
    pcp105_odBoxOk 5
      ⟨33677, 34701, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_105 :
    pcp105_odBoxOk 5
      ⟨34701, 35725, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_106 :
    pcp105_odBoxOk 5
      ⟨35725, 37773, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_107 :
    pcp105_odBoxOk 5
      ⟨37773, 39821, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_108 :
    pcp105_odBoxOk 5
      ⟨39821, 41869, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_109 :
    pcp105_odBoxOk 5
      ⟨41869, 43917, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_110 :
    pcp105_odBoxOk 5
      ⟨43917, 45965, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_111 :
    pcp105_odBoxOk 5
      ⟨91930, 95117, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od5_s1_112 :
    pcp105_odBoxOk 5
      ⟨95117, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp105_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨6751, 6753, 1024, 48, 13, 1, false⟩, ⟨6753, 6757, 1024, 48, 13, 1, false⟩,
   ⟨6757, 6765, 1024, 42, 12, 1, false⟩, ⟨6765, 6781, 1024, 42, 12, 1, false⟩,
   ⟨6781, 6797, 1024, 42, 12, 1, false⟩, ⟨6797, 6829, 1024, 42, 12, 1, false⟩,
   ⟨6829, 6861, 1024, 42, 11, 1, false⟩, ⟨6861, 6893, 1024, 42, 10, 1, false⟩,
   ⟨6893, 6925, 1024, 42, 10, 1, false⟩, ⟨6925, 6957, 1024, 42, 10, 1, false⟩,
   ⟨6957, 6989, 1024, 42, 10, 1, false⟩, ⟨6989, 7053, 1024, 42, 12, 1, false⟩,
   ⟨7053, 7117, 1024, 42, 10, 1, false⟩, ⟨7117, 7181, 1024, 42, 10, 1, false⟩,
   ⟨7181, 7245, 1024, 41, 10, 1, false⟩, ⟨7245, 7309, 1024, 41, 9, 1, false⟩,
   ⟨7309, 7373, 1024, 41, 9, 1, false⟩, ⟨7373, 7437, 1024, 41, 9, 1, false⟩,
   ⟨7437, 7501, 1024, 41, 9, 1, false⟩, ⟨7501, 7565, 1024, 41, 9, 1, false⟩,
   ⟨7565, 7629, 1024, 41, 9, 1, false⟩, ⟨7629, 7693, 1024, 41, 9, 1, false⟩,
   ⟨7693, 7757, 1024, 41, 9, 1, false⟩, ⟨7757, 7821, 1024, 41, 8, 1, false⟩,
   ⟨7821, 7885, 1024, 41, 8, 1, false⟩, ⟨7885, 7949, 1024, 41, 8, 1, false⟩,
   ⟨7949, 8013, 1024, 41, 8, 1, false⟩, ⟨8013, 8077, 1024, 41, 8, 1, false⟩,
   ⟨8077, 8141, 1024, 41, 8, 1, false⟩, ⟨8141, 8205, 1024, 41, 8, 1, false⟩,
   ⟨8205, 8269, 1024, 40, 8, 1, false⟩, ⟨8269, 8333, 1024, 40, 8, 1, false⟩,
   ⟨8333, 8397, 1024, 40, 8, 1, false⟩, ⟨8397, 8461, 1024, 40, 8, 1, false⟩,
   ⟨8461, 8525, 1024, 40, 8, 1, false⟩, ⟨8525, 8589, 1024, 40, 8, 1, false⟩,
   ⟨8589, 8653, 1024, 40, 8, 1, false⟩, ⟨8653, 8717, 1024, 40, 8, 1, false⟩,
   ⟨8717, 8781, 1024, 40, 8, 1, false⟩, ⟨8781, 8845, 1024, 40, 8, 1, false⟩,
   ⟨8845, 8909, 1024, 40, 8, 1, false⟩, ⟨8909, 8973, 1024, 40, 8, 1, false⟩,
   ⟨8973, 9037, 1024, 40, 8, 1, false⟩, ⟨9037, 9101, 1024, 40, 8, 1, false⟩,
   ⟨9101, 9165, 1024, 40, 8, 1, false⟩, ⟨9165, 9229, 1024, 40, 8, 1, false⟩,
   ⟨9229, 9293, 1024, 39, 7, 1, false⟩, ⟨9293, 9357, 1024, 39, 7, 1, false⟩,
   ⟨9357, 9421, 1024, 39, 7, 1, false⟩, ⟨9421, 9485, 1024, 39, 7, 1, false⟩,
   ⟨9485, 9549, 1024, 39, 7, 1, false⟩, ⟨9549, 9613, 1024, 39, 7, 1, false⟩,
   ⟨9613, 9741, 1024, 39, 10, 1, false⟩, ⟨9741, 9869, 1024, 39, 9, 1, false⟩,
   ⟨9869, 9997, 1024, 39, 8, 1, false⟩, ⟨9997, 10125, 1024, 39, 7, 1, false⟩,
   ⟨10125, 10253, 1024, 39, 7, 1, false⟩, ⟨10253, 10381, 1024, 38, 7, 1, false⟩,
   ⟨10381, 10509, 1024, 38, 7, 1, false⟩, ⟨10509, 10637, 1024, 38, 7, 1, false⟩]
def pcp105_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨10637, 10765, 1024, 38, 7, 1, false⟩, ⟨10765, 10893, 1024, 38, 6, 1, false⟩,
   ⟨10893, 11021, 1024, 38, 6, 1, false⟩, ⟨11021, 11149, 1024, 38, 6, 1, false⟩,
   ⟨11149, 11277, 1024, 38, 6, 1, false⟩, ⟨11277, 11405, 1024, 37, 5, 1, false⟩,
   ⟨11405, 11661, 1024, 37, 8, 1, false⟩, ⟨11661, 11917, 1024, 37, 7, 1, false⟩,
   ⟨11917, 12173, 1024, 37, 7, 1, false⟩, ⟨12173, 12429, 1024, 37, 6, 1, false⟩,
   ⟨12429, 12685, 1024, 36, 6, 1, false⟩, ⟨12685, 12941, 1024, 36, 6, 1, false⟩,
   ⟨12941, 13197, 1024, 36, 5, 1, false⟩, ⟨13197, 13453, 1024, 36, 5, 1, false⟩,
   ⟨13453, 13709, 1024, 35, 5, 1, false⟩, ⟨13709, 13965, 1024, 35, 5, 1, false⟩,
   ⟨13965, 14221, 1024, 35, 5, 1, false⟩, ⟨14221, 14477, 1024, 35, 5, 1, false⟩,
   ⟨14477, 14733, 1024, 34, 5, 1, false⟩, ⟨14733, 15245, 1024, 34, 7, 1, false⟩,
   ⟨15245, 15757, 1024, 34, 6, 1, false⟩, ⟨15757, 16269, 1024, 33, 6, 1, false⟩,
   ⟨16269, 16781, 1024, 33, 5, 1, false⟩, ⟨16781, 17293, 1024, 32, 5, 1, false⟩,
   ⟨17293, 17805, 1024, 32, 5, 1, false⟩, ⟨17805, 18317, 1024, 31, 5, 1, false⟩,
   ⟨18317, 18829, 1024, 31, 5, 1, false⟩, ⟨18829, 19341, 1024, 30, 5, 1, false⟩,
   ⟨19341, 19853, 1024, 30, 4, 1, false⟩, ⟨19853, 20365, 1024, 29, 6, 0, false⟩,
   ⟨20365, 20877, 1024, 29, 5, 0, false⟩, ⟨20877, 21389, 1024, 28, 5, 0, false⟩,
   ⟨21389, 22413, 1024, 28, 7, 1, false⟩, ⟨22413, 23437, 1024, 27, 6, 1, false⟩,
   ⟨23437, 24461, 1024, 26, 5, 1, false⟩, ⟨24461, 25485, 1024, 25, 6, 0, false⟩,
   ⟨25485, 26509, 1024, 24, 5, 0, false⟩, ⟨26509, 27533, 1024, 23, 5, 0, false⟩,
   ⟨27533, 28557, 1024, 22, 5, 0, false⟩, ⟨28557, 29581, 1024, 21, 5, 0, false⟩,
   ⟨29581, 30605, 1024, 20, 4, 0, false⟩, ⟨30605, 31629, 1024, 19, 4, 0, false⟩,
   ⟨31629, 32653, 1024, 18, 4, 0, false⟩, ⟨32653, 33677, 1024, 17, 4, 0, false⟩,
   ⟨33677, 34701, 1024, 16, 4, 0, false⟩, ⟨34701, 35725, 1024, 15, 4, 0, false⟩,
   ⟨35725, 37773, 1024, 14, 6, 1, false⟩, ⟨37773, 39821, 1024, 12, 6, 0, false⟩,
   ⟨39821, 41869, 1024, 10, 5, 0, false⟩, ⟨41869, 43917, 1024, 8, 5, 0, false⟩,
   ⟨43917, 45965, 1024, 6, 5, 0, false⟩, ⟨91930, 95117, 2048, 4, 3, 0, false⟩,
   ⟨95117, 98304, 2048, 2, 2, 0, false⟩]
def pcp105_od5_s1_boxes : List OddFastBox :=
  pcp105_od5_s1_boxes_c0 ++ pcp105_od5_s1_boxes_c1
private theorem pcp105_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 5 48 1 98304 2048
      10637 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 5 48 1 98304 2048
      6751 1024 (pcp105_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_59 <|
  hr
private theorem pcp105_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 5 48 1 98304 2048
      10637 1024 pcp105_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od5_s1_112 <|
  checkOddSegFast_nil (by decide)
theorem pcp105_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 5 48 1 98304 2048
      6751 1024 pcp105_od5_s1_boxes = true :=
  pcp105_od5_s1_ok_s0 <|
  pcp105_od5_s1_ok_last

theorem pcp105_od5_s1 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 5
        6751 1024 98304 2048) :=
  pcp105_oddSeg 5 6751 1024 (by decide) 98304 2048 (by decide)
    pcp105_od5_s1_boxes rfl pcp105_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
