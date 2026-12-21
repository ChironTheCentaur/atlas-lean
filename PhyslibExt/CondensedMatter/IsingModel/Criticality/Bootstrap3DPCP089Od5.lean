/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP089Core

/-!
# Parent Odd Continuum Chunk 5 for `[129/250,517/1000]x[5/4,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp089_od5_s0_0 :
    pcp089_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_1 :
    pcp089_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_2 :
    pcp089_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_3 :
    pcp089_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_4 :
    pcp089_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_5 :
    pcp089_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_6 :
    pcp089_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_7 :
    pcp089_odBoxOk 5
      ⟨405, 406, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_8 :
    pcp089_odBoxOk 5
      ⟨1624, 1625, 256, 48, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_9 :
    pcp089_odBoxOk 5
      ⟨3250, 3251, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od5_s0_10 :
    pcp089_odBoxOk 5
      ⟨6502, 6503, 1024, 48, 17, 4, true⟩ = true := by
  decide +kernel
def pcp089_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 12, 1, true⟩, ⟨200, 201, 32, 42, 11, 1, true⟩,
   ⟨201, 202, 32, 42, 12, 1, true⟩, ⟨404, 405, 64, 42, 12, 1, true⟩,
   ⟨405, 406, 64, 42, 16, 1, true⟩, ⟨1624, 1625, 256, 48, 13, 4, true⟩,
   ⟨3250, 3251, 512, 48, 14, 4, true⟩, ⟨6502, 6503, 1024, 48, 17, 4, true⟩]
theorem pcp089_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 5 48 1 6503 1024 96 16 pcp089_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od5_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 5
        96 16 6503 1024) :=
  pcp089_oddSeg 5 96 16 (by decide) 6503 1024 (by decide)
    pcp089_od5_s0_boxes rfl pcp089_od5_s0_ok

theorem pcp089_od5_s1_0 :
    pcp089_odBoxOk 5
      ⟨6711, 6713, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_1 :
    pcp089_odBoxOk 5
      ⟨6713, 6717, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_2 :
    pcp089_odBoxOk 5
      ⟨6717, 6725, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_3 :
    pcp089_odBoxOk 5
      ⟨6725, 6741, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_4 :
    pcp089_odBoxOk 5
      ⟨6741, 6757, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_5 :
    pcp089_odBoxOk 5
      ⟨6757, 6789, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_6 :
    pcp089_odBoxOk 5
      ⟨6789, 6821, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_7 :
    pcp089_odBoxOk 5
      ⟨6821, 6853, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_8 :
    pcp089_odBoxOk 5
      ⟨6853, 6885, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_9 :
    pcp089_odBoxOk 5
      ⟨6885, 6917, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_10 :
    pcp089_odBoxOk 5
      ⟨6917, 6949, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_11 :
    pcp089_odBoxOk 5
      ⟨6949, 7013, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_12 :
    pcp089_odBoxOk 5
      ⟨7013, 7077, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_13 :
    pcp089_odBoxOk 5
      ⟨7077, 7141, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_14 :
    pcp089_odBoxOk 5
      ⟨7141, 7205, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_15 :
    pcp089_odBoxOk 5
      ⟨7205, 7269, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_16 :
    pcp089_odBoxOk 5
      ⟨7269, 7333, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_17 :
    pcp089_odBoxOk 5
      ⟨7333, 7397, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_18 :
    pcp089_odBoxOk 5
      ⟨7397, 7461, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_19 :
    pcp089_odBoxOk 5
      ⟨7461, 7525, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_20 :
    pcp089_odBoxOk 5
      ⟨7525, 7589, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_21 :
    pcp089_odBoxOk 5
      ⟨7589, 7653, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_22 :
    pcp089_odBoxOk 5
      ⟨7653, 7717, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_23 :
    pcp089_odBoxOk 5
      ⟨7717, 7781, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_24 :
    pcp089_odBoxOk 5
      ⟨7781, 7845, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_25 :
    pcp089_odBoxOk 5
      ⟨7845, 7909, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_26 :
    pcp089_odBoxOk 5
      ⟨7909, 7973, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_27 :
    pcp089_odBoxOk 5
      ⟨7973, 8037, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_28 :
    pcp089_odBoxOk 5
      ⟨8037, 8101, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_29 :
    pcp089_odBoxOk 5
      ⟨8101, 8165, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_30 :
    pcp089_odBoxOk 5
      ⟨8165, 8229, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_31 :
    pcp089_odBoxOk 5
      ⟨8229, 8293, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_32 :
    pcp089_odBoxOk 5
      ⟨8293, 8357, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_33 :
    pcp089_odBoxOk 5
      ⟨8357, 8421, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_34 :
    pcp089_odBoxOk 5
      ⟨8421, 8485, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_35 :
    pcp089_odBoxOk 5
      ⟨8485, 8549, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_36 :
    pcp089_odBoxOk 5
      ⟨8549, 8613, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_37 :
    pcp089_odBoxOk 5
      ⟨8613, 8677, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_38 :
    pcp089_odBoxOk 5
      ⟨8677, 8741, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_39 :
    pcp089_odBoxOk 5
      ⟨8741, 8805, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_40 :
    pcp089_odBoxOk 5
      ⟨8805, 8869, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_41 :
    pcp089_odBoxOk 5
      ⟨8869, 8933, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_42 :
    pcp089_odBoxOk 5
      ⟨8933, 8997, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_43 :
    pcp089_odBoxOk 5
      ⟨8997, 9061, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_44 :
    pcp089_odBoxOk 5
      ⟨9061, 9125, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_45 :
    pcp089_odBoxOk 5
      ⟨9125, 9189, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_46 :
    pcp089_odBoxOk 5
      ⟨9189, 9253, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_47 :
    pcp089_odBoxOk 5
      ⟨9253, 9317, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_48 :
    pcp089_odBoxOk 5
      ⟨9317, 9381, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_49 :
    pcp089_odBoxOk 5
      ⟨9381, 9445, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_50 :
    pcp089_odBoxOk 5
      ⟨9445, 9509, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_51 :
    pcp089_odBoxOk 5
      ⟨9509, 9573, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_52 :
    pcp089_odBoxOk 5
      ⟨9573, 9701, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_53 :
    pcp089_odBoxOk 5
      ⟨9701, 9829, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_54 :
    pcp089_odBoxOk 5
      ⟨9829, 9957, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_55 :
    pcp089_odBoxOk 5
      ⟨9957, 10085, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_56 :
    pcp089_odBoxOk 5
      ⟨10085, 10213, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_57 :
    pcp089_odBoxOk 5
      ⟨10213, 10341, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_58 :
    pcp089_odBoxOk 5
      ⟨10341, 10469, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_59 :
    pcp089_odBoxOk 5
      ⟨10469, 10597, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_60 :
    pcp089_odBoxOk 5
      ⟨10597, 10725, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_61 :
    pcp089_odBoxOk 5
      ⟨10725, 10853, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_62 :
    pcp089_odBoxOk 5
      ⟨10853, 10981, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_63 :
    pcp089_odBoxOk 5
      ⟨10981, 11109, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_64 :
    pcp089_odBoxOk 5
      ⟨11109, 11237, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_65 :
    pcp089_odBoxOk 5
      ⟨11237, 11365, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_66 :
    pcp089_odBoxOk 5
      ⟨11365, 11621, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_67 :
    pcp089_odBoxOk 5
      ⟨11621, 11877, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_68 :
    pcp089_odBoxOk 5
      ⟨11877, 12133, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_69 :
    pcp089_odBoxOk 5
      ⟨12133, 12389, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_70 :
    pcp089_odBoxOk 5
      ⟨12389, 12645, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_71 :
    pcp089_odBoxOk 5
      ⟨12645, 12901, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_72 :
    pcp089_odBoxOk 5
      ⟨12901, 13157, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_73 :
    pcp089_odBoxOk 5
      ⟨13157, 13413, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_74 :
    pcp089_odBoxOk 5
      ⟨13413, 13669, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_75 :
    pcp089_odBoxOk 5
      ⟨13669, 13925, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_76 :
    pcp089_odBoxOk 5
      ⟨13925, 14181, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_77 :
    pcp089_odBoxOk 5
      ⟨14181, 14437, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_78 :
    pcp089_odBoxOk 5
      ⟨14437, 14693, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_79 :
    pcp089_odBoxOk 5
      ⟨14693, 15205, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_80 :
    pcp089_odBoxOk 5
      ⟨15205, 15717, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_81 :
    pcp089_odBoxOk 5
      ⟨15717, 16229, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_82 :
    pcp089_odBoxOk 5
      ⟨16229, 16741, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_83 :
    pcp089_odBoxOk 5
      ⟨16741, 17253, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_84 :
    pcp089_odBoxOk 5
      ⟨17253, 17765, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_85 :
    pcp089_odBoxOk 5
      ⟨17765, 18277, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_86 :
    pcp089_odBoxOk 5
      ⟨18277, 18789, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_87 :
    pcp089_odBoxOk 5
      ⟨18789, 19301, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_88 :
    pcp089_odBoxOk 5
      ⟨19301, 19813, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_89 :
    pcp089_odBoxOk 5
      ⟨19813, 20325, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_90 :
    pcp089_odBoxOk 5
      ⟨20325, 20837, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_91 :
    pcp089_odBoxOk 5
      ⟨20837, 21349, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_92 :
    pcp089_odBoxOk 5
      ⟨21349, 22373, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_93 :
    pcp089_odBoxOk 5
      ⟨22373, 23397, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_94 :
    pcp089_odBoxOk 5
      ⟨23397, 24421, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_95 :
    pcp089_odBoxOk 5
      ⟨24421, 25445, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_96 :
    pcp089_odBoxOk 5
      ⟨25445, 26469, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_97 :
    pcp089_odBoxOk 5
      ⟨26469, 27493, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_98 :
    pcp089_odBoxOk 5
      ⟨27493, 28517, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_99 :
    pcp089_odBoxOk 5
      ⟨28517, 29541, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_100 :
    pcp089_odBoxOk 5
      ⟨29541, 30565, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_101 :
    pcp089_odBoxOk 5
      ⟨30565, 31589, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_102 :
    pcp089_odBoxOk 5
      ⟨31589, 32613, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_103 :
    pcp089_odBoxOk 5
      ⟨32613, 33637, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_104 :
    pcp089_odBoxOk 5
      ⟨33637, 34661, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_105 :
    pcp089_odBoxOk 5
      ⟨34661, 35685, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_106 :
    pcp089_odBoxOk 5
      ⟨35685, 37733, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_107 :
    pcp089_odBoxOk 5
      ⟨37733, 39781, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_108 :
    pcp089_odBoxOk 5
      ⟨39781, 41829, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_109 :
    pcp089_odBoxOk 5
      ⟨41829, 43877, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_110 :
    pcp089_odBoxOk 5
      ⟨43877, 45925, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_111 :
    pcp089_odBoxOk 5
      ⟨91850, 95077, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od5_s1_112 :
    pcp089_odBoxOk 5
      ⟨95077, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨6711, 6713, 1024, 48, 12, 1, false⟩, ⟨6713, 6717, 1024, 48, 12, 1, false⟩,
   ⟨6717, 6725, 1024, 42, 12, 1, false⟩, ⟨6725, 6741, 1024, 42, 12, 1, false⟩,
   ⟨6741, 6757, 1024, 42, 12, 1, false⟩, ⟨6757, 6789, 1024, 42, 12, 1, false⟩,
   ⟨6789, 6821, 1024, 42, 11, 1, false⟩, ⟨6821, 6853, 1024, 42, 11, 1, false⟩,
   ⟨6853, 6885, 1024, 42, 10, 1, false⟩, ⟨6885, 6917, 1024, 42, 10, 1, false⟩,
   ⟨6917, 6949, 1024, 42, 10, 1, false⟩, ⟨6949, 7013, 1024, 42, 12, 1, false⟩,
   ⟨7013, 7077, 1024, 42, 10, 1, false⟩, ⟨7077, 7141, 1024, 42, 10, 1, false⟩,
   ⟨7141, 7205, 1024, 42, 10, 1, false⟩, ⟨7205, 7269, 1024, 41, 9, 1, false⟩,
   ⟨7269, 7333, 1024, 41, 9, 1, false⟩, ⟨7333, 7397, 1024, 41, 9, 1, false⟩,
   ⟨7397, 7461, 1024, 41, 9, 1, false⟩, ⟨7461, 7525, 1024, 41, 9, 1, false⟩,
   ⟨7525, 7589, 1024, 41, 9, 1, false⟩, ⟨7589, 7653, 1024, 41, 9, 1, false⟩,
   ⟨7653, 7717, 1024, 41, 8, 1, false⟩, ⟨7717, 7781, 1024, 41, 8, 1, false⟩,
   ⟨7781, 7845, 1024, 41, 8, 1, false⟩, ⟨7845, 7909, 1024, 41, 8, 1, false⟩,
   ⟨7909, 7973, 1024, 41, 8, 1, false⟩, ⟨7973, 8037, 1024, 41, 8, 1, false⟩,
   ⟨8037, 8101, 1024, 41, 8, 1, false⟩, ⟨8101, 8165, 1024, 41, 8, 1, false⟩,
   ⟨8165, 8229, 1024, 41, 8, 1, false⟩, ⟨8229, 8293, 1024, 40, 8, 1, false⟩,
   ⟨8293, 8357, 1024, 40, 8, 1, false⟩, ⟨8357, 8421, 1024, 40, 8, 1, false⟩,
   ⟨8421, 8485, 1024, 40, 8, 1, false⟩, ⟨8485, 8549, 1024, 40, 8, 1, false⟩,
   ⟨8549, 8613, 1024, 40, 8, 1, false⟩, ⟨8613, 8677, 1024, 40, 8, 1, false⟩,
   ⟨8677, 8741, 1024, 40, 8, 1, false⟩, ⟨8741, 8805, 1024, 40, 8, 1, false⟩,
   ⟨8805, 8869, 1024, 40, 8, 1, false⟩, ⟨8869, 8933, 1024, 40, 8, 1, false⟩,
   ⟨8933, 8997, 1024, 40, 8, 1, false⟩, ⟨8997, 9061, 1024, 40, 8, 1, false⟩,
   ⟨9061, 9125, 1024, 40, 8, 1, false⟩, ⟨9125, 9189, 1024, 40, 8, 1, false⟩,
   ⟨9189, 9253, 1024, 40, 8, 1, false⟩, ⟨9253, 9317, 1024, 39, 7, 1, false⟩,
   ⟨9317, 9381, 1024, 39, 7, 1, false⟩, ⟨9381, 9445, 1024, 39, 7, 1, false⟩,
   ⟨9445, 9509, 1024, 39, 7, 1, false⟩, ⟨9509, 9573, 1024, 39, 7, 1, false⟩,
   ⟨9573, 9701, 1024, 39, 11, 1, false⟩, ⟨9701, 9829, 1024, 39, 9, 1, false⟩,
   ⟨9829, 9957, 1024, 39, 8, 1, false⟩, ⟨9957, 10085, 1024, 39, 8, 1, false⟩,
   ⟨10085, 10213, 1024, 39, 7, 1, false⟩, ⟨10213, 10341, 1024, 39, 7, 1, false⟩,
   ⟨10341, 10469, 1024, 38, 7, 1, false⟩, ⟨10469, 10597, 1024, 38, 7, 1, false⟩]
def pcp089_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨10597, 10725, 1024, 38, 7, 1, false⟩, ⟨10725, 10853, 1024, 38, 6, 1, false⟩,
   ⟨10853, 10981, 1024, 38, 6, 1, false⟩, ⟨10981, 11109, 1024, 38, 6, 1, false⟩,
   ⟨11109, 11237, 1024, 38, 6, 1, false⟩, ⟨11237, 11365, 1024, 38, 6, 1, false⟩,
   ⟨11365, 11621, 1024, 37, 9, 1, false⟩, ⟨11621, 11877, 1024, 37, 7, 1, false⟩,
   ⟨11877, 12133, 1024, 37, 7, 1, false⟩, ⟨12133, 12389, 1024, 37, 6, 1, false⟩,
   ⟨12389, 12645, 1024, 36, 6, 1, false⟩, ⟨12645, 12901, 1024, 36, 6, 1, false⟩,
   ⟨12901, 13157, 1024, 36, 5, 1, false⟩, ⟨13157, 13413, 1024, 36, 5, 1, false⟩,
   ⟨13413, 13669, 1024, 35, 5, 1, false⟩, ⟨13669, 13925, 1024, 35, 5, 1, false⟩,
   ⟨13925, 14181, 1024, 35, 5, 1, false⟩, ⟨14181, 14437, 1024, 35, 5, 1, false⟩,
   ⟨14437, 14693, 1024, 34, 5, 1, false⟩, ⟨14693, 15205, 1024, 34, 7, 1, false⟩,
   ⟨15205, 15717, 1024, 34, 6, 1, false⟩, ⟨15717, 16229, 1024, 33, 6, 1, false⟩,
   ⟨16229, 16741, 1024, 33, 5, 1, false⟩, ⟨16741, 17253, 1024, 32, 5, 1, false⟩,
   ⟨17253, 17765, 1024, 32, 5, 1, false⟩, ⟨17765, 18277, 1024, 31, 5, 1, false⟩,
   ⟨18277, 18789, 1024, 31, 5, 1, false⟩, ⟨18789, 19301, 1024, 30, 5, 1, false⟩,
   ⟨19301, 19813, 1024, 30, 7, 0, false⟩, ⟨19813, 20325, 1024, 29, 5, 0, false⟩,
   ⟨20325, 20837, 1024, 29, 5, 0, false⟩, ⟨20837, 21349, 1024, 28, 5, 0, false⟩,
   ⟨21349, 22373, 1024, 28, 7, 1, false⟩, ⟨22373, 23397, 1024, 27, 6, 1, false⟩,
   ⟨23397, 24421, 1024, 26, 5, 1, false⟩, ⟨24421, 25445, 1024, 25, 6, 0, false⟩,
   ⟨25445, 26469, 1024, 24, 5, 0, false⟩, ⟨26469, 27493, 1024, 23, 5, 0, false⟩,
   ⟨27493, 28517, 1024, 22, 5, 0, false⟩, ⟨28517, 29541, 1024, 21, 5, 0, false⟩,
   ⟨29541, 30565, 1024, 20, 4, 0, false⟩, ⟨30565, 31589, 1024, 19, 4, 0, false⟩,
   ⟨31589, 32613, 1024, 18, 4, 0, false⟩, ⟨32613, 33637, 1024, 17, 4, 0, false⟩,
   ⟨33637, 34661, 1024, 16, 4, 0, false⟩, ⟨34661, 35685, 1024, 15, 4, 0, false⟩,
   ⟨35685, 37733, 1024, 14, 6, 1, false⟩, ⟨37733, 39781, 1024, 12, 6, 0, false⟩,
   ⟨39781, 41829, 1024, 10, 5, 0, false⟩, ⟨41829, 43877, 1024, 8, 5, 0, false⟩,
   ⟨43877, 45925, 1024, 6, 5, 0, false⟩, ⟨91850, 95077, 2048, 4, 3, 0, false⟩,
   ⟨95077, 98304, 2048, 2, 2, 0, false⟩]
def pcp089_od5_s1_boxes : List OddFastBox :=
  pcp089_od5_s1_boxes_c0 ++ pcp089_od5_s1_boxes_c1
private theorem pcp089_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 5 48 1 98304 2048
      10597 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 5 48 1 98304 2048
      6711 1024 (pcp089_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_59 <|
  hr
private theorem pcp089_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 5 48 1 98304 2048
      10597 1024 pcp089_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od5_s1_112 <|
  checkOddSegFast_nil (by decide)
theorem pcp089_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 5 48 1 98304 2048
      6711 1024 pcp089_od5_s1_boxes = true :=
  pcp089_od5_s1_ok_s0 <|
  pcp089_od5_s1_ok_last

theorem pcp089_od5_s1 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 5
        6711 1024 98304 2048) :=
  pcp089_oddSeg 5 6711 1024 (by decide) 98304 2048 (by decide)
    pcp089_od5_s1_boxes rfl pcp089_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
