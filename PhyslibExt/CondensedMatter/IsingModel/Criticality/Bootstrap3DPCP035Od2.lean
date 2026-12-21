/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP035Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[533/400,537/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp035_od2_s0_0 :
    pcp035_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od2_s0_1 :
    pcp035_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od2_s0_2 :
    pcp035_odBoxOk 2
      ⟨50, 51, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od2_s0_3 :
    pcp035_odBoxOk 2
      ⟨102, 103, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp035_od2_s0_4 :
    pcp035_odBoxOk 2
      ⟨824, 825, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp035_od2_s0_5 :
    pcp035_odBoxOk 2
      ⟨3300, 3301, 1024, 51, 19, 4, true⟩ = true := by
  decide +kernel
def pcp035_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 15, 1, true⟩,
   ⟨102, 103, 32, 45, 14, 4, true⟩, ⟨824, 825, 256, 51, 15, 4, true⟩,
   ⟨3300, 3301, 1024, 51, 19, 4, true⟩]
theorem pcp035_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 2 48 1 3301 1024 48 16 pcp035_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp035_od2_s0 :
    OnRect 1030 1034 2665 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 2
        48 16 3301 1024) :=
  pcp035_oddSeg 2 48 16 (by decide) 3301 1024 (by decide)
    pcp035_od2_s0_boxes rfl pcp035_od2_s0_ok

theorem pcp035_od2_s1_0 :
    pcp035_odBoxOk 2
      ⟨5749, 5751, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_1 :
    pcp035_odBoxOk 2
      ⟨5751, 5755, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_2 :
    pcp035_odBoxOk 2
      ⟨5755, 5763, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_3 :
    pcp035_odBoxOk 2
      ⟨5763, 5779, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_4 :
    pcp035_odBoxOk 2
      ⟨5779, 5795, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_5 :
    pcp035_odBoxOk 2
      ⟨5795, 5827, 1024, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_6 :
    pcp035_odBoxOk 2
      ⟨5827, 5859, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_7 :
    pcp035_odBoxOk 2
      ⟨5859, 5891, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_8 :
    pcp035_odBoxOk 2
      ⟨5891, 5923, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_9 :
    pcp035_odBoxOk 2
      ⟨5923, 5955, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_10 :
    pcp035_odBoxOk 2
      ⟨5955, 5987, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_11 :
    pcp035_odBoxOk 2
      ⟨5987, 6019, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_12 :
    pcp035_odBoxOk 2
      ⟨6019, 6051, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_13 :
    pcp035_odBoxOk 2
      ⟨6051, 6083, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_14 :
    pcp035_odBoxOk 2
      ⟨6083, 6115, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_15 :
    pcp035_odBoxOk 2
      ⟨6115, 6147, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_16 :
    pcp035_odBoxOk 2
      ⟨6147, 6179, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_17 :
    pcp035_odBoxOk 2
      ⟨6179, 6243, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_18 :
    pcp035_odBoxOk 2
      ⟨6243, 6307, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_19 :
    pcp035_odBoxOk 2
      ⟨6307, 6371, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_20 :
    pcp035_odBoxOk 2
      ⟨6371, 6435, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_21 :
    pcp035_odBoxOk 2
      ⟨6435, 6499, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_22 :
    pcp035_odBoxOk 2
      ⟨6499, 6563, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_23 :
    pcp035_odBoxOk 2
      ⟨6563, 6627, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_24 :
    pcp035_odBoxOk 2
      ⟨6627, 6691, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_25 :
    pcp035_odBoxOk 2
      ⟨6691, 6755, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_26 :
    pcp035_odBoxOk 2
      ⟨6755, 6819, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_27 :
    pcp035_odBoxOk 2
      ⟨6819, 6883, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_28 :
    pcp035_odBoxOk 2
      ⟨6883, 6947, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_29 :
    pcp035_odBoxOk 2
      ⟨6947, 7011, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_30 :
    pcp035_odBoxOk 2
      ⟨7011, 7075, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_31 :
    pcp035_odBoxOk 2
      ⟨7075, 7139, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_32 :
    pcp035_odBoxOk 2
      ⟨7139, 7203, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_33 :
    pcp035_odBoxOk 2
      ⟨7203, 7267, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_34 :
    pcp035_odBoxOk 2
      ⟨7267, 7331, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_35 :
    pcp035_odBoxOk 2
      ⟨7331, 7395, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_36 :
    pcp035_odBoxOk 2
      ⟨7395, 7459, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_37 :
    pcp035_odBoxOk 2
      ⟨7459, 7523, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_38 :
    pcp035_odBoxOk 2
      ⟨7523, 7587, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_39 :
    pcp035_odBoxOk 2
      ⟨7587, 7651, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_40 :
    pcp035_odBoxOk 2
      ⟨7651, 7715, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_41 :
    pcp035_odBoxOk 2
      ⟨7715, 7779, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_42 :
    pcp035_odBoxOk 2
      ⟨7779, 7843, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_43 :
    pcp035_odBoxOk 2
      ⟨7843, 7907, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_44 :
    pcp035_odBoxOk 2
      ⟨7907, 7971, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_45 :
    pcp035_odBoxOk 2
      ⟨7971, 8035, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_46 :
    pcp035_odBoxOk 2
      ⟨8035, 8099, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_47 :
    pcp035_odBoxOk 2
      ⟨8099, 8163, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_48 :
    pcp035_odBoxOk 2
      ⟨8163, 8227, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_49 :
    pcp035_odBoxOk 2
      ⟨8227, 8291, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_50 :
    pcp035_odBoxOk 2
      ⟨8291, 8355, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_51 :
    pcp035_odBoxOk 2
      ⟨8355, 8419, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_52 :
    pcp035_odBoxOk 2
      ⟨8419, 8483, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_53 :
    pcp035_odBoxOk 2
      ⟨8483, 8547, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_54 :
    pcp035_odBoxOk 2
      ⟨8547, 8611, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_55 :
    pcp035_odBoxOk 2
      ⟨8611, 8675, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_56 :
    pcp035_odBoxOk 2
      ⟨8675, 8739, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_57 :
    pcp035_odBoxOk 2
      ⟨8739, 8803, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_58 :
    pcp035_odBoxOk 2
      ⟨8803, 8867, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_59 :
    pcp035_odBoxOk 2
      ⟨8867, 8931, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_60 :
    pcp035_odBoxOk 2
      ⟨8931, 8995, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_61 :
    pcp035_odBoxOk 2
      ⟨8995, 9123, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_62 :
    pcp035_odBoxOk 2
      ⟨9123, 9251, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_63 :
    pcp035_odBoxOk 2
      ⟨9251, 9379, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_64 :
    pcp035_odBoxOk 2
      ⟨9379, 9507, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_65 :
    pcp035_odBoxOk 2
      ⟨9507, 9635, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_66 :
    pcp035_odBoxOk 2
      ⟨9635, 9763, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_67 :
    pcp035_odBoxOk 2
      ⟨9763, 9891, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_68 :
    pcp035_odBoxOk 2
      ⟨9891, 10019, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_69 :
    pcp035_odBoxOk 2
      ⟨10019, 10147, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_70 :
    pcp035_odBoxOk 2
      ⟨10147, 10275, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_71 :
    pcp035_odBoxOk 2
      ⟨10275, 10403, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_72 :
    pcp035_odBoxOk 2
      ⟨10403, 10531, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_73 :
    pcp035_odBoxOk 2
      ⟨10531, 10659, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_74 :
    pcp035_odBoxOk 2
      ⟨10659, 10787, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_75 :
    pcp035_odBoxOk 2
      ⟨10787, 10915, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_76 :
    pcp035_odBoxOk 2
      ⟨10915, 11043, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_77 :
    pcp035_odBoxOk 2
      ⟨11043, 11171, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_78 :
    pcp035_odBoxOk 2
      ⟨11171, 11299, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_79 :
    pcp035_odBoxOk 2
      ⟨11299, 11427, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_80 :
    pcp035_odBoxOk 2
      ⟨11427, 11555, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_81 :
    pcp035_odBoxOk 2
      ⟨11555, 11683, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_82 :
    pcp035_odBoxOk 2
      ⟨11683, 11811, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_83 :
    pcp035_odBoxOk 2
      ⟨11811, 12067, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_84 :
    pcp035_odBoxOk 2
      ⟨12067, 12323, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_85 :
    pcp035_odBoxOk 2
      ⟨12323, 12579, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_86 :
    pcp035_odBoxOk 2
      ⟨12579, 12835, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_87 :
    pcp035_odBoxOk 2
      ⟨12835, 13091, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_88 :
    pcp035_odBoxOk 2
      ⟨13091, 13347, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_89 :
    pcp035_odBoxOk 2
      ⟨13347, 13603, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_90 :
    pcp035_odBoxOk 2
      ⟨13603, 13859, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_91 :
    pcp035_odBoxOk 2
      ⟨13859, 14115, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_92 :
    pcp035_odBoxOk 2
      ⟨14115, 14371, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_93 :
    pcp035_odBoxOk 2
      ⟨14371, 14627, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_94 :
    pcp035_odBoxOk 2
      ⟨14627, 14883, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_95 :
    pcp035_odBoxOk 2
      ⟨14883, 15139, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_96 :
    pcp035_odBoxOk 2
      ⟨15139, 15395, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_97 :
    pcp035_odBoxOk 2
      ⟨15395, 15651, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_98 :
    pcp035_odBoxOk 2
      ⟨15651, 15907, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_99 :
    pcp035_odBoxOk 2
      ⟨15907, 16163, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_100 :
    pcp035_odBoxOk 2
      ⟨16163, 16675, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_101 :
    pcp035_odBoxOk 2
      ⟨16675, 17187, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_102 :
    pcp035_odBoxOk 2
      ⟨17187, 17699, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_103 :
    pcp035_odBoxOk 2
      ⟨17699, 18211, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_104 :
    pcp035_odBoxOk 2
      ⟨18211, 18723, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_105 :
    pcp035_odBoxOk 2
      ⟨18723, 19235, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_106 :
    pcp035_odBoxOk 2
      ⟨19235, 19747, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_107 :
    pcp035_odBoxOk 2
      ⟨19747, 20259, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_108 :
    pcp035_odBoxOk 2
      ⟨20259, 20771, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_109 :
    pcp035_odBoxOk 2
      ⟨20771, 21283, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_110 :
    pcp035_odBoxOk 2
      ⟨21283, 21795, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_111 :
    pcp035_odBoxOk 2
      ⟨21795, 22307, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_112 :
    pcp035_odBoxOk 2
      ⟨22307, 22819, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_113 :
    pcp035_odBoxOk 2
      ⟨22819, 23331, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_114 :
    pcp035_odBoxOk 2
      ⟨23331, 23843, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_115 :
    pcp035_odBoxOk 2
      ⟨23843, 24355, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_116 :
    pcp035_odBoxOk 2
      ⟨24355, 25379, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_117 :
    pcp035_odBoxOk 2
      ⟨25379, 26403, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_118 :
    pcp035_odBoxOk 2
      ⟨26403, 27427, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_119 :
    pcp035_odBoxOk 2
      ⟨27427, 28451, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_120 :
    pcp035_odBoxOk 2
      ⟨28451, 29475, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_121 :
    pcp035_odBoxOk 2
      ⟨29475, 30499, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_122 :
    pcp035_odBoxOk 2
      ⟨30499, 31523, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_123 :
    pcp035_odBoxOk 2
      ⟨31523, 32547, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_124 :
    pcp035_odBoxOk 2
      ⟨32547, 33571, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_125 :
    pcp035_odBoxOk 2
      ⟨33571, 34595, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_126 :
    pcp035_odBoxOk 2
      ⟨34595, 35619, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_127 :
    pcp035_odBoxOk 2
      ⟨35619, 36643, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_128 :
    pcp035_odBoxOk 2
      ⟨36643, 37667, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_129 :
    pcp035_odBoxOk 2
      ⟨37667, 38691, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_130 :
    pcp035_odBoxOk 2
      ⟨38691, 39715, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_131 :
    pcp035_odBoxOk 2
      ⟨39715, 41763, 1024, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_132 :
    pcp035_odBoxOk 2
      ⟨41763, 43811, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_133 :
    pcp035_odBoxOk 2
      ⟨43811, 45859, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_134 :
    pcp035_odBoxOk 2
      ⟨91718, 95011, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od2_s1_135 :
    pcp035_odBoxOk 2
      ⟨95011, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp035_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5749, 5751, 1024, 49, 13, 1, false⟩, ⟨5751, 5755, 1024, 49, 13, 1, false⟩,
   ⟨5755, 5763, 1024, 43, 13, 1, false⟩, ⟨5763, 5779, 1024, 43, 13, 1, false⟩,
   ⟨5779, 5795, 1024, 43, 12, 1, false⟩, ⟨5795, 5827, 1024, 43, 13, 2, false⟩,
   ⟨5827, 5859, 1024, 43, 12, 1, false⟩, ⟨5859, 5891, 1024, 43, 11, 1, false⟩,
   ⟨5891, 5923, 1024, 43, 11, 1, false⟩, ⟨5923, 5955, 1024, 43, 11, 1, false⟩,
   ⟨5955, 5987, 1024, 43, 11, 1, false⟩, ⟨5987, 6019, 1024, 43, 10, 1, false⟩,
   ⟨6019, 6051, 1024, 43, 10, 1, false⟩, ⟨6051, 6083, 1024, 43, 10, 1, false⟩,
   ⟨6083, 6115, 1024, 43, 10, 1, false⟩, ⟨6115, 6147, 1024, 43, 9, 1, false⟩,
   ⟨6147, 6179, 1024, 42, 9, 1, false⟩, ⟨6179, 6243, 1024, 42, 13, 1, false⟩,
   ⟨6243, 6307, 1024, 42, 11, 1, false⟩, ⟨6307, 6371, 1024, 42, 11, 1, false⟩,
   ⟨6371, 6435, 1024, 42, 11, 1, false⟩, ⟨6435, 6499, 1024, 42, 10, 1, false⟩,
   ⟨6499, 6563, 1024, 42, 10, 1, false⟩, ⟨6563, 6627, 1024, 42, 9, 1, false⟩,
   ⟨6627, 6691, 1024, 42, 9, 1, false⟩, ⟨6691, 6755, 1024, 42, 9, 1, false⟩,
   ⟨6755, 6819, 1024, 42, 9, 1, false⟩, ⟨6819, 6883, 1024, 42, 9, 1, false⟩,
   ⟨6883, 6947, 1024, 42, 9, 1, false⟩, ⟨6947, 7011, 1024, 42, 9, 1, false⟩,
   ⟨7011, 7075, 1024, 42, 9, 1, false⟩, ⟨7075, 7139, 1024, 42, 9, 1, false⟩,
   ⟨7139, 7203, 1024, 42, 9, 1, false⟩, ⟨7203, 7267, 1024, 41, 9, 1, false⟩,
   ⟨7267, 7331, 1024, 41, 9, 1, false⟩, ⟨7331, 7395, 1024, 41, 9, 1, false⟩,
   ⟨7395, 7459, 1024, 41, 9, 1, false⟩, ⟨7459, 7523, 1024, 41, 9, 1, false⟩,
   ⟨7523, 7587, 1024, 41, 9, 1, false⟩, ⟨7587, 7651, 1024, 41, 9, 1, false⟩,
   ⟨7651, 7715, 1024, 41, 8, 1, false⟩, ⟨7715, 7779, 1024, 41, 8, 1, false⟩,
   ⟨7779, 7843, 1024, 41, 8, 1, false⟩, ⟨7843, 7907, 1024, 41, 8, 1, false⟩,
   ⟨7907, 7971, 1024, 41, 8, 1, false⟩, ⟨7971, 8035, 1024, 41, 8, 1, false⟩,
   ⟨8035, 8099, 1024, 41, 7, 1, false⟩, ⟨8099, 8163, 1024, 41, 7, 1, false⟩,
   ⟨8163, 8227, 1024, 41, 7, 1, false⟩, ⟨8227, 8291, 1024, 40, 7, 1, false⟩,
   ⟨8291, 8355, 1024, 40, 7, 1, false⟩, ⟨8355, 8419, 1024, 40, 7, 1, false⟩,
   ⟨8419, 8483, 1024, 40, 7, 1, false⟩, ⟨8483, 8547, 1024, 40, 7, 1, false⟩,
   ⟨8547, 8611, 1024, 40, 7, 1, false⟩, ⟨8611, 8675, 1024, 40, 7, 1, false⟩,
   ⟨8675, 8739, 1024, 40, 7, 1, false⟩, ⟨8739, 8803, 1024, 40, 7, 1, false⟩,
   ⟨8803, 8867, 1024, 40, 7, 1, false⟩, ⟨8867, 8931, 1024, 40, 7, 1, false⟩]
def pcp035_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨8931, 8995, 1024, 40, 7, 1, false⟩, ⟨8995, 9123, 1024, 40, 11, 1, false⟩,
   ⟨9123, 9251, 1024, 40, 9, 1, false⟩, ⟨9251, 9379, 1024, 39, 9, 1, false⟩,
   ⟨9379, 9507, 1024, 39, 8, 1, false⟩, ⟨9507, 9635, 1024, 39, 7, 1, false⟩,
   ⟨9635, 9763, 1024, 39, 7, 1, false⟩, ⟨9763, 9891, 1024, 39, 7, 1, false⟩,
   ⟨9891, 10019, 1024, 39, 7, 1, false⟩, ⟨10019, 10147, 1024, 39, 7, 1, false⟩,
   ⟨10147, 10275, 1024, 39, 7, 1, false⟩, ⟨10275, 10403, 1024, 38, 7, 1, false⟩,
   ⟨10403, 10531, 1024, 38, 7, 1, false⟩, ⟨10531, 10659, 1024, 38, 7, 1, false⟩,
   ⟨10659, 10787, 1024, 38, 7, 1, false⟩, ⟨10787, 10915, 1024, 38, 6, 1, false⟩,
   ⟨10915, 11043, 1024, 38, 6, 1, false⟩, ⟨11043, 11171, 1024, 38, 6, 1, false⟩,
   ⟨11171, 11299, 1024, 38, 5, 1, false⟩, ⟨11299, 11427, 1024, 37, 5, 1, false⟩,
   ⟨11427, 11555, 1024, 37, 5, 1, false⟩, ⟨11555, 11683, 1024, 37, 5, 1, false⟩,
   ⟨11683, 11811, 1024, 37, 5, 1, false⟩, ⟨11811, 12067, 1024, 37, 9, 1, false⟩,
   ⟨12067, 12323, 1024, 37, 7, 1, false⟩, ⟨12323, 12579, 1024, 36, 7, 1, false⟩,
   ⟨12579, 12835, 1024, 36, 7, 1, false⟩, ⟨12835, 13091, 1024, 36, 6, 1, false⟩,
   ⟨13091, 13347, 1024, 36, 5, 1, false⟩, ⟨13347, 13603, 1024, 35, 5, 1, false⟩,
   ⟨13603, 13859, 1024, 35, 5, 1, false⟩, ⟨13859, 14115, 1024, 35, 5, 1, false⟩,
   ⟨14115, 14371, 1024, 35, 5, 1, false⟩, ⟨14371, 14627, 1024, 34, 5, 1, false⟩,
   ⟨14627, 14883, 1024, 34, 5, 1, false⟩, ⟨14883, 15139, 1024, 34, 5, 1, false⟩,
   ⟨15139, 15395, 1024, 34, 5, 1, false⟩, ⟨15395, 15651, 1024, 33, 5, 1, false⟩,
   ⟨15651, 15907, 1024, 33, 5, 1, false⟩, ⟨15907, 16163, 1024, 33, 5, 1, false⟩,
   ⟨16163, 16675, 1024, 33, 7, 1, false⟩, ⟨16675, 17187, 1024, 32, 6, 1, false⟩,
   ⟨17187, 17699, 1024, 32, 5, 1, false⟩, ⟨17699, 18211, 1024, 31, 5, 1, false⟩,
   ⟨18211, 18723, 1024, 31, 5, 1, false⟩, ⟨18723, 19235, 1024, 30, 5, 1, false⟩,
   ⟨19235, 19747, 1024, 30, 5, 1, false⟩, ⟨19747, 20259, 1024, 29, 5, 1, false⟩,
   ⟨20259, 20771, 1024, 29, 5, 1, false⟩, ⟨20771, 21283, 1024, 28, 5, 1, false⟩,
   ⟨21283, 21795, 1024, 28, 4, 1, false⟩, ⟨21795, 22307, 1024, 27, 4, 1, false⟩,
   ⟨22307, 22819, 1024, 27, 4, 1, false⟩, ⟨22819, 23331, 1024, 26, 6, 0, false⟩,
   ⟨23331, 23843, 1024, 26, 5, 0, false⟩, ⟨23843, 24355, 1024, 25, 5, 0, false⟩,
   ⟨24355, 25379, 1024, 25, 6, 1, false⟩, ⟨25379, 26403, 1024, 24, 5, 1, false⟩,
   ⟨26403, 27427, 1024, 23, 5, 1, false⟩, ⟨27427, 28451, 1024, 22, 6, 0, false⟩]
def pcp035_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨28451, 29475, 1024, 21, 5, 0, false⟩, ⟨29475, 30499, 1024, 20, 5, 0, false⟩,
   ⟨30499, 31523, 1024, 19, 5, 0, false⟩, ⟨31523, 32547, 1024, 18, 5, 0, false⟩,
   ⟨32547, 33571, 1024, 17, 5, 0, false⟩, ⟨33571, 34595, 1024, 16, 4, 0, false⟩,
   ⟨34595, 35619, 1024, 15, 4, 0, false⟩, ⟨35619, 36643, 1024, 14, 4, 0, false⟩,
   ⟨36643, 37667, 1024, 13, 4, 0, false⟩, ⟨37667, 38691, 1024, 12, 4, 0, false⟩,
   ⟨38691, 39715, 1024, 11, 4, 0, false⟩, ⟨39715, 41763, 1024, 10, 6, 1, false⟩,
   ⟨41763, 43811, 1024, 8, 6, 0, false⟩, ⟨43811, 45859, 1024, 6, 5, 0, false⟩,
   ⟨91718, 95011, 2048, 4, 3, 0, false⟩, ⟨95011, 98304, 2048, 2, 2, 0, false⟩]
def pcp035_od2_s1_boxes : List OddFastBox :=
  pcp035_od2_s1_boxes_c0 ++ pcp035_od2_s1_boxes_c1 ++ pcp035_od2_s1_boxes_c2
private theorem pcp035_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 2 48 1 98304 2048
      8931 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 2 48 1 98304 2048
      5749 1024 (pcp035_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_59 <|
  hr
private theorem pcp035_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 2 48 1 98304 2048
      28451 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 2 48 1 98304 2048
      8931 1024 (pcp035_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_119 <|
  hr
private theorem pcp035_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 2 48 1 98304 2048
      28451 1024 pcp035_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od2_s1_135 <|
  checkOddSegFast_nil (by decide)
theorem pcp035_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 2 48 1 98304 2048
      5749 1024 pcp035_od2_s1_boxes = true :=
  pcp035_od2_s1_ok_s0 <|
  pcp035_od2_s1_ok_s1 <|
  pcp035_od2_s1_ok_last

theorem pcp035_od2_s1 :
    OnRect 1030 1034 2665 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 2
        5749 1024 98304 2048) :=
  pcp035_oddSeg 2 5749 1024 (by decide) 98304 2048 (by decide)
    pcp035_od2_s1_boxes rfl pcp035_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
