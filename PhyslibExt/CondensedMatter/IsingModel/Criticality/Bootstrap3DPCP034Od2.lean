/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP034Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp034_od2_s0_0 :
    pcp034_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od2_s0_1 :
    pcp034_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od2_s0_2 :
    pcp034_odBoxOk 2
      ⟨50, 51, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od2_s0_3 :
    pcp034_odBoxOk 2
      ⟨102, 103, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp034_od2_s0_4 :
    pcp034_odBoxOk 2
      ⟨824, 825, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp034_od2_s0_5 :
    pcp034_odBoxOk 2
      ⟨3300, 3301, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
def pcp034_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 15, 1, true⟩,
   ⟨102, 103, 32, 45, 14, 4, true⟩, ⟨824, 825, 256, 51, 15, 4, true⟩,
   ⟨3300, 3301, 1024, 51, 17, 4, true⟩]
theorem pcp034_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 2 48 1 3301 1024 48 16 pcp034_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp034_od2_s0 :
    OnRect 515 517 1320 1330 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 2
        48 16 3301 1024) :=
  pcp034_oddSeg 2 48 16 (by decide) 3301 1024 (by decide)
    pcp034_od2_s0_boxes rfl pcp034_od2_s0_ok

theorem pcp034_od2_s1_0 :
    pcp034_odBoxOk 2
      ⟨5701, 5703, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_1 :
    pcp034_odBoxOk 2
      ⟨5703, 5707, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_2 :
    pcp034_odBoxOk 2
      ⟨5707, 5715, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_3 :
    pcp034_odBoxOk 2
      ⟨5715, 5731, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_4 :
    pcp034_odBoxOk 2
      ⟨5731, 5747, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_5 :
    pcp034_odBoxOk 2
      ⟨5747, 5779, 1024, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_6 :
    pcp034_odBoxOk 2
      ⟨5779, 5811, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_7 :
    pcp034_odBoxOk 2
      ⟨5811, 5843, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_8 :
    pcp034_odBoxOk 2
      ⟨5843, 5875, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_9 :
    pcp034_odBoxOk 2
      ⟨5875, 5907, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_10 :
    pcp034_odBoxOk 2
      ⟨5907, 5939, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_11 :
    pcp034_odBoxOk 2
      ⟨5939, 5971, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_12 :
    pcp034_odBoxOk 2
      ⟨5971, 6003, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_13 :
    pcp034_odBoxOk 2
      ⟨6003, 6035, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_14 :
    pcp034_odBoxOk 2
      ⟨6035, 6067, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_15 :
    pcp034_odBoxOk 2
      ⟨6067, 6099, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_16 :
    pcp034_odBoxOk 2
      ⟨6099, 6131, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_17 :
    pcp034_odBoxOk 2
      ⟨6131, 6195, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_18 :
    pcp034_odBoxOk 2
      ⟨6195, 6259, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_19 :
    pcp034_odBoxOk 2
      ⟨6259, 6323, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_20 :
    pcp034_odBoxOk 2
      ⟨6323, 6387, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_21 :
    pcp034_odBoxOk 2
      ⟨6387, 6451, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_22 :
    pcp034_odBoxOk 2
      ⟨6451, 6515, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_23 :
    pcp034_odBoxOk 2
      ⟨6515, 6579, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_24 :
    pcp034_odBoxOk 2
      ⟨6579, 6643, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_25 :
    pcp034_odBoxOk 2
      ⟨6643, 6707, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_26 :
    pcp034_odBoxOk 2
      ⟨6707, 6771, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_27 :
    pcp034_odBoxOk 2
      ⟨6771, 6835, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_28 :
    pcp034_odBoxOk 2
      ⟨6835, 6899, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_29 :
    pcp034_odBoxOk 2
      ⟨6899, 6963, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_30 :
    pcp034_odBoxOk 2
      ⟨6963, 7027, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_31 :
    pcp034_odBoxOk 2
      ⟨7027, 7091, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_32 :
    pcp034_odBoxOk 2
      ⟨7091, 7155, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_33 :
    pcp034_odBoxOk 2
      ⟨7155, 7219, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_34 :
    pcp034_odBoxOk 2
      ⟨7219, 7283, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_35 :
    pcp034_odBoxOk 2
      ⟨7283, 7347, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_36 :
    pcp034_odBoxOk 2
      ⟨7347, 7411, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_37 :
    pcp034_odBoxOk 2
      ⟨7411, 7475, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_38 :
    pcp034_odBoxOk 2
      ⟨7475, 7539, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_39 :
    pcp034_odBoxOk 2
      ⟨7539, 7603, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_40 :
    pcp034_odBoxOk 2
      ⟨7603, 7667, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_41 :
    pcp034_odBoxOk 2
      ⟨7667, 7731, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_42 :
    pcp034_odBoxOk 2
      ⟨7731, 7795, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_43 :
    pcp034_odBoxOk 2
      ⟨7795, 7859, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_44 :
    pcp034_odBoxOk 2
      ⟨7859, 7923, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_45 :
    pcp034_odBoxOk 2
      ⟨7923, 7987, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_46 :
    pcp034_odBoxOk 2
      ⟨7987, 8051, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_47 :
    pcp034_odBoxOk 2
      ⟨8051, 8115, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_48 :
    pcp034_odBoxOk 2
      ⟨8115, 8179, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_49 :
    pcp034_odBoxOk 2
      ⟨8179, 8243, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_50 :
    pcp034_odBoxOk 2
      ⟨8243, 8307, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_51 :
    pcp034_odBoxOk 2
      ⟨8307, 8371, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_52 :
    pcp034_odBoxOk 2
      ⟨8371, 8435, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_53 :
    pcp034_odBoxOk 2
      ⟨8435, 8499, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_54 :
    pcp034_odBoxOk 2
      ⟨8499, 8563, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_55 :
    pcp034_odBoxOk 2
      ⟨8563, 8627, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_56 :
    pcp034_odBoxOk 2
      ⟨8627, 8691, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_57 :
    pcp034_odBoxOk 2
      ⟨8691, 8755, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_58 :
    pcp034_odBoxOk 2
      ⟨8755, 8819, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_59 :
    pcp034_odBoxOk 2
      ⟨8819, 8883, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_60 :
    pcp034_odBoxOk 2
      ⟨8883, 8947, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_61 :
    pcp034_odBoxOk 2
      ⟨8947, 9075, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_62 :
    pcp034_odBoxOk 2
      ⟨9075, 9203, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_63 :
    pcp034_odBoxOk 2
      ⟨9203, 9331, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_64 :
    pcp034_odBoxOk 2
      ⟨9331, 9459, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_65 :
    pcp034_odBoxOk 2
      ⟨9459, 9587, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_66 :
    pcp034_odBoxOk 2
      ⟨9587, 9715, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_67 :
    pcp034_odBoxOk 2
      ⟨9715, 9843, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_68 :
    pcp034_odBoxOk 2
      ⟨9843, 9971, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_69 :
    pcp034_odBoxOk 2
      ⟨9971, 10099, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_70 :
    pcp034_odBoxOk 2
      ⟨10099, 10227, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_71 :
    pcp034_odBoxOk 2
      ⟨10227, 10355, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_72 :
    pcp034_odBoxOk 2
      ⟨10355, 10483, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_73 :
    pcp034_odBoxOk 2
      ⟨10483, 10611, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_74 :
    pcp034_odBoxOk 2
      ⟨10611, 10739, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_75 :
    pcp034_odBoxOk 2
      ⟨10739, 10867, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_76 :
    pcp034_odBoxOk 2
      ⟨10867, 10995, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_77 :
    pcp034_odBoxOk 2
      ⟨10995, 11123, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_78 :
    pcp034_odBoxOk 2
      ⟨11123, 11251, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_79 :
    pcp034_odBoxOk 2
      ⟨11251, 11379, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_80 :
    pcp034_odBoxOk 2
      ⟨11379, 11507, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_81 :
    pcp034_odBoxOk 2
      ⟨11507, 11635, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_82 :
    pcp034_odBoxOk 2
      ⟨11635, 11763, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_83 :
    pcp034_odBoxOk 2
      ⟨11763, 12019, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_84 :
    pcp034_odBoxOk 2
      ⟨12019, 12275, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_85 :
    pcp034_odBoxOk 2
      ⟨12275, 12531, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_86 :
    pcp034_odBoxOk 2
      ⟨12531, 12787, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_87 :
    pcp034_odBoxOk 2
      ⟨12787, 13043, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_88 :
    pcp034_odBoxOk 2
      ⟨13043, 13299, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_89 :
    pcp034_odBoxOk 2
      ⟨13299, 13555, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_90 :
    pcp034_odBoxOk 2
      ⟨13555, 13811, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_91 :
    pcp034_odBoxOk 2
      ⟨13811, 14067, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_92 :
    pcp034_odBoxOk 2
      ⟨14067, 14323, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_93 :
    pcp034_odBoxOk 2
      ⟨14323, 14579, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_94 :
    pcp034_odBoxOk 2
      ⟨14579, 14835, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_95 :
    pcp034_odBoxOk 2
      ⟨14835, 15091, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_96 :
    pcp034_odBoxOk 2
      ⟨15091, 15347, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_97 :
    pcp034_odBoxOk 2
      ⟨15347, 15603, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_98 :
    pcp034_odBoxOk 2
      ⟨15603, 15859, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_99 :
    pcp034_odBoxOk 2
      ⟨15859, 16115, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_100 :
    pcp034_odBoxOk 2
      ⟨16115, 16627, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_101 :
    pcp034_odBoxOk 2
      ⟨16627, 17139, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_102 :
    pcp034_odBoxOk 2
      ⟨17139, 17651, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_103 :
    pcp034_odBoxOk 2
      ⟨17651, 18163, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_104 :
    pcp034_odBoxOk 2
      ⟨18163, 18675, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_105 :
    pcp034_odBoxOk 2
      ⟨18675, 19187, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_106 :
    pcp034_odBoxOk 2
      ⟨19187, 19699, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_107 :
    pcp034_odBoxOk 2
      ⟨19699, 20211, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_108 :
    pcp034_odBoxOk 2
      ⟨20211, 20723, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_109 :
    pcp034_odBoxOk 2
      ⟨20723, 21235, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_110 :
    pcp034_odBoxOk 2
      ⟨21235, 21747, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_111 :
    pcp034_odBoxOk 2
      ⟨21747, 22259, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_112 :
    pcp034_odBoxOk 2
      ⟨22259, 22771, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_113 :
    pcp034_odBoxOk 2
      ⟨22771, 23283, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_114 :
    pcp034_odBoxOk 2
      ⟨23283, 23795, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_115 :
    pcp034_odBoxOk 2
      ⟨23795, 24307, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_116 :
    pcp034_odBoxOk 2
      ⟨24307, 25331, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_117 :
    pcp034_odBoxOk 2
      ⟨25331, 26355, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_118 :
    pcp034_odBoxOk 2
      ⟨26355, 27379, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_119 :
    pcp034_odBoxOk 2
      ⟨27379, 28403, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_120 :
    pcp034_odBoxOk 2
      ⟨28403, 29427, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_121 :
    pcp034_odBoxOk 2
      ⟨29427, 30451, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_122 :
    pcp034_odBoxOk 2
      ⟨30451, 31475, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_123 :
    pcp034_odBoxOk 2
      ⟨31475, 32499, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_124 :
    pcp034_odBoxOk 2
      ⟨32499, 33523, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_125 :
    pcp034_odBoxOk 2
      ⟨33523, 34547, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_126 :
    pcp034_odBoxOk 2
      ⟨34547, 35571, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_127 :
    pcp034_odBoxOk 2
      ⟨35571, 36595, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_128 :
    pcp034_odBoxOk 2
      ⟨36595, 37619, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_129 :
    pcp034_odBoxOk 2
      ⟨37619, 38643, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_130 :
    pcp034_odBoxOk 2
      ⟨38643, 39667, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_131 :
    pcp034_odBoxOk 2
      ⟨39667, 41715, 1024, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_132 :
    pcp034_odBoxOk 2
      ⟨41715, 43763, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_133 :
    pcp034_odBoxOk 2
      ⟨43763, 45811, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_134 :
    pcp034_odBoxOk 2
      ⟨91622, 94963, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od2_s1_135 :
    pcp034_odBoxOk 2
      ⟨94963, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp034_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5701, 5703, 1024, 49, 13, 1, false⟩, ⟨5703, 5707, 1024, 49, 13, 1, false⟩,
   ⟨5707, 5715, 1024, 43, 13, 1, false⟩, ⟨5715, 5731, 1024, 43, 13, 1, false⟩,
   ⟨5731, 5747, 1024, 43, 12, 1, false⟩, ⟨5747, 5779, 1024, 43, 13, 2, false⟩,
   ⟨5779, 5811, 1024, 43, 12, 1, false⟩, ⟨5811, 5843, 1024, 43, 11, 1, false⟩,
   ⟨5843, 5875, 1024, 43, 11, 1, false⟩, ⟨5875, 5907, 1024, 43, 11, 1, false⟩,
   ⟨5907, 5939, 1024, 43, 11, 1, false⟩, ⟨5939, 5971, 1024, 43, 11, 1, false⟩,
   ⟨5971, 6003, 1024, 43, 10, 1, false⟩, ⟨6003, 6035, 1024, 43, 10, 1, false⟩,
   ⟨6035, 6067, 1024, 43, 10, 1, false⟩, ⟨6067, 6099, 1024, 43, 9, 1, false⟩,
   ⟨6099, 6131, 1024, 43, 9, 1, false⟩, ⟨6131, 6195, 1024, 43, 13, 1, false⟩,
   ⟨6195, 6259, 1024, 42, 11, 1, false⟩, ⟨6259, 6323, 1024, 42, 11, 1, false⟩,
   ⟨6323, 6387, 1024, 42, 11, 1, false⟩, ⟨6387, 6451, 1024, 42, 10, 1, false⟩,
   ⟨6451, 6515, 1024, 42, 10, 1, false⟩, ⟨6515, 6579, 1024, 42, 9, 1, false⟩,
   ⟨6579, 6643, 1024, 42, 9, 1, false⟩, ⟨6643, 6707, 1024, 42, 9, 1, false⟩,
   ⟨6707, 6771, 1024, 42, 9, 1, false⟩, ⟨6771, 6835, 1024, 42, 9, 1, false⟩,
   ⟨6835, 6899, 1024, 42, 9, 1, false⟩, ⟨6899, 6963, 1024, 42, 9, 1, false⟩,
   ⟨6963, 7027, 1024, 42, 9, 1, false⟩, ⟨7027, 7091, 1024, 42, 9, 1, false⟩,
   ⟨7091, 7155, 1024, 42, 9, 1, false⟩, ⟨7155, 7219, 1024, 42, 9, 1, false⟩,
   ⟨7219, 7283, 1024, 41, 9, 1, false⟩, ⟨7283, 7347, 1024, 41, 9, 1, false⟩,
   ⟨7347, 7411, 1024, 41, 9, 1, false⟩, ⟨7411, 7475, 1024, 41, 9, 1, false⟩,
   ⟨7475, 7539, 1024, 41, 9, 1, false⟩, ⟨7539, 7603, 1024, 41, 9, 1, false⟩,
   ⟨7603, 7667, 1024, 41, 8, 1, false⟩, ⟨7667, 7731, 1024, 41, 8, 1, false⟩,
   ⟨7731, 7795, 1024, 41, 8, 1, false⟩, ⟨7795, 7859, 1024, 41, 8, 1, false⟩,
   ⟨7859, 7923, 1024, 41, 8, 1, false⟩, ⟨7923, 7987, 1024, 41, 8, 1, false⟩,
   ⟨7987, 8051, 1024, 41, 7, 1, false⟩, ⟨8051, 8115, 1024, 41, 7, 1, false⟩,
   ⟨8115, 8179, 1024, 41, 7, 1, false⟩, ⟨8179, 8243, 1024, 41, 7, 1, false⟩,
   ⟨8243, 8307, 1024, 40, 7, 1, false⟩, ⟨8307, 8371, 1024, 40, 7, 1, false⟩,
   ⟨8371, 8435, 1024, 40, 7, 1, false⟩, ⟨8435, 8499, 1024, 40, 7, 1, false⟩,
   ⟨8499, 8563, 1024, 40, 7, 1, false⟩, ⟨8563, 8627, 1024, 40, 7, 1, false⟩,
   ⟨8627, 8691, 1024, 40, 7, 1, false⟩, ⟨8691, 8755, 1024, 40, 7, 1, false⟩,
   ⟨8755, 8819, 1024, 40, 7, 1, false⟩, ⟨8819, 8883, 1024, 40, 7, 1, false⟩]
def pcp034_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨8883, 8947, 1024, 40, 7, 1, false⟩, ⟨8947, 9075, 1024, 40, 11, 1, false⟩,
   ⟨9075, 9203, 1024, 40, 9, 1, false⟩, ⟨9203, 9331, 1024, 40, 9, 1, false⟩,
   ⟨9331, 9459, 1024, 39, 8, 1, false⟩, ⟨9459, 9587, 1024, 39, 7, 1, false⟩,
   ⟨9587, 9715, 1024, 39, 7, 1, false⟩, ⟨9715, 9843, 1024, 39, 7, 1, false⟩,
   ⟨9843, 9971, 1024, 39, 7, 1, false⟩, ⟨9971, 10099, 1024, 39, 7, 1, false⟩,
   ⟨10099, 10227, 1024, 39, 7, 1, false⟩, ⟨10227, 10355, 1024, 39, 7, 1, false⟩,
   ⟨10355, 10483, 1024, 38, 7, 1, false⟩, ⟨10483, 10611, 1024, 38, 7, 1, false⟩,
   ⟨10611, 10739, 1024, 38, 7, 1, false⟩, ⟨10739, 10867, 1024, 38, 6, 1, false⟩,
   ⟨10867, 10995, 1024, 38, 6, 1, false⟩, ⟨10995, 11123, 1024, 38, 6, 1, false⟩,
   ⟨11123, 11251, 1024, 38, 5, 1, false⟩, ⟨11251, 11379, 1024, 38, 5, 1, false⟩,
   ⟨11379, 11507, 1024, 37, 5, 1, false⟩, ⟨11507, 11635, 1024, 37, 5, 1, false⟩,
   ⟨11635, 11763, 1024, 37, 5, 1, false⟩, ⟨11763, 12019, 1024, 37, 9, 1, false⟩,
   ⟨12019, 12275, 1024, 37, 7, 1, false⟩, ⟨12275, 12531, 1024, 37, 7, 1, false⟩,
   ⟨12531, 12787, 1024, 36, 7, 1, false⟩, ⟨12787, 13043, 1024, 36, 6, 1, false⟩,
   ⟨13043, 13299, 1024, 36, 5, 1, false⟩, ⟨13299, 13555, 1024, 36, 5, 1, false⟩,
   ⟨13555, 13811, 1024, 35, 5, 1, false⟩, ⟨13811, 14067, 1024, 35, 5, 1, false⟩,
   ⟨14067, 14323, 1024, 35, 5, 1, false⟩, ⟨14323, 14579, 1024, 35, 5, 1, false⟩,
   ⟨14579, 14835, 1024, 34, 5, 1, false⟩, ⟨14835, 15091, 1024, 34, 5, 1, false⟩,
   ⟨15091, 15347, 1024, 34, 5, 1, false⟩, ⟨15347, 15603, 1024, 34, 5, 1, false⟩,
   ⟨15603, 15859, 1024, 33, 5, 1, false⟩, ⟨15859, 16115, 1024, 33, 5, 1, false⟩,
   ⟨16115, 16627, 1024, 33, 7, 1, false⟩, ⟨16627, 17139, 1024, 32, 6, 1, false⟩,
   ⟨17139, 17651, 1024, 32, 5, 1, false⟩, ⟨17651, 18163, 1024, 31, 5, 1, false⟩,
   ⟨18163, 18675, 1024, 31, 5, 1, false⟩, ⟨18675, 19187, 1024, 30, 5, 1, false⟩,
   ⟨19187, 19699, 1024, 30, 5, 1, false⟩, ⟨19699, 20211, 1024, 29, 5, 1, false⟩,
   ⟨20211, 20723, 1024, 29, 5, 1, false⟩, ⟨20723, 21235, 1024, 28, 5, 1, false⟩,
   ⟨21235, 21747, 1024, 28, 4, 1, false⟩, ⟨21747, 22259, 1024, 27, 4, 1, false⟩,
   ⟨22259, 22771, 1024, 27, 4, 1, false⟩, ⟨22771, 23283, 1024, 26, 6, 0, false⟩,
   ⟨23283, 23795, 1024, 26, 5, 0, false⟩, ⟨23795, 24307, 1024, 25, 5, 0, false⟩,
   ⟨24307, 25331, 1024, 25, 6, 1, false⟩, ⟨25331, 26355, 1024, 24, 5, 1, false⟩,
   ⟨26355, 27379, 1024, 23, 5, 1, false⟩, ⟨27379, 28403, 1024, 22, 6, 0, false⟩]
def pcp034_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨28403, 29427, 1024, 21, 5, 0, false⟩, ⟨29427, 30451, 1024, 20, 5, 0, false⟩,
   ⟨30451, 31475, 1024, 19, 5, 0, false⟩, ⟨31475, 32499, 1024, 18, 5, 0, false⟩,
   ⟨32499, 33523, 1024, 17, 5, 0, false⟩, ⟨33523, 34547, 1024, 16, 4, 0, false⟩,
   ⟨34547, 35571, 1024, 15, 4, 0, false⟩, ⟨35571, 36595, 1024, 14, 4, 0, false⟩,
   ⟨36595, 37619, 1024, 13, 4, 0, false⟩, ⟨37619, 38643, 1024, 12, 4, 0, false⟩,
   ⟨38643, 39667, 1024, 11, 4, 0, false⟩, ⟨39667, 41715, 1024, 10, 6, 1, false⟩,
   ⟨41715, 43763, 1024, 8, 6, 0, false⟩, ⟨43763, 45811, 1024, 6, 5, 0, false⟩,
   ⟨91622, 94963, 2048, 4, 3, 0, false⟩, ⟨94963, 98304, 2048, 2, 2, 0, false⟩]
def pcp034_od2_s1_boxes : List OddFastBox :=
  pcp034_od2_s1_boxes_c0 ++ pcp034_od2_s1_boxes_c1 ++ pcp034_od2_s1_boxes_c2
private theorem pcp034_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 2 48 1 98304 2048
      8883 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 2 48 1 98304 2048
      5701 1024 (pcp034_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_59 <|
  hr
private theorem pcp034_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 2 48 1 98304 2048
      28403 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 2 48 1 98304 2048
      8883 1024 (pcp034_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_119 <|
  hr
private theorem pcp034_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 2 48 1 98304 2048
      28403 1024 pcp034_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od2_s1_135 <|
  checkOddSegFast_nil (by decide)
theorem pcp034_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 2 48 1 98304 2048
      5701 1024 pcp034_od2_s1_boxes = true :=
  pcp034_od2_s1_ok_s0 <|
  pcp034_od2_s1_ok_s1 <|
  pcp034_od2_s1_ok_last

theorem pcp034_od2_s1 :
    OnRect 515 517 1320 1330 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 2
        5701 1024 98304 2048) :=
  pcp034_oddSeg 2 5701 1024 (by decide) 98304 2048 (by decide)
    pcp034_od2_s1_boxes rfl pcp034_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
