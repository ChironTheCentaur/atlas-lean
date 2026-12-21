/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP121Core

/-!
# Parent Odd Continuum Chunk 6 for `[2057/4000,103/200]x[1089/800,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp121_od6_s0_0 :
    pcp121_odBoxOk 6
      ⟨56, 57, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_1 :
    pcp121_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_2 :
    pcp121_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_3 :
    pcp121_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_4 :
    pcp121_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_5 :
    pcp121_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_6 :
    pcp121_odBoxOk 6
      ⟨119, 120, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_7 :
    pcp121_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_8 :
    pcp121_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_9 :
    pcp121_odBoxOk 6
      ⟨242, 243, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_10 :
    pcp121_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_11 :
    pcp121_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_12 :
    pcp121_odBoxOk 6
      ⟨488, 489, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_13 :
    pcp121_odBoxOk 6
      ⟨978, 979, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_14 :
    pcp121_odBoxOk 6
      ⟨979, 980, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_15 :
    pcp121_odBoxOk 6
      ⟨980, 981, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_16 :
    pcp121_odBoxOk 6
      ⟨1962, 1963, 256, 47, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s0_17 :
    pcp121_odBoxOk 6
      ⟨7852, 7853, 1024, 47, 16, 2, false⟩ = true := by
  decide +kernel
def pcp121_od6_s0_boxes : List OddFastBox :=
  [⟨56, 57, 8, 41, 10, 1, true⟩, ⟨114, 115, 16, 41, 8, 1, true⟩, ⟨115, 116, 16, 41, 9, 1, true⟩,
   ⟨116, 117, 16, 41, 9, 1, true⟩, ⟨117, 118, 16, 41, 9, 1, true⟩,
   ⟨118, 119, 16, 41, 10, 1, true⟩, ⟨119, 120, 16, 41, 12, 1, true⟩,
   ⟨240, 241, 32, 41, 11, 1, false⟩, ⟨241, 242, 32, 41, 11, 1, false⟩,
   ⟨242, 243, 32, 41, 13, 1, false⟩, ⟨486, 487, 64, 41, 11, 1, false⟩,
   ⟨487, 488, 64, 41, 11, 1, false⟩, ⟨488, 489, 64, 41, 13, 1, false⟩,
   ⟨978, 979, 128, 41, 12, 1, false⟩, ⟨979, 980, 128, 41, 13, 1, false⟩,
   ⟨980, 981, 128, 41, 15, 1, false⟩, ⟨1962, 1963, 256, 47, 15, 2, false⟩,
   ⟨7852, 7853, 1024, 47, 16, 2, false⟩]
theorem pcp121_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 6 48 1 7853 1024 56 8 pcp121_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od6_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 6
        56 8 7853 1024) :=
  pcp121_oddSeg 6 56 8 (by decide) 7853 1024 (by decide)
    pcp121_od6_s0_boxes rfl pcp121_od6_s0_ok

theorem pcp121_od6_s1_0 :
    pcp121_odBoxOk 6
      ⟨7885, 7887, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_1 :
    pcp121_odBoxOk 6
      ⟨7887, 7891, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_2 :
    pcp121_odBoxOk 6
      ⟨7891, 7899, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_3 :
    pcp121_odBoxOk 6
      ⟨7899, 7907, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_4 :
    pcp121_odBoxOk 6
      ⟨7907, 7923, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_5 :
    pcp121_odBoxOk 6
      ⟨7923, 7939, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_6 :
    pcp121_odBoxOk 6
      ⟨7939, 7955, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_7 :
    pcp121_odBoxOk 6
      ⟨7955, 7987, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_8 :
    pcp121_odBoxOk 6
      ⟨7987, 8019, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_9 :
    pcp121_odBoxOk 6
      ⟨8019, 8051, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_10 :
    pcp121_odBoxOk 6
      ⟨8051, 8083, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_11 :
    pcp121_odBoxOk 6
      ⟨8083, 8115, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_12 :
    pcp121_odBoxOk 6
      ⟨8115, 8179, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_13 :
    pcp121_odBoxOk 6
      ⟨8179, 8243, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_14 :
    pcp121_odBoxOk 6
      ⟨8243, 8307, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_15 :
    pcp121_odBoxOk 6
      ⟨8307, 8371, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_16 :
    pcp121_odBoxOk 6
      ⟨8371, 8435, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_17 :
    pcp121_odBoxOk 6
      ⟨8435, 8499, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_18 :
    pcp121_odBoxOk 6
      ⟨8499, 8563, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_19 :
    pcp121_odBoxOk 6
      ⟨8563, 8691, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_20 :
    pcp121_odBoxOk 6
      ⟨8691, 8819, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_21 :
    pcp121_odBoxOk 6
      ⟨8819, 8947, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_22 :
    pcp121_odBoxOk 6
      ⟨8947, 9075, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_23 :
    pcp121_odBoxOk 6
      ⟨9075, 9203, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_24 :
    pcp121_odBoxOk 6
      ⟨9203, 9331, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_25 :
    pcp121_odBoxOk 6
      ⟨9331, 9459, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_26 :
    pcp121_odBoxOk 6
      ⟨9459, 9587, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_27 :
    pcp121_odBoxOk 6
      ⟨9587, 9715, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_28 :
    pcp121_odBoxOk 6
      ⟨9715, 9843, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_29 :
    pcp121_odBoxOk 6
      ⟨9843, 9971, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_30 :
    pcp121_odBoxOk 6
      ⟨9971, 10099, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_31 :
    pcp121_odBoxOk 6
      ⟨10099, 10227, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_32 :
    pcp121_odBoxOk 6
      ⟨10227, 10355, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_33 :
    pcp121_odBoxOk 6
      ⟨10355, 10483, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_34 :
    pcp121_odBoxOk 6
      ⟨10483, 10611, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_35 :
    pcp121_odBoxOk 6
      ⟨10611, 10739, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_36 :
    pcp121_odBoxOk 6
      ⟨10739, 10867, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_37 :
    pcp121_odBoxOk 6
      ⟨10867, 10995, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_38 :
    pcp121_odBoxOk 6
      ⟨10995, 11123, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_39 :
    pcp121_odBoxOk 6
      ⟨11123, 11251, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_40 :
    pcp121_odBoxOk 6
      ⟨11251, 11379, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_41 :
    pcp121_odBoxOk 6
      ⟨11379, 11507, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_42 :
    pcp121_odBoxOk 6
      ⟨11507, 11635, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_43 :
    pcp121_odBoxOk 6
      ⟨11635, 11699, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_44 :
    pcp121_odBoxOk 6
      ⟨11699, 11763, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_45 :
    pcp121_odBoxOk 6
      ⟨11763, 11827, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_46 :
    pcp121_odBoxOk 6
      ⟨11827, 11891, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_47 :
    pcp121_odBoxOk 6
      ⟨11891, 11955, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_48 :
    pcp121_odBoxOk 6
      ⟨11955, 12019, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_49 :
    pcp121_odBoxOk 6
      ⟨12019, 12083, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_50 :
    pcp121_odBoxOk 6
      ⟨12083, 12147, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_51 :
    pcp121_odBoxOk 6
      ⟨12147, 12211, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_52 :
    pcp121_odBoxOk 6
      ⟨12211, 12275, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_53 :
    pcp121_odBoxOk 6
      ⟨12275, 12339, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_54 :
    pcp121_odBoxOk 6
      ⟨12339, 12403, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_55 :
    pcp121_odBoxOk 6
      ⟨12403, 12467, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_56 :
    pcp121_odBoxOk 6
      ⟨12467, 12531, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_57 :
    pcp121_odBoxOk 6
      ⟨12531, 12595, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_58 :
    pcp121_odBoxOk 6
      ⟨12595, 12659, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_59 :
    pcp121_odBoxOk 6
      ⟨12659, 12723, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_60 :
    pcp121_odBoxOk 6
      ⟨12723, 12851, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_61 :
    pcp121_odBoxOk 6
      ⟨12851, 12979, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_62 :
    pcp121_odBoxOk 6
      ⟨12979, 13107, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_63 :
    pcp121_odBoxOk 6
      ⟨13107, 13235, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_64 :
    pcp121_odBoxOk 6
      ⟨13235, 13363, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_65 :
    pcp121_odBoxOk 6
      ⟨13363, 13491, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_66 :
    pcp121_odBoxOk 6
      ⟨13491, 13619, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_67 :
    pcp121_odBoxOk 6
      ⟨13619, 13747, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_68 :
    pcp121_odBoxOk 6
      ⟨13747, 13875, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_69 :
    pcp121_odBoxOk 6
      ⟨13875, 14003, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_70 :
    pcp121_odBoxOk 6
      ⟨14003, 14259, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_71 :
    pcp121_odBoxOk 6
      ⟨14259, 14515, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_72 :
    pcp121_odBoxOk 6
      ⟨14515, 14771, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_73 :
    pcp121_odBoxOk 6
      ⟨14771, 15027, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_74 :
    pcp121_odBoxOk 6
      ⟨15027, 15283, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_75 :
    pcp121_odBoxOk 6
      ⟨15283, 15539, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_76 :
    pcp121_odBoxOk 6
      ⟨15539, 15795, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_77 :
    pcp121_odBoxOk 6
      ⟨15795, 16051, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_78 :
    pcp121_odBoxOk 6
      ⟨16051, 16307, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_79 :
    pcp121_odBoxOk 6
      ⟨16307, 16819, 1024, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_80 :
    pcp121_odBoxOk 6
      ⟨16819, 17331, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_81 :
    pcp121_odBoxOk 6
      ⟨17331, 17843, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_82 :
    pcp121_odBoxOk 6
      ⟨17843, 18355, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_83 :
    pcp121_odBoxOk 6
      ⟨18355, 18867, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_84 :
    pcp121_odBoxOk 6
      ⟨18867, 19379, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_85 :
    pcp121_odBoxOk 6
      ⟨19379, 19891, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_86 :
    pcp121_odBoxOk 6
      ⟨19891, 20403, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_87 :
    pcp121_odBoxOk 6
      ⟨20403, 20915, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_88 :
    pcp121_odBoxOk 6
      ⟨20915, 21427, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_89 :
    pcp121_odBoxOk 6
      ⟨21427, 22451, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_90 :
    pcp121_odBoxOk 6
      ⟨22451, 23475, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_91 :
    pcp121_odBoxOk 6
      ⟨23475, 24499, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_92 :
    pcp121_odBoxOk 6
      ⟨24499, 25523, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_93 :
    pcp121_odBoxOk 6
      ⟨25523, 26547, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_94 :
    pcp121_odBoxOk 6
      ⟨26547, 27571, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_95 :
    pcp121_odBoxOk 6
      ⟨27571, 28595, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_96 :
    pcp121_odBoxOk 6
      ⟨28595, 29619, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_97 :
    pcp121_odBoxOk 6
      ⟨29619, 30643, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_98 :
    pcp121_odBoxOk 6
      ⟨30643, 31667, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_99 :
    pcp121_odBoxOk 6
      ⟨31667, 32691, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_100 :
    pcp121_odBoxOk 6
      ⟨32691, 34739, 1024, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_101 :
    pcp121_odBoxOk 6
      ⟨34739, 36787, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_102 :
    pcp121_odBoxOk 6
      ⟨36787, 38835, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_103 :
    pcp121_odBoxOk 6
      ⟨38835, 40883, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_104 :
    pcp121_odBoxOk 6
      ⟨40883, 42931, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_105 :
    pcp121_odBoxOk 6
      ⟨42931, 44979, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_106 :
    pcp121_odBoxOk 6
      ⟨44979, 47027, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od6_s1_107 :
    pcp121_odBoxOk 6
      ⟨47027, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨7885, 7887, 1024, 47, 15, 1, false⟩, ⟨7887, 7891, 1024, 47, 14, 1, false⟩,
   ⟨7891, 7899, 1024, 41, 14, 1, false⟩, ⟨7899, 7907, 1024, 41, 13, 1, false⟩,
   ⟨7907, 7923, 1024, 41, 13, 1, false⟩, ⟨7923, 7939, 1024, 41, 12, 1, false⟩,
   ⟨7939, 7955, 1024, 41, 11, 1, false⟩, ⟨7955, 7987, 1024, 41, 13, 1, false⟩,
   ⟨7987, 8019, 1024, 41, 11, 1, false⟩, ⟨8019, 8051, 1024, 41, 10, 1, false⟩,
   ⟨8051, 8083, 1024, 41, 9, 1, false⟩, ⟨8083, 8115, 1024, 41, 9, 1, false⟩,
   ⟨8115, 8179, 1024, 41, 11, 1, false⟩, ⟨8179, 8243, 1024, 41, 9, 1, false⟩,
   ⟨8243, 8307, 1024, 40, 9, 1, false⟩, ⟨8307, 8371, 1024, 40, 9, 1, false⟩,
   ⟨8371, 8435, 1024, 40, 8, 1, false⟩, ⟨8435, 8499, 1024, 40, 8, 1, false⟩,
   ⟨8499, 8563, 1024, 40, 8, 1, false⟩, ⟨8563, 8691, 1024, 40, 11, 1, false⟩,
   ⟨8691, 8819, 1024, 40, 9, 1, false⟩, ⟨8819, 8947, 1024, 40, 8, 1, false⟩,
   ⟨8947, 9075, 1024, 40, 8, 1, false⟩, ⟨9075, 9203, 1024, 40, 7, 1, false⟩,
   ⟨9203, 9331, 1024, 40, 7, 1, false⟩, ⟨9331, 9459, 1024, 39, 7, 1, false⟩,
   ⟨9459, 9587, 1024, 39, 7, 1, false⟩, ⟨9587, 9715, 1024, 39, 7, 1, false⟩,
   ⟨9715, 9843, 1024, 39, 7, 1, false⟩, ⟨9843, 9971, 1024, 39, 7, 1, false⟩,
   ⟨9971, 10099, 1024, 39, 7, 1, false⟩, ⟨10099, 10227, 1024, 39, 7, 1, false⟩,
   ⟨10227, 10355, 1024, 39, 7, 1, false⟩, ⟨10355, 10483, 1024, 38, 7, 1, false⟩,
   ⟨10483, 10611, 1024, 38, 7, 1, false⟩, ⟨10611, 10739, 1024, 38, 7, 1, false⟩,
   ⟨10739, 10867, 1024, 38, 7, 1, false⟩, ⟨10867, 10995, 1024, 38, 7, 1, false⟩,
   ⟨10995, 11123, 1024, 38, 7, 1, false⟩, ⟨11123, 11251, 1024, 38, 8, 1, false⟩,
   ⟨11251, 11379, 1024, 38, 8, 1, false⟩, ⟨11379, 11507, 1024, 37, 9, 1, false⟩,
   ⟨11507, 11635, 1024, 37, 9, 1, false⟩, ⟨11635, 11699, 1024, 37, 7, 1, false⟩,
   ⟨11699, 11763, 1024, 37, 7, 1, false⟩, ⟨11763, 11827, 1024, 37, 7, 1, false⟩,
   ⟨11827, 11891, 1024, 37, 7, 1, false⟩, ⟨11891, 11955, 1024, 37, 7, 1, false⟩,
   ⟨11955, 12019, 1024, 37, 7, 1, false⟩, ⟨12019, 12083, 1024, 37, 7, 1, false⟩,
   ⟨12083, 12147, 1024, 37, 7, 1, false⟩, ⟨12147, 12211, 1024, 37, 7, 1, false⟩,
   ⟨12211, 12275, 1024, 37, 7, 1, false⟩, ⟨12275, 12339, 1024, 37, 7, 1, false⟩,
   ⟨12339, 12403, 1024, 36, 7, 1, false⟩, ⟨12403, 12467, 1024, 36, 7, 1, false⟩,
   ⟨12467, 12531, 1024, 36, 7, 1, false⟩, ⟨12531, 12595, 1024, 36, 7, 1, false⟩,
   ⟨12595, 12659, 1024, 36, 7, 1, false⟩, ⟨12659, 12723, 1024, 36, 7, 1, false⟩]
def pcp121_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨12723, 12851, 1024, 36, 10, 1, false⟩, ⟨12851, 12979, 1024, 36, 9, 1, false⟩,
   ⟨12979, 13107, 1024, 36, 7, 1, false⟩, ⟨13107, 13235, 1024, 36, 7, 1, false⟩,
   ⟨13235, 13363, 1024, 36, 7, 1, false⟩, ⟨13363, 13491, 1024, 35, 7, 1, false⟩,
   ⟨13491, 13619, 1024, 35, 7, 1, false⟩, ⟨13619, 13747, 1024, 35, 6, 1, false⟩,
   ⟨13747, 13875, 1024, 35, 6, 1, false⟩, ⟨13875, 14003, 1024, 35, 6, 1, false⟩,
   ⟨14003, 14259, 1024, 35, 8, 1, false⟩, ⟨14259, 14515, 1024, 35, 7, 1, false⟩,
   ⟨14515, 14771, 1024, 34, 7, 1, false⟩, ⟨14771, 15027, 1024, 34, 6, 1, false⟩,
   ⟨15027, 15283, 1024, 34, 6, 1, false⟩, ⟨15283, 15539, 1024, 34, 5, 1, false⟩,
   ⟨15539, 15795, 1024, 33, 5, 1, false⟩, ⟨15795, 16051, 1024, 33, 5, 1, false⟩,
   ⟨16051, 16307, 1024, 33, 5, 1, false⟩, ⟨16307, 16819, 1024, 33, 8, 1, false⟩,
   ⟨16819, 17331, 1024, 32, 6, 1, false⟩, ⟨17331, 17843, 1024, 32, 6, 1, false⟩,
   ⟨17843, 18355, 1024, 31, 5, 1, false⟩, ⟨18355, 18867, 1024, 31, 5, 1, false⟩,
   ⟨18867, 19379, 1024, 30, 5, 1, false⟩, ⟨19379, 19891, 1024, 30, 5, 1, false⟩,
   ⟨19891, 20403, 1024, 29, 5, 1, false⟩, ⟨20403, 20915, 1024, 29, 6, 0, false⟩,
   ⟨20915, 21427, 1024, 28, 5, 0, false⟩, ⟨21427, 22451, 1024, 28, 7, 1, false⟩,
   ⟨22451, 23475, 1024, 27, 6, 1, false⟩, ⟨23475, 24499, 1024, 26, 6, 0, false⟩,
   ⟨24499, 25523, 1024, 25, 5, 0, false⟩, ⟨25523, 26547, 1024, 24, 5, 0, false⟩,
   ⟨26547, 27571, 1024, 23, 5, 0, false⟩, ⟨27571, 28595, 1024, 22, 5, 0, false⟩,
   ⟨28595, 29619, 1024, 21, 4, 0, false⟩, ⟨29619, 30643, 1024, 20, 4, 0, false⟩,
   ⟨30643, 31667, 1024, 19, 4, 0, false⟩, ⟨31667, 32691, 1024, 18, 4, 0, false⟩,
   ⟨32691, 34739, 1024, 17, 7, 0, false⟩, ⟨34739, 36787, 1024, 15, 6, 0, false⟩,
   ⟨36787, 38835, 1024, 13, 5, 0, false⟩, ⟨38835, 40883, 1024, 11, 5, 0, false⟩,
   ⟨40883, 42931, 1024, 9, 5, 0, false⟩, ⟨42931, 44979, 1024, 7, 4, 0, false⟩,
   ⟨44979, 47027, 1024, 5, 4, 0, false⟩, ⟨47027, 49152, 1024, 3, 3, 0, false⟩]
def pcp121_od6_s1_boxes : List OddFastBox :=
  pcp121_od6_s1_boxes_c0 ++ pcp121_od6_s1_boxes_c1
private theorem pcp121_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 6 48 1 49152 1024
      12723 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 6 48 1 49152 1024
      7885 1024 (pcp121_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_59 <|
  hr
private theorem pcp121_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 6 48 1 49152 1024
      12723 1024 pcp121_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od6_s1_107 <|
  checkOddSegFast_nil (by decide)
theorem pcp121_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 6 48 1 49152 1024
      7885 1024 pcp121_od6_s1_boxes = true :=
  pcp121_od6_s1_ok_s0 <|
  pcp121_od6_s1_ok_last

theorem pcp121_od6_s1 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 6
        7885 1024 49152 1024) :=
  pcp121_oddSeg 6 7885 1024 (by decide) 49152 1024 (by decide)
    pcp121_od6_s1_boxes rfl pcp121_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
