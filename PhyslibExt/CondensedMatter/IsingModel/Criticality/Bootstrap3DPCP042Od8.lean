/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 8 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od8_s0_0 :
    pcp042_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_1 :
    pcp042_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_2 :
    pcp042_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_3 :
    pcp042_odBoxOk 8
      ⟨75, 76, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_4 :
    pcp042_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_5 :
    pcp042_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_6 :
    pcp042_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_7 :
    pcp042_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_8 :
    pcp042_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_9 :
    pcp042_odBoxOk 8
      ⟨157, 158, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_10 :
    pcp042_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_11 :
    pcp042_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_12 :
    pcp042_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_13 :
    pcp042_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_14 :
    pcp042_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_15 :
    pcp042_odBoxOk 8
      ⟨321, 322, 32, 38, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_16 :
    pcp042_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_17 :
    pcp042_odBoxOk 8
      ⟨645, 646, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_18 :
    pcp042_odBoxOk 8
      ⟨646, 647, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_19 :
    pcp042_odBoxOk 8
      ⟨1294, 1295, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_20 :
    pcp042_odBoxOk 8
      ⟨1295, 1296, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_21 :
    pcp042_odBoxOk 8
      ⟨2592, 2593, 256, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s0_22 :
    pcp042_odBoxOk 8
      ⟨10372, 10373, 1024, 44, 15, 2, false⟩ = true := by
  decide +kernel
def pcp042_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨75, 76, 8, 39, 10, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 11, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 10, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 11, 1, false⟩, ⟨321, 322, 32, 38, 15, 2, false⟩,
   ⟨644, 645, 64, 38, 11, 1, false⟩, ⟨645, 646, 64, 38, 12, 1, false⟩,
   ⟨646, 647, 64, 38, 13, 1, false⟩, ⟨1294, 1295, 128, 38, 13, 1, false⟩,
   ⟨1295, 1296, 128, 38, 14, 1, false⟩, ⟨2592, 2593, 256, 44, 15, 2, false⟩,
   ⟨10372, 10373, 1024, 44, 15, 2, false⟩]
theorem pcp042_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 8 48 1 10373 1024 72 8 pcp042_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od8_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 8
        72 8 10373 1024) :=
  pcp042_oddSeg 8 72 8 (by decide) 10373 1024 (by decide)
    pcp042_od8_s0_boxes rfl pcp042_od8_s0_ok

theorem pcp042_od8_s1_0 :
    pcp042_odBoxOk 8
      ⟨10453, 10455, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_1 :
    pcp042_odBoxOk 8
      ⟨10455, 10459, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_2 :
    pcp042_odBoxOk 8
      ⟨10459, 10467, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_3 :
    pcp042_odBoxOk 8
      ⟨10467, 10483, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_4 :
    pcp042_odBoxOk 8
      ⟨10483, 10499, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_5 :
    pcp042_odBoxOk 8
      ⟨10499, 10515, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_6 :
    pcp042_odBoxOk 8
      ⟨10515, 10547, 1024, 38, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_7 :
    pcp042_odBoxOk 8
      ⟨10547, 10579, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_8 :
    pcp042_odBoxOk 8
      ⟨10579, 10611, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_9 :
    pcp042_odBoxOk 8
      ⟨10611, 10643, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_10 :
    pcp042_odBoxOk 8
      ⟨10643, 10675, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_11 :
    pcp042_odBoxOk 8
      ⟨10675, 10707, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_12 :
    pcp042_odBoxOk 8
      ⟨10707, 10739, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_13 :
    pcp042_odBoxOk 8
      ⟨10739, 10803, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_14 :
    pcp042_odBoxOk 8
      ⟨10803, 10867, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_15 :
    pcp042_odBoxOk 8
      ⟨10867, 10931, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_16 :
    pcp042_odBoxOk 8
      ⟨10931, 10995, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_17 :
    pcp042_odBoxOk 8
      ⟨10995, 11059, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_18 :
    pcp042_odBoxOk 8
      ⟨11059, 11123, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_19 :
    pcp042_odBoxOk 8
      ⟨11123, 11187, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_20 :
    pcp042_odBoxOk 8
      ⟨11187, 11251, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_21 :
    pcp042_odBoxOk 8
      ⟨11251, 11315, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_22 :
    pcp042_odBoxOk 8
      ⟨11315, 11379, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_23 :
    pcp042_odBoxOk 8
      ⟨11379, 11443, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_24 :
    pcp042_odBoxOk 8
      ⟨11443, 11507, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_25 :
    pcp042_odBoxOk 8
      ⟨11507, 11571, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_26 :
    pcp042_odBoxOk 8
      ⟨11571, 11699, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_27 :
    pcp042_odBoxOk 8
      ⟨11699, 11827, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_28 :
    pcp042_odBoxOk 8
      ⟨11827, 11955, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_29 :
    pcp042_odBoxOk 8
      ⟨11955, 12083, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_30 :
    pcp042_odBoxOk 8
      ⟨12083, 12211, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_31 :
    pcp042_odBoxOk 8
      ⟨12211, 12339, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_32 :
    pcp042_odBoxOk 8
      ⟨12339, 12467, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_33 :
    pcp042_odBoxOk 8
      ⟨12467, 12595, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_34 :
    pcp042_odBoxOk 8
      ⟨12595, 12723, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_35 :
    pcp042_odBoxOk 8
      ⟨12723, 12851, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_36 :
    pcp042_odBoxOk 8
      ⟨12851, 12979, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_37 :
    pcp042_odBoxOk 8
      ⟨12979, 13107, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_38 :
    pcp042_odBoxOk 8
      ⟨13107, 13235, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_39 :
    pcp042_odBoxOk 8
      ⟨13235, 13363, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_40 :
    pcp042_odBoxOk 8
      ⟨13363, 13491, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_41 :
    pcp042_odBoxOk 8
      ⟨13491, 13619, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_42 :
    pcp042_odBoxOk 8
      ⟨13619, 13747, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_43 :
    pcp042_odBoxOk 8
      ⟨13747, 13875, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_44 :
    pcp042_odBoxOk 8
      ⟨13875, 14003, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_45 :
    pcp042_odBoxOk 8
      ⟨14003, 14131, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_46 :
    pcp042_odBoxOk 8
      ⟨14131, 14259, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_47 :
    pcp042_odBoxOk 8
      ⟨14259, 14387, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_48 :
    pcp042_odBoxOk 8
      ⟨14387, 14515, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_49 :
    pcp042_odBoxOk 8
      ⟨14515, 14643, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_50 :
    pcp042_odBoxOk 8
      ⟨14643, 14899, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_51 :
    pcp042_odBoxOk 8
      ⟨14899, 15155, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_52 :
    pcp042_odBoxOk 8
      ⟨15155, 15411, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_53 :
    pcp042_odBoxOk 8
      ⟨15411, 15667, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_54 :
    pcp042_odBoxOk 8
      ⟨15667, 15923, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_55 :
    pcp042_odBoxOk 8
      ⟨15923, 16179, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_56 :
    pcp042_odBoxOk 8
      ⟨16179, 16435, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_57 :
    pcp042_odBoxOk 8
      ⟨16435, 16691, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_58 :
    pcp042_odBoxOk 8
      ⟨16691, 16947, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_59 :
    pcp042_odBoxOk 8
      ⟨16947, 17203, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_60 :
    pcp042_odBoxOk 8
      ⟨17203, 17459, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_61 :
    pcp042_odBoxOk 8
      ⟨17459, 17715, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_62 :
    pcp042_odBoxOk 8
      ⟨17715, 18227, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_63 :
    pcp042_odBoxOk 8
      ⟨18227, 18739, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_64 :
    pcp042_odBoxOk 8
      ⟨18739, 19251, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_65 :
    pcp042_odBoxOk 8
      ⟨19251, 19763, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_66 :
    pcp042_odBoxOk 8
      ⟨19763, 20275, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_67 :
    pcp042_odBoxOk 8
      ⟨20275, 20787, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_68 :
    pcp042_odBoxOk 8
      ⟨20787, 21299, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_69 :
    pcp042_odBoxOk 8
      ⟨21299, 21811, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_70 :
    pcp042_odBoxOk 8
      ⟨21811, 22323, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_71 :
    pcp042_odBoxOk 8
      ⟨22323, 22835, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_72 :
    pcp042_odBoxOk 8
      ⟨22835, 23347, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_73 :
    pcp042_odBoxOk 8
      ⟨23347, 24371, 1024, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_74 :
    pcp042_odBoxOk 8
      ⟨24371, 25395, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_75 :
    pcp042_odBoxOk 8
      ⟨25395, 26419, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_76 :
    pcp042_odBoxOk 8
      ⟨26419, 27443, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_77 :
    pcp042_odBoxOk 8
      ⟨27443, 28467, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_78 :
    pcp042_odBoxOk 8
      ⟨28467, 29491, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_79 :
    pcp042_odBoxOk 8
      ⟨29491, 30515, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_80 :
    pcp042_odBoxOk 8
      ⟨30515, 31539, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_81 :
    pcp042_odBoxOk 8
      ⟨31539, 32563, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_82 :
    pcp042_odBoxOk 8
      ⟨32563, 33587, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_83 :
    pcp042_odBoxOk 8
      ⟨33587, 34611, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_84 :
    pcp042_odBoxOk 8
      ⟨34611, 36659, 1024, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_85 :
    pcp042_odBoxOk 8
      ⟨36659, 38707, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_86 :
    pcp042_odBoxOk 8
      ⟨38707, 40755, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_87 :
    pcp042_odBoxOk 8
      ⟨40755, 42803, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_88 :
    pcp042_odBoxOk 8
      ⟨42803, 44851, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_89 :
    pcp042_odBoxOk 8
      ⟨44851, 46899, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od8_s1_90 :
    pcp042_odBoxOk 8
      ⟨46899, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp042_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10453, 10455, 1024, 44, 12, 1, false⟩, ⟨10455, 10459, 1024, 44, 12, 1, false⟩,
   ⟨10459, 10467, 1024, 38, 12, 1, false⟩, ⟨10467, 10483, 1024, 38, 12, 1, false⟩,
   ⟨10483, 10499, 1024, 38, 11, 1, false⟩, ⟨10499, 10515, 1024, 38, 11, 1, false⟩,
   ⟨10515, 10547, 1024, 38, 13, 2, false⟩, ⟨10547, 10579, 1024, 38, 11, 1, false⟩,
   ⟨10579, 10611, 1024, 38, 10, 1, false⟩, ⟨10611, 10643, 1024, 38, 10, 1, false⟩,
   ⟨10643, 10675, 1024, 38, 9, 1, false⟩, ⟨10675, 10707, 1024, 38, 9, 1, false⟩,
   ⟨10707, 10739, 1024, 38, 9, 1, false⟩, ⟨10739, 10803, 1024, 38, 11, 1, false⟩,
   ⟨10803, 10867, 1024, 38, 9, 1, false⟩, ⟨10867, 10931, 1024, 38, 9, 1, false⟩,
   ⟨10931, 10995, 1024, 38, 9, 1, false⟩, ⟨10995, 11059, 1024, 38, 8, 1, false⟩,
   ⟨11059, 11123, 1024, 38, 8, 1, false⟩, ⟨11123, 11187, 1024, 38, 8, 1, false⟩,
   ⟨11187, 11251, 1024, 38, 7, 1, false⟩, ⟨11251, 11315, 1024, 38, 7, 1, false⟩,
   ⟨11315, 11379, 1024, 37, 7, 1, false⟩, ⟨11379, 11443, 1024, 37, 7, 1, false⟩,
   ⟨11443, 11507, 1024, 37, 7, 1, false⟩, ⟨11507, 11571, 1024, 37, 7, 1, false⟩,
   ⟨11571, 11699, 1024, 37, 10, 1, false⟩, ⟨11699, 11827, 1024, 37, 9, 1, false⟩,
   ⟨11827, 11955, 1024, 37, 8, 1, false⟩, ⟨11955, 12083, 1024, 37, 8, 1, false⟩,
   ⟨12083, 12211, 1024, 37, 8, 1, false⟩, ⟨12211, 12339, 1024, 37, 7, 1, false⟩,
   ⟨12339, 12467, 1024, 36, 7, 1, false⟩, ⟨12467, 12595, 1024, 36, 7, 1, false⟩,
   ⟨12595, 12723, 1024, 36, 7, 1, false⟩, ⟨12723, 12851, 1024, 36, 7, 1, false⟩,
   ⟨12851, 12979, 1024, 36, 7, 1, false⟩, ⟨12979, 13107, 1024, 36, 7, 1, false⟩,
   ⟨13107, 13235, 1024, 36, 7, 1, false⟩, ⟨13235, 13363, 1024, 36, 7, 1, false⟩,
   ⟨13363, 13491, 1024, 35, 7, 1, false⟩, ⟨13491, 13619, 1024, 35, 7, 1, false⟩,
   ⟨13619, 13747, 1024, 35, 7, 1, false⟩, ⟨13747, 13875, 1024, 35, 6, 1, false⟩,
   ⟨13875, 14003, 1024, 35, 6, 1, false⟩, ⟨14003, 14131, 1024, 35, 6, 1, false⟩,
   ⟨14131, 14259, 1024, 35, 6, 1, false⟩, ⟨14259, 14387, 1024, 35, 6, 1, false⟩,
   ⟨14387, 14515, 1024, 34, 5, 1, false⟩, ⟨14515, 14643, 1024, 34, 5, 1, false⟩,
   ⟨14643, 14899, 1024, 34, 8, 1, false⟩, ⟨14899, 15155, 1024, 34, 7, 1, false⟩,
   ⟨15155, 15411, 1024, 34, 7, 1, false⟩, ⟨15411, 15667, 1024, 33, 6, 1, false⟩,
   ⟨15667, 15923, 1024, 33, 6, 1, false⟩, ⟨15923, 16179, 1024, 33, 6, 1, false⟩,
   ⟨16179, 16435, 1024, 33, 5, 1, false⟩, ⟨16435, 16691, 1024, 32, 5, 1, false⟩,
   ⟨16691, 16947, 1024, 32, 5, 1, false⟩, ⟨16947, 17203, 1024, 32, 5, 1, false⟩]
def pcp042_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨17203, 17459, 1024, 32, 5, 1, false⟩, ⟨17459, 17715, 1024, 31, 5, 1, false⟩,
   ⟨17715, 18227, 1024, 31, 7, 1, false⟩, ⟨18227, 18739, 1024, 31, 6, 1, false⟩,
   ⟨18739, 19251, 1024, 30, 5, 1, false⟩, ⟨19251, 19763, 1024, 30, 5, 1, false⟩,
   ⟨19763, 20275, 1024, 29, 5, 1, false⟩, ⟨20275, 20787, 1024, 29, 5, 1, false⟩,
   ⟨20787, 21299, 1024, 28, 5, 1, false⟩, ⟨21299, 21811, 1024, 28, 5, 1, false⟩,
   ⟨21811, 22323, 1024, 27, 5, 1, false⟩, ⟨22323, 22835, 1024, 27, 4, 1, false⟩,
   ⟨22835, 23347, 1024, 26, 4, 1, false⟩, ⟨23347, 24371, 1024, 26, 6, 1, false⟩,
   ⟨24371, 25395, 1024, 25, 5, 1, false⟩, ⟨25395, 26419, 1024, 24, 5, 1, false⟩,
   ⟨26419, 27443, 1024, 23, 6, 0, false⟩, ⟨27443, 28467, 1024, 22, 5, 0, false⟩,
   ⟨28467, 29491, 1024, 21, 5, 0, false⟩, ⟨29491, 30515, 1024, 20, 5, 0, false⟩,
   ⟨30515, 31539, 1024, 19, 5, 0, false⟩, ⟨31539, 32563, 1024, 18, 4, 0, false⟩,
   ⟨32563, 33587, 1024, 17, 4, 0, false⟩, ⟨33587, 34611, 1024, 16, 4, 0, false⟩,
   ⟨34611, 36659, 1024, 15, 6, 1, false⟩, ⟨36659, 38707, 1024, 13, 5, 0, false⟩,
   ⟨38707, 40755, 1024, 11, 5, 0, false⟩, ⟨40755, 42803, 1024, 9, 5, 0, false⟩,
   ⟨42803, 44851, 1024, 7, 5, 0, false⟩, ⟨44851, 46899, 1024, 5, 4, 0, false⟩,
   ⟨46899, 49152, 1024, 3, 3, 0, false⟩]
def pcp042_od8_s1_boxes : List OddFastBox :=
  pcp042_od8_s1_boxes_c0 ++ pcp042_od8_s1_boxes_c1
private theorem pcp042_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 8 48 1 49152 1024
      17203 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 8 48 1 49152 1024
      10453 1024 (pcp042_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_59 <|
  hr
private theorem pcp042_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 8 48 1 49152 1024
      17203 1024 pcp042_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od8_s1_90 <|
  checkOddSegFast_nil (by decide)
theorem pcp042_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 8 48 1 49152 1024
      10453 1024 pcp042_od8_s1_boxes = true :=
  pcp042_od8_s1_ok_s0 <|
  pcp042_od8_s1_ok_last

theorem pcp042_od8_s1 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 8
        10453 1024 49152 1024) :=
  pcp042_oddSeg 8 10453 1024 (by decide) 49152 1024 (by decide)
    pcp042_od8_s1_boxes rfl pcp042_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
