/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP058Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[131/100,33/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp058_od5_s0_0 :
    pcp058_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od5_s0_1 :
    pcp058_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od5_s0_2 :
    pcp058_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od5_s0_3 :
    pcp058_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od5_s0_4 :
    pcp058_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od5_s0_5 :
    pcp058_odBoxOk 5
      ⟨398, 399, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od5_s0_6 :
    pcp058_odBoxOk 5
      ⟨399, 400, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od5_s0_7 :
    pcp058_odBoxOk 5
      ⟨800, 801, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od5_s0_8 :
    pcp058_odBoxOk 5
      ⟨1602, 1603, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp058_od5_s0_9 :
    pcp058_odBoxOk 5
      ⟨6412, 6413, 1024, 48, 15, 5, true⟩ = true := by
  decide +kernel
def pcp058_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨398, 399, 64, 42, 12, 1, true⟩, ⟨399, 400, 64, 42, 13, 1, true⟩,
   ⟨800, 801, 128, 42, 14, 1, true⟩, ⟨1602, 1603, 256, 48, 14, 4, true⟩,
   ⟨6412, 6413, 1024, 48, 15, 5, true⟩]
theorem pcp058_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 5 48 1 6413 1024 96 16 pcp058_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp058_od5_s0 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 5
        96 16 6413 1024) :=
  pcp058_oddSeg 5 96 16 (by decide) 6413 1024 (by decide)
    pcp058_od5_s0_boxes rfl pcp058_od5_s0_ok

theorem pcp058_od5_s1_0 :
    pcp058_odBoxOk 5
      ⟨7613, 7615, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_1 :
    pcp058_odBoxOk 5
      ⟨7615, 7619, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_2 :
    pcp058_odBoxOk 5
      ⟨7619, 7627, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_3 :
    pcp058_odBoxOk 5
      ⟨7627, 7643, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_4 :
    pcp058_odBoxOk 5
      ⟨7643, 7659, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_5 :
    pcp058_odBoxOk 5
      ⟨7659, 7675, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_6 :
    pcp058_odBoxOk 5
      ⟨7675, 7707, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_7 :
    pcp058_odBoxOk 5
      ⟨7707, 7739, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_8 :
    pcp058_odBoxOk 5
      ⟨7739, 7771, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_9 :
    pcp058_odBoxOk 5
      ⟨7771, 7803, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_10 :
    pcp058_odBoxOk 5
      ⟨7803, 7835, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_11 :
    pcp058_odBoxOk 5
      ⟨7835, 7867, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_12 :
    pcp058_odBoxOk 5
      ⟨7867, 7899, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_13 :
    pcp058_odBoxOk 5
      ⟨7899, 7931, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_14 :
    pcp058_odBoxOk 5
      ⟨7931, 7963, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_15 :
    pcp058_odBoxOk 5
      ⟨7963, 8027, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_16 :
    pcp058_odBoxOk 5
      ⟨8027, 8091, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_17 :
    pcp058_odBoxOk 5
      ⟨8091, 8155, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_18 :
    pcp058_odBoxOk 5
      ⟨8155, 8219, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_19 :
    pcp058_odBoxOk 5
      ⟨8219, 8283, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_20 :
    pcp058_odBoxOk 5
      ⟨8283, 8347, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_21 :
    pcp058_odBoxOk 5
      ⟨8347, 8411, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_22 :
    pcp058_odBoxOk 5
      ⟨8411, 8475, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_23 :
    pcp058_odBoxOk 5
      ⟨8475, 8539, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_24 :
    pcp058_odBoxOk 5
      ⟨8539, 8603, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_25 :
    pcp058_odBoxOk 5
      ⟨8603, 8667, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_26 :
    pcp058_odBoxOk 5
      ⟨8667, 8731, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_27 :
    pcp058_odBoxOk 5
      ⟨8731, 8795, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_28 :
    pcp058_odBoxOk 5
      ⟨8795, 8859, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_29 :
    pcp058_odBoxOk 5
      ⟨8859, 8923, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_30 :
    pcp058_odBoxOk 5
      ⟨8923, 9051, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_31 :
    pcp058_odBoxOk 5
      ⟨9051, 9179, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_32 :
    pcp058_odBoxOk 5
      ⟨9179, 9307, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_33 :
    pcp058_odBoxOk 5
      ⟨9307, 9435, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_34 :
    pcp058_odBoxOk 5
      ⟨9435, 9563, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_35 :
    pcp058_odBoxOk 5
      ⟨9563, 9691, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_36 :
    pcp058_odBoxOk 5
      ⟨9691, 9819, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_37 :
    pcp058_odBoxOk 5
      ⟨9819, 9947, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_38 :
    pcp058_odBoxOk 5
      ⟨9947, 10075, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_39 :
    pcp058_odBoxOk 5
      ⟨10075, 10203, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_40 :
    pcp058_odBoxOk 5
      ⟨10203, 10331, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_41 :
    pcp058_odBoxOk 5
      ⟨10331, 10459, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_42 :
    pcp058_odBoxOk 5
      ⟨10459, 10587, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_43 :
    pcp058_odBoxOk 5
      ⟨10587, 10715, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_44 :
    pcp058_odBoxOk 5
      ⟨10715, 10843, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_45 :
    pcp058_odBoxOk 5
      ⟨10843, 10971, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_46 :
    pcp058_odBoxOk 5
      ⟨10971, 11227, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_47 :
    pcp058_odBoxOk 5
      ⟨11227, 11483, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_48 :
    pcp058_odBoxOk 5
      ⟨11483, 11739, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_49 :
    pcp058_odBoxOk 5
      ⟨11739, 11995, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_50 :
    pcp058_odBoxOk 5
      ⟨11995, 12251, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_51 :
    pcp058_odBoxOk 5
      ⟨12251, 12507, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_52 :
    pcp058_odBoxOk 5
      ⟨12507, 12763, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_53 :
    pcp058_odBoxOk 5
      ⟨12763, 13019, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_54 :
    pcp058_odBoxOk 5
      ⟨13019, 13275, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_55 :
    pcp058_odBoxOk 5
      ⟨13275, 13531, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_56 :
    pcp058_odBoxOk 5
      ⟨13531, 13787, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_57 :
    pcp058_odBoxOk 5
      ⟨13787, 14043, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_58 :
    pcp058_odBoxOk 5
      ⟨14043, 14299, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_59 :
    pcp058_odBoxOk 5
      ⟨14299, 14811, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_60 :
    pcp058_odBoxOk 5
      ⟨14811, 15323, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_61 :
    pcp058_odBoxOk 5
      ⟨15323, 15835, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_62 :
    pcp058_odBoxOk 5
      ⟨15835, 16347, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_63 :
    pcp058_odBoxOk 5
      ⟨16347, 16859, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_64 :
    pcp058_odBoxOk 5
      ⟨16859, 17371, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_65 :
    pcp058_odBoxOk 5
      ⟨17371, 17883, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_66 :
    pcp058_odBoxOk 5
      ⟨17883, 18395, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_67 :
    pcp058_odBoxOk 5
      ⟨18395, 18907, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_68 :
    pcp058_odBoxOk 5
      ⟨18907, 19419, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_69 :
    pcp058_odBoxOk 5
      ⟨19419, 20443, 1024, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_70 :
    pcp058_odBoxOk 5
      ⟨20443, 21467, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_71 :
    pcp058_odBoxOk 5
      ⟨21467, 22491, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_72 :
    pcp058_odBoxOk 5
      ⟨22491, 23515, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_73 :
    pcp058_odBoxOk 5
      ⟨23515, 24539, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_74 :
    pcp058_odBoxOk 5
      ⟨24539, 25563, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_75 :
    pcp058_odBoxOk 5
      ⟨25563, 26587, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_76 :
    pcp058_odBoxOk 5
      ⟨26587, 27611, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_77 :
    pcp058_odBoxOk 5
      ⟨27611, 28635, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_78 :
    pcp058_odBoxOk 5
      ⟨28635, 29659, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_79 :
    pcp058_odBoxOk 5
      ⟨29659, 31707, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_80 :
    pcp058_odBoxOk 5
      ⟨31707, 33755, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_81 :
    pcp058_odBoxOk 5
      ⟨33755, 35803, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_82 :
    pcp058_odBoxOk 5
      ⟨35803, 37851, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_83 :
    pcp058_odBoxOk 5
      ⟨37851, 39899, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_84 :
    pcp058_odBoxOk 5
      ⟨39899, 41947, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_85 :
    pcp058_odBoxOk 5
      ⟨41947, 43995, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_86 :
    pcp058_odBoxOk 5
      ⟨43995, 46043, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od5_s1_87 :
    pcp058_odBoxOk 5
      ⟨46043, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp058_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7613, 7615, 1024, 47, 14, 1, false⟩, ⟨7615, 7619, 1024, 47, 13, 1, false⟩,
   ⟨7619, 7627, 1024, 41, 13, 1, false⟩, ⟨7627, 7643, 1024, 41, 13, 1, false⟩,
   ⟨7643, 7659, 1024, 41, 12, 1, false⟩, ⟨7659, 7675, 1024, 41, 11, 1, false⟩,
   ⟨7675, 7707, 1024, 41, 14, 1, false⟩, ⟨7707, 7739, 1024, 41, 11, 1, false⟩,
   ⟨7739, 7771, 1024, 41, 11, 1, false⟩, ⟨7771, 7803, 1024, 41, 10, 1, false⟩,
   ⟨7803, 7835, 1024, 41, 10, 1, false⟩, ⟨7835, 7867, 1024, 41, 10, 1, false⟩,
   ⟨7867, 7899, 1024, 41, 10, 1, false⟩, ⟨7899, 7931, 1024, 41, 10, 1, false⟩,
   ⟨7931, 7963, 1024, 41, 9, 1, false⟩, ⟨7963, 8027, 1024, 41, 12, 1, false⟩,
   ⟨8027, 8091, 1024, 41, 10, 1, false⟩, ⟨8091, 8155, 1024, 41, 10, 1, false⟩,
   ⟨8155, 8219, 1024, 41, 10, 1, false⟩, ⟨8219, 8283, 1024, 40, 9, 1, false⟩,
   ⟨8283, 8347, 1024, 40, 9, 1, false⟩, ⟨8347, 8411, 1024, 40, 9, 1, false⟩,
   ⟨8411, 8475, 1024, 40, 9, 1, false⟩, ⟨8475, 8539, 1024, 40, 8, 1, false⟩,
   ⟨8539, 8603, 1024, 40, 8, 1, false⟩, ⟨8603, 8667, 1024, 40, 8, 1, false⟩,
   ⟨8667, 8731, 1024, 40, 8, 1, false⟩, ⟨8731, 8795, 1024, 40, 8, 1, false⟩,
   ⟨8795, 8859, 1024, 40, 8, 1, false⟩, ⟨8859, 8923, 1024, 40, 8, 1, false⟩,
   ⟨8923, 9051, 1024, 40, 10, 1, false⟩, ⟨9051, 9179, 1024, 40, 9, 1, false⟩,
   ⟨9179, 9307, 1024, 40, 8, 1, false⟩, ⟨9307, 9435, 1024, 39, 8, 1, false⟩,
   ⟨9435, 9563, 1024, 39, 8, 1, false⟩, ⟨9563, 9691, 1024, 39, 8, 1, false⟩,
   ⟨9691, 9819, 1024, 39, 8, 1, false⟩, ⟨9819, 9947, 1024, 39, 7, 1, false⟩,
   ⟨9947, 10075, 1024, 39, 7, 1, false⟩, ⟨10075, 10203, 1024, 39, 7, 1, false⟩,
   ⟨10203, 10331, 1024, 39, 7, 1, false⟩, ⟨10331, 10459, 1024, 38, 7, 1, false⟩,
   ⟨10459, 10587, 1024, 38, 7, 1, false⟩, ⟨10587, 10715, 1024, 38, 6, 1, false⟩,
   ⟨10715, 10843, 1024, 38, 6, 1, false⟩, ⟨10843, 10971, 1024, 38, 6, 1, false⟩,
   ⟨10971, 11227, 1024, 38, 9, 1, false⟩, ⟨11227, 11483, 1024, 38, 8, 1, false⟩,
   ⟨11483, 11739, 1024, 37, 7, 1, false⟩, ⟨11739, 11995, 1024, 37, 7, 1, false⟩,
   ⟨11995, 12251, 1024, 37, 6, 1, false⟩, ⟨12251, 12507, 1024, 37, 6, 1, false⟩,
   ⟨12507, 12763, 1024, 36, 6, 1, false⟩, ⟨12763, 13019, 1024, 36, 6, 1, false⟩,
   ⟨13019, 13275, 1024, 36, 6, 1, false⟩, ⟨13275, 13531, 1024, 36, 6, 1, false⟩,
   ⟨13531, 13787, 1024, 35, 6, 1, false⟩, ⟨13787, 14043, 1024, 35, 5, 1, false⟩,
   ⟨14043, 14299, 1024, 35, 5, 1, false⟩, ⟨14299, 14811, 1024, 35, 7, 1, false⟩]
def pcp058_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨14811, 15323, 1024, 34, 6, 1, false⟩, ⟨15323, 15835, 1024, 34, 6, 1, false⟩,
   ⟨15835, 16347, 1024, 33, 6, 1, false⟩, ⟨16347, 16859, 1024, 33, 6, 1, false⟩,
   ⟨16859, 17371, 1024, 32, 5, 1, false⟩, ⟨17371, 17883, 1024, 32, 5, 1, false⟩,
   ⟨17883, 18395, 1024, 31, 5, 1, false⟩, ⟨18395, 18907, 1024, 31, 5, 1, false⟩,
   ⟨18907, 19419, 1024, 30, 5, 1, false⟩, ⟨19419, 20443, 1024, 30, 8, 1, false⟩,
   ⟨20443, 21467, 1024, 29, 6, 1, false⟩, ⟨21467, 22491, 1024, 28, 6, 1, false⟩,
   ⟨22491, 23515, 1024, 27, 6, 0, false⟩, ⟨23515, 24539, 1024, 26, 6, 0, false⟩,
   ⟨24539, 25563, 1024, 25, 5, 0, false⟩, ⟨25563, 26587, 1024, 24, 5, 0, false⟩,
   ⟨26587, 27611, 1024, 23, 5, 0, false⟩, ⟨27611, 28635, 1024, 22, 4, 0, false⟩,
   ⟨28635, 29659, 1024, 21, 4, 0, false⟩, ⟨29659, 31707, 1024, 20, 6, 1, false⟩,
   ⟨31707, 33755, 1024, 18, 6, 0, false⟩, ⟨33755, 35803, 1024, 16, 6, 0, false⟩,
   ⟨35803, 37851, 1024, 14, 5, 0, false⟩, ⟨37851, 39899, 1024, 12, 5, 0, false⟩,
   ⟨39899, 41947, 1024, 10, 5, 0, false⟩, ⟨41947, 43995, 1024, 8, 4, 0, false⟩,
   ⟨43995, 46043, 1024, 6, 4, 0, false⟩, ⟨46043, 49152, 1024, 4, 4, 0, false⟩]
def pcp058_od5_s1_boxes : List OddFastBox :=
  pcp058_od5_s1_boxes_c0 ++ pcp058_od5_s1_boxes_c1
private theorem pcp058_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 5 48 1 49152 1024
      14811 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 5 48 1 49152 1024
      7613 1024 (pcp058_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_59 <|
  hr
private theorem pcp058_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 5 48 1 49152 1024
      14811 1024 pcp058_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od5_s1_87 <|
  checkOddSegFast_nil (by decide)
theorem pcp058_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 5 48 1 49152 1024
      7613 1024 pcp058_od5_s1_boxes = true :=
  pcp058_od5_s1_ok_s0 <|
  pcp058_od5_s1_ok_last

theorem pcp058_od5_s1 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 5
        7613 1024 49152 1024) :=
  pcp058_oddSeg 5 7613 1024 (by decide) 49152 1024 (by decide)
    pcp058_od5_s1_boxes rfl pcp058_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
