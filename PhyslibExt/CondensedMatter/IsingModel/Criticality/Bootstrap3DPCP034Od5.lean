/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP034Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp034_od5_s0_0 :
    pcp034_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od5_s0_1 :
    pcp034_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od5_s0_2 :
    pcp034_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od5_s0_3 :
    pcp034_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od5_s0_4 :
    pcp034_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od5_s0_5 :
    pcp034_odBoxOk 5
      ⟨398, 399, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od5_s0_6 :
    pcp034_odBoxOk 5
      ⟨399, 400, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od5_s0_7 :
    pcp034_odBoxOk 5
      ⟨400, 401, 64, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp034_od5_s0_8 :
    pcp034_odBoxOk 5
      ⟨1604, 1605, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp034_od5_s0_9 :
    pcp034_odBoxOk 5
      ⟨6420, 6421, 1024, 48, 15, 4, true⟩ = true := by
  decide +kernel
def pcp034_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨398, 399, 64, 42, 11, 1, true⟩, ⟨399, 400, 64, 42, 12, 1, true⟩,
   ⟨400, 401, 64, 42, 14, 4, true⟩, ⟨1604, 1605, 256, 48, 14, 4, true⟩,
   ⟨6420, 6421, 1024, 48, 15, 4, true⟩]
theorem pcp034_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 5 48 1 6421 1024 96 16 pcp034_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp034_od5_s0 :
    OnRect 515 517 1320 1330 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 5
        96 16 6421 1024) :=
  pcp034_oddSeg 5 96 16 (by decide) 6421 1024 (by decide)
    pcp034_od5_s0_boxes rfl pcp034_od5_s0_ok

theorem pcp034_od5_s1_0 :
    pcp034_odBoxOk 5
      ⟨7621, 7623, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_1 :
    pcp034_odBoxOk 5
      ⟨7623, 7627, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_2 :
    pcp034_odBoxOk 5
      ⟨7627, 7635, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_3 :
    pcp034_odBoxOk 5
      ⟨7635, 7651, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_4 :
    pcp034_odBoxOk 5
      ⟨7651, 7667, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_5 :
    pcp034_odBoxOk 5
      ⟨7667, 7683, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_6 :
    pcp034_odBoxOk 5
      ⟨7683, 7715, 1024, 41, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_7 :
    pcp034_odBoxOk 5
      ⟨7715, 7747, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_8 :
    pcp034_odBoxOk 5
      ⟨7747, 7779, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_9 :
    pcp034_odBoxOk 5
      ⟨7779, 7811, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_10 :
    pcp034_odBoxOk 5
      ⟨7811, 7843, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_11 :
    pcp034_odBoxOk 5
      ⟨7843, 7875, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_12 :
    pcp034_odBoxOk 5
      ⟨7875, 7907, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_13 :
    pcp034_odBoxOk 5
      ⟨7907, 7939, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_14 :
    pcp034_odBoxOk 5
      ⟨7939, 7971, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_15 :
    pcp034_odBoxOk 5
      ⟨7971, 8035, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_16 :
    pcp034_odBoxOk 5
      ⟨8035, 8099, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_17 :
    pcp034_odBoxOk 5
      ⟨8099, 8163, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_18 :
    pcp034_odBoxOk 5
      ⟨8163, 8227, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_19 :
    pcp034_odBoxOk 5
      ⟨8227, 8291, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_20 :
    pcp034_odBoxOk 5
      ⟨8291, 8355, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_21 :
    pcp034_odBoxOk 5
      ⟨8355, 8419, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_22 :
    pcp034_odBoxOk 5
      ⟨8419, 8483, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_23 :
    pcp034_odBoxOk 5
      ⟨8483, 8547, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_24 :
    pcp034_odBoxOk 5
      ⟨8547, 8611, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_25 :
    pcp034_odBoxOk 5
      ⟨8611, 8675, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_26 :
    pcp034_odBoxOk 5
      ⟨8675, 8739, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_27 :
    pcp034_odBoxOk 5
      ⟨8739, 8803, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_28 :
    pcp034_odBoxOk 5
      ⟨8803, 8867, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_29 :
    pcp034_odBoxOk 5
      ⟨8867, 8931, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_30 :
    pcp034_odBoxOk 5
      ⟨8931, 9059, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_31 :
    pcp034_odBoxOk 5
      ⟨9059, 9187, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_32 :
    pcp034_odBoxOk 5
      ⟨9187, 9315, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_33 :
    pcp034_odBoxOk 5
      ⟨9315, 9443, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_34 :
    pcp034_odBoxOk 5
      ⟨9443, 9571, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_35 :
    pcp034_odBoxOk 5
      ⟨9571, 9699, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_36 :
    pcp034_odBoxOk 5
      ⟨9699, 9827, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_37 :
    pcp034_odBoxOk 5
      ⟨9827, 9955, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_38 :
    pcp034_odBoxOk 5
      ⟨9955, 10083, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_39 :
    pcp034_odBoxOk 5
      ⟨10083, 10211, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_40 :
    pcp034_odBoxOk 5
      ⟨10211, 10339, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_41 :
    pcp034_odBoxOk 5
      ⟨10339, 10467, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_42 :
    pcp034_odBoxOk 5
      ⟨10467, 10595, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_43 :
    pcp034_odBoxOk 5
      ⟨10595, 10723, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_44 :
    pcp034_odBoxOk 5
      ⟨10723, 10851, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_45 :
    pcp034_odBoxOk 5
      ⟨10851, 10979, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_46 :
    pcp034_odBoxOk 5
      ⟨10979, 11235, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_47 :
    pcp034_odBoxOk 5
      ⟨11235, 11491, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_48 :
    pcp034_odBoxOk 5
      ⟨11491, 11747, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_49 :
    pcp034_odBoxOk 5
      ⟨11747, 12003, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_50 :
    pcp034_odBoxOk 5
      ⟨12003, 12259, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_51 :
    pcp034_odBoxOk 5
      ⟨12259, 12515, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_52 :
    pcp034_odBoxOk 5
      ⟨12515, 12771, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_53 :
    pcp034_odBoxOk 5
      ⟨12771, 13027, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_54 :
    pcp034_odBoxOk 5
      ⟨13027, 13283, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_55 :
    pcp034_odBoxOk 5
      ⟨13283, 13539, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_56 :
    pcp034_odBoxOk 5
      ⟨13539, 13795, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_57 :
    pcp034_odBoxOk 5
      ⟨13795, 14051, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_58 :
    pcp034_odBoxOk 5
      ⟨14051, 14307, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_59 :
    pcp034_odBoxOk 5
      ⟨14307, 14819, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_60 :
    pcp034_odBoxOk 5
      ⟨14819, 15331, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_61 :
    pcp034_odBoxOk 5
      ⟨15331, 15843, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_62 :
    pcp034_odBoxOk 5
      ⟨15843, 16355, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_63 :
    pcp034_odBoxOk 5
      ⟨16355, 16867, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_64 :
    pcp034_odBoxOk 5
      ⟨16867, 17379, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_65 :
    pcp034_odBoxOk 5
      ⟨17379, 17891, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_66 :
    pcp034_odBoxOk 5
      ⟨17891, 18403, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_67 :
    pcp034_odBoxOk 5
      ⟨18403, 18915, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_68 :
    pcp034_odBoxOk 5
      ⟨18915, 19427, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_69 :
    pcp034_odBoxOk 5
      ⟨19427, 20451, 1024, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_70 :
    pcp034_odBoxOk 5
      ⟨20451, 21475, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_71 :
    pcp034_odBoxOk 5
      ⟨21475, 22499, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_72 :
    pcp034_odBoxOk 5
      ⟨22499, 23523, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_73 :
    pcp034_odBoxOk 5
      ⟨23523, 24547, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_74 :
    pcp034_odBoxOk 5
      ⟨24547, 25571, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_75 :
    pcp034_odBoxOk 5
      ⟨25571, 26595, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_76 :
    pcp034_odBoxOk 5
      ⟨26595, 27619, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_77 :
    pcp034_odBoxOk 5
      ⟨27619, 28643, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_78 :
    pcp034_odBoxOk 5
      ⟨28643, 29667, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_79 :
    pcp034_odBoxOk 5
      ⟨29667, 31715, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_80 :
    pcp034_odBoxOk 5
      ⟨31715, 33763, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_81 :
    pcp034_odBoxOk 5
      ⟨33763, 35811, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_82 :
    pcp034_odBoxOk 5
      ⟨35811, 37859, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_83 :
    pcp034_odBoxOk 5
      ⟨37859, 39907, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_84 :
    pcp034_odBoxOk 5
      ⟨39907, 41955, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_85 :
    pcp034_odBoxOk 5
      ⟨41955, 44003, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_86 :
    pcp034_odBoxOk 5
      ⟨44003, 46051, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od5_s1_87 :
    pcp034_odBoxOk 5
      ⟨46051, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp034_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7621, 7623, 1024, 47, 14, 1, false⟩, ⟨7623, 7627, 1024, 47, 13, 1, false⟩,
   ⟨7627, 7635, 1024, 41, 13, 1, false⟩, ⟨7635, 7651, 1024, 41, 13, 1, false⟩,
   ⟨7651, 7667, 1024, 41, 12, 1, false⟩, ⟨7667, 7683, 1024, 41, 11, 1, false⟩,
   ⟨7683, 7715, 1024, 41, 13, 2, false⟩, ⟨7715, 7747, 1024, 41, 12, 1, false⟩,
   ⟨7747, 7779, 1024, 41, 11, 1, false⟩, ⟨7779, 7811, 1024, 41, 10, 1, false⟩,
   ⟨7811, 7843, 1024, 41, 10, 1, false⟩, ⟨7843, 7875, 1024, 41, 10, 1, false⟩,
   ⟨7875, 7907, 1024, 41, 10, 1, false⟩, ⟨7907, 7939, 1024, 41, 10, 1, false⟩,
   ⟨7939, 7971, 1024, 41, 10, 1, false⟩, ⟨7971, 8035, 1024, 41, 13, 1, false⟩,
   ⟨8035, 8099, 1024, 41, 11, 1, false⟩, ⟨8099, 8163, 1024, 41, 10, 1, false⟩,
   ⟨8163, 8227, 1024, 41, 10, 1, false⟩, ⟨8227, 8291, 1024, 40, 9, 1, false⟩,
   ⟨8291, 8355, 1024, 40, 9, 1, false⟩, ⟨8355, 8419, 1024, 40, 9, 1, false⟩,
   ⟨8419, 8483, 1024, 40, 9, 1, false⟩, ⟨8483, 8547, 1024, 40, 8, 1, false⟩,
   ⟨8547, 8611, 1024, 40, 8, 1, false⟩, ⟨8611, 8675, 1024, 40, 8, 1, false⟩,
   ⟨8675, 8739, 1024, 40, 8, 1, false⟩, ⟨8739, 8803, 1024, 40, 8, 1, false⟩,
   ⟨8803, 8867, 1024, 40, 8, 1, false⟩, ⟨8867, 8931, 1024, 40, 8, 1, false⟩,
   ⟨8931, 9059, 1024, 40, 11, 1, false⟩, ⟨9059, 9187, 1024, 40, 9, 1, false⟩,
   ⟨9187, 9315, 1024, 40, 9, 1, false⟩, ⟨9315, 9443, 1024, 39, 8, 1, false⟩,
   ⟨9443, 9571, 1024, 39, 8, 1, false⟩, ⟨9571, 9699, 1024, 39, 8, 1, false⟩,
   ⟨9699, 9827, 1024, 39, 8, 1, false⟩, ⟨9827, 9955, 1024, 39, 7, 1, false⟩,
   ⟨9955, 10083, 1024, 39, 7, 1, false⟩, ⟨10083, 10211, 1024, 39, 7, 1, false⟩,
   ⟨10211, 10339, 1024, 39, 7, 1, false⟩, ⟨10339, 10467, 1024, 38, 7, 1, false⟩,
   ⟨10467, 10595, 1024, 38, 7, 1, false⟩, ⟨10595, 10723, 1024, 38, 6, 1, false⟩,
   ⟨10723, 10851, 1024, 38, 6, 1, false⟩, ⟨10851, 10979, 1024, 38, 6, 1, false⟩,
   ⟨10979, 11235, 1024, 38, 9, 1, false⟩, ⟨11235, 11491, 1024, 38, 8, 1, false⟩,
   ⟨11491, 11747, 1024, 37, 7, 1, false⟩, ⟨11747, 12003, 1024, 37, 7, 1, false⟩,
   ⟨12003, 12259, 1024, 37, 7, 1, false⟩, ⟨12259, 12515, 1024, 37, 6, 1, false⟩,
   ⟨12515, 12771, 1024, 36, 6, 1, false⟩, ⟨12771, 13027, 1024, 36, 6, 1, false⟩,
   ⟨13027, 13283, 1024, 36, 6, 1, false⟩, ⟨13283, 13539, 1024, 36, 6, 1, false⟩,
   ⟨13539, 13795, 1024, 35, 6, 1, false⟩, ⟨13795, 14051, 1024, 35, 5, 1, false⟩,
   ⟨14051, 14307, 1024, 35, 5, 1, false⟩, ⟨14307, 14819, 1024, 35, 8, 1, false⟩]
def pcp034_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨14819, 15331, 1024, 34, 6, 1, false⟩, ⟨15331, 15843, 1024, 34, 6, 1, false⟩,
   ⟨15843, 16355, 1024, 33, 6, 1, false⟩, ⟨16355, 16867, 1024, 33, 6, 1, false⟩,
   ⟨16867, 17379, 1024, 32, 5, 1, false⟩, ⟨17379, 17891, 1024, 32, 5, 1, false⟩,
   ⟨17891, 18403, 1024, 31, 5, 1, false⟩, ⟨18403, 18915, 1024, 31, 5, 1, false⟩,
   ⟨18915, 19427, 1024, 30, 5, 1, false⟩, ⟨19427, 20451, 1024, 30, 8, 1, false⟩,
   ⟨20451, 21475, 1024, 29, 6, 1, false⟩, ⟨21475, 22499, 1024, 28, 6, 1, false⟩,
   ⟨22499, 23523, 1024, 27, 6, 0, false⟩, ⟨23523, 24547, 1024, 26, 6, 0, false⟩,
   ⟨24547, 25571, 1024, 25, 5, 0, false⟩, ⟨25571, 26595, 1024, 24, 5, 0, false⟩,
   ⟨26595, 27619, 1024, 23, 5, 0, false⟩, ⟨27619, 28643, 1024, 22, 4, 0, false⟩,
   ⟨28643, 29667, 1024, 21, 4, 0, false⟩, ⟨29667, 31715, 1024, 20, 7, 1, false⟩,
   ⟨31715, 33763, 1024, 18, 6, 0, false⟩, ⟨33763, 35811, 1024, 16, 6, 0, false⟩,
   ⟨35811, 37859, 1024, 14, 5, 0, false⟩, ⟨37859, 39907, 1024, 12, 5, 0, false⟩,
   ⟨39907, 41955, 1024, 10, 5, 0, false⟩, ⟨41955, 44003, 1024, 8, 4, 0, false⟩,
   ⟨44003, 46051, 1024, 6, 4, 0, false⟩, ⟨46051, 49152, 1024, 4, 4, 0, false⟩]
def pcp034_od5_s1_boxes : List OddFastBox :=
  pcp034_od5_s1_boxes_c0 ++ pcp034_od5_s1_boxes_c1
private theorem pcp034_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 5 48 1 49152 1024
      14819 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 5 48 1 49152 1024
      7621 1024 (pcp034_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_59 <|
  hr
private theorem pcp034_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 5 48 1 49152 1024
      14819 1024 pcp034_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od5_s1_87 <|
  checkOddSegFast_nil (by decide)
theorem pcp034_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 5 48 1 49152 1024
      7621 1024 pcp034_od5_s1_boxes = true :=
  pcp034_od5_s1_ok_s0 <|
  pcp034_od5_s1_ok_last

theorem pcp034_od5_s1 :
    OnRect 515 517 1320 1330 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 5
        7621 1024 49152 1024) :=
  pcp034_oddSeg 5 7621 1024 (by decide) 49152 1024 (by decide)
    pcp034_od5_s1_boxes rfl pcp034_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
