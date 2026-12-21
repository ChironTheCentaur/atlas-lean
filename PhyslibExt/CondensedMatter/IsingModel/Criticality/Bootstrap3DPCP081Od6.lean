/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP081Core

/-!
# Parent Odd Continuum Chunk 6 for `[1021/2000,64/125]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp081_od6_s0_0 :
    pcp081_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_1 :
    pcp081_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_2 :
    pcp081_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_3 :
    pcp081_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_4 :
    pcp081_odBoxOk 6
      ⟨116, 117, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_5 :
    pcp081_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_6 :
    pcp081_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_7 :
    pcp081_odBoxOk 6
      ⟨236, 237, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_8 :
    pcp081_odBoxOk 6
      ⟨474, 475, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_9 :
    pcp081_odBoxOk 6
      ⟨475, 476, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_10 :
    pcp081_odBoxOk 6
      ⟨952, 953, 128, 41, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_11 :
    pcp081_odBoxOk 6
      ⟨1906, 1907, 256, 47, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_12 :
    pcp081_odBoxOk 6
      ⟨3814, 3815, 512, 47, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp081_od6_s0_13 :
    pcp081_odBoxOk 6
      ⟨7630, 7631, 1024, 47, 14, 5, true⟩ = true := by
  decide +kernel
def pcp081_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩,
   ⟨114, 115, 16, 41, 10, 1, true⟩, ⟨115, 116, 16, 41, 10, 1, true⟩,
   ⟨116, 117, 16, 41, 12, 1, true⟩, ⟨234, 235, 32, 41, 10, 1, true⟩,
   ⟨235, 236, 32, 41, 11, 1, true⟩, ⟨236, 237, 32, 41, 12, 1, true⟩,
   ⟨474, 475, 64, 41, 12, 1, true⟩, ⟨475, 476, 64, 41, 13, 1, true⟩,
   ⟨952, 953, 128, 41, 16, 1, true⟩, ⟨1906, 1907, 256, 47, 13, 4, true⟩,
   ⟨3814, 3815, 512, 47, 14, 4, true⟩, ⟨7630, 7631, 1024, 47, 14, 5, true⟩]
theorem pcp081_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 6 48 1 7631 1024 112 16 pcp081_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp081_od6_s0 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 6
        112 16 7631 1024) :=
  pcp081_oddSeg 6 112 16 (by decide) 7631 1024 (by decide)
    pcp081_od6_s0_boxes rfl pcp081_od6_s0_ok

theorem pcp081_od6_s1_0 :
    pcp081_odBoxOk 6
      ⟨7791, 7793, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_1 :
    pcp081_odBoxOk 6
      ⟨7793, 7797, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_2 :
    pcp081_odBoxOk 6
      ⟨7797, 7805, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_3 :
    pcp081_odBoxOk 6
      ⟨7805, 7821, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_4 :
    pcp081_odBoxOk 6
      ⟨7821, 7853, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_5 :
    pcp081_odBoxOk 6
      ⟨7853, 7885, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_6 :
    pcp081_odBoxOk 6
      ⟨7885, 7917, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_7 :
    pcp081_odBoxOk 6
      ⟨7917, 7949, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_8 :
    pcp081_odBoxOk 6
      ⟨7949, 8013, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_9 :
    pcp081_odBoxOk 6
      ⟨8013, 8077, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_10 :
    pcp081_odBoxOk 6
      ⟨8077, 8141, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_11 :
    pcp081_odBoxOk 6
      ⟨8141, 8205, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_12 :
    pcp081_odBoxOk 6
      ⟨8205, 8269, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_13 :
    pcp081_odBoxOk 6
      ⟨8269, 8333, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_14 :
    pcp081_odBoxOk 6
      ⟨8333, 8461, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_15 :
    pcp081_odBoxOk 6
      ⟨8461, 8589, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_16 :
    pcp081_odBoxOk 6
      ⟨8589, 8717, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_17 :
    pcp081_odBoxOk 6
      ⟨8717, 8845, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_18 :
    pcp081_odBoxOk 6
      ⟨8845, 8973, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_19 :
    pcp081_odBoxOk 6
      ⟨8973, 9101, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_20 :
    pcp081_odBoxOk 6
      ⟨9101, 9229, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_21 :
    pcp081_odBoxOk 6
      ⟨9229, 9357, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_22 :
    pcp081_odBoxOk 6
      ⟨9357, 9485, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_23 :
    pcp081_odBoxOk 6
      ⟨9485, 9613, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_24 :
    pcp081_odBoxOk 6
      ⟨9613, 9741, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_25 :
    pcp081_odBoxOk 6
      ⟨9741, 9869, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_26 :
    pcp081_odBoxOk 6
      ⟨9869, 9997, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_27 :
    pcp081_odBoxOk 6
      ⟨9997, 10125, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_28 :
    pcp081_odBoxOk 6
      ⟨10125, 10253, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_29 :
    pcp081_odBoxOk 6
      ⟨10253, 10509, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_30 :
    pcp081_odBoxOk 6
      ⟨10509, 10765, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_31 :
    pcp081_odBoxOk 6
      ⟨10765, 11021, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_32 :
    pcp081_odBoxOk 6
      ⟨11021, 11277, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_33 :
    pcp081_odBoxOk 6
      ⟨11277, 11533, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_34 :
    pcp081_odBoxOk 6
      ⟨11533, 11789, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_35 :
    pcp081_odBoxOk 6
      ⟨11789, 12045, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_36 :
    pcp081_odBoxOk 6
      ⟨12045, 12301, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_37 :
    pcp081_odBoxOk 6
      ⟨12301, 12557, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_38 :
    pcp081_odBoxOk 6
      ⟨12557, 12813, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_39 :
    pcp081_odBoxOk 6
      ⟨12813, 13069, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_40 :
    pcp081_odBoxOk 6
      ⟨13069, 13325, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_41 :
    pcp081_odBoxOk 6
      ⟨13325, 13581, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_42 :
    pcp081_odBoxOk 6
      ⟨13581, 13837, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_43 :
    pcp081_odBoxOk 6
      ⟨13837, 14093, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_44 :
    pcp081_odBoxOk 6
      ⟨14093, 14349, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_45 :
    pcp081_odBoxOk 6
      ⟨14349, 14605, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_46 :
    pcp081_odBoxOk 6
      ⟨14605, 14861, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_47 :
    pcp081_odBoxOk 6
      ⟨14861, 15373, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_48 :
    pcp081_odBoxOk 6
      ⟨15373, 15885, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_49 :
    pcp081_odBoxOk 6
      ⟨15885, 16397, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_50 :
    pcp081_odBoxOk 6
      ⟨16397, 16909, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_51 :
    pcp081_odBoxOk 6
      ⟨16909, 17421, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_52 :
    pcp081_odBoxOk 6
      ⟨17421, 17933, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_53 :
    pcp081_odBoxOk 6
      ⟨17933, 18445, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_54 :
    pcp081_odBoxOk 6
      ⟨18445, 18957, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_55 :
    pcp081_odBoxOk 6
      ⟨18957, 19469, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_56 :
    pcp081_odBoxOk 6
      ⟨19469, 20493, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_57 :
    pcp081_odBoxOk 6
      ⟨20493, 21517, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_58 :
    pcp081_odBoxOk 6
      ⟨21517, 22541, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_59 :
    pcp081_odBoxOk 6
      ⟨22541, 23565, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_60 :
    pcp081_odBoxOk 6
      ⟨23565, 24589, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_61 :
    pcp081_odBoxOk 6
      ⟨24589, 25613, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_62 :
    pcp081_odBoxOk 6
      ⟨25613, 26637, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_63 :
    pcp081_odBoxOk 6
      ⟨26637, 27661, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_64 :
    pcp081_odBoxOk 6
      ⟨27661, 28685, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_65 :
    pcp081_odBoxOk 6
      ⟨28685, 30733, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_66 :
    pcp081_odBoxOk 6
      ⟨30733, 32781, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_67 :
    pcp081_odBoxOk 6
      ⟨32781, 34829, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_68 :
    pcp081_odBoxOk 6
      ⟨34829, 36877, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_69 :
    pcp081_odBoxOk 6
      ⟨36877, 38925, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_70 :
    pcp081_odBoxOk 6
      ⟨38925, 40973, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_71 :
    pcp081_odBoxOk 6
      ⟨40973, 43021, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_72 :
    pcp081_odBoxOk 6
      ⟨43021, 45069, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_73 :
    pcp081_odBoxOk 6
      ⟨90138, 94221, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od6_s1_74 :
    pcp081_odBoxOk 6
      ⟨94221, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp081_od6_s1_boxes : List OddFastBox :=
  [⟨7791, 7793, 1024, 47, 12, 1, false⟩, ⟨7793, 7797, 1024, 47, 12, 1, false⟩,
   ⟨7797, 7805, 1024, 41, 12, 1, false⟩, ⟨7805, 7821, 1024, 41, 12, 1, false⟩,
   ⟨7821, 7853, 1024, 41, 14, 1, false⟩, ⟨7853, 7885, 1024, 41, 11, 1, false⟩,
   ⟨7885, 7917, 1024, 41, 10, 1, false⟩, ⟨7917, 7949, 1024, 41, 10, 1, false⟩,
   ⟨7949, 8013, 1024, 41, 12, 1, false⟩, ⟨8013, 8077, 1024, 41, 10, 1, false⟩,
   ⟨8077, 8141, 1024, 41, 9, 1, false⟩, ⟨8141, 8205, 1024, 41, 9, 1, false⟩,
   ⟨8205, 8269, 1024, 40, 8, 1, false⟩, ⟨8269, 8333, 1024, 40, 8, 1, false⟩,
   ⟨8333, 8461, 1024, 40, 12, 1, false⟩, ⟨8461, 8589, 1024, 40, 9, 1, false⟩,
   ⟨8589, 8717, 1024, 40, 8, 1, false⟩, ⟨8717, 8845, 1024, 40, 8, 1, false⟩,
   ⟨8845, 8973, 1024, 40, 7, 1, false⟩, ⟨8973, 9101, 1024, 40, 7, 1, false⟩,
   ⟨9101, 9229, 1024, 40, 7, 1, false⟩, ⟨9229, 9357, 1024, 39, 7, 1, false⟩,
   ⟨9357, 9485, 1024, 39, 7, 1, false⟩, ⟨9485, 9613, 1024, 39, 7, 1, false⟩,
   ⟨9613, 9741, 1024, 39, 7, 1, false⟩, ⟨9741, 9869, 1024, 39, 7, 1, false⟩,
   ⟨9869, 9997, 1024, 39, 6, 1, false⟩, ⟨9997, 10125, 1024, 39, 6, 1, false⟩,
   ⟨10125, 10253, 1024, 39, 6, 1, false⟩, ⟨10253, 10509, 1024, 38, 9, 1, false⟩,
   ⟨10509, 10765, 1024, 38, 8, 1, false⟩, ⟨10765, 11021, 1024, 38, 8, 1, false⟩,
   ⟨11021, 11277, 1024, 38, 7, 1, false⟩, ⟨11277, 11533, 1024, 37, 7, 1, false⟩,
   ⟨11533, 11789, 1024, 37, 7, 1, false⟩, ⟨11789, 12045, 1024, 37, 7, 1, false⟩,
   ⟨12045, 12301, 1024, 37, 7, 1, false⟩, ⟨12301, 12557, 1024, 36, 7, 1, false⟩,
   ⟨12557, 12813, 1024, 36, 6, 1, false⟩, ⟨12813, 13069, 1024, 36, 6, 1, false⟩,
   ⟨13069, 13325, 1024, 36, 6, 1, false⟩, ⟨13325, 13581, 1024, 35, 6, 1, false⟩,
   ⟨13581, 13837, 1024, 35, 6, 1, false⟩, ⟨13837, 14093, 1024, 35, 5, 1, false⟩,
   ⟨14093, 14349, 1024, 35, 5, 1, false⟩, ⟨14349, 14605, 1024, 34, 5, 1, false⟩,
   ⟨14605, 14861, 1024, 34, 5, 1, false⟩, ⟨14861, 15373, 1024, 34, 8, 1, false⟩,
   ⟨15373, 15885, 1024, 33, 6, 1, false⟩, ⟨15885, 16397, 1024, 33, 6, 1, false⟩,
   ⟨16397, 16909, 1024, 32, 6, 1, false⟩, ⟨16909, 17421, 1024, 32, 5, 1, false⟩,
   ⟨17421, 17933, 1024, 31, 5, 1, false⟩, ⟨17933, 18445, 1024, 31, 5, 1, false⟩,
   ⟨18445, 18957, 1024, 30, 5, 1, false⟩, ⟨18957, 19469, 1024, 30, 5, 1, false⟩,
   ⟨19469, 20493, 1024, 29, 8, 1, false⟩, ⟨20493, 21517, 1024, 28, 6, 1, false⟩,
   ⟨21517, 22541, 1024, 27, 5, 1, false⟩, ⟨22541, 23565, 1024, 26, 6, 0, false⟩,
   ⟨23565, 24589, 1024, 25, 5, 0, false⟩, ⟨24589, 25613, 1024, 24, 5, 0, false⟩,
   ⟨25613, 26637, 1024, 23, 5, 0, false⟩, ⟨26637, 27661, 1024, 22, 4, 0, false⟩,
   ⟨27661, 28685, 1024, 21, 4, 0, false⟩, ⟨28685, 30733, 1024, 20, 6, 1, false⟩,
   ⟨30733, 32781, 1024, 18, 6, 0, false⟩, ⟨32781, 34829, 1024, 16, 5, 0, false⟩,
   ⟨34829, 36877, 1024, 14, 5, 0, false⟩, ⟨36877, 38925, 1024, 12, 5, 0, false⟩,
   ⟨38925, 40973, 1024, 10, 4, 0, false⟩, ⟨40973, 43021, 1024, 8, 4, 0, false⟩,
   ⟨43021, 45069, 1024, 6, 4, 0, false⟩, ⟨90138, 94221, 2048, 4, 3, 0, false⟩,
   ⟨94221, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp081_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 6 48 1 98304 2048 7791 1024 pcp081_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od6_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp081_od6_s1 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 6
        7791 1024 98304 2048) :=
  pcp081_oddSeg 6 7791 1024 (by decide) 98304 2048 (by decide)
    pcp081_od6_s1_boxes rfl pcp081_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
