/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP053Core

/-!
# Parent Odd Continuum Chunk 5 for `[1027/2000,103/200]x[521/400,21/16]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp053_od5_s0_0 :
    pcp053_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_1 :
    pcp053_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_2 :
    pcp053_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_3 :
    pcp053_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_4 :
    pcp053_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_5 :
    pcp053_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_6 :
    pcp053_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_7 :
    pcp053_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_8 :
    pcp053_odBoxOk 5
      ⟨810, 811, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_9 :
    pcp053_odBoxOk 5
      ⟨811, 812, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp053_od5_s0_10 :
    pcp053_odBoxOk 5
      ⟨6496, 6497, 1024, 48, 15, 4, true⟩ = true := by
  decide +kernel
def pcp053_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 11, 1, true⟩,
   ⟨198, 199, 32, 42, 10, 1, true⟩, ⟨199, 200, 32, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 11, 1, true⟩, ⟨201, 202, 32, 42, 13, 1, true⟩,
   ⟨404, 405, 64, 42, 13, 1, true⟩, ⟨810, 811, 128, 42, 14, 1, true⟩,
   ⟨811, 812, 128, 42, 14, 4, true⟩, ⟨6496, 6497, 1024, 48, 15, 4, true⟩]
theorem pcp053_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 5 48 1 6497 1024 96 16 pcp053_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp053_od5_s0 :
    OnRect 1027 1030 2605 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp053_alpha 48 1 5
        96 16 6497 1024) :=
  pcp053_oddSeg 5 96 16 (by decide) 6497 1024 (by decide)
    pcp053_od5_s0_boxes rfl pcp053_od5_s0_ok

theorem pcp053_od5_s1_0 :
    pcp053_odBoxOk 5
      ⟨7505, 7507, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_1 :
    pcp053_odBoxOk 5
      ⟨7507, 7511, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_2 :
    pcp053_odBoxOk 5
      ⟨7511, 7519, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_3 :
    pcp053_odBoxOk 5
      ⟨7519, 7535, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_4 :
    pcp053_odBoxOk 5
      ⟨7535, 7567, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_5 :
    pcp053_odBoxOk 5
      ⟨7567, 7599, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_6 :
    pcp053_odBoxOk 5
      ⟨7599, 7631, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_7 :
    pcp053_odBoxOk 5
      ⟨7631, 7663, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_8 :
    pcp053_odBoxOk 5
      ⟨7663, 7695, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_9 :
    pcp053_odBoxOk 5
      ⟨7695, 7727, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_10 :
    pcp053_odBoxOk 5
      ⟨7727, 7791, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_11 :
    pcp053_odBoxOk 5
      ⟨7791, 7855, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_12 :
    pcp053_odBoxOk 5
      ⟨7855, 7919, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_13 :
    pcp053_odBoxOk 5
      ⟨7919, 7983, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_14 :
    pcp053_odBoxOk 5
      ⟨7983, 8047, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_15 :
    pcp053_odBoxOk 5
      ⟨8047, 8111, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_16 :
    pcp053_odBoxOk 5
      ⟨8111, 8175, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_17 :
    pcp053_odBoxOk 5
      ⟨8175, 8239, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_18 :
    pcp053_odBoxOk 5
      ⟨8239, 8367, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_19 :
    pcp053_odBoxOk 5
      ⟨8367, 8495, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_20 :
    pcp053_odBoxOk 5
      ⟨8495, 8623, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_21 :
    pcp053_odBoxOk 5
      ⟨8623, 8751, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_22 :
    pcp053_odBoxOk 5
      ⟨8751, 8879, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_23 :
    pcp053_odBoxOk 5
      ⟨8879, 9007, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_24 :
    pcp053_odBoxOk 5
      ⟨9007, 9135, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_25 :
    pcp053_odBoxOk 5
      ⟨9135, 9263, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_26 :
    pcp053_odBoxOk 5
      ⟨9263, 9391, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_27 :
    pcp053_odBoxOk 5
      ⟨9391, 9519, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_28 :
    pcp053_odBoxOk 5
      ⟨9519, 9647, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_29 :
    pcp053_odBoxOk 5
      ⟨9647, 9903, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_30 :
    pcp053_odBoxOk 5
      ⟨9903, 10159, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_31 :
    pcp053_odBoxOk 5
      ⟨10159, 10415, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_32 :
    pcp053_odBoxOk 5
      ⟨10415, 10671, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_33 :
    pcp053_odBoxOk 5
      ⟨10671, 10927, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_34 :
    pcp053_odBoxOk 5
      ⟨10927, 11183, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_35 :
    pcp053_odBoxOk 5
      ⟨11183, 11439, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_36 :
    pcp053_odBoxOk 5
      ⟨11439, 11695, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_37 :
    pcp053_odBoxOk 5
      ⟨11695, 11951, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_38 :
    pcp053_odBoxOk 5
      ⟨11951, 12207, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_39 :
    pcp053_odBoxOk 5
      ⟨12207, 12463, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_40 :
    pcp053_odBoxOk 5
      ⟨12463, 12719, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_41 :
    pcp053_odBoxOk 5
      ⟨12719, 12975, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_42 :
    pcp053_odBoxOk 5
      ⟨12975, 13231, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_43 :
    pcp053_odBoxOk 5
      ⟨13231, 13743, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_44 :
    pcp053_odBoxOk 5
      ⟨13743, 14255, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_45 :
    pcp053_odBoxOk 5
      ⟨14255, 14767, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_46 :
    pcp053_odBoxOk 5
      ⟨14767, 15279, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_47 :
    pcp053_odBoxOk 5
      ⟨15279, 15791, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_48 :
    pcp053_odBoxOk 5
      ⟨15791, 16303, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_49 :
    pcp053_odBoxOk 5
      ⟨16303, 16815, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_50 :
    pcp053_odBoxOk 5
      ⟨16815, 17327, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_51 :
    pcp053_odBoxOk 5
      ⟨17327, 17839, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_52 :
    pcp053_odBoxOk 5
      ⟨17839, 18351, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_53 :
    pcp053_odBoxOk 5
      ⟨18351, 18863, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_54 :
    pcp053_odBoxOk 5
      ⟨18863, 19375, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_55 :
    pcp053_odBoxOk 5
      ⟨19375, 19887, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_56 :
    pcp053_odBoxOk 5
      ⟨19887, 20399, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_57 :
    pcp053_odBoxOk 5
      ⟨20399, 21423, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_58 :
    pcp053_odBoxOk 5
      ⟨21423, 22447, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_59 :
    pcp053_odBoxOk 5
      ⟨22447, 23471, 1024, 27, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_60 :
    pcp053_odBoxOk 5
      ⟨23471, 24495, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_61 :
    pcp053_odBoxOk 5
      ⟨24495, 25519, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_62 :
    pcp053_odBoxOk 5
      ⟨25519, 26543, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_63 :
    pcp053_odBoxOk 5
      ⟨26543, 27567, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_64 :
    pcp053_odBoxOk 5
      ⟨27567, 28591, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_65 :
    pcp053_odBoxOk 5
      ⟨28591, 29615, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_66 :
    pcp053_odBoxOk 5
      ⟨29615, 30639, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_67 :
    pcp053_odBoxOk 5
      ⟨30639, 31663, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_68 :
    pcp053_odBoxOk 5
      ⟨31663, 32687, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_69 :
    pcp053_odBoxOk 5
      ⟨32687, 34735, 1024, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_70 :
    pcp053_odBoxOk 5
      ⟨34735, 36783, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_71 :
    pcp053_odBoxOk 5
      ⟨36783, 38831, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_72 :
    pcp053_odBoxOk 5
      ⟨38831, 40879, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_73 :
    pcp053_odBoxOk 5
      ⟨40879, 42927, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_74 :
    pcp053_odBoxOk 5
      ⟨42927, 44975, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_75 :
    pcp053_odBoxOk 5
      ⟨44975, 47023, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od5_s1_76 :
    pcp053_odBoxOk 5
      ⟨47023, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp053_od5_s1_boxes : List OddFastBox :=
  [⟨7505, 7507, 1024, 47, 12, 1, false⟩, ⟨7507, 7511, 1024, 47, 12, 1, false⟩,
   ⟨7511, 7519, 1024, 41, 12, 1, false⟩, ⟨7519, 7535, 1024, 41, 12, 1, false⟩,
   ⟨7535, 7567, 1024, 41, 13, 1, false⟩, ⟨7567, 7599, 1024, 41, 11, 1, false⟩,
   ⟨7599, 7631, 1024, 41, 10, 1, false⟩, ⟨7631, 7663, 1024, 41, 10, 1, false⟩,
   ⟨7663, 7695, 1024, 41, 10, 1, false⟩, ⟨7695, 7727, 1024, 41, 9, 1, false⟩,
   ⟨7727, 7791, 1024, 41, 11, 1, false⟩, ⟨7791, 7855, 1024, 41, 10, 1, false⟩,
   ⟨7855, 7919, 1024, 41, 9, 1, false⟩, ⟨7919, 7983, 1024, 41, 9, 1, false⟩,
   ⟨7983, 8047, 1024, 41, 8, 1, false⟩, ⟨8047, 8111, 1024, 41, 8, 1, false⟩,
   ⟨8111, 8175, 1024, 41, 8, 1, false⟩, ⟨8175, 8239, 1024, 41, 8, 1, false⟩,
   ⟨8239, 8367, 1024, 40, 10, 1, false⟩, ⟨8367, 8495, 1024, 40, 9, 1, false⟩,
   ⟨8495, 8623, 1024, 40, 8, 1, false⟩, ⟨8623, 8751, 1024, 40, 8, 1, false⟩,
   ⟨8751, 8879, 1024, 40, 7, 1, false⟩, ⟨8879, 9007, 1024, 40, 7, 1, false⟩,
   ⟨9007, 9135, 1024, 40, 7, 1, false⟩, ⟨9135, 9263, 1024, 40, 7, 1, false⟩,
   ⟨9263, 9391, 1024, 39, 6, 1, false⟩, ⟨9391, 9519, 1024, 39, 6, 1, false⟩,
   ⟨9519, 9647, 1024, 39, 6, 1, false⟩, ⟨9647, 9903, 1024, 39, 9, 1, false⟩,
   ⟨9903, 10159, 1024, 39, 7, 1, false⟩, ⟨10159, 10415, 1024, 39, 7, 1, false⟩,
   ⟨10415, 10671, 1024, 38, 7, 1, false⟩, ⟨10671, 10927, 1024, 38, 6, 1, false⟩,
   ⟨10927, 11183, 1024, 38, 6, 1, false⟩, ⟨11183, 11439, 1024, 38, 6, 1, false⟩,
   ⟨11439, 11695, 1024, 37, 6, 1, false⟩, ⟨11695, 11951, 1024, 37, 6, 1, false⟩,
   ⟨11951, 12207, 1024, 37, 5, 1, false⟩, ⟨12207, 12463, 1024, 37, 5, 1, false⟩,
   ⟨12463, 12719, 1024, 36, 5, 1, false⟩, ⟨12719, 12975, 1024, 36, 5, 1, false⟩,
   ⟨12975, 13231, 1024, 36, 5, 1, false⟩, ⟨13231, 13743, 1024, 36, 8, 1, false⟩,
   ⟨13743, 14255, 1024, 35, 7, 1, false⟩, ⟨14255, 14767, 1024, 35, 6, 1, false⟩,
   ⟨14767, 15279, 1024, 34, 6, 1, false⟩, ⟨15279, 15791, 1024, 34, 5, 1, false⟩,
   ⟨15791, 16303, 1024, 33, 5, 1, false⟩, ⟨16303, 16815, 1024, 33, 5, 1, false⟩,
   ⟨16815, 17327, 1024, 32, 5, 1, false⟩, ⟨17327, 17839, 1024, 32, 5, 1, false⟩,
   ⟨17839, 18351, 1024, 31, 5, 1, false⟩, ⟨18351, 18863, 1024, 31, 5, 1, false⟩,
   ⟨18863, 19375, 1024, 30, 7, 0, false⟩, ⟨19375, 19887, 1024, 30, 6, 0, false⟩,
   ⟨19887, 20399, 1024, 29, 5, 0, false⟩, ⟨20399, 21423, 1024, 29, 6, 1, false⟩,
   ⟨21423, 22447, 1024, 28, 6, 1, false⟩, ⟨22447, 23471, 1024, 27, 9, 0, false⟩,
   ⟨23471, 24495, 1024, 26, 6, 0, false⟩, ⟨24495, 25519, 1024, 25, 5, 0, false⟩,
   ⟨25519, 26543, 1024, 24, 5, 0, false⟩, ⟨26543, 27567, 1024, 23, 5, 0, false⟩,
   ⟨27567, 28591, 1024, 22, 5, 0, false⟩, ⟨28591, 29615, 1024, 21, 4, 0, false⟩,
   ⟨29615, 30639, 1024, 20, 4, 0, false⟩, ⟨30639, 31663, 1024, 19, 4, 0, false⟩,
   ⟨31663, 32687, 1024, 18, 4, 0, false⟩, ⟨32687, 34735, 1024, 17, 6, 1, false⟩,
   ⟨34735, 36783, 1024, 15, 6, 0, false⟩, ⟨36783, 38831, 1024, 13, 5, 0, false⟩,
   ⟨38831, 40879, 1024, 11, 5, 0, false⟩, ⟨40879, 42927, 1024, 9, 5, 0, false⟩,
   ⟨42927, 44975, 1024, 7, 4, 0, false⟩, ⟨44975, 47023, 1024, 5, 4, 0, false⟩,
   ⟨47023, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp053_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 5 48 1 49152 1024 7505 1024 pcp053_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od5_s1_76 <|
  checkOddSegFast_nil (by decide)

theorem pcp053_od5_s1 :
    OnRect 1027 1030 2605 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp053_alpha 48 1 5
        7505 1024 49152 1024) :=
  pcp053_oddSeg 5 7505 1024 (by decide) 49152 1024 (by decide)
    pcp053_od5_s1_boxes rfl pcp053_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
