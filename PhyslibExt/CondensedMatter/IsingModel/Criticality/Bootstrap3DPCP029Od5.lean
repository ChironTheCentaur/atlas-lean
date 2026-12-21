/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_od5_s0_0 :
    pcp029_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od5_s0_1 :
    pcp029_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od5_s0_2 :
    pcp029_odBoxOk 5
      ⟨196, 197, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od5_s0_3 :
    pcp029_odBoxOk 5
      ⟨197, 198, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od5_s0_4 :
    pcp029_odBoxOk 5
      ⟨198, 199, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od5_s0_5 :
    pcp029_odBoxOk 5
      ⟨398, 399, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od5_s0_6 :
    pcp029_odBoxOk 5
      ⟨399, 400, 64, 42, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp029_od5_s0_7 :
    pcp029_odBoxOk 5
      ⟨3200, 3201, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od5_s0_8 :
    pcp029_odBoxOk 5
      ⟨6402, 6403, 1024, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp029_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 11, 1, true⟩,
   ⟨197, 198, 32, 42, 12, 1, true⟩, ⟨198, 199, 32, 42, 13, 1, true⟩,
   ⟨398, 399, 64, 42, 13, 1, true⟩, ⟨399, 400, 64, 42, 16, 5, true⟩,
   ⟨3200, 3201, 512, 48, 14, 4, true⟩, ⟨6402, 6403, 1024, 48, 14, 4, true⟩]
theorem pcp029_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 5 48 1 6403 1024 96 16 pcp029_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od5_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 5
        96 16 6403 1024) :=
  pcp029_oddSeg 5 96 16 (by decide) 6403 1024 (by decide)
    pcp029_od5_s0_boxes rfl pcp029_od5_s0_ok

theorem pcp029_od5_s1_0 :
    pcp029_odBoxOk 5
      ⟨7411, 7413, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_1 :
    pcp029_odBoxOk 5
      ⟨7413, 7417, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_2 :
    pcp029_odBoxOk 5
      ⟨7417, 7425, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_3 :
    pcp029_odBoxOk 5
      ⟨7425, 7441, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_4 :
    pcp029_odBoxOk 5
      ⟨7441, 7457, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_5 :
    pcp029_odBoxOk 5
      ⟨7457, 7489, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_6 :
    pcp029_odBoxOk 5
      ⟨7489, 7521, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_7 :
    pcp029_odBoxOk 5
      ⟨7521, 7553, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_8 :
    pcp029_odBoxOk 5
      ⟨7553, 7585, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_9 :
    pcp029_odBoxOk 5
      ⟨7585, 7617, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_10 :
    pcp029_odBoxOk 5
      ⟨7617, 7649, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_11 :
    pcp029_odBoxOk 5
      ⟨7649, 7713, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_12 :
    pcp029_odBoxOk 5
      ⟨7713, 7777, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_13 :
    pcp029_odBoxOk 5
      ⟨7777, 7841, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_14 :
    pcp029_odBoxOk 5
      ⟨7841, 7905, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_15 :
    pcp029_odBoxOk 5
      ⟨7905, 7969, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_16 :
    pcp029_odBoxOk 5
      ⟨7969, 8033, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_17 :
    pcp029_odBoxOk 5
      ⟨8033, 8097, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_18 :
    pcp029_odBoxOk 5
      ⟨8097, 8161, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_19 :
    pcp029_odBoxOk 5
      ⟨8161, 8225, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_20 :
    pcp029_odBoxOk 5
      ⟨8225, 8353, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_21 :
    pcp029_odBoxOk 5
      ⟨8353, 8481, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_22 :
    pcp029_odBoxOk 5
      ⟨8481, 8609, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_23 :
    pcp029_odBoxOk 5
      ⟨8609, 8737, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_24 :
    pcp029_odBoxOk 5
      ⟨8737, 8865, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_25 :
    pcp029_odBoxOk 5
      ⟨8865, 8993, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_26 :
    pcp029_odBoxOk 5
      ⟨8993, 9121, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_27 :
    pcp029_odBoxOk 5
      ⟨9121, 9249, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_28 :
    pcp029_odBoxOk 5
      ⟨9249, 9377, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_29 :
    pcp029_odBoxOk 5
      ⟨9377, 9505, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_30 :
    pcp029_odBoxOk 5
      ⟨9505, 9633, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_31 :
    pcp029_odBoxOk 5
      ⟨9633, 9889, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_32 :
    pcp029_odBoxOk 5
      ⟨9889, 10145, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_33 :
    pcp029_odBoxOk 5
      ⟨10145, 10401, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_34 :
    pcp029_odBoxOk 5
      ⟨10401, 10657, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_35 :
    pcp029_odBoxOk 5
      ⟨10657, 10913, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_36 :
    pcp029_odBoxOk 5
      ⟨10913, 11169, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_37 :
    pcp029_odBoxOk 5
      ⟨11169, 11425, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_38 :
    pcp029_odBoxOk 5
      ⟨11425, 11681, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_39 :
    pcp029_odBoxOk 5
      ⟨11681, 11937, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_40 :
    pcp029_odBoxOk 5
      ⟨11937, 12193, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_41 :
    pcp029_odBoxOk 5
      ⟨12193, 12449, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_42 :
    pcp029_odBoxOk 5
      ⟨12449, 12705, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_43 :
    pcp029_odBoxOk 5
      ⟨12705, 12961, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_44 :
    pcp029_odBoxOk 5
      ⟨12961, 13217, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_45 :
    pcp029_odBoxOk 5
      ⟨13217, 13473, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_46 :
    pcp029_odBoxOk 5
      ⟨13473, 13729, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_47 :
    pcp029_odBoxOk 5
      ⟨13729, 13985, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_48 :
    pcp029_odBoxOk 5
      ⟨13985, 14241, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_49 :
    pcp029_odBoxOk 5
      ⟨14241, 14753, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_50 :
    pcp029_odBoxOk 5
      ⟨14753, 15265, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_51 :
    pcp029_odBoxOk 5
      ⟨15265, 15777, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_52 :
    pcp029_odBoxOk 5
      ⟨15777, 16289, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_53 :
    pcp029_odBoxOk 5
      ⟨16289, 16801, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_54 :
    pcp029_odBoxOk 5
      ⟨16801, 17313, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_55 :
    pcp029_odBoxOk 5
      ⟨17313, 17825, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_56 :
    pcp029_odBoxOk 5
      ⟨17825, 18337, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_57 :
    pcp029_odBoxOk 5
      ⟨18337, 18849, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_58 :
    pcp029_odBoxOk 5
      ⟨18849, 19361, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_59 :
    pcp029_odBoxOk 5
      ⟨19361, 19873, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_60 :
    pcp029_odBoxOk 5
      ⟨19873, 20385, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_61 :
    pcp029_odBoxOk 5
      ⟨20385, 20897, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_62 :
    pcp029_odBoxOk 5
      ⟨20897, 21409, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_63 :
    pcp029_odBoxOk 5
      ⟨21409, 22433, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_64 :
    pcp029_odBoxOk 5
      ⟨22433, 23457, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_65 :
    pcp029_odBoxOk 5
      ⟨23457, 24481, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_66 :
    pcp029_odBoxOk 5
      ⟨24481, 25505, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_67 :
    pcp029_odBoxOk 5
      ⟨25505, 26529, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_68 :
    pcp029_odBoxOk 5
      ⟨26529, 27553, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_69 :
    pcp029_odBoxOk 5
      ⟨27553, 28577, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_70 :
    pcp029_odBoxOk 5
      ⟨28577, 29601, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_71 :
    pcp029_odBoxOk 5
      ⟨29601, 30625, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_72 :
    pcp029_odBoxOk 5
      ⟨30625, 31649, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_73 :
    pcp029_odBoxOk 5
      ⟨31649, 33697, 1024, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_74 :
    pcp029_odBoxOk 5
      ⟨33697, 35745, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_75 :
    pcp029_odBoxOk 5
      ⟨35745, 37793, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_76 :
    pcp029_odBoxOk 5
      ⟨37793, 39841, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_77 :
    pcp029_odBoxOk 5
      ⟨39841, 41889, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_78 :
    pcp029_odBoxOk 5
      ⟨41889, 43937, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_79 :
    pcp029_odBoxOk 5
      ⟨43937, 45985, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od5_s1_80 :
    pcp029_odBoxOk 5
      ⟨45985, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp029_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7411, 7413, 1024, 47, 13, 1, false⟩, ⟨7413, 7417, 1024, 47, 12, 1, false⟩,
   ⟨7417, 7425, 1024, 41, 12, 1, false⟩, ⟨7425, 7441, 1024, 41, 12, 1, false⟩,
   ⟨7441, 7457, 1024, 41, 12, 1, false⟩, ⟨7457, 7489, 1024, 41, 15, 1, false⟩,
   ⟨7489, 7521, 1024, 41, 12, 1, false⟩, ⟨7521, 7553, 1024, 41, 11, 1, false⟩,
   ⟨7553, 7585, 1024, 41, 10, 1, false⟩, ⟨7585, 7617, 1024, 41, 10, 1, false⟩,
   ⟨7617, 7649, 1024, 41, 10, 1, false⟩, ⟨7649, 7713, 1024, 41, 12, 1, false⟩,
   ⟨7713, 7777, 1024, 41, 10, 1, false⟩, ⟨7777, 7841, 1024, 41, 10, 1, false⟩,
   ⟨7841, 7905, 1024, 41, 9, 1, false⟩, ⟨7905, 7969, 1024, 41, 9, 1, false⟩,
   ⟨7969, 8033, 1024, 41, 8, 1, false⟩, ⟨8033, 8097, 1024, 41, 8, 1, false⟩,
   ⟨8097, 8161, 1024, 41, 8, 1, false⟩, ⟨8161, 8225, 1024, 41, 8, 1, false⟩,
   ⟨8225, 8353, 1024, 40, 10, 1, false⟩, ⟨8353, 8481, 1024, 40, 9, 1, false⟩,
   ⟨8481, 8609, 1024, 40, 8, 1, false⟩, ⟨8609, 8737, 1024, 40, 8, 1, false⟩,
   ⟨8737, 8865, 1024, 40, 7, 1, false⟩, ⟨8865, 8993, 1024, 40, 7, 1, false⟩,
   ⟨8993, 9121, 1024, 40, 7, 1, false⟩, ⟨9121, 9249, 1024, 40, 7, 1, false⟩,
   ⟨9249, 9377, 1024, 39, 7, 1, false⟩, ⟨9377, 9505, 1024, 39, 6, 1, false⟩,
   ⟨9505, 9633, 1024, 39, 6, 1, false⟩, ⟨9633, 9889, 1024, 39, 9, 1, false⟩,
   ⟨9889, 10145, 1024, 39, 8, 1, false⟩, ⟨10145, 10401, 1024, 39, 7, 1, false⟩,
   ⟨10401, 10657, 1024, 38, 7, 1, false⟩, ⟨10657, 10913, 1024, 38, 7, 1, false⟩,
   ⟨10913, 11169, 1024, 38, 6, 1, false⟩, ⟨11169, 11425, 1024, 38, 6, 1, false⟩,
   ⟨11425, 11681, 1024, 37, 6, 1, false⟩, ⟨11681, 11937, 1024, 37, 6, 1, false⟩,
   ⟨11937, 12193, 1024, 37, 6, 1, false⟩, ⟨12193, 12449, 1024, 37, 6, 1, false⟩,
   ⟨12449, 12705, 1024, 36, 6, 1, false⟩, ⟨12705, 12961, 1024, 36, 6, 1, false⟩,
   ⟨12961, 13217, 1024, 36, 5, 1, false⟩, ⟨13217, 13473, 1024, 36, 5, 1, false⟩,
   ⟨13473, 13729, 1024, 35, 5, 1, false⟩, ⟨13729, 13985, 1024, 35, 5, 1, false⟩,
   ⟨13985, 14241, 1024, 35, 5, 1, false⟩, ⟨14241, 14753, 1024, 35, 8, 1, false⟩,
   ⟨14753, 15265, 1024, 34, 7, 1, false⟩, ⟨15265, 15777, 1024, 34, 6, 1, false⟩,
   ⟨15777, 16289, 1024, 33, 6, 1, false⟩, ⟨16289, 16801, 1024, 33, 6, 1, false⟩,
   ⟨16801, 17313, 1024, 32, 6, 1, false⟩, ⟨17313, 17825, 1024, 32, 5, 1, false⟩,
   ⟨17825, 18337, 1024, 31, 5, 1, false⟩, ⟨18337, 18849, 1024, 31, 5, 1, false⟩,
   ⟨18849, 19361, 1024, 30, 5, 1, false⟩, ⟨19361, 19873, 1024, 30, 6, 0, false⟩]
def pcp029_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨19873, 20385, 1024, 29, 6, 0, false⟩, ⟨20385, 20897, 1024, 29, 5, 0, false⟩,
   ⟨20897, 21409, 1024, 28, 5, 0, false⟩, ⟨21409, 22433, 1024, 28, 7, 1, false⟩,
   ⟨22433, 23457, 1024, 27, 6, 1, false⟩, ⟨23457, 24481, 1024, 26, 6, 0, false⟩,
   ⟨24481, 25505, 1024, 25, 6, 0, false⟩, ⟨25505, 26529, 1024, 24, 5, 0, false⟩,
   ⟨26529, 27553, 1024, 23, 5, 0, false⟩, ⟨27553, 28577, 1024, 22, 5, 0, false⟩,
   ⟨28577, 29601, 1024, 21, 4, 0, false⟩, ⟨29601, 30625, 1024, 20, 4, 0, false⟩,
   ⟨30625, 31649, 1024, 19, 4, 0, false⟩, ⟨31649, 33697, 1024, 18, 7, 1, false⟩,
   ⟨33697, 35745, 1024, 16, 6, 0, false⟩, ⟨35745, 37793, 1024, 14, 6, 0, false⟩,
   ⟨37793, 39841, 1024, 12, 5, 0, false⟩, ⟨39841, 41889, 1024, 10, 5, 0, false⟩,
   ⟨41889, 43937, 1024, 8, 5, 0, false⟩, ⟨43937, 45985, 1024, 6, 4, 0, false⟩,
   ⟨45985, 49152, 1024, 4, 4, 0, false⟩]
def pcp029_od5_s1_boxes : List OddFastBox :=
  pcp029_od5_s1_boxes_c0 ++ pcp029_od5_s1_boxes_c1
private theorem pcp029_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 5 48 1 49152 1024
      19873 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 5 48 1 49152 1024
      7411 1024 (pcp029_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_59 <|
  hr
private theorem pcp029_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 5 48 1 49152 1024
      19873 1024 pcp029_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od5_s1_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp029_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 5 48 1 49152 1024
      7411 1024 pcp029_od5_s1_boxes = true :=
  pcp029_od5_s1_ok_s0 <|
  pcp029_od5_s1_ok_last

theorem pcp029_od5_s1 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 5
        7411 1024 49152 1024) :=
  pcp029_oddSeg 5 7411 1024 (by decide) 49152 1024 (by decide)
    pcp029_od5_s1_boxes rfl pcp029_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
