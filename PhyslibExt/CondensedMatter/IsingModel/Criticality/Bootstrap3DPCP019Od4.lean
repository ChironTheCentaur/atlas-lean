/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP019Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[517/400,521/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp019_od4_s0_0 :
    pcp019_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_1 :
    pcp019_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_2 :
    pcp019_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_3 :
    pcp019_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_4 :
    pcp019_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_5 :
    pcp019_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_6 :
    pcp019_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_7 :
    pcp019_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_8 :
    pcp019_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_9 :
    pcp019_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_10 :
    pcp019_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_11 :
    pcp019_odBoxOk 4
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_12 :
    pcp019_odBoxOk 4
      ⟨376, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_13 :
    pcp019_odBoxOk 4
      ⟨754, 755, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_14 :
    pcp019_odBoxOk 4
      ⟨3020, 3021, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s0_15 :
    pcp019_odBoxOk 4
      ⟨6042, 6043, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp019_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 9, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 11, 1, false⟩, ⟨187, 188, 32, 43, 12, 1, false⟩,
   ⟨376, 377, 64, 43, 12, 1, false⟩, ⟨754, 755, 128, 43, 13, 1, false⟩,
   ⟨3020, 3021, 512, 49, 14, 1, false⟩, ⟨6042, 6043, 1024, 49, 17, 2, false⟩]
theorem pcp019_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 4 48 1 6043 1024 40 8 pcp019_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od4_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 4
        40 8 6043 1024) :=
  pcp019_oddSeg 4 40 8 (by decide) 6043 1024 (by decide)
    pcp019_od4_s0_boxes rfl pcp019_od4_s0_ok

theorem pcp019_od4_s1_0 :
    pcp019_odBoxOk 4
      ⟨6379, 6381, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_1 :
    pcp019_odBoxOk 4
      ⟨6381, 6385, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_2 :
    pcp019_odBoxOk 4
      ⟨6385, 6393, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_3 :
    pcp019_odBoxOk 4
      ⟨6393, 6409, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_4 :
    pcp019_odBoxOk 4
      ⟨6409, 6441, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_5 :
    pcp019_odBoxOk 4
      ⟨6441, 6473, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_6 :
    pcp019_odBoxOk 4
      ⟨6473, 6505, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_7 :
    pcp019_odBoxOk 4
      ⟨6505, 6569, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_8 :
    pcp019_odBoxOk 4
      ⟨6569, 6633, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_9 :
    pcp019_odBoxOk 4
      ⟨6633, 6697, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_10 :
    pcp019_odBoxOk 4
      ⟨6697, 6761, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_11 :
    pcp019_odBoxOk 4
      ⟨6761, 6825, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_12 :
    pcp019_odBoxOk 4
      ⟨6825, 6889, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_13 :
    pcp019_odBoxOk 4
      ⟨6889, 6953, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_14 :
    pcp019_odBoxOk 4
      ⟨6953, 7017, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_15 :
    pcp019_odBoxOk 4
      ⟨7017, 7145, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_16 :
    pcp019_odBoxOk 4
      ⟨7145, 7273, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_17 :
    pcp019_odBoxOk 4
      ⟨7273, 7401, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_18 :
    pcp019_odBoxOk 4
      ⟨7401, 7529, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_19 :
    pcp019_odBoxOk 4
      ⟨7529, 7657, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_20 :
    pcp019_odBoxOk 4
      ⟨7657, 7785, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_21 :
    pcp019_odBoxOk 4
      ⟨7785, 7913, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_22 :
    pcp019_odBoxOk 4
      ⟨7913, 8041, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_23 :
    pcp019_odBoxOk 4
      ⟨8041, 8169, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_24 :
    pcp019_odBoxOk 4
      ⟨8169, 8297, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_25 :
    pcp019_odBoxOk 4
      ⟨8297, 8425, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_26 :
    pcp019_odBoxOk 4
      ⟨8425, 8553, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_27 :
    pcp019_odBoxOk 4
      ⟨8553, 8681, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_28 :
    pcp019_odBoxOk 4
      ⟨8681, 8809, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_29 :
    pcp019_odBoxOk 4
      ⟨8809, 8937, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_30 :
    pcp019_odBoxOk 4
      ⟨8937, 9065, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_31 :
    pcp019_odBoxOk 4
      ⟨9065, 9193, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_32 :
    pcp019_odBoxOk 4
      ⟨9193, 9321, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_33 :
    pcp019_odBoxOk 4
      ⟨9321, 9449, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_34 :
    pcp019_odBoxOk 4
      ⟨9449, 9577, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_35 :
    pcp019_odBoxOk 4
      ⟨9577, 9705, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_36 :
    pcp019_odBoxOk 4
      ⟨9705, 9833, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_37 :
    pcp019_odBoxOk 4
      ⟨9833, 9961, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_38 :
    pcp019_odBoxOk 4
      ⟨9961, 10089, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_39 :
    pcp019_odBoxOk 4
      ⟨10089, 10217, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_40 :
    pcp019_odBoxOk 4
      ⟨10217, 10345, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_41 :
    pcp019_odBoxOk 4
      ⟨10345, 10473, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_42 :
    pcp019_odBoxOk 4
      ⟨10473, 10601, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_43 :
    pcp019_odBoxOk 4
      ⟨10601, 10729, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_44 :
    pcp019_odBoxOk 4
      ⟨10729, 10857, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_45 :
    pcp019_odBoxOk 4
      ⟨10857, 11113, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_46 :
    pcp019_odBoxOk 4
      ⟨11113, 11369, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_47 :
    pcp019_odBoxOk 4
      ⟨11369, 11625, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_48 :
    pcp019_odBoxOk 4
      ⟨11625, 11881, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_49 :
    pcp019_odBoxOk 4
      ⟨11881, 12137, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_50 :
    pcp019_odBoxOk 4
      ⟨12137, 12393, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_51 :
    pcp019_odBoxOk 4
      ⟨12393, 12649, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_52 :
    pcp019_odBoxOk 4
      ⟨12649, 12905, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_53 :
    pcp019_odBoxOk 4
      ⟨12905, 13161, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_54 :
    pcp019_odBoxOk 4
      ⟨13161, 13417, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_55 :
    pcp019_odBoxOk 4
      ⟨13417, 13673, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_56 :
    pcp019_odBoxOk 4
      ⟨13673, 13929, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_57 :
    pcp019_odBoxOk 4
      ⟨13929, 14185, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_58 :
    pcp019_odBoxOk 4
      ⟨14185, 14441, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_59 :
    pcp019_odBoxOk 4
      ⟨14441, 14697, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_60 :
    pcp019_odBoxOk 4
      ⟨14697, 14953, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_61 :
    pcp019_odBoxOk 4
      ⟨14953, 15209, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_62 :
    pcp019_odBoxOk 4
      ⟨15209, 15721, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_63 :
    pcp019_odBoxOk 4
      ⟨15721, 16233, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_64 :
    pcp019_odBoxOk 4
      ⟨16233, 16745, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_65 :
    pcp019_odBoxOk 4
      ⟨16745, 17257, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_66 :
    pcp019_odBoxOk 4
      ⟨17257, 17769, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_67 :
    pcp019_odBoxOk 4
      ⟨17769, 18281, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_68 :
    pcp019_odBoxOk 4
      ⟨18281, 18793, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_69 :
    pcp019_odBoxOk 4
      ⟨18793, 19305, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_70 :
    pcp019_odBoxOk 4
      ⟨19305, 19817, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_71 :
    pcp019_odBoxOk 4
      ⟨19817, 20329, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_72 :
    pcp019_odBoxOk 4
      ⟨20329, 20841, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_73 :
    pcp019_odBoxOk 4
      ⟨20841, 21353, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_74 :
    pcp019_odBoxOk 4
      ⟨21353, 21865, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_75 :
    pcp019_odBoxOk 4
      ⟨21865, 22889, 1024, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_76 :
    pcp019_odBoxOk 4
      ⟨22889, 23913, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_77 :
    pcp019_odBoxOk 4
      ⟨23913, 24937, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_78 :
    pcp019_odBoxOk 4
      ⟨24937, 25961, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_79 :
    pcp019_odBoxOk 4
      ⟨25961, 26985, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_80 :
    pcp019_odBoxOk 4
      ⟨26985, 28009, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_81 :
    pcp019_odBoxOk 4
      ⟨28009, 29033, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_82 :
    pcp019_odBoxOk 4
      ⟨29033, 30057, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_83 :
    pcp019_odBoxOk 4
      ⟨30057, 31081, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_84 :
    pcp019_odBoxOk 4
      ⟨31081, 32105, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_85 :
    pcp019_odBoxOk 4
      ⟨32105, 33129, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_86 :
    pcp019_odBoxOk 4
      ⟨33129, 34153, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_87 :
    pcp019_odBoxOk 4
      ⟨34153, 36201, 1024, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_88 :
    pcp019_odBoxOk 4
      ⟨36201, 38249, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_89 :
    pcp019_odBoxOk 4
      ⟨38249, 40297, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_90 :
    pcp019_odBoxOk 4
      ⟨40297, 42345, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_91 :
    pcp019_odBoxOk 4
      ⟨42345, 44393, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_92 :
    pcp019_odBoxOk 4
      ⟨44393, 46441, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od4_s1_93 :
    pcp019_odBoxOk 4
      ⟨46441, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp019_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6379, 6381, 1024, 48, 13, 1, false⟩, ⟨6381, 6385, 1024, 48, 12, 1, false⟩,
   ⟨6385, 6393, 1024, 42, 12, 1, false⟩, ⟨6393, 6409, 1024, 42, 11, 1, false⟩,
   ⟨6409, 6441, 1024, 42, 11, 1, false⟩, ⟨6441, 6473, 1024, 42, 10, 1, false⟩,
   ⟨6473, 6505, 1024, 42, 10, 1, false⟩, ⟨6505, 6569, 1024, 42, 12, 1, false⟩,
   ⟨6569, 6633, 1024, 42, 10, 1, false⟩, ⟨6633, 6697, 1024, 42, 9, 1, false⟩,
   ⟨6697, 6761, 1024, 42, 9, 1, false⟩, ⟨6761, 6825, 1024, 42, 8, 1, false⟩,
   ⟨6825, 6889, 1024, 42, 8, 1, false⟩, ⟨6889, 6953, 1024, 42, 8, 1, false⟩,
   ⟨6953, 7017, 1024, 42, 7, 1, false⟩, ⟨7017, 7145, 1024, 42, 10, 1, false⟩,
   ⟨7145, 7273, 1024, 42, 9, 1, false⟩, ⟨7273, 7401, 1024, 41, 8, 1, false⟩,
   ⟨7401, 7529, 1024, 41, 8, 1, false⟩, ⟨7529, 7657, 1024, 41, 7, 1, false⟩,
   ⟨7657, 7785, 1024, 41, 7, 1, false⟩, ⟨7785, 7913, 1024, 41, 7, 1, false⟩,
   ⟨7913, 8041, 1024, 41, 7, 1, false⟩, ⟨8041, 8169, 1024, 41, 7, 1, false⟩,
   ⟨8169, 8297, 1024, 41, 7, 1, false⟩, ⟨8297, 8425, 1024, 40, 7, 1, false⟩,
   ⟨8425, 8553, 1024, 40, 7, 1, false⟩, ⟨8553, 8681, 1024, 40, 7, 1, false⟩,
   ⟨8681, 8809, 1024, 40, 7, 1, false⟩, ⟨8809, 8937, 1024, 40, 7, 1, false⟩,
   ⟨8937, 9065, 1024, 40, 7, 1, false⟩, ⟨9065, 9193, 1024, 40, 7, 1, false⟩,
   ⟨9193, 9321, 1024, 40, 6, 1, false⟩, ⟨9321, 9449, 1024, 39, 6, 1, false⟩,
   ⟨9449, 9577, 1024, 39, 6, 1, false⟩, ⟨9577, 9705, 1024, 39, 6, 1, false⟩,
   ⟨9705, 9833, 1024, 39, 6, 1, false⟩, ⟨9833, 9961, 1024, 39, 6, 1, false⟩,
   ⟨9961, 10089, 1024, 39, 6, 1, false⟩, ⟨10089, 10217, 1024, 39, 6, 1, false⟩,
   ⟨10217, 10345, 1024, 39, 6, 1, false⟩, ⟨10345, 10473, 1024, 38, 6, 1, false⟩,
   ⟨10473, 10601, 1024, 38, 6, 1, false⟩, ⟨10601, 10729, 1024, 38, 6, 1, false⟩,
   ⟨10729, 10857, 1024, 38, 5, 1, false⟩, ⟨10857, 11113, 1024, 38, 9, 1, false⟩,
   ⟨11113, 11369, 1024, 38, 7, 1, false⟩, ⟨11369, 11625, 1024, 37, 7, 1, false⟩,
   ⟨11625, 11881, 1024, 37, 7, 1, false⟩, ⟨11881, 12137, 1024, 37, 7, 1, false⟩,
   ⟨12137, 12393, 1024, 37, 7, 1, false⟩, ⟨12393, 12649, 1024, 36, 6, 1, false⟩,
   ⟨12649, 12905, 1024, 36, 6, 1, false⟩, ⟨12905, 13161, 1024, 36, 6, 1, false⟩,
   ⟨13161, 13417, 1024, 36, 5, 1, false⟩, ⟨13417, 13673, 1024, 35, 5, 1, false⟩,
   ⟨13673, 13929, 1024, 35, 5, 1, false⟩, ⟨13929, 14185, 1024, 35, 5, 1, false⟩,
   ⟨14185, 14441, 1024, 35, 5, 1, false⟩, ⟨14441, 14697, 1024, 34, 5, 1, false⟩]
def pcp019_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨14697, 14953, 1024, 34, 5, 1, false⟩, ⟨14953, 15209, 1024, 34, 5, 1, false⟩,
   ⟨15209, 15721, 1024, 34, 8, 1, false⟩, ⟨15721, 16233, 1024, 33, 6, 1, false⟩,
   ⟨16233, 16745, 1024, 33, 6, 1, false⟩, ⟨16745, 17257, 1024, 32, 5, 1, false⟩,
   ⟨17257, 17769, 1024, 32, 5, 1, false⟩, ⟨17769, 18281, 1024, 31, 5, 1, false⟩,
   ⟨18281, 18793, 1024, 31, 5, 1, false⟩, ⟨18793, 19305, 1024, 30, 5, 1, false⟩,
   ⟨19305, 19817, 1024, 30, 5, 1, false⟩, ⟨19817, 20329, 1024, 29, 5, 1, false⟩,
   ⟨20329, 20841, 1024, 29, 4, 1, false⟩, ⟨20841, 21353, 1024, 28, 4, 1, false⟩,
   ⟨21353, 21865, 1024, 28, 6, 0, false⟩, ⟨21865, 22889, 1024, 27, 7, 1, false⟩,
   ⟨22889, 23913, 1024, 26, 5, 1, false⟩, ⟨23913, 24937, 1024, 25, 5, 1, false⟩,
   ⟨24937, 25961, 1024, 24, 6, 0, false⟩, ⟨25961, 26985, 1024, 23, 5, 0, false⟩,
   ⟨26985, 28009, 1024, 22, 5, 0, false⟩, ⟨28009, 29033, 1024, 21, 5, 0, false⟩,
   ⟨29033, 30057, 1024, 20, 5, 0, false⟩, ⟨30057, 31081, 1024, 19, 4, 0, false⟩,
   ⟨31081, 32105, 1024, 18, 4, 0, false⟩, ⟨32105, 33129, 1024, 17, 4, 0, false⟩,
   ⟨33129, 34153, 1024, 16, 4, 0, false⟩, ⟨34153, 36201, 1024, 15, 7, 1, false⟩,
   ⟨36201, 38249, 1024, 13, 6, 0, false⟩, ⟨38249, 40297, 1024, 11, 5, 0, false⟩,
   ⟨40297, 42345, 1024, 9, 5, 0, false⟩, ⟨42345, 44393, 1024, 7, 5, 0, false⟩,
   ⟨44393, 46441, 1024, 5, 4, 0, false⟩, ⟨46441, 49152, 1024, 3, 3, 0, false⟩]
def pcp019_od4_s1_boxes : List OddFastBox :=
  pcp019_od4_s1_boxes_c0 ++ pcp019_od4_s1_boxes_c1
private theorem pcp019_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 4 48 1 49152 1024
      14697 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 4 48 1 49152 1024
      6379 1024 (pcp019_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_59 <|
  hr
private theorem pcp019_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 4 48 1 49152 1024
      14697 1024 pcp019_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od4_s1_93 <|
  checkOddSegFast_nil (by decide)
theorem pcp019_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 4 48 1 49152 1024
      6379 1024 pcp019_od4_s1_boxes = true :=
  pcp019_od4_s1_ok_s0 <|
  pcp019_od4_s1_ok_last

theorem pcp019_od4_s1 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 4
        6379 1024 49152 1024) :=
  pcp019_oddSeg 4 6379 1024 (by decide) 49152 1024 (by decide)
    pcp019_od4_s1_boxes rfl pcp019_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
