/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP081Core

/-!
# Parent Odd Continuum Chunk 2 for `[1021/2000,64/125]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp081_od2_s0_0 :
    pcp081_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp081_od2_s0_1 :
    pcp081_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od2_s0_2 :
    pcp081_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od2_s0_3 :
    pcp081_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od2_s0_4 :
    pcp081_odBoxOk 2
      ⟨210, 211, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od2_s0_5 :
    pcp081_odBoxOk 2
      ⟨422, 423, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od2_s0_6 :
    pcp081_odBoxOk 2
      ⟨1692, 1693, 512, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp081_od2_s0_7 :
    pcp081_odBoxOk 2
      ⟨3386, 3387, 1024, 51, 16, 5, true⟩ = true := by
  decide +kernel
def pcp081_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 12, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 12, 1, true⟩,
   ⟨104, 105, 32, 45, 12, 1, true⟩, ⟨210, 211, 64, 45, 13, 1, true⟩,
   ⟨422, 423, 128, 45, 16, 1, true⟩, ⟨1692, 1693, 512, 51, 14, 4, true⟩,
   ⟨3386, 3387, 1024, 51, 16, 5, true⟩]
theorem pcp081_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 2 48 1 3387 1024 24 8 pcp081_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp081_od2_s0 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 2
        24 8 3387 1024) :=
  pcp081_oddSeg 2 24 8 (by decide) 3387 1024 (by decide)
    pcp081_od2_s0_boxes rfl pcp081_od2_s0_ok

theorem pcp081_od2_s1_0 :
    pcp081_odBoxOk 2
      ⟨5019, 5021, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_1 :
    pcp081_odBoxOk 2
      ⟨5021, 5025, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_2 :
    pcp081_odBoxOk 2
      ⟨5025, 5033, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_3 :
    pcp081_odBoxOk 2
      ⟨5033, 5049, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_4 :
    pcp081_odBoxOk 2
      ⟨5049, 5081, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_5 :
    pcp081_odBoxOk 2
      ⟨5081, 5113, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_6 :
    pcp081_odBoxOk 2
      ⟨5113, 5145, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_7 :
    pcp081_odBoxOk 2
      ⟨5145, 5209, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_8 :
    pcp081_odBoxOk 2
      ⟨5209, 5273, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_9 :
    pcp081_odBoxOk 2
      ⟨5273, 5337, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_10 :
    pcp081_odBoxOk 2
      ⟨5337, 5401, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_11 :
    pcp081_odBoxOk 2
      ⟨5401, 5465, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_12 :
    pcp081_odBoxOk 2
      ⟨5465, 5529, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_13 :
    pcp081_odBoxOk 2
      ⟨5529, 5593, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_14 :
    pcp081_odBoxOk 2
      ⟨5593, 5657, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_15 :
    pcp081_odBoxOk 2
      ⟨5657, 5721, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_16 :
    pcp081_odBoxOk 2
      ⟨5721, 5849, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_17 :
    pcp081_odBoxOk 2
      ⟨5849, 5977, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_18 :
    pcp081_odBoxOk 2
      ⟨5977, 6105, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_19 :
    pcp081_odBoxOk 2
      ⟨6105, 6233, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_20 :
    pcp081_odBoxOk 2
      ⟨6233, 6361, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_21 :
    pcp081_odBoxOk 2
      ⟨6361, 6489, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_22 :
    pcp081_odBoxOk 2
      ⟨6489, 6617, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_23 :
    pcp081_odBoxOk 2
      ⟨6617, 6745, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_24 :
    pcp081_odBoxOk 2
      ⟨6745, 6873, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_25 :
    pcp081_odBoxOk 2
      ⟨6873, 7001, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_26 :
    pcp081_odBoxOk 2
      ⟨7001, 7129, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_27 :
    pcp081_odBoxOk 2
      ⟨7129, 7257, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_28 :
    pcp081_odBoxOk 2
      ⟨7257, 7385, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_29 :
    pcp081_odBoxOk 2
      ⟨7385, 7513, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_30 :
    pcp081_odBoxOk 2
      ⟨7513, 7641, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_31 :
    pcp081_odBoxOk 2
      ⟨7641, 7769, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_32 :
    pcp081_odBoxOk 2
      ⟨7769, 7897, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_33 :
    pcp081_odBoxOk 2
      ⟨7897, 8025, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_34 :
    pcp081_odBoxOk 2
      ⟨8025, 8153, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_35 :
    pcp081_odBoxOk 2
      ⟨8153, 8281, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_36 :
    pcp081_odBoxOk 2
      ⟨8281, 8409, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_37 :
    pcp081_odBoxOk 2
      ⟨8409, 8537, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_38 :
    pcp081_odBoxOk 2
      ⟨8537, 8665, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_39 :
    pcp081_odBoxOk 2
      ⟨8665, 8793, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_40 :
    pcp081_odBoxOk 2
      ⟨8793, 8921, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_41 :
    pcp081_odBoxOk 2
      ⟨8921, 9049, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_42 :
    pcp081_odBoxOk 2
      ⟨9049, 9305, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_43 :
    pcp081_odBoxOk 2
      ⟨9305, 9561, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_44 :
    pcp081_odBoxOk 2
      ⟨9561, 9817, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_45 :
    pcp081_odBoxOk 2
      ⟨9817, 10073, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_46 :
    pcp081_odBoxOk 2
      ⟨10073, 10329, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_47 :
    pcp081_odBoxOk 2
      ⟨10329, 10585, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_48 :
    pcp081_odBoxOk 2
      ⟨10585, 10841, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_49 :
    pcp081_odBoxOk 2
      ⟨10841, 11097, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_50 :
    pcp081_odBoxOk 2
      ⟨11097, 11353, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_51 :
    pcp081_odBoxOk 2
      ⟨11353, 11609, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_52 :
    pcp081_odBoxOk 2
      ⟨11609, 11865, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_53 :
    pcp081_odBoxOk 2
      ⟨11865, 12121, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_54 :
    pcp081_odBoxOk 2
      ⟨12121, 12377, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_55 :
    pcp081_odBoxOk 2
      ⟨12377, 12633, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_56 :
    pcp081_odBoxOk 2
      ⟨12633, 12889, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_57 :
    pcp081_odBoxOk 2
      ⟨12889, 13145, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_58 :
    pcp081_odBoxOk 2
      ⟨13145, 13657, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_59 :
    pcp081_odBoxOk 2
      ⟨13657, 14169, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_60 :
    pcp081_odBoxOk 2
      ⟨14169, 14681, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_61 :
    pcp081_odBoxOk 2
      ⟨14681, 15193, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_62 :
    pcp081_odBoxOk 2
      ⟨15193, 15705, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_63 :
    pcp081_odBoxOk 2
      ⟨15705, 16217, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_64 :
    pcp081_odBoxOk 2
      ⟨16217, 16729, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_65 :
    pcp081_odBoxOk 2
      ⟨16729, 17241, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_66 :
    pcp081_odBoxOk 2
      ⟨17241, 17753, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_67 :
    pcp081_odBoxOk 2
      ⟨17753, 18265, 1024, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_68 :
    pcp081_odBoxOk 2
      ⟨18265, 19289, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_69 :
    pcp081_odBoxOk 2
      ⟨19289, 20313, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_70 :
    pcp081_odBoxOk 2
      ⟨20313, 21337, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_71 :
    pcp081_odBoxOk 2
      ⟨21337, 22361, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_72 :
    pcp081_odBoxOk 2
      ⟨22361, 23385, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_73 :
    pcp081_odBoxOk 2
      ⟨23385, 24409, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_74 :
    pcp081_odBoxOk 2
      ⟨24409, 25433, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_75 :
    pcp081_odBoxOk 2
      ⟨25433, 26457, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_76 :
    pcp081_odBoxOk 2
      ⟨26457, 27481, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_77 :
    pcp081_odBoxOk 2
      ⟨27481, 29529, 1024, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_78 :
    pcp081_odBoxOk 2
      ⟨29529, 31577, 1024, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_79 :
    pcp081_odBoxOk 2
      ⟨31577, 33625, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_80 :
    pcp081_odBoxOk 2
      ⟨33625, 35673, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_81 :
    pcp081_odBoxOk 2
      ⟨35673, 37721, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_82 :
    pcp081_odBoxOk 2
      ⟨37721, 39769, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_83 :
    pcp081_odBoxOk 2
      ⟨39769, 41817, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_84 :
    pcp081_odBoxOk 2
      ⟨41817, 43865, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_85 :
    pcp081_odBoxOk 2
      ⟨43865, 45913, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od2_s1_86 :
    pcp081_odBoxOk 2
      ⟨45913, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp081_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5019, 5021, 1024, 50, 12, 1, false⟩, ⟨5021, 5025, 1024, 50, 12, 1, false⟩,
   ⟨5025, 5033, 1024, 44, 12, 1, false⟩, ⟨5033, 5049, 1024, 44, 12, 1, false⟩,
   ⟨5049, 5081, 1024, 44, 12, 1, false⟩, ⟨5081, 5113, 1024, 44, 11, 1, false⟩,
   ⟨5113, 5145, 1024, 44, 11, 1, false⟩, ⟨5145, 5209, 1024, 43, 13, 1, false⟩,
   ⟨5209, 5273, 1024, 43, 11, 1, false⟩, ⟨5273, 5337, 1024, 43, 10, 1, false⟩,
   ⟨5337, 5401, 1024, 43, 10, 1, false⟩, ⟨5401, 5465, 1024, 43, 9, 1, false⟩,
   ⟨5465, 5529, 1024, 43, 9, 1, false⟩, ⟨5529, 5593, 1024, 43, 9, 1, false⟩,
   ⟨5593, 5657, 1024, 43, 9, 1, false⟩, ⟨5657, 5721, 1024, 43, 9, 1, false⟩,
   ⟨5721, 5849, 1024, 43, 11, 1, false⟩, ⟨5849, 5977, 1024, 43, 10, 1, false⟩,
   ⟨5977, 6105, 1024, 43, 9, 1, false⟩, ⟨6105, 6233, 1024, 43, 9, 1, false⟩,
   ⟨6233, 6361, 1024, 42, 9, 1, false⟩, ⟨6361, 6489, 1024, 42, 8, 1, false⟩,
   ⟨6489, 6617, 1024, 42, 8, 1, false⟩, ⟨6617, 6745, 1024, 42, 8, 1, false⟩,
   ⟨6745, 6873, 1024, 42, 8, 1, false⟩, ⟨6873, 7001, 1024, 42, 7, 1, false⟩,
   ⟨7001, 7129, 1024, 42, 7, 1, false⟩, ⟨7129, 7257, 1024, 42, 7, 1, false⟩,
   ⟨7257, 7385, 1024, 41, 7, 1, false⟩, ⟨7385, 7513, 1024, 41, 7, 1, false⟩,
   ⟨7513, 7641, 1024, 41, 7, 1, false⟩, ⟨7641, 7769, 1024, 41, 7, 1, false⟩,
   ⟨7769, 7897, 1024, 41, 7, 1, false⟩, ⟨7897, 8025, 1024, 41, 7, 1, false⟩,
   ⟨8025, 8153, 1024, 41, 7, 1, false⟩, ⟨8153, 8281, 1024, 41, 7, 1, false⟩,
   ⟨8281, 8409, 1024, 40, 7, 1, false⟩, ⟨8409, 8537, 1024, 40, 7, 1, false⟩,
   ⟨8537, 8665, 1024, 40, 7, 1, false⟩, ⟨8665, 8793, 1024, 40, 7, 1, false⟩,
   ⟨8793, 8921, 1024, 40, 7, 1, false⟩, ⟨8921, 9049, 1024, 40, 7, 1, false⟩,
   ⟨9049, 9305, 1024, 40, 9, 1, false⟩, ⟨9305, 9561, 1024, 39, 9, 1, false⟩,
   ⟨9561, 9817, 1024, 39, 8, 1, false⟩, ⟨9817, 10073, 1024, 39, 8, 1, false⟩,
   ⟨10073, 10329, 1024, 39, 7, 1, false⟩, ⟨10329, 10585, 1024, 38, 7, 1, false⟩,
   ⟨10585, 10841, 1024, 38, 7, 1, false⟩, ⟨10841, 11097, 1024, 38, 7, 1, false⟩,
   ⟨11097, 11353, 1024, 38, 6, 1, false⟩, ⟨11353, 11609, 1024, 37, 6, 1, false⟩,
   ⟨11609, 11865, 1024, 37, 6, 1, false⟩, ⟨11865, 12121, 1024, 37, 6, 1, false⟩,
   ⟨12121, 12377, 1024, 37, 5, 1, false⟩, ⟨12377, 12633, 1024, 36, 5, 1, false⟩,
   ⟨12633, 12889, 1024, 36, 5, 1, false⟩, ⟨12889, 13145, 1024, 36, 5, 1, false⟩,
   ⟨13145, 13657, 1024, 36, 8, 1, false⟩, ⟨13657, 14169, 1024, 35, 7, 1, false⟩]
def pcp081_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨14169, 14681, 1024, 35, 6, 1, false⟩, ⟨14681, 15193, 1024, 34, 6, 1, false⟩,
   ⟨15193, 15705, 1024, 34, 5, 1, false⟩, ⟨15705, 16217, 1024, 33, 5, 1, false⟩,
   ⟨16217, 16729, 1024, 33, 5, 1, false⟩, ⟨16729, 17241, 1024, 32, 5, 1, false⟩,
   ⟨17241, 17753, 1024, 32, 5, 1, false⟩, ⟨17753, 18265, 1024, 31, 4, 1, false⟩,
   ⟨18265, 19289, 1024, 31, 7, 1, false⟩, ⟨19289, 20313, 1024, 30, 6, 1, false⟩,
   ⟨20313, 21337, 1024, 29, 5, 1, false⟩, ⟨21337, 22361, 1024, 28, 6, 0, false⟩,
   ⟨22361, 23385, 1024, 27, 5, 0, false⟩, ⟨23385, 24409, 1024, 26, 5, 0, false⟩,
   ⟨24409, 25433, 1024, 25, 5, 0, false⟩, ⟨25433, 26457, 1024, 24, 4, 0, false⟩,
   ⟨26457, 27481, 1024, 23, 4, 0, false⟩, ⟨27481, 29529, 1024, 22, 6, 1, false⟩,
   ⟨29529, 31577, 1024, 20, 6, 0, false⟩, ⟨31577, 33625, 1024, 18, 5, 0, false⟩,
   ⟨33625, 35673, 1024, 16, 5, 0, false⟩, ⟨35673, 37721, 1024, 14, 5, 0, false⟩,
   ⟨37721, 39769, 1024, 12, 4, 0, false⟩, ⟨39769, 41817, 1024, 10, 4, 0, false⟩,
   ⟨41817, 43865, 1024, 8, 4, 0, false⟩, ⟨43865, 45913, 1024, 6, 4, 0, false⟩,
   ⟨45913, 49152, 1024, 4, 4, 0, false⟩]
def pcp081_od2_s1_boxes : List OddFastBox :=
  pcp081_od2_s1_boxes_c0 ++ pcp081_od2_s1_boxes_c1
private theorem pcp081_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 2 48 1 49152 1024
      14169 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 2 48 1 49152 1024
      5019 1024 (pcp081_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_59 <|
  hr
private theorem pcp081_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 2 48 1 49152 1024
      14169 1024 pcp081_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od2_s1_86 <|
  checkOddSegFast_nil (by decide)
theorem pcp081_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 2 48 1 49152 1024
      5019 1024 pcp081_od2_s1_boxes = true :=
  pcp081_od2_s1_ok_s0 <|
  pcp081_od2_s1_ok_last

theorem pcp081_od2_s1 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 2
        5019 1024 49152 1024) :=
  pcp081_oddSeg 2 5019 1024 (by decide) 49152 1024 (by decide)
    pcp081_od2_s1_boxes rfl pcp081_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
