/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP081Core

/-!
# Parent Odd Continuum Chunk 4 for `[1021/2000,64/125]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp081_od4_s0_0 :
    pcp081_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_1 :
    pcp081_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_2 :
    pcp081_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_3 :
    pcp081_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_4 :
    pcp081_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_5 :
    pcp081_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_6 :
    pcp081_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_7 :
    pcp081_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_8 :
    pcp081_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_9 :
    pcp081_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_10 :
    pcp081_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_11 :
    pcp081_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_12 :
    pcp081_odBoxOk 4
      ⟨378, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_13 :
    pcp081_odBoxOk 4
      ⟨758, 759, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_14 :
    pcp081_odBoxOk 4
      ⟨3036, 3037, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s0_15 :
    pcp081_odBoxOk 4
      ⟨6074, 6075, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
def pcp081_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 12, 1, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 12, 1, false⟩, ⟨378, 379, 64, 43, 12, 1, false⟩,
   ⟨758, 759, 128, 43, 13, 1, false⟩, ⟨3036, 3037, 512, 49, 14, 1, false⟩,
   ⟨6074, 6075, 1024, 49, 17, 1, false⟩]
theorem pcp081_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 4 48 1 6075 1024 40 8 pcp081_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp081_od4_s0 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 4
        40 8 6075 1024) :=
  pcp081_oddSeg 4 40 8 (by decide) 6075 1024 (by decide)
    pcp081_od4_s0_boxes rfl pcp081_od4_s0_ok

theorem pcp081_od4_s1_0 :
    pcp081_odBoxOk 4
      ⟨6363, 6365, 1024, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_1 :
    pcp081_odBoxOk 4
      ⟨6365, 6369, 1024, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_2 :
    pcp081_odBoxOk 4
      ⟨6369, 6377, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_3 :
    pcp081_odBoxOk 4
      ⟨6377, 6393, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_4 :
    pcp081_odBoxOk 4
      ⟨6393, 6425, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_5 :
    pcp081_odBoxOk 4
      ⟨6425, 6457, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_6 :
    pcp081_odBoxOk 4
      ⟨6457, 6521, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_7 :
    pcp081_odBoxOk 4
      ⟨6521, 6585, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_8 :
    pcp081_odBoxOk 4
      ⟨6585, 6649, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_9 :
    pcp081_odBoxOk 4
      ⟨6649, 6713, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_10 :
    pcp081_odBoxOk 4
      ⟨6713, 6777, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_11 :
    pcp081_odBoxOk 4
      ⟨6777, 6905, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_12 :
    pcp081_odBoxOk 4
      ⟨6905, 7033, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_13 :
    pcp081_odBoxOk 4
      ⟨7033, 7161, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_14 :
    pcp081_odBoxOk 4
      ⟨7161, 7289, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_15 :
    pcp081_odBoxOk 4
      ⟨7289, 7417, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_16 :
    pcp081_odBoxOk 4
      ⟨7417, 7545, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_17 :
    pcp081_odBoxOk 4
      ⟨7545, 7673, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_18 :
    pcp081_odBoxOk 4
      ⟨7673, 7801, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_19 :
    pcp081_odBoxOk 4
      ⟨7801, 7929, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_20 :
    pcp081_odBoxOk 4
      ⟨7929, 8057, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_21 :
    pcp081_odBoxOk 4
      ⟨8057, 8185, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_22 :
    pcp081_odBoxOk 4
      ⟨8185, 8313, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_23 :
    pcp081_odBoxOk 4
      ⟨8313, 8569, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_24 :
    pcp081_odBoxOk 4
      ⟨8569, 8825, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_25 :
    pcp081_odBoxOk 4
      ⟨8825, 9081, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_26 :
    pcp081_odBoxOk 4
      ⟨9081, 9337, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_27 :
    pcp081_odBoxOk 4
      ⟨9337, 9593, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_28 :
    pcp081_odBoxOk 4
      ⟨9593, 9849, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_29 :
    pcp081_odBoxOk 4
      ⟨9849, 10105, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_30 :
    pcp081_odBoxOk 4
      ⟨10105, 10361, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_31 :
    pcp081_odBoxOk 4
      ⟨10361, 10617, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_32 :
    pcp081_odBoxOk 4
      ⟨10617, 10873, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_33 :
    pcp081_odBoxOk 4
      ⟨10873, 11129, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_34 :
    pcp081_odBoxOk 4
      ⟨11129, 11385, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_35 :
    pcp081_odBoxOk 4
      ⟨11385, 11641, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_36 :
    pcp081_odBoxOk 4
      ⟨11641, 11897, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_37 :
    pcp081_odBoxOk 4
      ⟨11897, 12153, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_38 :
    pcp081_odBoxOk 4
      ⟨12153, 12409, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_39 :
    pcp081_odBoxOk 4
      ⟨12409, 12665, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_40 :
    pcp081_odBoxOk 4
      ⟨12665, 12921, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_41 :
    pcp081_odBoxOk 4
      ⟨12921, 13177, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_42 :
    pcp081_odBoxOk 4
      ⟨13177, 13433, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_43 :
    pcp081_odBoxOk 4
      ⟨13433, 13689, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_44 :
    pcp081_odBoxOk 4
      ⟨13689, 13945, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_45 :
    pcp081_odBoxOk 4
      ⟨13945, 14457, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_46 :
    pcp081_odBoxOk 4
      ⟨14457, 14969, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_47 :
    pcp081_odBoxOk 4
      ⟨14969, 15481, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_48 :
    pcp081_odBoxOk 4
      ⟨15481, 15993, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_49 :
    pcp081_odBoxOk 4
      ⟨15993, 16505, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_50 :
    pcp081_odBoxOk 4
      ⟨16505, 17017, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_51 :
    pcp081_odBoxOk 4
      ⟨17017, 17529, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_52 :
    pcp081_odBoxOk 4
      ⟨17529, 18041, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_53 :
    pcp081_odBoxOk 4
      ⟨18041, 18553, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_54 :
    pcp081_odBoxOk 4
      ⟨18553, 19065, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_55 :
    pcp081_odBoxOk 4
      ⟨19065, 20089, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_56 :
    pcp081_odBoxOk 4
      ⟨20089, 21113, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_57 :
    pcp081_odBoxOk 4
      ⟨21113, 22137, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_58 :
    pcp081_odBoxOk 4
      ⟨22137, 23161, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_59 :
    pcp081_odBoxOk 4
      ⟨23161, 24185, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_60 :
    pcp081_odBoxOk 4
      ⟨24185, 25209, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_61 :
    pcp081_odBoxOk 4
      ⟨25209, 26233, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_62 :
    pcp081_odBoxOk 4
      ⟨26233, 27257, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_63 :
    pcp081_odBoxOk 4
      ⟨27257, 28281, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_64 :
    pcp081_odBoxOk 4
      ⟨28281, 30329, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_65 :
    pcp081_odBoxOk 4
      ⟨30329, 32377, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_66 :
    pcp081_odBoxOk 4
      ⟨32377, 34425, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_67 :
    pcp081_odBoxOk 4
      ⟨34425, 36473, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_68 :
    pcp081_odBoxOk 4
      ⟨36473, 38521, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_69 :
    pcp081_odBoxOk 4
      ⟨38521, 40569, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_70 :
    pcp081_odBoxOk 4
      ⟨40569, 42617, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_71 :
    pcp081_odBoxOk 4
      ⟨42617, 44665, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_72 :
    pcp081_odBoxOk 4
      ⟨44665, 46713, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od4_s1_73 :
    pcp081_odBoxOk 4
      ⟨46713, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp081_od4_s1_boxes : List OddFastBox :=
  [⟨6363, 6365, 1024, 48, 11, 1, false⟩, ⟨6365, 6369, 1024, 48, 11, 1, false⟩,
   ⟨6369, 6377, 1024, 42, 11, 1, false⟩, ⟨6377, 6393, 1024, 42, 11, 1, false⟩,
   ⟨6393, 6425, 1024, 42, 11, 1, false⟩, ⟨6425, 6457, 1024, 42, 10, 1, false⟩,
   ⟨6457, 6521, 1024, 42, 11, 1, false⟩, ⟨6521, 6585, 1024, 42, 10, 1, false⟩,
   ⟨6585, 6649, 1024, 42, 9, 1, false⟩, ⟨6649, 6713, 1024, 42, 9, 1, false⟩,
   ⟨6713, 6777, 1024, 42, 8, 1, false⟩, ⟨6777, 6905, 1024, 42, 11, 1, false⟩,
   ⟨6905, 7033, 1024, 42, 9, 1, false⟩, ⟨7033, 7161, 1024, 42, 8, 1, false⟩,
   ⟨7161, 7289, 1024, 42, 8, 1, false⟩, ⟨7289, 7417, 1024, 41, 8, 1, false⟩,
   ⟨7417, 7545, 1024, 41, 7, 1, false⟩, ⟨7545, 7673, 1024, 41, 7, 1, false⟩,
   ⟨7673, 7801, 1024, 41, 7, 1, false⟩, ⟨7801, 7929, 1024, 41, 7, 1, false⟩,
   ⟨7929, 8057, 1024, 41, 7, 1, false⟩, ⟨8057, 8185, 1024, 41, 7, 1, false⟩,
   ⟨8185, 8313, 1024, 41, 7, 1, false⟩, ⟨8313, 8569, 1024, 40, 9, 1, false⟩,
   ⟨8569, 8825, 1024, 40, 8, 1, false⟩, ⟨8825, 9081, 1024, 40, 8, 1, false⟩,
   ⟨9081, 9337, 1024, 40, 7, 1, false⟩, ⟨9337, 9593, 1024, 39, 7, 1, false⟩,
   ⟨9593, 9849, 1024, 39, 7, 1, false⟩, ⟨9849, 10105, 1024, 39, 7, 1, false⟩,
   ⟨10105, 10361, 1024, 39, 7, 1, false⟩, ⟨10361, 10617, 1024, 38, 7, 1, false⟩,
   ⟨10617, 10873, 1024, 38, 7, 1, false⟩, ⟨10873, 11129, 1024, 38, 7, 1, false⟩,
   ⟨11129, 11385, 1024, 38, 7, 1, false⟩, ⟨11385, 11641, 1024, 37, 6, 1, false⟩,
   ⟨11641, 11897, 1024, 37, 6, 1, false⟩, ⟨11897, 12153, 1024, 37, 6, 1, false⟩,
   ⟨12153, 12409, 1024, 37, 6, 1, false⟩, ⟨12409, 12665, 1024, 36, 6, 1, false⟩,
   ⟨12665, 12921, 1024, 36, 5, 1, false⟩, ⟨12921, 13177, 1024, 36, 5, 1, false⟩,
   ⟨13177, 13433, 1024, 36, 5, 1, false⟩, ⟨13433, 13689, 1024, 35, 5, 1, false⟩,
   ⟨13689, 13945, 1024, 35, 5, 1, false⟩, ⟨13945, 14457, 1024, 35, 7, 1, false⟩,
   ⟨14457, 14969, 1024, 34, 6, 1, false⟩, ⟨14969, 15481, 1024, 34, 6, 1, false⟩,
   ⟨15481, 15993, 1024, 33, 5, 1, false⟩, ⟨15993, 16505, 1024, 33, 5, 1, false⟩,
   ⟨16505, 17017, 1024, 32, 5, 1, false⟩, ⟨17017, 17529, 1024, 32, 5, 1, false⟩,
   ⟨17529, 18041, 1024, 31, 5, 1, false⟩, ⟨18041, 18553, 1024, 31, 5, 1, false⟩,
   ⟨18553, 19065, 1024, 30, 4, 1, false⟩, ⟨19065, 20089, 1024, 30, 6, 1, false⟩,
   ⟨20089, 21113, 1024, 29, 6, 1, false⟩, ⟨21113, 22137, 1024, 28, 5, 1, false⟩,
   ⟨22137, 23161, 1024, 27, 6, 0, false⟩, ⟨23161, 24185, 1024, 26, 5, 0, false⟩,
   ⟨24185, 25209, 1024, 25, 5, 0, false⟩, ⟨25209, 26233, 1024, 24, 5, 0, false⟩,
   ⟨26233, 27257, 1024, 23, 4, 0, false⟩, ⟨27257, 28281, 1024, 22, 4, 0, false⟩,
   ⟨28281, 30329, 1024, 21, 6, 1, false⟩, ⟨30329, 32377, 1024, 19, 6, 0, false⟩,
   ⟨32377, 34425, 1024, 17, 5, 0, false⟩, ⟨34425, 36473, 1024, 15, 5, 0, false⟩,
   ⟨36473, 38521, 1024, 13, 5, 0, false⟩, ⟨38521, 40569, 1024, 11, 4, 0, false⟩,
   ⟨40569, 42617, 1024, 9, 4, 0, false⟩, ⟨42617, 44665, 1024, 7, 4, 0, false⟩,
   ⟨44665, 46713, 1024, 5, 4, 0, false⟩, ⟨46713, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp081_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 4 48 1 49152 1024 6363 1024 pcp081_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od4_s1_73 <|
  checkOddSegFast_nil (by decide)

theorem pcp081_od4_s1 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 4
        6363 1024 49152 1024) :=
  pcp081_oddSeg 4 6363 1024 (by decide) 49152 1024 (by decide)
    pcp081_od4_s1_boxes rfl pcp081_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
