/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od4_s0_0 :
    pcp002_odBoxOk 4
      ⟨160, 161, 32, 43, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_1 :
    pcp002_odBoxOk 4
      ⟨161, 163, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_2 :
    pcp002_odBoxOk 4
      ⟨163, 165, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_3 :
    pcp002_odBoxOk 4
      ⟨165, 167, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_4 :
    pcp002_odBoxOk 4
      ⟨167, 169, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_5 :
    pcp002_odBoxOk 4
      ⟨169, 171, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_6 :
    pcp002_odBoxOk 4
      ⟨171, 173, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_7 :
    pcp002_odBoxOk 4
      ⟨173, 175, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_8 :
    pcp002_odBoxOk 4
      ⟨175, 177, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_9 :
    pcp002_odBoxOk 4
      ⟨177, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_10 :
    pcp002_odBoxOk 4
      ⟨179, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_11 :
    pcp002_odBoxOk 4
      ⟨181, 183, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_12 :
    pcp002_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_13 :
    pcp002_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_14 :
    pcp002_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_15 :
    pcp002_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_16 :
    pcp002_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_17 :
    pcp002_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_18 :
    pcp002_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_19 :
    pcp002_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_20 :
    pcp002_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_21 :
    pcp002_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_22 :
    pcp002_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_23 :
    pcp002_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_24 :
    pcp002_odBoxOk 4
      ⟨387, 388, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_25 :
    pcp002_odBoxOk 4
      ⟨776, 777, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_26 :
    pcp002_odBoxOk 4
      ⟨777, 778, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_27 :
    pcp002_odBoxOk 4
      ⟨3112, 3113, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s0_28 :
    pcp002_odBoxOk 4
      ⟨3113, 3114, 512, 48, 18, 2, false⟩ = true := by
  decide +kernel
def pcp002_od4_s0_boxes : List OddFastBox :=
  [⟨160, 161, 32, 43, 14, 1, true⟩, ⟨161, 163, 32, 43, 12, 1, true⟩,
   ⟨163, 165, 32, 43, 11, 1, true⟩, ⟨165, 167, 32, 43, 10, 1, true⟩,
   ⟨167, 169, 32, 43, 10, 1, true⟩, ⟨169, 171, 32, 43, 10, 1, true⟩,
   ⟨171, 173, 32, 43, 10, 1, true⟩, ⟨173, 175, 32, 43, 10, 1, true⟩,
   ⟨175, 177, 32, 43, 10, 1, true⟩, ⟨177, 179, 32, 43, 13, 1, false⟩,
   ⟨179, 181, 32, 43, 12, 1, false⟩, ⟨181, 183, 32, 43, 13, 1, false⟩,
   ⟨183, 184, 32, 43, 10, 1, false⟩, ⟨184, 185, 32, 43, 10, 1, false⟩,
   ⟨185, 186, 32, 43, 11, 1, false⟩, ⟨186, 187, 32, 43, 11, 1, false⟩,
   ⟨187, 188, 32, 43, 11, 1, false⟩, ⟨188, 189, 32, 43, 11, 1, false⟩,
   ⟨189, 190, 32, 43, 12, 1, false⟩, ⟨190, 191, 32, 43, 12, 1, false⟩,
   ⟨191, 192, 32, 43, 13, 1, false⟩, ⟨384, 385, 64, 42, 12, 1, false⟩,
   ⟨385, 386, 64, 42, 13, 1, false⟩, ⟨386, 387, 64, 42, 13, 1, false⟩,
   ⟨387, 388, 64, 42, 14, 1, false⟩, ⟨776, 777, 128, 42, 14, 1, false⟩,
   ⟨777, 778, 128, 42, 15, 1, false⟩, ⟨3112, 3113, 512, 48, 15, 1, false⟩,
   ⟨3113, 3114, 512, 48, 18, 2, false⟩]
theorem pcp002_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 4 48 1 3114 512 160 32 pcp002_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od4_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 4
        160 32 3114 512) :=
  pcp002_oddSeg 4 160 32 (by decide) 3114 512 (by decide)
    pcp002_od4_s0_boxes rfl pcp002_od4_s0_ok

theorem pcp002_od4_s1_0 :
    pcp002_odBoxOk 4
      ⟨1577, 1578, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_1 :
    pcp002_odBoxOk 4
      ⟨789, 790, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_2 :
    pcp002_odBoxOk 4
      ⟨395, 396, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_3 :
    pcp002_odBoxOk 4
      ⟨396, 397, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_4 :
    pcp002_odBoxOk 4
      ⟨397, 398, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_5 :
    pcp002_odBoxOk 4
      ⟨199, 200, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_6 :
    pcp002_odBoxOk 4
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_7 :
    pcp002_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_8 :
    pcp002_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_9 :
    pcp002_odBoxOk 4
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_10 :
    pcp002_odBoxOk 4
      ⟨102, 103, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_11 :
    pcp002_odBoxOk 4
      ⟨103, 104, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_12 :
    pcp002_odBoxOk 4
      ⟨104, 105, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_13 :
    pcp002_odBoxOk 4
      ⟨105, 106, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_14 :
    pcp002_odBoxOk 4
      ⟨106, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_15 :
    pcp002_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_16 :
    pcp002_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_17 :
    pcp002_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_18 :
    pcp002_odBoxOk 4
      ⟨55, 56, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_19 :
    pcp002_odBoxOk 4
      ⟨56, 57, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_20 :
    pcp002_odBoxOk 4
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_21 :
    pcp002_odBoxOk 4
      ⟨58, 59, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_22 :
    pcp002_odBoxOk 4
      ⟨59, 60, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_23 :
    pcp002_odBoxOk 4
      ⟨60, 61, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_24 :
    pcp002_odBoxOk 4
      ⟨61, 62, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_25 :
    pcp002_odBoxOk 4
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_26 :
    pcp002_odBoxOk 4
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_27 :
    pcp002_odBoxOk 4
      ⟨64, 65, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_28 :
    pcp002_odBoxOk 4
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_29 :
    pcp002_odBoxOk 4
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_30 :
    pcp002_odBoxOk 4
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_31 :
    pcp002_odBoxOk 4
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_32 :
    pcp002_odBoxOk 4
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_33 :
    pcp002_odBoxOk 4
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_34 :
    pcp002_odBoxOk 4
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_35 :
    pcp002_odBoxOk 4
      ⟨72, 73, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_36 :
    pcp002_odBoxOk 4
      ⟨73, 74, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_37 :
    pcp002_odBoxOk 4
      ⟨74, 75, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_38 :
    pcp002_odBoxOk 4
      ⟨75, 76, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_39 :
    pcp002_odBoxOk 4
      ⟨76, 77, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_40 :
    pcp002_odBoxOk 4
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_41 :
    pcp002_odBoxOk 4
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_42 :
    pcp002_odBoxOk 4
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_43 :
    pcp002_odBoxOk 4
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_44 :
    pcp002_odBoxOk 4
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_45 :
    pcp002_odBoxOk 4
      ⟨159, 160, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_46 :
    pcp002_odBoxOk 4
      ⟨160, 161, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_47 :
    pcp002_odBoxOk 4
      ⟨161, 162, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_48 :
    pcp002_odBoxOk 4
      ⟨162, 163, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_49 :
    pcp002_odBoxOk 4
      ⟨163, 164, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_50 :
    pcp002_odBoxOk 4
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_51 :
    pcp002_odBoxOk 4
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_52 :
    pcp002_odBoxOk 4
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_53 :
    pcp002_odBoxOk 4
      ⟨331, 332, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_54 :
    pcp002_odBoxOk 4
      ⟨332, 333, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_55 :
    pcp002_odBoxOk 4
      ⟨333, 334, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_56 :
    pcp002_odBoxOk 4
      ⟨334, 335, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_57 :
    pcp002_odBoxOk 4
      ⟨335, 336, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_58 :
    pcp002_odBoxOk 4
      ⟨336, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_59 :
    pcp002_odBoxOk 4
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_60 :
    pcp002_odBoxOk 4
      ⟨338, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_61 :
    pcp002_odBoxOk 4
      ⟨339, 340, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_62 :
    pcp002_odBoxOk 4
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_63 :
    pcp002_odBoxOk 4
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_64 :
    pcp002_odBoxOk 4
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_65 :
    pcp002_odBoxOk 4
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_66 :
    pcp002_odBoxOk 4
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_67 :
    pcp002_odBoxOk 4
      ⟨345, 347, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_68 :
    pcp002_odBoxOk 4
      ⟨347, 349, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_69 :
    pcp002_odBoxOk 4
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_70 :
    pcp002_odBoxOk 4
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_71 :
    pcp002_odBoxOk 4
      ⟨353, 355, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_72 :
    pcp002_odBoxOk 4
      ⟨355, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_73 :
    pcp002_odBoxOk 4
      ⟨357, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_74 :
    pcp002_odBoxOk 4
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_75 :
    pcp002_odBoxOk 4
      ⟨361, 365, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_76 :
    pcp002_odBoxOk 4
      ⟨365, 369, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_77 :
    pcp002_odBoxOk 4
      ⟨369, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_78 :
    pcp002_odBoxOk 4
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_79 :
    pcp002_odBoxOk 4
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_80 :
    pcp002_odBoxOk 4
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_81 :
    pcp002_odBoxOk 4
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_82 :
    pcp002_odBoxOk 4
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_83 :
    pcp002_odBoxOk 4
      ⟨393, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_84 :
    pcp002_odBoxOk 4
      ⟨397, 401, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_85 :
    pcp002_odBoxOk 4
      ⟨401, 409, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_86 :
    pcp002_odBoxOk 4
      ⟨409, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_87 :
    pcp002_odBoxOk 4
      ⟨417, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_88 :
    pcp002_odBoxOk 4
      ⟨425, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_89 :
    pcp002_odBoxOk 4
      ⟨433, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_90 :
    pcp002_odBoxOk 4
      ⟨441, 449, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_91 :
    pcp002_odBoxOk 4
      ⟨449, 457, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_92 :
    pcp002_odBoxOk 4
      ⟨457, 465, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_93 :
    pcp002_odBoxOk 4
      ⟨465, 473, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_94 :
    pcp002_odBoxOk 4
      ⟨473, 481, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_95 :
    pcp002_odBoxOk 4
      ⟨481, 489, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_96 :
    pcp002_odBoxOk 4
      ⟨489, 497, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_97 :
    pcp002_odBoxOk 4
      ⟨497, 513, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_98 :
    pcp002_odBoxOk 4
      ⟨513, 529, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_99 :
    pcp002_odBoxOk 4
      ⟨529, 545, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_100 :
    pcp002_odBoxOk 4
      ⟨545, 561, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_101 :
    pcp002_odBoxOk 4
      ⟨561, 577, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_102 :
    pcp002_odBoxOk 4
      ⟨577, 593, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_103 :
    pcp002_odBoxOk 4
      ⟨593, 609, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_104 :
    pcp002_odBoxOk 4
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_105 :
    pcp002_odBoxOk 4
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_106 :
    pcp002_odBoxOk 4
      ⟨641, 657, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_107 :
    pcp002_odBoxOk 4
      ⟨657, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_108 :
    pcp002_odBoxOk 4
      ⟨673, 689, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_109 :
    pcp002_odBoxOk 4
      ⟨689, 705, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_110 :
    pcp002_odBoxOk 4
      ⟨705, 721, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_111 :
    pcp002_odBoxOk 4
      ⟨721, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_112 :
    pcp002_odBoxOk 4
      ⟨737, 769, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_113 :
    pcp002_odBoxOk 4
      ⟨769, 801, 32, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_114 :
    pcp002_odBoxOk 4
      ⟨801, 833, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_115 :
    pcp002_odBoxOk 4
      ⟨833, 865, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_116 :
    pcp002_odBoxOk 4
      ⟨865, 897, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_117 :
    pcp002_odBoxOk 4
      ⟨897, 929, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_118 :
    pcp002_odBoxOk 4
      ⟨929, 961, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_119 :
    pcp002_odBoxOk 4
      ⟨961, 993, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_120 :
    pcp002_odBoxOk 4
      ⟨993, 1025, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_121 :
    pcp002_odBoxOk 4
      ⟨1025, 1057, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_122 :
    pcp002_odBoxOk 4
      ⟨1057, 1089, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_123 :
    pcp002_odBoxOk 4
      ⟨1089, 1121, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_124 :
    pcp002_odBoxOk 4
      ⟨1121, 1153, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_125 :
    pcp002_odBoxOk 4
      ⟨1153, 1185, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_126 :
    pcp002_odBoxOk 4
      ⟨1185, 1217, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_127 :
    pcp002_odBoxOk 4
      ⟨1217, 1249, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_128 :
    pcp002_odBoxOk 4
      ⟨1249, 1281, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_129 :
    pcp002_odBoxOk 4
      ⟨1281, 1345, 32, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_130 :
    pcp002_odBoxOk 4
      ⟨1345, 1409, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_131 :
    pcp002_odBoxOk 4
      ⟨2818, 2945, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od4_s1_132 :
    pcp002_odBoxOk 4
      ⟨2945, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨1577, 1578, 256, 48, 15, 1, false⟩, ⟨789, 790, 128, 42, 15, 1, false⟩,
   ⟨395, 396, 64, 42, 15, 1, false⟩, ⟨396, 397, 64, 42, 13, 1, false⟩,
   ⟨397, 398, 64, 42, 13, 1, false⟩, ⟨199, 200, 32, 42, 14, 1, false⟩,
   ⟨200, 201, 32, 42, 12, 1, false⟩, ⟨201, 202, 32, 42, 11, 1, false⟩,
   ⟨202, 203, 32, 42, 11, 1, false⟩, ⟨203, 204, 32, 42, 11, 1, false⟩,
   ⟨102, 103, 16, 42, 13, 1, false⟩, ⟨103, 104, 16, 42, 11, 1, false⟩,
   ⟨104, 105, 16, 42, 11, 1, false⟩, ⟨105, 106, 16, 42, 10, 1, false⟩,
   ⟨106, 107, 16, 42, 10, 1, false⟩, ⟨107, 108, 16, 42, 9, 1, false⟩,
   ⟨108, 109, 16, 42, 9, 1, false⟩, ⟨109, 110, 16, 42, 9, 1, false⟩,
   ⟨55, 56, 8, 42, 11, 1, false⟩, ⟨56, 57, 8, 41, 10, 1, false⟩, ⟨57, 58, 8, 41, 9, 1, false⟩,
   ⟨58, 59, 8, 41, 9, 1, false⟩, ⟨59, 60, 8, 41, 9, 1, false⟩, ⟨60, 61, 8, 41, 9, 1, false⟩,
   ⟨61, 62, 8, 41, 9, 1, false⟩, ⟨62, 63, 8, 41, 8, 1, false⟩, ⟨63, 64, 8, 41, 8, 1, false⟩,
   ⟨64, 65, 8, 40, 8, 1, false⟩, ⟨65, 66, 8, 40, 8, 1, false⟩, ⟨66, 67, 8, 40, 8, 1, false⟩,
   ⟨67, 68, 8, 40, 8, 1, false⟩, ⟨68, 69, 8, 40, 8, 1, false⟩, ⟨69, 70, 8, 40, 8, 1, false⟩,
   ⟨70, 71, 8, 40, 8, 1, false⟩, ⟨71, 72, 8, 40, 8, 1, false⟩, ⟨72, 73, 8, 39, 9, 1, false⟩,
   ⟨73, 74, 8, 39, 9, 1, false⟩, ⟨74, 75, 8, 39, 9, 1, false⟩, ⟨75, 76, 8, 39, 9, 1, false⟩,
   ⟨76, 77, 8, 39, 10, 1, false⟩, ⟨154, 155, 16, 39, 8, 1, false⟩,
   ⟨155, 156, 16, 39, 8, 1, false⟩, ⟨156, 157, 16, 39, 8, 1, false⟩,
   ⟨157, 158, 16, 39, 9, 1, false⟩, ⟨158, 159, 16, 39, 9, 1, false⟩,
   ⟨159, 160, 16, 39, 9, 1, false⟩, ⟨160, 161, 16, 38, 9, 1, false⟩,
   ⟨161, 162, 16, 38, 9, 1, false⟩, ⟨162, 163, 16, 38, 10, 1, false⟩,
   ⟨163, 164, 16, 38, 11, 1, false⟩, ⟨328, 329, 32, 38, 9, 1, false⟩,
   ⟨329, 330, 32, 38, 9, 1, false⟩, ⟨330, 331, 32, 38, 9, 1, false⟩,
   ⟨331, 332, 32, 38, 10, 1, false⟩, ⟨332, 333, 32, 38, 10, 1, false⟩,
   ⟨333, 334, 32, 38, 11, 1, false⟩, ⟨334, 335, 32, 38, 11, 1, false⟩,
   ⟨335, 336, 32, 38, 11, 1, false⟩, ⟨336, 337, 32, 38, 11, 1, false⟩,
   ⟨337, 338, 32, 38, 11, 1, false⟩]
def pcp002_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨338, 339, 32, 38, 11, 1, false⟩, ⟨339, 340, 32, 38, 11, 1, false⟩,
   ⟨340, 341, 32, 38, 10, 1, false⟩, ⟨341, 342, 32, 38, 10, 1, false⟩,
   ⟨342, 343, 32, 38, 10, 1, false⟩, ⟨343, 344, 32, 38, 9, 1, false⟩,
   ⟨344, 345, 32, 38, 9, 1, false⟩, ⟨345, 347, 32, 38, 11, 1, false⟩,
   ⟨347, 349, 32, 38, 10, 1, false⟩, ⟨349, 351, 32, 38, 9, 1, false⟩,
   ⟨351, 353, 32, 38, 9, 1, false⟩, ⟨353, 355, 32, 37, 8, 1, false⟩,
   ⟨355, 357, 32, 37, 8, 1, false⟩, ⟨357, 359, 32, 37, 8, 1, false⟩,
   ⟨359, 361, 32, 37, 7, 1, false⟩, ⟨361, 365, 32, 37, 10, 1, false⟩,
   ⟨365, 369, 32, 37, 9, 1, false⟩, ⟨369, 373, 32, 37, 8, 1, false⟩,
   ⟨373, 377, 32, 37, 7, 1, false⟩, ⟨377, 381, 32, 37, 7, 1, false⟩,
   ⟨381, 385, 32, 37, 7, 1, false⟩, ⟨385, 389, 32, 36, 7, 1, false⟩,
   ⟨389, 393, 32, 36, 7, 1, false⟩, ⟨393, 397, 32, 36, 6, 1, false⟩,
   ⟨397, 401, 32, 36, 6, 1, false⟩, ⟨401, 409, 32, 36, 8, 1, false⟩,
   ⟨409, 417, 32, 36, 7, 1, false⟩, ⟨417, 425, 32, 35, 7, 1, false⟩,
   ⟨425, 433, 32, 35, 6, 1, false⟩, ⟨433, 441, 32, 35, 6, 1, false⟩,
   ⟨441, 449, 32, 35, 6, 1, false⟩, ⟨449, 457, 32, 34, 6, 1, false⟩,
   ⟨457, 465, 32, 34, 5, 1, false⟩, ⟨465, 473, 32, 34, 5, 1, false⟩,
   ⟨473, 481, 32, 34, 5, 1, false⟩, ⟨481, 489, 32, 33, 5, 1, false⟩,
   ⟨489, 497, 32, 33, 5, 1, false⟩, ⟨497, 513, 32, 33, 7, 1, false⟩,
   ⟨513, 529, 32, 32, 6, 1, false⟩, ⟨529, 545, 32, 32, 6, 1, false⟩,
   ⟨545, 561, 32, 31, 6, 1, false⟩, ⟨561, 577, 32, 31, 7, 0, false⟩,
   ⟨577, 593, 32, 30, 6, 0, false⟩, ⟨593, 609, 32, 30, 6, 0, false⟩,
   ⟨609, 625, 32, 29, 5, 0, false⟩, ⟨625, 641, 32, 29, 5, 0, false⟩,
   ⟨641, 657, 32, 28, 5, 0, false⟩, ⟨657, 673, 32, 28, 5, 0, false⟩,
   ⟨673, 689, 32, 27, 5, 0, false⟩, ⟨689, 705, 32, 27, 5, 0, false⟩,
   ⟨705, 721, 32, 26, 5, 0, false⟩, ⟨721, 737, 32, 26, 5, 0, false⟩,
   ⟨737, 769, 32, 25, 7, 1, false⟩, ⟨769, 801, 32, 24, 7, 0, false⟩,
   ⟨801, 833, 32, 23, 6, 0, false⟩, ⟨833, 865, 32, 22, 5, 0, false⟩,
   ⟨865, 897, 32, 21, 5, 0, false⟩, ⟨897, 929, 32, 20, 5, 0, false⟩,
   ⟨929, 961, 32, 19, 5, 0, false⟩, ⟨961, 993, 32, 18, 5, 0, false⟩]
def pcp002_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨993, 1025, 32, 17, 5, 0, false⟩, ⟨1025, 1057, 32, 16, 5, 0, false⟩,
   ⟨1057, 1089, 32, 15, 5, 0, false⟩, ⟨1089, 1121, 32, 14, 5, 0, false⟩,
   ⟨1121, 1153, 32, 13, 4, 0, false⟩, ⟨1153, 1185, 32, 12, 4, 0, false⟩,
   ⟨1185, 1217, 32, 11, 4, 0, false⟩, ⟨1217, 1249, 32, 10, 4, 0, false⟩,
   ⟨1249, 1281, 32, 9, 4, 0, false⟩, ⟨1281, 1345, 32, 8, 7, 0, false⟩,
   ⟨1345, 1409, 32, 6, 5, 0, false⟩, ⟨2818, 2945, 64, 4, 4, 0, false⟩,
   ⟨2945, 3072, 64, 2, 2, 0, false⟩]
def pcp002_od4_s1_boxes : List OddFastBox :=
  pcp002_od4_s1_boxes_c0 ++ pcp002_od4_s1_boxes_c1 ++ pcp002_od4_s1_boxes_c2
private theorem pcp002_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 4 48 1 3072 64
      338 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 4 48 1 3072 64
      1577 256 (pcp002_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_59 <|
  hr
private theorem pcp002_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 4 48 1 3072 64
      993 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 4 48 1 3072 64
      338 32 (pcp002_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_119 <|
  hr
private theorem pcp002_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 4 48 1 3072 64
      993 32 pcp002_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od4_s1_132 <|
  checkOddSegFast_nil (by decide)
theorem pcp002_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 4 48 1 3072 64
      1577 256 pcp002_od4_s1_boxes = true :=
  pcp002_od4_s1_ok_s0 <|
  pcp002_od4_s1_ok_s1 <|
  pcp002_od4_s1_ok_last

theorem pcp002_od4_s1 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 4
        1577 256 3072 64) :=
  pcp002_oddSeg 4 1577 256 (by decide) 3072 64 (by decide)
    pcp002_od4_s1_boxes rfl pcp002_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
