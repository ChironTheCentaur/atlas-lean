/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP088Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[4311/3200,4329/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp088_od4_s0_0 :
    pcp088_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_1 :
    pcp088_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_2 :
    pcp088_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_3 :
    pcp088_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_4 :
    pcp088_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_5 :
    pcp088_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_6 :
    pcp088_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_7 :
    pcp088_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_8 :
    pcp088_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_9 :
    pcp088_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_10 :
    pcp088_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_11 :
    pcp088_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_12 :
    pcp088_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_13 :
    pcp088_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_14 :
    pcp088_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_15 :
    pcp088_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_16 :
    pcp088_odBoxOk 4
      ⟨384, 385, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_17 :
    pcp088_odBoxOk 4
      ⟨1540, 1541, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s0_18 :
    pcp088_odBoxOk 4
      ⟨1541, 1542, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
def pcp088_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 11, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨382, 383, 64, 43, 11, 1, false⟩,
   ⟨383, 384, 64, 43, 12, 1, false⟩, ⟨384, 385, 64, 42, 14, 1, false⟩,
   ⟨1540, 1541, 256, 48, 13, 1, false⟩, ⟨1541, 1542, 256, 48, 17, 1, false⟩]
theorem pcp088_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 4 48 1 1542 256 40 8 pcp088_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp088_od4_s0 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 4
        40 8 1542 256) :=
  pcp088_oddSeg 4 40 8 (by decide) 1542 256 (by decide)
    pcp088_od4_s0_boxes rfl pcp088_od4_s0_ok

theorem pcp088_od4_s1_0 :
    pcp088_odBoxOk 4
      ⟨789, 790, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_1 :
    pcp088_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_2 :
    pcp088_odBoxOk 4
      ⟨198, 199, 32, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_3 :
    pcp088_odBoxOk 4
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_4 :
    pcp088_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_5 :
    pcp088_odBoxOk 4
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_6 :
    pcp088_odBoxOk 4
      ⟨101, 102, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_7 :
    pcp088_odBoxOk 4
      ⟨102, 103, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_8 :
    pcp088_odBoxOk 4
      ⟨103, 104, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_9 :
    pcp088_odBoxOk 4
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_10 :
    pcp088_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_11 :
    pcp088_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_12 :
    pcp088_odBoxOk 4
      ⟨107, 108, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_13 :
    pcp088_odBoxOk 4
      ⟨54, 55, 8, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_14 :
    pcp088_odBoxOk 4
      ⟨55, 56, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_15 :
    pcp088_odBoxOk 4
      ⟨56, 57, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_16 :
    pcp088_odBoxOk 4
      ⟨57, 58, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_17 :
    pcp088_odBoxOk 4
      ⟨58, 59, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_18 :
    pcp088_odBoxOk 4
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_19 :
    pcp088_odBoxOk 4
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_20 :
    pcp088_odBoxOk 4
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_21 :
    pcp088_odBoxOk 4
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_22 :
    pcp088_odBoxOk 4
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_23 :
    pcp088_odBoxOk 4
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_24 :
    pcp088_odBoxOk 4
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_25 :
    pcp088_odBoxOk 4
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_26 :
    pcp088_odBoxOk 4
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_27 :
    pcp088_odBoxOk 4
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_28 :
    pcp088_odBoxOk 4
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_29 :
    pcp088_odBoxOk 4
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_30 :
    pcp088_odBoxOk 4
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_31 :
    pcp088_odBoxOk 4
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_32 :
    pcp088_odBoxOk 4
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_33 :
    pcp088_odBoxOk 4
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_34 :
    pcp088_odBoxOk 4
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_35 :
    pcp088_odBoxOk 4
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_36 :
    pcp088_odBoxOk 4
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_37 :
    pcp088_odBoxOk 4
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_38 :
    pcp088_odBoxOk 4
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_39 :
    pcp088_odBoxOk 4
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_40 :
    pcp088_odBoxOk 4
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_41 :
    pcp088_odBoxOk 4
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_42 :
    pcp088_odBoxOk 4
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_43 :
    pcp088_odBoxOk 4
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_44 :
    pcp088_odBoxOk 4
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_45 :
    pcp088_odBoxOk 4
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_46 :
    pcp088_odBoxOk 4
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_47 :
    pcp088_odBoxOk 4
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_48 :
    pcp088_odBoxOk 4
      ⟨89, 90, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_49 :
    pcp088_odBoxOk 4
      ⟨90, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_50 :
    pcp088_odBoxOk 4
      ⟨91, 92, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_51 :
    pcp088_odBoxOk 4
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_52 :
    pcp088_odBoxOk 4
      ⟨93, 95, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_53 :
    pcp088_odBoxOk 4
      ⟨95, 97, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_54 :
    pcp088_odBoxOk 4
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_55 :
    pcp088_odBoxOk 4
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_56 :
    pcp088_odBoxOk 4
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_57 :
    pcp088_odBoxOk 4
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_58 :
    pcp088_odBoxOk 4
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_59 :
    pcp088_odBoxOk 4
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_60 :
    pcp088_odBoxOk 4
      ⟨109, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_61 :
    pcp088_odBoxOk 4
      ⟨111, 113, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_62 :
    pcp088_odBoxOk 4
      ⟨113, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_63 :
    pcp088_odBoxOk 4
      ⟨115, 117, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_64 :
    pcp088_odBoxOk 4
      ⟨117, 119, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_65 :
    pcp088_odBoxOk 4
      ⟨119, 123, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_66 :
    pcp088_odBoxOk 4
      ⟨123, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_67 :
    pcp088_odBoxOk 4
      ⟨127, 131, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_68 :
    pcp088_odBoxOk 4
      ⟨131, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_69 :
    pcp088_odBoxOk 4
      ⟨135, 139, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_70 :
    pcp088_odBoxOk 4
      ⟨139, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_71 :
    pcp088_odBoxOk 4
      ⟨143, 147, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_72 :
    pcp088_odBoxOk 4
      ⟨147, 151, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_73 :
    pcp088_odBoxOk 4
      ⟨151, 155, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_74 :
    pcp088_odBoxOk 4
      ⟨155, 159, 8, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_75 :
    pcp088_odBoxOk 4
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_76 :
    pcp088_odBoxOk 4
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_77 :
    pcp088_odBoxOk 4
      ⟨167, 175, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_78 :
    pcp088_odBoxOk 4
      ⟨175, 183, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_79 :
    pcp088_odBoxOk 4
      ⟨183, 191, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_80 :
    pcp088_odBoxOk 4
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_81 :
    pcp088_odBoxOk 4
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_82 :
    pcp088_odBoxOk 4
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_83 :
    pcp088_odBoxOk 4
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_84 :
    pcp088_odBoxOk 4
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_85 :
    pcp088_odBoxOk 4
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_86 :
    pcp088_odBoxOk 4
      ⟨239, 247, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_87 :
    pcp088_odBoxOk 4
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_88 :
    pcp088_odBoxOk 4
      ⟨255, 271, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_89 :
    pcp088_odBoxOk 4
      ⟨271, 287, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_90 :
    pcp088_odBoxOk 4
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_91 :
    pcp088_odBoxOk 4
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_92 :
    pcp088_odBoxOk 4
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_93 :
    pcp088_odBoxOk 4
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_94 :
    pcp088_odBoxOk 4
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od4_s1_95 :
    pcp088_odBoxOk 4
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp088_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨789, 790, 128, 42, 13, 1, false⟩, ⟨395, 396, 64, 42, 13, 1, false⟩,
   ⟨198, 199, 32, 42, 15, 1, false⟩, ⟨199, 200, 32, 42, 11, 1, false⟩,
   ⟨200, 201, 32, 42, 11, 1, false⟩, ⟨201, 202, 32, 42, 10, 1, false⟩,
   ⟨101, 102, 16, 42, 13, 1, false⟩, ⟨102, 103, 16, 42, 10, 1, false⟩,
   ⟨103, 104, 16, 42, 10, 1, false⟩, ⟨104, 105, 16, 42, 9, 1, false⟩,
   ⟨105, 106, 16, 42, 9, 1, false⟩, ⟨106, 107, 16, 42, 9, 1, false⟩,
   ⟨107, 108, 16, 42, 8, 1, false⟩, ⟨54, 55, 8, 42, 12, 1, false⟩, ⟨55, 56, 8, 42, 9, 1, false⟩,
   ⟨56, 57, 8, 41, 9, 1, false⟩, ⟨57, 58, 8, 41, 8, 1, false⟩, ⟨58, 59, 8, 41, 8, 1, false⟩,
   ⟨59, 60, 8, 41, 7, 1, false⟩, ⟨60, 61, 8, 41, 7, 1, false⟩, ⟨61, 62, 8, 41, 7, 1, false⟩,
   ⟨62, 63, 8, 41, 7, 1, false⟩, ⟨63, 64, 8, 41, 7, 1, false⟩, ⟨64, 65, 8, 40, 7, 1, false⟩,
   ⟨65, 66, 8, 40, 7, 1, false⟩, ⟨66, 67, 8, 40, 7, 1, false⟩, ⟨67, 68, 8, 40, 7, 1, false⟩,
   ⟨68, 69, 8, 40, 7, 1, false⟩, ⟨69, 70, 8, 40, 7, 1, false⟩, ⟨70, 71, 8, 40, 7, 1, false⟩,
   ⟨71, 72, 8, 40, 7, 1, false⟩, ⟨72, 73, 8, 39, 7, 1, false⟩, ⟨73, 74, 8, 39, 7, 1, false⟩,
   ⟨74, 75, 8, 39, 7, 1, false⟩, ⟨75, 76, 8, 39, 7, 1, false⟩, ⟨76, 77, 8, 39, 7, 1, false⟩,
   ⟨77, 78, 8, 39, 7, 1, false⟩, ⟨78, 79, 8, 39, 7, 1, false⟩, ⟨79, 80, 8, 39, 7, 1, false⟩,
   ⟨80, 81, 8, 38, 7, 1, false⟩, ⟨81, 82, 8, 38, 7, 1, false⟩, ⟨82, 83, 8, 38, 7, 1, false⟩,
   ⟨83, 84, 8, 38, 7, 1, false⟩, ⟨84, 85, 8, 38, 7, 1, false⟩, ⟨85, 86, 8, 38, 6, 1, false⟩,
   ⟨86, 87, 8, 38, 6, 1, false⟩, ⟨87, 88, 8, 38, 6, 1, false⟩, ⟨88, 89, 8, 37, 6, 1, false⟩,
   ⟨89, 90, 8, 37, 6, 1, false⟩, ⟨90, 91, 8, 37, 6, 1, false⟩, ⟨91, 92, 8, 37, 6, 1, false⟩,
   ⟨92, 93, 8, 37, 6, 1, false⟩, ⟨93, 95, 8, 37, 10, 1, false⟩, ⟨95, 97, 8, 37, 8, 1, false⟩,
   ⟨97, 99, 8, 36, 7, 1, false⟩, ⟨99, 101, 8, 36, 7, 1, false⟩, ⟨101, 103, 8, 36, 7, 1, false⟩,
   ⟨103, 105, 8, 36, 6, 1, false⟩, ⟨105, 107, 8, 35, 6, 1, false⟩, ⟨107, 109, 8, 35, 5, 1, false⟩]
def pcp088_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨109, 111, 8, 35, 5, 1, false⟩, ⟨111, 113, 8, 35, 5, 1, false⟩, ⟨113, 115, 8, 34, 5, 1, false⟩,
   ⟨115, 117, 8, 34, 5, 1, false⟩, ⟨117, 119, 8, 34, 5, 1, false⟩, ⟨119, 123, 8, 34, 9, 1, false⟩,
   ⟨123, 127, 8, 33, 6, 1, false⟩, ⟨127, 131, 8, 33, 6, 1, false⟩, ⟨131, 135, 8, 32, 5, 1, false⟩,
   ⟨135, 139, 8, 32, 5, 1, false⟩, ⟨139, 143, 8, 31, 5, 1, false⟩, ⟨143, 147, 8, 31, 5, 1, false⟩,
   ⟨147, 151, 8, 30, 5, 1, false⟩, ⟨151, 155, 8, 30, 5, 1, false⟩, ⟨155, 159, 8, 29, 4, 1, false⟩,
   ⟨159, 163, 8, 29, 5, 0, false⟩, ⟨163, 167, 8, 28, 5, 0, false⟩, ⟨167, 175, 8, 28, 6, 1, false⟩,
   ⟨175, 183, 8, 27, 5, 1, false⟩, ⟨183, 191, 8, 26, 6, 0, false⟩, ⟨191, 199, 8, 25, 5, 0, false⟩,
   ⟨199, 207, 8, 24, 5, 0, false⟩, ⟨207, 215, 8, 23, 5, 0, false⟩, ⟨215, 223, 8, 22, 5, 0, false⟩,
   ⟨223, 231, 8, 21, 4, 0, false⟩, ⟨231, 239, 8, 20, 4, 0, false⟩, ⟨239, 247, 8, 19, 4, 0, false⟩,
   ⟨247, 255, 8, 18, 4, 0, false⟩, ⟨255, 271, 8, 17, 6, 1, false⟩, ⟨271, 287, 8, 15, 5, 0, false⟩,
   ⟨287, 303, 8, 13, 5, 0, false⟩, ⟨303, 319, 8, 11, 5, 0, false⟩, ⟨319, 335, 8, 9, 5, 0, false⟩,
   ⟨335, 351, 8, 7, 4, 0, false⟩, ⟨351, 367, 8, 5, 4, 0, false⟩, ⟨367, 384, 8, 3, 3, 0, false⟩]
def pcp088_od4_s1_boxes : List OddFastBox :=
  pcp088_od4_s1_boxes_c0 ++ pcp088_od4_s1_boxes_c1
private theorem pcp088_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 4 48 1 384 8
      109 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 4 48 1 384 8
      789 128 (pcp088_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_59 <|
  hr
private theorem pcp088_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 4 48 1 384 8
      109 8 pcp088_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od4_s1_95 <|
  checkOddSegFast_nil (by decide)
theorem pcp088_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 4 48 1 384 8
      789 128 pcp088_od4_s1_boxes = true :=
  pcp088_od4_s1_ok_s0 <|
  pcp088_od4_s1_ok_last

theorem pcp088_od4_s1 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 4
        789 128 384 8) :=
  pcp088_oddSeg 4 789 128 (by decide) 384 8 (by decide)
    pcp088_od4_s1_boxes rfl pcp088_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
