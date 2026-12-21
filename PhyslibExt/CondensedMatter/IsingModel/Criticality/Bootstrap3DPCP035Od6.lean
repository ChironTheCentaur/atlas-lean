/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP035Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[533/400,537/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp035_od6_s0_0 :
    pcp035_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 2, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_1 :
    pcp035_odBoxOk 6
      ⟨113, 114, 16, 41, 13, 2, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_2 :
    pcp035_odBoxOk 6
      ⟨228, 229, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_3 :
    pcp035_odBoxOk 6
      ⟨229, 230, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_4 :
    pcp035_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_5 :
    pcp035_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_6 :
    pcp035_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_7 :
    pcp035_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_8 :
    pcp035_odBoxOk 6
      ⟨234, 235, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_9 :
    pcp035_odBoxOk 6
      ⟨470, 471, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_10 :
    pcp035_odBoxOk 6
      ⟨471, 472, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_11 :
    pcp035_odBoxOk 6
      ⟨472, 473, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_12 :
    pcp035_odBoxOk 6
      ⟨473, 474, 64, 41, 20, 4, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_13 :
    pcp035_odBoxOk 6
      ⟨1896, 1897, 256, 47, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od6_s0_14 :
    pcp035_odBoxOk 6
      ⟨1897, 1898, 256, 47, 15, 4, true⟩ = true := by
  decide +kernel
def pcp035_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 13, 2, true⟩, ⟨113, 114, 16, 41, 13, 2, true⟩,
   ⟨228, 229, 32, 41, 10, 1, true⟩, ⟨229, 230, 32, 41, 10, 1, true⟩,
   ⟨230, 231, 32, 41, 10, 1, true⟩, ⟨231, 232, 32, 41, 10, 1, true⟩,
   ⟨232, 233, 32, 41, 11, 1, true⟩, ⟨233, 234, 32, 41, 11, 1, true⟩,
   ⟨234, 235, 32, 41, 12, 1, true⟩, ⟨470, 471, 64, 41, 11, 1, true⟩,
   ⟨471, 472, 64, 41, 11, 1, true⟩, ⟨472, 473, 64, 41, 12, 1, true⟩,
   ⟨473, 474, 64, 41, 20, 4, true⟩, ⟨1896, 1897, 256, 47, 14, 1, true⟩,
   ⟨1897, 1898, 256, 47, 15, 4, true⟩]
theorem pcp035_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 6 48 1 1898 256 112 16 pcp035_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp035_od6_s0 :
    OnRect 1030 1034 2665 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 6
        112 16 1898 256) :=
  pcp035_oddSeg 6 112 16 (by decide) 1898 256 (by decide)
    pcp035_od6_s0_boxes rfl pcp035_od6_s0_ok

theorem pcp035_od6_s1_0 :
    pcp035_odBoxOk 6
      ⟨997, 998, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_1 :
    pcp035_odBoxOk 6
      ⟨499, 500, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_2 :
    pcp035_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_3 :
    pcp035_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_4 :
    pcp035_odBoxOk 6
      ⟨251, 252, 32, 41, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_5 :
    pcp035_odBoxOk 6
      ⟨252, 253, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_6 :
    pcp035_odBoxOk 6
      ⟨253, 254, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_7 :
    pcp035_odBoxOk 6
      ⟨254, 255, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_8 :
    pcp035_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_9 :
    pcp035_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_10 :
    pcp035_odBoxOk 6
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_11 :
    pcp035_odBoxOk 6
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_12 :
    pcp035_odBoxOk 6
      ⟨259, 260, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_13 :
    pcp035_odBoxOk 6
      ⟨130, 131, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_14 :
    pcp035_odBoxOk 6
      ⟨131, 132, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_15 :
    pcp035_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_16 :
    pcp035_odBoxOk 6
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_17 :
    pcp035_odBoxOk 6
      ⟨134, 135, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_18 :
    pcp035_odBoxOk 6
      ⟨135, 136, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_19 :
    pcp035_odBoxOk 6
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_20 :
    pcp035_odBoxOk 6
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_21 :
    pcp035_odBoxOk 6
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_22 :
    pcp035_odBoxOk 6
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_23 :
    pcp035_odBoxOk 6
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_24 :
    pcp035_odBoxOk 6
      ⟨141, 142, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_25 :
    pcp035_odBoxOk 6
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_26 :
    pcp035_odBoxOk 6
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_27 :
    pcp035_odBoxOk 6
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_28 :
    pcp035_odBoxOk 6
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_29 :
    pcp035_odBoxOk 6
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_30 :
    pcp035_odBoxOk 6
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_31 :
    pcp035_odBoxOk 6
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_32 :
    pcp035_odBoxOk 6
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_33 :
    pcp035_odBoxOk 6
      ⟨75, 76, 8, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_34 :
    pcp035_odBoxOk 6
      ⟨76, 77, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_35 :
    pcp035_odBoxOk 6
      ⟨77, 78, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_36 :
    pcp035_odBoxOk 6
      ⟨78, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_37 :
    pcp035_odBoxOk 6
      ⟨79, 80, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_38 :
    pcp035_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_39 :
    pcp035_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_40 :
    pcp035_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_41 :
    pcp035_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_42 :
    pcp035_odBoxOk 6
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_43 :
    pcp035_odBoxOk 6
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_44 :
    pcp035_odBoxOk 6
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_45 :
    pcp035_odBoxOk 6
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_46 :
    pcp035_odBoxOk 6
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_47 :
    pcp035_odBoxOk 6
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_48 :
    pcp035_odBoxOk 6
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_49 :
    pcp035_odBoxOk 6
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_50 :
    pcp035_odBoxOk 6
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_51 :
    pcp035_odBoxOk 6
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_52 :
    pcp035_odBoxOk 6
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_53 :
    pcp035_odBoxOk 6
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_54 :
    pcp035_odBoxOk 6
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_55 :
    pcp035_odBoxOk 6
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_56 :
    pcp035_odBoxOk 6
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_57 :
    pcp035_odBoxOk 6
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_58 :
    pcp035_odBoxOk 6
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_59 :
    pcp035_odBoxOk 6
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_60 :
    pcp035_odBoxOk 6
      ⟨102, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_61 :
    pcp035_odBoxOk 6
      ⟨103, 104, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_62 :
    pcp035_odBoxOk 6
      ⟨104, 105, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_63 :
    pcp035_odBoxOk 6
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_64 :
    pcp035_odBoxOk 6
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_65 :
    pcp035_odBoxOk 6
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_66 :
    pcp035_odBoxOk 6
      ⟨108, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_67 :
    pcp035_odBoxOk 6
      ⟨109, 110, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_68 :
    pcp035_odBoxOk 6
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_69 :
    pcp035_odBoxOk 6
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_70 :
    pcp035_odBoxOk 6
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_71 :
    pcp035_odBoxOk 6
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_72 :
    pcp035_odBoxOk 6
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_73 :
    pcp035_odBoxOk 6
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_74 :
    pcp035_odBoxOk 6
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_75 :
    pcp035_odBoxOk 6
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_76 :
    pcp035_odBoxOk 6
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_77 :
    pcp035_odBoxOk 6
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_78 :
    pcp035_odBoxOk 6
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_79 :
    pcp035_odBoxOk 6
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_80 :
    pcp035_odBoxOk 6
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_81 :
    pcp035_odBoxOk 6
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_82 :
    pcp035_odBoxOk 6
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_83 :
    pcp035_odBoxOk 6
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_84 :
    pcp035_odBoxOk 6
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_85 :
    pcp035_odBoxOk 6
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_86 :
    pcp035_odBoxOk 6
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_87 :
    pcp035_odBoxOk 6
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_88 :
    pcp035_odBoxOk 6
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_89 :
    pcp035_odBoxOk 6
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_90 :
    pcp035_odBoxOk 6
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_91 :
    pcp035_odBoxOk 6
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_92 :
    pcp035_odBoxOk 6
      ⟨43, 44, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_93 :
    pcp035_odBoxOk 6
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_94 :
    pcp035_odBoxOk 6
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_95 :
    pcp035_odBoxOk 6
      ⟨46, 47, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_96 :
    pcp035_odBoxOk 6
      ⟨47, 48, 2, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_97 :
    pcp035_odBoxOk 6
      ⟨48, 49, 2, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_98 :
    pcp035_odBoxOk 6
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_99 :
    pcp035_odBoxOk 6
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_100 :
    pcp035_odBoxOk 6
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_101 :
    pcp035_odBoxOk 6
      ⟨53, 55, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_102 :
    pcp035_odBoxOk 6
      ⟨55, 57, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_103 :
    pcp035_odBoxOk 6
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_104 :
    pcp035_odBoxOk 6
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_105 :
    pcp035_odBoxOk 6
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_106 :
    pcp035_odBoxOk 6
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_107 :
    pcp035_odBoxOk 6
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_108 :
    pcp035_odBoxOk 6
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_109 :
    pcp035_odBoxOk 6
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_110 :
    pcp035_odBoxOk 6
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_111 :
    pcp035_odBoxOk 6
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_112 :
    pcp035_odBoxOk 6
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_113 :
    pcp035_odBoxOk 6
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_114 :
    pcp035_odBoxOk 6
      ⟨79, 83, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_115 :
    pcp035_odBoxOk 6
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_116 :
    pcp035_odBoxOk 6
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_117 :
    pcp035_odBoxOk 6
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od6_s1_118 :
    pcp035_odBoxOk 6
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp035_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨997, 998, 128, 41, 12, 1, false⟩, ⟨499, 500, 64, 41, 12, 1, false⟩,
   ⟨500, 501, 64, 41, 11, 1, false⟩, ⟨501, 502, 64, 41, 11, 1, false⟩,
   ⟨251, 252, 32, 41, 13, 2, false⟩, ⟨252, 253, 32, 41, 11, 1, false⟩,
   ⟨253, 254, 32, 41, 10, 1, false⟩, ⟨254, 255, 32, 41, 10, 1, false⟩,
   ⟨255, 256, 32, 41, 9, 1, false⟩, ⟨256, 257, 32, 40, 9, 1, false⟩,
   ⟨257, 258, 32, 40, 9, 1, false⟩, ⟨258, 259, 32, 40, 9, 1, false⟩,
   ⟨259, 260, 32, 40, 9, 1, false⟩, ⟨130, 131, 16, 40, 12, 1, false⟩,
   ⟨131, 132, 16, 40, 10, 1, false⟩, ⟨132, 133, 16, 40, 9, 1, false⟩,
   ⟨133, 134, 16, 40, 9, 1, false⟩, ⟨134, 135, 16, 40, 9, 1, false⟩,
   ⟨135, 136, 16, 40, 9, 1, false⟩, ⟨136, 137, 16, 40, 8, 1, false⟩,
   ⟨137, 138, 16, 40, 8, 1, false⟩, ⟨138, 139, 16, 40, 7, 1, false⟩,
   ⟨139, 140, 16, 40, 7, 1, false⟩, ⟨140, 141, 16, 40, 7, 1, false⟩,
   ⟨141, 142, 16, 40, 7, 1, false⟩, ⟨142, 143, 16, 40, 7, 1, false⟩,
   ⟨143, 144, 16, 40, 7, 1, false⟩, ⟨144, 145, 16, 39, 7, 1, false⟩,
   ⟨145, 146, 16, 39, 7, 1, false⟩, ⟨146, 147, 16, 39, 7, 1, false⟩,
   ⟨147, 148, 16, 39, 7, 1, false⟩, ⟨148, 149, 16, 39, 7, 1, false⟩,
   ⟨149, 150, 16, 39, 7, 1, false⟩, ⟨75, 76, 8, 39, 11, 1, false⟩, ⟨76, 77, 8, 39, 9, 1, false⟩,
   ⟨77, 78, 8, 39, 9, 1, false⟩, ⟨78, 79, 8, 39, 8, 1, false⟩, ⟨79, 80, 8, 39, 8, 1, false⟩,
   ⟨80, 81, 8, 38, 7, 1, false⟩, ⟨81, 82, 8, 38, 7, 1, false⟩, ⟨82, 83, 8, 38, 7, 1, false⟩,
   ⟨83, 84, 8, 38, 7, 1, false⟩, ⟨84, 85, 8, 38, 7, 1, false⟩, ⟨85, 86, 8, 38, 7, 1, false⟩,
   ⟨86, 87, 8, 38, 7, 1, false⟩, ⟨87, 88, 8, 38, 7, 1, false⟩, ⟨88, 89, 8, 37, 7, 1, false⟩,
   ⟨89, 90, 8, 37, 7, 1, false⟩, ⟨90, 91, 8, 37, 7, 1, false⟩, ⟨91, 92, 8, 37, 7, 1, false⟩,
   ⟨92, 93, 8, 37, 7, 1, false⟩, ⟨93, 94, 8, 37, 7, 1, false⟩, ⟨94, 95, 8, 37, 7, 1, false⟩,
   ⟨95, 96, 8, 37, 7, 1, false⟩, ⟨96, 97, 8, 36, 7, 1, false⟩, ⟨97, 98, 8, 36, 6, 1, false⟩,
   ⟨98, 99, 8, 36, 6, 1, false⟩, ⟨99, 100, 8, 36, 6, 1, false⟩, ⟨100, 101, 8, 36, 6, 1, false⟩,
   ⟨101, 102, 8, 36, 6, 1, false⟩]
def pcp035_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨102, 103, 8, 36, 5, 1, false⟩, ⟨103, 104, 8, 36, 5, 1, false⟩, ⟨104, 105, 8, 35, 5, 1, false⟩,
   ⟨105, 106, 8, 35, 5, 1, false⟩, ⟨106, 107, 8, 35, 5, 1, false⟩, ⟨107, 108, 8, 35, 5, 1, false⟩,
   ⟨108, 109, 8, 35, 5, 1, false⟩, ⟨109, 110, 8, 35, 5, 1, false⟩, ⟨55, 56, 4, 35, 8, 1, false⟩,
   ⟨56, 57, 4, 34, 7, 1, false⟩, ⟨57, 58, 4, 34, 7, 1, false⟩, ⟨58, 59, 4, 34, 7, 1, false⟩,
   ⟨59, 60, 4, 34, 6, 1, false⟩, ⟨60, 61, 4, 33, 5, 1, false⟩, ⟨61, 62, 4, 33, 5, 1, false⟩,
   ⟨62, 63, 4, 33, 5, 1, false⟩, ⟨63, 64, 4, 33, 5, 1, false⟩, ⟨64, 65, 4, 32, 5, 1, false⟩,
   ⟨65, 66, 4, 32, 5, 1, false⟩, ⟨66, 67, 4, 32, 5, 1, false⟩, ⟨67, 68, 4, 32, 5, 1, false⟩,
   ⟨68, 69, 4, 31, 5, 1, false⟩, ⟨69, 70, 4, 31, 5, 1, false⟩, ⟨70, 71, 4, 31, 5, 1, false⟩,
   ⟨71, 72, 4, 31, 5, 1, false⟩, ⟨36, 37, 2, 30, 7, 1, false⟩, ⟨37, 38, 2, 30, 6, 1, false⟩,
   ⟨38, 39, 2, 29, 5, 1, false⟩, ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩,
   ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 5, 1, false⟩, ⟨43, 44, 2, 27, 5, 1, false⟩,
   ⟨44, 45, 2, 26, 5, 1, false⟩, ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨46, 47, 2, 25, 5, 1, false⟩,
   ⟨47, 48, 2, 25, 4, 1, false⟩, ⟨48, 49, 2, 24, 4, 1, false⟩, ⟨49, 50, 2, 24, 6, 0, false⟩,
   ⟨50, 51, 2, 23, 5, 0, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 5, 1, false⟩,
   ⟨55, 57, 2, 21, 5, 1, false⟩, ⟨57, 59, 2, 20, 7, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 4, 0, false⟩,
   ⟨73, 75, 2, 12, 4, 0, false⟩, ⟨75, 77, 2, 11, 4, 0, false⟩, ⟨77, 79, 2, 10, 4, 0, false⟩,
   ⟨79, 83, 2, 9, 7, 1, false⟩, ⟨83, 87, 2, 7, 6, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨182, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
def pcp035_od6_s1_boxes : List OddFastBox :=
  pcp035_od6_s1_boxes_c0 ++ pcp035_od6_s1_boxes_c1
private theorem pcp035_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 6 48 1 192 4
      102 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 6 48 1 192 4
      997 128 (pcp035_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_59 <|
  hr
private theorem pcp035_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 6 48 1 192 4
      102 8 pcp035_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od6_s1_118 <|
  checkOddSegFast_nil (by decide)
theorem pcp035_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 6 48 1 192 4
      997 128 pcp035_od6_s1_boxes = true :=
  pcp035_od6_s1_ok_s0 <|
  pcp035_od6_s1_ok_last

theorem pcp035_od6_s1 :
    OnRect 1030 1034 2665 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 6
        997 128 192 4) :=
  pcp035_oddSeg 6 997 128 (by decide) 192 4 (by decide)
    pcp035_od6_s1_boxes rfl pcp035_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
