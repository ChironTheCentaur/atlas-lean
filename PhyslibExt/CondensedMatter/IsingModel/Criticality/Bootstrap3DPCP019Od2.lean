/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP019Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[517/400,521/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp019_od2_s0_0 :
    pcp019_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp019_od2_s0_1 :
    pcp019_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od2_s0_2 :
    pcp019_odBoxOk 2
      ⟨102, 103, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od2_s0_3 :
    pcp019_odBoxOk 2
      ⟨103, 104, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od2_s0_4 :
    pcp019_odBoxOk 2
      ⟨416, 417, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od2_s0_5 :
    pcp019_odBoxOk 2
      ⟨417, 418, 128, 45, 16, 5, true⟩ = true := by
  decide +kernel
def pcp019_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 13, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨102, 103, 32, 45, 11, 1, true⟩,
   ⟨103, 104, 32, 45, 13, 1, true⟩, ⟨416, 417, 128, 45, 13, 1, true⟩,
   ⟨417, 418, 128, 45, 16, 5, true⟩]
theorem pcp019_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 2 48 1 418 128 24 8 pcp019_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od2_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 2
        24 8 418 128) :=
  pcp019_oddSeg 2 24 8 (by decide) 418 128 (by decide)
    pcp019_od2_s0_boxes rfl pcp019_od2_s0_ok

theorem pcp019_od2_s1_0 :
    pcp019_odBoxOk 2
      ⟨326, 327, 64, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_1 :
    pcp019_odBoxOk 2
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_2 :
    pcp019_odBoxOk 2
      ⟨164, 165, 32, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_3 :
    pcp019_odBoxOk 2
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_4 :
    pcp019_odBoxOk 2
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_5 :
    pcp019_odBoxOk 2
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_6 :
    pcp019_odBoxOk 2
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_7 :
    pcp019_odBoxOk 2
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_8 :
    pcp019_odBoxOk 2
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_9 :
    pcp019_odBoxOk 2
      ⟨171, 172, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_10 :
    pcp019_odBoxOk 2
      ⟨86, 87, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_11 :
    pcp019_odBoxOk 2
      ⟨87, 88, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_12 :
    pcp019_odBoxOk 2
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_13 :
    pcp019_odBoxOk 2
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_14 :
    pcp019_odBoxOk 2
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_15 :
    pcp019_odBoxOk 2
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_16 :
    pcp019_odBoxOk 2
      ⟨92, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_17 :
    pcp019_odBoxOk 2
      ⟨93, 94, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_18 :
    pcp019_odBoxOk 2
      ⟨94, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_19 :
    pcp019_odBoxOk 2
      ⟨95, 96, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_20 :
    pcp019_odBoxOk 2
      ⟨96, 97, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_21 :
    pcp019_odBoxOk 2
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_22 :
    pcp019_odBoxOk 2
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_23 :
    pcp019_odBoxOk 2
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_24 :
    pcp019_odBoxOk 2
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_25 :
    pcp019_odBoxOk 2
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_26 :
    pcp019_odBoxOk 2
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_27 :
    pcp019_odBoxOk 2
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_28 :
    pcp019_odBoxOk 2
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_29 :
    pcp019_odBoxOk 2
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_30 :
    pcp019_odBoxOk 2
      ⟨106, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_31 :
    pcp019_odBoxOk 2
      ⟨107, 108, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_32 :
    pcp019_odBoxOk 2
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_33 :
    pcp019_odBoxOk 2
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_34 :
    pcp019_odBoxOk 2
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_35 :
    pcp019_odBoxOk 2
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_36 :
    pcp019_odBoxOk 2
      ⟨112, 113, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_37 :
    pcp019_odBoxOk 2
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_38 :
    pcp019_odBoxOk 2
      ⟨114, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_39 :
    pcp019_odBoxOk 2
      ⟨115, 116, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_40 :
    pcp019_odBoxOk 2
      ⟨116, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_41 :
    pcp019_odBoxOk 2
      ⟨117, 118, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_42 :
    pcp019_odBoxOk 2
      ⟨118, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_43 :
    pcp019_odBoxOk 2
      ⟨119, 120, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_44 :
    pcp019_odBoxOk 2
      ⟨120, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_45 :
    pcp019_odBoxOk 2
      ⟨121, 123, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_46 :
    pcp019_odBoxOk 2
      ⟨123, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_47 :
    pcp019_odBoxOk 2
      ⟨125, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_48 :
    pcp019_odBoxOk 2
      ⟨127, 129, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_49 :
    pcp019_odBoxOk 2
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_50 :
    pcp019_odBoxOk 2
      ⟨131, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_51 :
    pcp019_odBoxOk 2
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_52 :
    pcp019_odBoxOk 2
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_53 :
    pcp019_odBoxOk 2
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_54 :
    pcp019_odBoxOk 2
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_55 :
    pcp019_odBoxOk 2
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_56 :
    pcp019_odBoxOk 2
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_57 :
    pcp019_odBoxOk 2
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_58 :
    pcp019_odBoxOk 2
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_59 :
    pcp019_odBoxOk 2
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_60 :
    pcp019_odBoxOk 2
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_61 :
    pcp019_odBoxOk 2
      ⟨153, 155, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_62 :
    pcp019_odBoxOk 2
      ⟨155, 157, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_63 :
    pcp019_odBoxOk 2
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_64 :
    pcp019_odBoxOk 2
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_65 :
    pcp019_odBoxOk 2
      ⟨161, 165, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_66 :
    pcp019_odBoxOk 2
      ⟨165, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_67 :
    pcp019_odBoxOk 2
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_68 :
    pcp019_odBoxOk 2
      ⟨173, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_69 :
    pcp019_odBoxOk 2
      ⟨177, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_70 :
    pcp019_odBoxOk 2
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_71 :
    pcp019_odBoxOk 2
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_72 :
    pcp019_odBoxOk 2
      ⟨189, 193, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_73 :
    pcp019_odBoxOk 2
      ⟨193, 197, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_74 :
    pcp019_odBoxOk 2
      ⟨197, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_75 :
    pcp019_odBoxOk 2
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_76 :
    pcp019_odBoxOk 2
      ⟨205, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_77 :
    pcp019_odBoxOk 2
      ⟨209, 213, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_78 :
    pcp019_odBoxOk 2
      ⟨213, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_79 :
    pcp019_odBoxOk 2
      ⟨217, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_80 :
    pcp019_odBoxOk 2
      ⟨221, 229, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_81 :
    pcp019_odBoxOk 2
      ⟨229, 237, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_82 :
    pcp019_odBoxOk 2
      ⟨237, 245, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_83 :
    pcp019_odBoxOk 2
      ⟨245, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_84 :
    pcp019_odBoxOk 2
      ⟨253, 261, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_85 :
    pcp019_odBoxOk 2
      ⟨261, 269, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_86 :
    pcp019_odBoxOk 2
      ⟨269, 277, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_87 :
    pcp019_odBoxOk 2
      ⟨277, 285, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_88 :
    pcp019_odBoxOk 2
      ⟨285, 293, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_89 :
    pcp019_odBoxOk 2
      ⟨293, 301, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_90 :
    pcp019_odBoxOk 2
      ⟨301, 309, 16, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_91 :
    pcp019_odBoxOk 2
      ⟨309, 317, 16, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_92 :
    pcp019_odBoxOk 2
      ⟨317, 325, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_93 :
    pcp019_odBoxOk 2
      ⟨325, 341, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_94 :
    pcp019_odBoxOk 2
      ⟨341, 357, 16, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_95 :
    pcp019_odBoxOk 2
      ⟨357, 373, 16, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_96 :
    pcp019_odBoxOk 2
      ⟨373, 389, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_97 :
    pcp019_odBoxOk 2
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_98 :
    pcp019_odBoxOk 2
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_99 :
    pcp019_odBoxOk 2
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_100 :
    pcp019_odBoxOk 2
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_101 :
    pcp019_odBoxOk 2
      ⟨453, 469, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_102 :
    pcp019_odBoxOk 2
      ⟨469, 485, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_103 :
    pcp019_odBoxOk 2
      ⟨485, 501, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_104 :
    pcp019_odBoxOk 2
      ⟨501, 517, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_105 :
    pcp019_odBoxOk 2
      ⟨517, 533, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_106 :
    pcp019_odBoxOk 2
      ⟨533, 565, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_107 :
    pcp019_odBoxOk 2
      ⟨565, 597, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_108 :
    pcp019_odBoxOk 2
      ⟨597, 629, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_109 :
    pcp019_odBoxOk 2
      ⟨629, 661, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_110 :
    pcp019_odBoxOk 2
      ⟨661, 693, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_111 :
    pcp019_odBoxOk 2
      ⟨693, 725, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od2_s1_112 :
    pcp019_odBoxOk 2
      ⟨725, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp019_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨326, 327, 64, 43, 15, 2, false⟩, ⟨327, 328, 64, 43, 13, 1, false⟩,
   ⟨164, 165, 32, 43, 14, 2, false⟩, ⟨165, 166, 32, 43, 12, 1, false⟩,
   ⟨166, 167, 32, 43, 11, 1, false⟩, ⟨167, 168, 32, 43, 11, 1, false⟩,
   ⟨168, 169, 32, 43, 11, 1, false⟩, ⟨169, 170, 32, 43, 10, 1, false⟩,
   ⟨170, 171, 32, 43, 10, 1, false⟩, ⟨171, 172, 32, 43, 10, 1, false⟩,
   ⟨86, 87, 16, 43, 13, 1, false⟩, ⟨87, 88, 16, 43, 11, 1, false⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 9, 1, false⟩,
   ⟨92, 93, 16, 43, 9, 1, false⟩, ⟨93, 94, 16, 43, 9, 1, false⟩, ⟨94, 95, 16, 43, 9, 1, false⟩,
   ⟨95, 96, 16, 43, 9, 1, false⟩, ⟨96, 97, 16, 42, 9, 1, false⟩, ⟨97, 98, 16, 42, 9, 1, false⟩,
   ⟨98, 99, 16, 42, 9, 1, false⟩, ⟨99, 100, 16, 42, 9, 1, false⟩, ⟨100, 101, 16, 42, 9, 1, false⟩,
   ⟨101, 102, 16, 42, 9, 1, false⟩, ⟨102, 103, 16, 42, 9, 1, false⟩,
   ⟨103, 104, 16, 42, 9, 1, false⟩, ⟨104, 105, 16, 42, 9, 1, false⟩,
   ⟨105, 106, 16, 42, 8, 1, false⟩, ⟨106, 107, 16, 42, 8, 1, false⟩,
   ⟨107, 108, 16, 42, 8, 1, false⟩, ⟨108, 109, 16, 42, 8, 1, false⟩,
   ⟨109, 110, 16, 42, 8, 1, false⟩, ⟨110, 111, 16, 42, 8, 1, false⟩,
   ⟨111, 112, 16, 42, 8, 1, false⟩, ⟨112, 113, 16, 41, 8, 1, false⟩,
   ⟨113, 114, 16, 41, 8, 1, false⟩, ⟨114, 115, 16, 41, 7, 1, false⟩,
   ⟨115, 116, 16, 41, 7, 1, false⟩, ⟨116, 117, 16, 41, 7, 1, false⟩,
   ⟨117, 118, 16, 41, 7, 1, false⟩, ⟨118, 119, 16, 41, 7, 1, false⟩,
   ⟨119, 120, 16, 41, 7, 1, false⟩, ⟨120, 121, 16, 41, 7, 1, false⟩,
   ⟨121, 123, 16, 41, 12, 1, false⟩, ⟨123, 125, 16, 41, 10, 1, false⟩,
   ⟨125, 127, 16, 41, 9, 1, false⟩, ⟨127, 129, 16, 41, 9, 1, false⟩,
   ⟨129, 131, 16, 40, 8, 1, false⟩, ⟨131, 133, 16, 40, 8, 1, false⟩,
   ⟨133, 135, 16, 40, 7, 1, false⟩, ⟨135, 137, 16, 40, 7, 1, false⟩,
   ⟨137, 139, 16, 40, 7, 1, false⟩, ⟨139, 141, 16, 40, 7, 1, false⟩,
   ⟨141, 143, 16, 40, 7, 1, false⟩, ⟨143, 145, 16, 40, 7, 1, false⟩,
   ⟨145, 147, 16, 39, 7, 1, false⟩, ⟨147, 149, 16, 39, 7, 1, false⟩,
   ⟨149, 151, 16, 39, 7, 1, false⟩]
def pcp019_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨151, 153, 16, 39, 7, 1, false⟩, ⟨153, 155, 16, 39, 6, 1, false⟩,
   ⟨155, 157, 16, 39, 6, 1, false⟩, ⟨157, 159, 16, 39, 6, 1, false⟩,
   ⟨159, 161, 16, 39, 6, 1, false⟩, ⟨161, 165, 16, 38, 10, 1, false⟩,
   ⟨165, 169, 16, 38, 7, 1, false⟩, ⟨169, 173, 16, 38, 7, 1, false⟩,
   ⟨173, 177, 16, 38, 7, 1, false⟩, ⟨177, 181, 16, 37, 6, 1, false⟩,
   ⟨181, 185, 16, 37, 6, 1, false⟩, ⟨185, 189, 16, 37, 6, 1, false⟩,
   ⟨189, 193, 16, 37, 5, 1, false⟩, ⟨193, 197, 16, 36, 5, 1, false⟩,
   ⟨197, 201, 16, 36, 5, 1, false⟩, ⟨201, 205, 16, 36, 5, 1, false⟩,
   ⟨205, 209, 16, 36, 5, 1, false⟩, ⟨209, 213, 16, 35, 5, 1, false⟩,
   ⟨213, 217, 16, 35, 5, 1, false⟩, ⟨217, 221, 16, 35, 5, 1, false⟩,
   ⟨221, 229, 16, 35, 7, 1, false⟩, ⟨229, 237, 16, 34, 6, 1, false⟩,
   ⟨237, 245, 16, 34, 6, 1, false⟩, ⟨245, 253, 16, 33, 5, 1, false⟩,
   ⟨253, 261, 16, 33, 5, 1, false⟩, ⟨261, 269, 16, 32, 5, 1, false⟩,
   ⟨269, 277, 16, 32, 5, 1, false⟩, ⟨277, 285, 16, 31, 5, 1, false⟩,
   ⟨285, 293, 16, 31, 5, 1, false⟩, ⟨293, 301, 16, 30, 5, 1, false⟩,
   ⟨301, 309, 16, 30, 4, 1, false⟩, ⟨309, 317, 16, 29, 4, 1, false⟩,
   ⟨317, 325, 16, 29, 6, 0, false⟩, ⟨325, 341, 16, 28, 7, 1, false⟩,
   ⟨341, 357, 16, 27, 6, 1, false⟩, ⟨357, 373, 16, 26, 5, 1, false⟩,
   ⟨373, 389, 16, 25, 6, 0, false⟩, ⟨389, 405, 16, 24, 5, 0, false⟩,
   ⟨405, 421, 16, 23, 5, 0, false⟩, ⟨421, 437, 16, 22, 5, 0, false⟩,
   ⟨437, 453, 16, 21, 5, 0, false⟩, ⟨453, 469, 16, 20, 4, 0, false⟩,
   ⟨469, 485, 16, 19, 4, 0, false⟩, ⟨485, 501, 16, 18, 4, 0, false⟩,
   ⟨501, 517, 16, 17, 4, 0, false⟩, ⟨517, 533, 16, 16, 4, 0, false⟩,
   ⟨533, 565, 16, 15, 6, 1, false⟩, ⟨565, 597, 16, 13, 6, 0, false⟩,
   ⟨597, 629, 16, 11, 5, 0, false⟩, ⟨629, 661, 16, 9, 5, 0, false⟩,
   ⟨661, 693, 16, 7, 5, 0, false⟩, ⟨693, 725, 16, 5, 4, 0, false⟩, ⟨725, 768, 16, 3, 3, 0, false⟩]
def pcp019_od2_s1_boxes : List OddFastBox :=
  pcp019_od2_s1_boxes_c0 ++ pcp019_od2_s1_boxes_c1
private theorem pcp019_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 2 48 1 768 16
      151 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 2 48 1 768 16
      326 64 (pcp019_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_59 <|
  hr
private theorem pcp019_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 2 48 1 768 16
      151 16 pcp019_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od2_s1_112 <|
  checkOddSegFast_nil (by decide)
theorem pcp019_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 2 48 1 768 16
      326 64 pcp019_od2_s1_boxes = true :=
  pcp019_od2_s1_ok_s0 <|
  pcp019_od2_s1_ok_last

theorem pcp019_od2_s1 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 2
        326 64 768 16) :=
  pcp019_oddSeg 2 326 64 (by decide) 768 16 (by decide)
    pcp019_od2_s1_boxes rfl pcp019_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
