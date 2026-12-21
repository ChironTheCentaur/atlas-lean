/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP086Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[261/200,263/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp086_od2_s0_0 :
    pcp086_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp086_od2_s0_1 :
    pcp086_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od2_s0_2 :
    pcp086_odBoxOk 2
      ⟨102, 103, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od2_s0_3 :
    pcp086_odBoxOk 2
      ⟨103, 104, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od2_s0_4 :
    pcp086_odBoxOk 2
      ⟨416, 417, 128, 45, 18, 5, true⟩ = true := by
  decide +kernel
def pcp086_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 13, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨102, 103, 32, 45, 11, 1, true⟩,
   ⟨103, 104, 32, 45, 14, 1, true⟩, ⟨416, 417, 128, 45, 18, 5, true⟩]
theorem pcp086_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 2 48 1 417 128 24 8 pcp086_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp086_od2_s0 :
    OnRect 1024 1027 2610 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp086_alpha 48 1 2
        24 8 417 128) :=
  pcp086_oddSeg 2 24 8 (by decide) 417 128 (by decide)
    pcp086_od2_s0_boxes rfl pcp086_od2_s0_ok

theorem pcp086_od2_s1_0 :
    pcp086_odBoxOk 2
      ⟨647, 648, 128, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_1 :
    pcp086_odBoxOk 2
      ⟨324, 325, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_2 :
    pcp086_odBoxOk 2
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_3 :
    pcp086_odBoxOk 2
      ⟨163, 164, 32, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_4 :
    pcp086_odBoxOk 2
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_5 :
    pcp086_odBoxOk 2
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_6 :
    pcp086_odBoxOk 2
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_7 :
    pcp086_odBoxOk 2
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_8 :
    pcp086_odBoxOk 2
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_9 :
    pcp086_odBoxOk 2
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_10 :
    pcp086_odBoxOk 2
      ⟨85, 86, 16, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_11 :
    pcp086_odBoxOk 2
      ⟨86, 87, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_12 :
    pcp086_odBoxOk 2
      ⟨87, 88, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_13 :
    pcp086_odBoxOk 2
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_14 :
    pcp086_odBoxOk 2
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_15 :
    pcp086_odBoxOk 2
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_16 :
    pcp086_odBoxOk 2
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_17 :
    pcp086_odBoxOk 2
      ⟨92, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_18 :
    pcp086_odBoxOk 2
      ⟨93, 94, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_19 :
    pcp086_odBoxOk 2
      ⟨94, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_20 :
    pcp086_odBoxOk 2
      ⟨95, 96, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_21 :
    pcp086_odBoxOk 2
      ⟨96, 97, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_22 :
    pcp086_odBoxOk 2
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_23 :
    pcp086_odBoxOk 2
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_24 :
    pcp086_odBoxOk 2
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_25 :
    pcp086_odBoxOk 2
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_26 :
    pcp086_odBoxOk 2
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_27 :
    pcp086_odBoxOk 2
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_28 :
    pcp086_odBoxOk 2
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_29 :
    pcp086_odBoxOk 2
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_30 :
    pcp086_odBoxOk 2
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_31 :
    pcp086_odBoxOk 2
      ⟨106, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_32 :
    pcp086_odBoxOk 2
      ⟨107, 108, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_33 :
    pcp086_odBoxOk 2
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_34 :
    pcp086_odBoxOk 2
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_35 :
    pcp086_odBoxOk 2
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_36 :
    pcp086_odBoxOk 2
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_37 :
    pcp086_odBoxOk 2
      ⟨112, 113, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_38 :
    pcp086_odBoxOk 2
      ⟨113, 114, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_39 :
    pcp086_odBoxOk 2
      ⟨114, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_40 :
    pcp086_odBoxOk 2
      ⟨115, 116, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_41 :
    pcp086_odBoxOk 2
      ⟨116, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_42 :
    pcp086_odBoxOk 2
      ⟨117, 118, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_43 :
    pcp086_odBoxOk 2
      ⟨118, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_44 :
    pcp086_odBoxOk 2
      ⟨119, 120, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_45 :
    pcp086_odBoxOk 2
      ⟨120, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_46 :
    pcp086_odBoxOk 2
      ⟨121, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_47 :
    pcp086_odBoxOk 2
      ⟨123, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_48 :
    pcp086_odBoxOk 2
      ⟨125, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_49 :
    pcp086_odBoxOk 2
      ⟨127, 129, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_50 :
    pcp086_odBoxOk 2
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_51 :
    pcp086_odBoxOk 2
      ⟨131, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_52 :
    pcp086_odBoxOk 2
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_53 :
    pcp086_odBoxOk 2
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_54 :
    pcp086_odBoxOk 2
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_55 :
    pcp086_odBoxOk 2
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_56 :
    pcp086_odBoxOk 2
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_57 :
    pcp086_odBoxOk 2
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_58 :
    pcp086_odBoxOk 2
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_59 :
    pcp086_odBoxOk 2
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_60 :
    pcp086_odBoxOk 2
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_61 :
    pcp086_odBoxOk 2
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_62 :
    pcp086_odBoxOk 2
      ⟨153, 155, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_63 :
    pcp086_odBoxOk 2
      ⟨155, 157, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_64 :
    pcp086_odBoxOk 2
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_65 :
    pcp086_odBoxOk 2
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_66 :
    pcp086_odBoxOk 2
      ⟨161, 163, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_67 :
    pcp086_odBoxOk 2
      ⟨163, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_68 :
    pcp086_odBoxOk 2
      ⟨167, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_69 :
    pcp086_odBoxOk 2
      ⟨171, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_70 :
    pcp086_odBoxOk 2
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_71 :
    pcp086_odBoxOk 2
      ⟨179, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_72 :
    pcp086_odBoxOk 2
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_73 :
    pcp086_odBoxOk 2
      ⟨187, 191, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_74 :
    pcp086_odBoxOk 2
      ⟨191, 195, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_75 :
    pcp086_odBoxOk 2
      ⟨195, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_76 :
    pcp086_odBoxOk 2
      ⟨199, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_77 :
    pcp086_odBoxOk 2
      ⟨203, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_78 :
    pcp086_odBoxOk 2
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_79 :
    pcp086_odBoxOk 2
      ⟨211, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_80 :
    pcp086_odBoxOk 2
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_81 :
    pcp086_odBoxOk 2
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_82 :
    pcp086_odBoxOk 2
      ⟨223, 231, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_83 :
    pcp086_odBoxOk 2
      ⟨231, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_84 :
    pcp086_odBoxOk 2
      ⟨239, 247, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_85 :
    pcp086_odBoxOk 2
      ⟨247, 255, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_86 :
    pcp086_odBoxOk 2
      ⟨255, 263, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_87 :
    pcp086_odBoxOk 2
      ⟨263, 271, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_88 :
    pcp086_odBoxOk 2
      ⟨271, 279, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_89 :
    pcp086_odBoxOk 2
      ⟨279, 287, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_90 :
    pcp086_odBoxOk 2
      ⟨287, 295, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_91 :
    pcp086_odBoxOk 2
      ⟨295, 303, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_92 :
    pcp086_odBoxOk 2
      ⟨303, 311, 16, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_93 :
    pcp086_odBoxOk 2
      ⟨311, 319, 16, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_94 :
    pcp086_odBoxOk 2
      ⟨319, 327, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_95 :
    pcp086_odBoxOk 2
      ⟨327, 343, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_96 :
    pcp086_odBoxOk 2
      ⟨343, 359, 16, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_97 :
    pcp086_odBoxOk 2
      ⟨359, 375, 16, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_98 :
    pcp086_odBoxOk 2
      ⟨375, 391, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_99 :
    pcp086_odBoxOk 2
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_100 :
    pcp086_odBoxOk 2
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_101 :
    pcp086_odBoxOk 2
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_102 :
    pcp086_odBoxOk 2
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_103 :
    pcp086_odBoxOk 2
      ⟨455, 471, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_104 :
    pcp086_odBoxOk 2
      ⟨471, 487, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_105 :
    pcp086_odBoxOk 2
      ⟨487, 503, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_106 :
    pcp086_odBoxOk 2
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_107 :
    pcp086_odBoxOk 2
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_108 :
    pcp086_odBoxOk 2
      ⟨535, 567, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_109 :
    pcp086_odBoxOk 2
      ⟨567, 599, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_110 :
    pcp086_odBoxOk 2
      ⟨599, 631, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_111 :
    pcp086_odBoxOk 2
      ⟨631, 663, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_112 :
    pcp086_odBoxOk 2
      ⟨663, 695, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_113 :
    pcp086_odBoxOk 2
      ⟨695, 727, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od2_s1_114 :
    pcp086_odBoxOk 2
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp086_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨647, 648, 128, 43, 15, 2, false⟩, ⟨324, 325, 64, 43, 15, 1, false⟩,
   ⟨325, 326, 64, 43, 12, 1, false⟩, ⟨163, 164, 32, 43, 16, 1, false⟩,
   ⟨164, 165, 32, 43, 12, 1, false⟩, ⟨165, 166, 32, 43, 11, 1, false⟩,
   ⟨166, 167, 32, 43, 11, 1, false⟩, ⟨167, 168, 32, 43, 11, 1, false⟩,
   ⟨168, 169, 32, 43, 10, 1, false⟩, ⟨169, 170, 32, 43, 10, 1, false⟩,
   ⟨85, 86, 16, 43, 13, 2, false⟩, ⟨86, 87, 16, 43, 11, 1, false⟩, ⟨87, 88, 16, 43, 11, 1, false⟩,
   ⟨88, 89, 16, 43, 10, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 9, 1, false⟩,
   ⟨91, 92, 16, 43, 9, 1, false⟩, ⟨92, 93, 16, 43, 9, 1, false⟩, ⟨93, 94, 16, 43, 9, 1, false⟩,
   ⟨94, 95, 16, 43, 9, 1, false⟩, ⟨95, 96, 16, 43, 9, 1, false⟩, ⟨96, 97, 16, 42, 9, 1, false⟩,
   ⟨97, 98, 16, 42, 9, 1, false⟩, ⟨98, 99, 16, 42, 9, 1, false⟩, ⟨99, 100, 16, 42, 9, 1, false⟩,
   ⟨100, 101, 16, 42, 9, 1, false⟩, ⟨101, 102, 16, 42, 9, 1, false⟩,
   ⟨102, 103, 16, 42, 9, 1, false⟩, ⟨103, 104, 16, 42, 9, 1, false⟩,
   ⟨104, 105, 16, 42, 8, 1, false⟩, ⟨105, 106, 16, 42, 8, 1, false⟩,
   ⟨106, 107, 16, 42, 8, 1, false⟩, ⟨107, 108, 16, 42, 8, 1, false⟩,
   ⟨108, 109, 16, 42, 8, 1, false⟩, ⟨109, 110, 16, 42, 8, 1, false⟩,
   ⟨110, 111, 16, 42, 8, 1, false⟩, ⟨111, 112, 16, 42, 8, 1, false⟩,
   ⟨112, 113, 16, 41, 8, 1, false⟩, ⟨113, 114, 16, 41, 7, 1, false⟩,
   ⟨114, 115, 16, 41, 7, 1, false⟩, ⟨115, 116, 16, 41, 7, 1, false⟩,
   ⟨116, 117, 16, 41, 7, 1, false⟩, ⟨117, 118, 16, 41, 7, 1, false⟩,
   ⟨118, 119, 16, 41, 7, 1, false⟩, ⟨119, 120, 16, 41, 7, 1, false⟩,
   ⟨120, 121, 16, 41, 7, 1, false⟩, ⟨121, 123, 16, 41, 11, 1, false⟩,
   ⟨123, 125, 16, 41, 9, 1, false⟩, ⟨125, 127, 16, 41, 9, 1, false⟩,
   ⟨127, 129, 16, 41, 9, 1, false⟩, ⟨129, 131, 16, 40, 8, 1, false⟩,
   ⟨131, 133, 16, 40, 8, 1, false⟩, ⟨133, 135, 16, 40, 7, 1, false⟩,
   ⟨135, 137, 16, 40, 7, 1, false⟩, ⟨137, 139, 16, 40, 7, 1, false⟩,
   ⟨139, 141, 16, 40, 7, 1, false⟩, ⟨141, 143, 16, 40, 7, 1, false⟩,
   ⟨143, 145, 16, 40, 7, 1, false⟩, ⟨145, 147, 16, 39, 7, 1, false⟩,
   ⟨147, 149, 16, 39, 7, 1, false⟩]
def pcp086_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨149, 151, 16, 39, 7, 1, false⟩, ⟨151, 153, 16, 39, 7, 1, false⟩,
   ⟨153, 155, 16, 39, 6, 1, false⟩, ⟨155, 157, 16, 39, 6, 1, false⟩,
   ⟨157, 159, 16, 39, 6, 1, false⟩, ⟨159, 161, 16, 39, 6, 1, false⟩,
   ⟨161, 163, 16, 38, 5, 1, false⟩, ⟨163, 167, 16, 38, 8, 1, false⟩,
   ⟨167, 171, 16, 38, 7, 1, false⟩, ⟨171, 175, 16, 38, 7, 1, false⟩,
   ⟨175, 179, 16, 38, 7, 1, false⟩, ⟨179, 183, 16, 37, 6, 1, false⟩,
   ⟨183, 187, 16, 37, 6, 1, false⟩, ⟨187, 191, 16, 37, 5, 1, false⟩,
   ⟨191, 195, 16, 37, 5, 1, false⟩, ⟨195, 199, 16, 36, 5, 1, false⟩,
   ⟨199, 203, 16, 36, 5, 1, false⟩, ⟨203, 207, 16, 36, 5, 1, false⟩,
   ⟨207, 211, 16, 36, 5, 1, false⟩, ⟨211, 215, 16, 35, 5, 1, false⟩,
   ⟨215, 219, 16, 35, 5, 1, false⟩, ⟨219, 223, 16, 35, 5, 1, false⟩,
   ⟨223, 231, 16, 35, 7, 1, false⟩, ⟨231, 239, 16, 34, 6, 1, false⟩,
   ⟨239, 247, 16, 34, 6, 1, false⟩, ⟨247, 255, 16, 33, 5, 1, false⟩,
   ⟨255, 263, 16, 33, 5, 1, false⟩, ⟨263, 271, 16, 32, 5, 1, false⟩,
   ⟨271, 279, 16, 32, 5, 1, false⟩, ⟨279, 287, 16, 31, 5, 1, false⟩,
   ⟨287, 295, 16, 31, 5, 1, false⟩, ⟨295, 303, 16, 30, 5, 1, false⟩,
   ⟨303, 311, 16, 30, 4, 1, false⟩, ⟨311, 319, 16, 29, 4, 1, false⟩,
   ⟨319, 327, 16, 29, 6, 0, false⟩, ⟨327, 343, 16, 28, 7, 1, false⟩,
   ⟨343, 359, 16, 27, 6, 1, false⟩, ⟨359, 375, 16, 26, 5, 1, false⟩,
   ⟨375, 391, 16, 25, 6, 0, false⟩, ⟨391, 407, 16, 24, 5, 0, false⟩,
   ⟨407, 423, 16, 23, 5, 0, false⟩, ⟨423, 439, 16, 22, 5, 0, false⟩,
   ⟨439, 455, 16, 21, 5, 0, false⟩, ⟨455, 471, 16, 20, 4, 0, false⟩,
   ⟨471, 487, 16, 19, 4, 0, false⟩, ⟨487, 503, 16, 18, 4, 0, false⟩,
   ⟨503, 519, 16, 17, 4, 0, false⟩, ⟨519, 535, 16, 16, 4, 0, false⟩,
   ⟨535, 567, 16, 15, 6, 1, false⟩, ⟨567, 599, 16, 13, 6, 0, false⟩,
   ⟨599, 631, 16, 11, 5, 0, false⟩, ⟨631, 663, 16, 9, 5, 0, false⟩,
   ⟨663, 695, 16, 7, 5, 0, false⟩, ⟨695, 727, 16, 5, 4, 0, false⟩, ⟨727, 768, 16, 3, 3, 0, false⟩]
def pcp086_od2_s1_boxes : List OddFastBox :=
  pcp086_od2_s1_boxes_c0 ++ pcp086_od2_s1_boxes_c1
private theorem pcp086_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 2 48 1 768 16
      149 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 2 48 1 768 16
      647 128 (pcp086_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_59 <|
  hr
private theorem pcp086_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 2 48 1 768 16
      149 16 pcp086_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od2_s1_114 <|
  checkOddSegFast_nil (by decide)
theorem pcp086_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 2 48 1 768 16
      647 128 pcp086_od2_s1_boxes = true :=
  pcp086_od2_s1_ok_s0 <|
  pcp086_od2_s1_ok_last

theorem pcp086_od2_s1 :
    OnRect 1024 1027 2610 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp086_alpha 48 1 2
        647 128 768 16) :=
  pcp086_oddSeg 2 647 128 (by decide) 768 16 (by decide)
    pcp086_od2_s1_boxes rfl pcp086_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
