/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP100Core

/-!
# Parent Odd Continuum Chunk 8 for `[64/125,1027/2000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp100_od8_s0_0 :
    pcp100_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_1 :
    pcp100_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_2 :
    pcp100_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_3 :
    pcp100_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_4 :
    pcp100_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_5 :
    pcp100_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_6 :
    pcp100_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_7 :
    pcp100_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_8 :
    pcp100_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_9 :
    pcp100_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_10 :
    pcp100_odBoxOk 8
      ⟨158, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_11 :
    pcp100_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_12 :
    pcp100_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_13 :
    pcp100_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_14 :
    pcp100_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_15 :
    pcp100_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_16 :
    pcp100_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_17 :
    pcp100_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_18 :
    pcp100_odBoxOk 8
      ⟨325, 326, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_19 :
    pcp100_odBoxOk 8
      ⟨326, 327, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_20 :
    pcp100_odBoxOk 8
      ⟨327, 328, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_21 :
    pcp100_odBoxOk 8
      ⟨328, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_22 :
    pcp100_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_23 :
    pcp100_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_24 :
    pcp100_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_25 :
    pcp100_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_26 :
    pcp100_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_27 :
    pcp100_odBoxOk 8
      ⟨167, 168, 16, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_28 :
    pcp100_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_29 :
    pcp100_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_30 :
    pcp100_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_31 :
    pcp100_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_32 :
    pcp100_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_33 :
    pcp100_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_34 :
    pcp100_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_35 :
    pcp100_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_36 :
    pcp100_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_37 :
    pcp100_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_38 :
    pcp100_odBoxOk 8
      ⟨89, 90, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_39 :
    pcp100_odBoxOk 8
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_40 :
    pcp100_odBoxOk 8
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_41 :
    pcp100_odBoxOk 8
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_42 :
    pcp100_odBoxOk 8
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_43 :
    pcp100_odBoxOk 8
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_44 :
    pcp100_odBoxOk 8
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_45 :
    pcp100_odBoxOk 8
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_46 :
    pcp100_odBoxOk 8
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_47 :
    pcp100_odBoxOk 8
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_48 :
    pcp100_odBoxOk 8
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_49 :
    pcp100_odBoxOk 8
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_50 :
    pcp100_odBoxOk 8
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_51 :
    pcp100_odBoxOk 8
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_52 :
    pcp100_odBoxOk 8
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_53 :
    pcp100_odBoxOk 8
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_54 :
    pcp100_odBoxOk 8
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_55 :
    pcp100_odBoxOk 8
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_56 :
    pcp100_odBoxOk 8
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_57 :
    pcp100_odBoxOk 8
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_58 :
    pcp100_odBoxOk 8
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_59 :
    pcp100_odBoxOk 8
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_60 :
    pcp100_odBoxOk 8
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_61 :
    pcp100_odBoxOk 8
      ⟨112, 113, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_62 :
    pcp100_odBoxOk 8
      ⟨113, 115, 8, 34, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_63 :
    pcp100_odBoxOk 8
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_64 :
    pcp100_odBoxOk 8
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_65 :
    pcp100_odBoxOk 8
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_66 :
    pcp100_odBoxOk 8
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_67 :
    pcp100_odBoxOk 8
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_68 :
    pcp100_odBoxOk 8
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_69 :
    pcp100_odBoxOk 8
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_70 :
    pcp100_odBoxOk 8
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_71 :
    pcp100_odBoxOk 8
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_72 :
    pcp100_odBoxOk 8
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_73 :
    pcp100_odBoxOk 8
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_74 :
    pcp100_odBoxOk 8
      ⟨137, 139, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_75 :
    pcp100_odBoxOk 8
      ⟨139, 141, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_76 :
    pcp100_odBoxOk 8
      ⟨141, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_77 :
    pcp100_odBoxOk 8
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_78 :
    pcp100_odBoxOk 8
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_79 :
    pcp100_odBoxOk 8
      ⟨151, 155, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_80 :
    pcp100_odBoxOk 8
      ⟨155, 159, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_81 :
    pcp100_odBoxOk 8
      ⟨159, 163, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_82 :
    pcp100_odBoxOk 8
      ⟨163, 167, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_83 :
    pcp100_odBoxOk 8
      ⟨167, 171, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_84 :
    pcp100_odBoxOk 8
      ⟨171, 175, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_85 :
    pcp100_odBoxOk 8
      ⟨175, 179, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_86 :
    pcp100_odBoxOk 8
      ⟨179, 183, 8, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_87 :
    pcp100_odBoxOk 8
      ⟨183, 187, 8, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_88 :
    pcp100_odBoxOk 8
      ⟨187, 191, 8, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_89 :
    pcp100_odBoxOk 8
      ⟨191, 199, 8, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_90 :
    pcp100_odBoxOk 8
      ⟨199, 207, 8, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_91 :
    pcp100_odBoxOk 8
      ⟨207, 215, 8, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_92 :
    pcp100_odBoxOk 8
      ⟨215, 223, 8, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_93 :
    pcp100_odBoxOk 8
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_94 :
    pcp100_odBoxOk 8
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_95 :
    pcp100_odBoxOk 8
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_96 :
    pcp100_odBoxOk 8
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_97 :
    pcp100_odBoxOk 8
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_98 :
    pcp100_odBoxOk 8
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_99 :
    pcp100_odBoxOk 8
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_100 :
    pcp100_odBoxOk 8
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_101 :
    pcp100_odBoxOk 8
      ⟨287, 303, 8, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_102 :
    pcp100_odBoxOk 8
      ⟨303, 319, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_103 :
    pcp100_odBoxOk 8
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_104 :
    pcp100_odBoxOk 8
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_105 :
    pcp100_odBoxOk 8
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od8_s0_106 :
    pcp100_odBoxOk 8
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp100_od8_s0_boxes_c0 : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 7, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 8, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 9, 1, false⟩,
   ⟨158, 159, 16, 39, 10, 1, false⟩, ⟨318, 319, 32, 39, 9, 1, false⟩,
   ⟨319, 320, 32, 39, 9, 1, false⟩, ⟨320, 321, 32, 38, 9, 1, false⟩,
   ⟨321, 322, 32, 38, 9, 1, false⟩, ⟨322, 323, 32, 38, 10, 1, false⟩,
   ⟨323, 324, 32, 38, 10, 1, false⟩, ⟨324, 325, 32, 38, 11, 1, false⟩,
   ⟨325, 326, 32, 38, 11, 1, false⟩, ⟨326, 327, 32, 38, 11, 1, false⟩,
   ⟨327, 328, 32, 38, 11, 1, false⟩, ⟨328, 329, 32, 38, 10, 1, false⟩,
   ⟨329, 330, 32, 38, 10, 1, false⟩, ⟨330, 331, 32, 38, 9, 1, false⟩,
   ⟨331, 332, 32, 38, 9, 1, false⟩, ⟨332, 333, 32, 38, 9, 1, false⟩,
   ⟨333, 334, 32, 38, 9, 1, false⟩, ⟨167, 168, 16, 38, 12, 1, false⟩,
   ⟨168, 169, 16, 38, 9, 1, false⟩, ⟨169, 170, 16, 38, 9, 1, false⟩,
   ⟨170, 171, 16, 38, 8, 1, false⟩, ⟨171, 172, 16, 38, 8, 1, false⟩,
   ⟨172, 173, 16, 38, 8, 1, false⟩, ⟨173, 174, 16, 38, 7, 1, false⟩,
   ⟨174, 175, 16, 38, 7, 1, false⟩, ⟨175, 176, 16, 38, 7, 1, false⟩,
   ⟨176, 177, 16, 37, 7, 1, false⟩, ⟨177, 178, 16, 37, 7, 1, false⟩,
   ⟨89, 90, 8, 37, 10, 1, false⟩, ⟨90, 91, 8, 37, 8, 1, false⟩, ⟨91, 92, 8, 37, 8, 1, false⟩,
   ⟨92, 93, 8, 37, 7, 1, false⟩, ⟨93, 94, 8, 37, 7, 1, false⟩, ⟨94, 95, 8, 37, 7, 1, false⟩,
   ⟨95, 96, 8, 37, 7, 1, false⟩, ⟨96, 97, 8, 36, 7, 1, false⟩, ⟨97, 98, 8, 36, 7, 1, false⟩,
   ⟨98, 99, 8, 36, 7, 1, false⟩, ⟨99, 100, 8, 36, 7, 1, false⟩, ⟨100, 101, 8, 36, 7, 1, false⟩,
   ⟨101, 102, 8, 36, 7, 1, false⟩, ⟨102, 103, 8, 36, 7, 1, false⟩, ⟨103, 104, 8, 36, 6, 1, false⟩,
   ⟨104, 105, 8, 35, 6, 1, false⟩, ⟨105, 106, 8, 35, 6, 1, false⟩, ⟨106, 107, 8, 35, 6, 1, false⟩,
   ⟨107, 108, 8, 35, 6, 1, false⟩, ⟨108, 109, 8, 35, 6, 1, false⟩, ⟨109, 110, 8, 35, 6, 1, false⟩,
   ⟨110, 111, 8, 35, 6, 1, false⟩]
def pcp100_od8_s0_boxes_c1 : List OddFastBox :=
  [⟨111, 112, 8, 35, 6, 1, false⟩, ⟨112, 113, 8, 34, 5, 1, false⟩,
   ⟨113, 115, 8, 34, 10, 1, false⟩, ⟨115, 117, 8, 34, 7, 1, false⟩,
   ⟨117, 119, 8, 34, 7, 1, false⟩, ⟨119, 121, 8, 34, 7, 1, false⟩, ⟨121, 123, 8, 33, 7, 1, false⟩,
   ⟨123, 125, 8, 33, 6, 1, false⟩, ⟨125, 127, 8, 33, 6, 1, false⟩, ⟨127, 129, 8, 33, 6, 1, false⟩,
   ⟨129, 131, 8, 32, 5, 1, false⟩, ⟨131, 133, 8, 32, 5, 1, false⟩, ⟨133, 135, 8, 32, 5, 1, false⟩,
   ⟨135, 137, 8, 32, 5, 1, false⟩, ⟨137, 139, 8, 31, 5, 1, false⟩, ⟨139, 141, 8, 31, 5, 1, false⟩,
   ⟨141, 143, 8, 31, 5, 1, false⟩, ⟨143, 147, 8, 31, 7, 1, false⟩, ⟨147, 151, 8, 30, 6, 1, false⟩,
   ⟨151, 155, 8, 30, 6, 1, false⟩, ⟨155, 159, 8, 29, 5, 1, false⟩, ⟨159, 163, 8, 29, 5, 1, false⟩,
   ⟨163, 167, 8, 28, 5, 1, false⟩, ⟨167, 171, 8, 28, 5, 1, false⟩, ⟨171, 175, 8, 27, 5, 1, false⟩,
   ⟨175, 179, 8, 27, 5, 1, false⟩, ⟨179, 183, 8, 26, 5, 1, false⟩, ⟨183, 187, 8, 26, 4, 1, false⟩,
   ⟨187, 191, 8, 25, 4, 1, false⟩, ⟨191, 199, 8, 25, 7, 1, false⟩, ⟨199, 207, 8, 24, 6, 1, false⟩,
   ⟨207, 215, 8, 23, 5, 1, false⟩, ⟨215, 223, 8, 22, 7, 0, false⟩, ⟨223, 231, 8, 21, 5, 0, false⟩,
   ⟨231, 239, 8, 20, 5, 0, false⟩, ⟨239, 247, 8, 19, 5, 0, false⟩, ⟨247, 255, 8, 18, 5, 0, false⟩,
   ⟨255, 263, 8, 17, 5, 0, false⟩, ⟨263, 271, 8, 16, 4, 0, false⟩, ⟨271, 279, 8, 15, 4, 0, false⟩,
   ⟨279, 287, 8, 14, 4, 0, false⟩, ⟨287, 303, 8, 13, 6, 1, false⟩, ⟨303, 319, 8, 11, 6, 0, false⟩,
   ⟨319, 335, 8, 9, 5, 0, false⟩, ⟨335, 351, 8, 7, 5, 0, false⟩, ⟨351, 367, 8, 5, 4, 0, false⟩,
   ⟨367, 384, 8, 3, 3, 0, false⟩]
def pcp100_od8_s0_boxes : List OddFastBox :=
  pcp100_od8_s0_boxes_c0 ++ pcp100_od8_s0_boxes_c1
private theorem pcp100_od8_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 8 48 1 384 8
      111 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 8 48 1 384 8
      72 8 (pcp100_od8_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_59 <|
  hr
private theorem pcp100_od8_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 8 48 1 384 8
      111 8 pcp100_od8_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od8_s0_106 <|
  checkOddSegFast_nil (by decide)
theorem pcp100_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 8 48 1 384 8
      72 8 pcp100_od8_s0_boxes = true :=
  pcp100_od8_s0_ok_s0 <|
  pcp100_od8_s0_ok_last

theorem pcp100_od8_s0 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 8
        72 8 384 8) :=
  pcp100_oddSeg 8 72 8 (by decide) 384 8 (by decide)
    pcp100_od8_s0_boxes rfl pcp100_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
