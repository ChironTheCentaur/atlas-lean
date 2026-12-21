/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP118Core

/-!
# Parent Odd Continuum Chunk 4 for `[409/800,64/125]x[1063/800,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp118_od4_s0_0 :
    pcp118_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_1 :
    pcp118_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_2 :
    pcp118_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_3 :
    pcp118_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_4 :
    pcp118_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_5 :
    pcp118_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_6 :
    pcp118_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_7 :
    pcp118_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_8 :
    pcp118_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_9 :
    pcp118_odBoxOk 4
      ⟨93, 94, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_10 :
    pcp118_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_11 :
    pcp118_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_12 :
    pcp118_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_13 :
    pcp118_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_14 :
    pcp118_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_15 :
    pcp118_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_16 :
    pcp118_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_17 :
    pcp118_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_18 :
    pcp118_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_19 :
    pcp118_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_20 :
    pcp118_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_21 :
    pcp118_odBoxOk 4
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_22 :
    pcp118_odBoxOk 4
      ⟨196, 197, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_23 :
    pcp118_odBoxOk 4
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_24 :
    pcp118_odBoxOk 4
      ⟨198, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_25 :
    pcp118_odBoxOk 4
      ⟨199, 200, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_26 :
    pcp118_odBoxOk 4
      ⟨100, 101, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_27 :
    pcp118_odBoxOk 4
      ⟨101, 102, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_28 :
    pcp118_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_29 :
    pcp118_odBoxOk 4
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_30 :
    pcp118_odBoxOk 4
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_31 :
    pcp118_odBoxOk 4
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_32 :
    pcp118_odBoxOk 4
      ⟨53, 54, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_33 :
    pcp118_odBoxOk 4
      ⟨54, 55, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_34 :
    pcp118_odBoxOk 4
      ⟨55, 56, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_35 :
    pcp118_odBoxOk 4
      ⟨56, 57, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_36 :
    pcp118_odBoxOk 4
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_37 :
    pcp118_odBoxOk 4
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_38 :
    pcp118_odBoxOk 4
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_39 :
    pcp118_odBoxOk 4
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_40 :
    pcp118_odBoxOk 4
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_41 :
    pcp118_odBoxOk 4
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_42 :
    pcp118_odBoxOk 4
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_43 :
    pcp118_odBoxOk 4
      ⟨64, 65, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_44 :
    pcp118_odBoxOk 4
      ⟨65, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_45 :
    pcp118_odBoxOk 4
      ⟨67, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_46 :
    pcp118_odBoxOk 4
      ⟨69, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_47 :
    pcp118_odBoxOk 4
      ⟨71, 73, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_48 :
    pcp118_odBoxOk 4
      ⟨73, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_49 :
    pcp118_odBoxOk 4
      ⟨75, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_50 :
    pcp118_odBoxOk 4
      ⟨77, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_51 :
    pcp118_odBoxOk 4
      ⟨79, 81, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_52 :
    pcp118_odBoxOk 4
      ⟨81, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_53 :
    pcp118_odBoxOk 4
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_54 :
    pcp118_odBoxOk 4
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_55 :
    pcp118_odBoxOk 4
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_56 :
    pcp118_odBoxOk 4
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_57 :
    pcp118_odBoxOk 4
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_58 :
    pcp118_odBoxOk 4
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_59 :
    pcp118_odBoxOk 4
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_60 :
    pcp118_odBoxOk 4
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_61 :
    pcp118_odBoxOk 4
      ⟨99, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_62 :
    pcp118_odBoxOk 4
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_63 :
    pcp118_odBoxOk 4
      ⟨103, 105, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_64 :
    pcp118_odBoxOk 4
      ⟨105, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_65 :
    pcp118_odBoxOk 4
      ⟨107, 111, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_66 :
    pcp118_odBoxOk 4
      ⟨111, 115, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_67 :
    pcp118_odBoxOk 4
      ⟨115, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_68 :
    pcp118_odBoxOk 4
      ⟨119, 123, 8, 34, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_69 :
    pcp118_odBoxOk 4
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_70 :
    pcp118_odBoxOk 4
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_71 :
    pcp118_odBoxOk 4
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_72 :
    pcp118_odBoxOk 4
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_73 :
    pcp118_odBoxOk 4
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_74 :
    pcp118_odBoxOk 4
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_75 :
    pcp118_odBoxOk 4
      ⟨147, 155, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_76 :
    pcp118_odBoxOk 4
      ⟨155, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_77 :
    pcp118_odBoxOk 4
      ⟨163, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_78 :
    pcp118_odBoxOk 4
      ⟨171, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_79 :
    pcp118_odBoxOk 4
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_80 :
    pcp118_odBoxOk 4
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_81 :
    pcp118_odBoxOk 4
      ⟨195, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_82 :
    pcp118_odBoxOk 4
      ⟨203, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_83 :
    pcp118_odBoxOk 4
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_84 :
    pcp118_odBoxOk 4
      ⟨219, 235, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_85 :
    pcp118_odBoxOk 4
      ⟨235, 251, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_86 :
    pcp118_odBoxOk 4
      ⟨251, 267, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_87 :
    pcp118_odBoxOk 4
      ⟨267, 283, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_88 :
    pcp118_odBoxOk 4
      ⟨283, 299, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_89 :
    pcp118_odBoxOk 4
      ⟨299, 315, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_90 :
    pcp118_odBoxOk 4
      ⟨315, 331, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_91 :
    pcp118_odBoxOk 4
      ⟨331, 347, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_92 :
    pcp118_odBoxOk 4
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od4_s0_93 :
    pcp118_odBoxOk 4
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp118_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 9, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 9, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 10, 1, false⟩,
   ⟨93, 94, 16, 43, 12, 1, false⟩, ⟨188, 189, 32, 43, 10, 1, false⟩,
   ⟨189, 190, 32, 43, 10, 1, false⟩, ⟨190, 191, 32, 43, 11, 1, false⟩,
   ⟨191, 192, 32, 43, 12, 1, false⟩, ⟨384, 385, 64, 42, 11, 1, false⟩,
   ⟨385, 386, 64, 42, 12, 1, false⟩, ⟨386, 387, 64, 42, 12, 1, false⟩,
   ⟨387, 388, 64, 42, 13, 1, false⟩, ⟨388, 389, 64, 42, 14, 1, false⟩,
   ⟨389, 390, 64, 42, 13, 1, false⟩, ⟨390, 391, 64, 42, 12, 1, false⟩,
   ⟨391, 392, 64, 42, 12, 1, false⟩, ⟨196, 197, 32, 42, 14, 1, false⟩,
   ⟨197, 198, 32, 42, 11, 1, false⟩, ⟨198, 199, 32, 42, 10, 1, false⟩,
   ⟨199, 200, 32, 42, 10, 1, false⟩, ⟨100, 101, 16, 42, 12, 1, false⟩,
   ⟨101, 102, 16, 42, 10, 1, false⟩, ⟨102, 103, 16, 42, 9, 1, false⟩,
   ⟨103, 104, 16, 42, 9, 1, false⟩, ⟨104, 105, 16, 42, 8, 1, false⟩,
   ⟨105, 106, 16, 42, 8, 1, false⟩, ⟨53, 54, 8, 42, 10, 1, false⟩, ⟨54, 55, 8, 42, 9, 1, false⟩,
   ⟨55, 56, 8, 42, 8, 1, false⟩, ⟨56, 57, 8, 41, 8, 1, false⟩, ⟨57, 58, 8, 41, 7, 1, false⟩,
   ⟨58, 59, 8, 41, 7, 1, false⟩, ⟨59, 60, 8, 41, 7, 1, false⟩, ⟨60, 61, 8, 41, 7, 1, false⟩,
   ⟨61, 62, 8, 41, 7, 1, false⟩, ⟨62, 63, 8, 41, 7, 1, false⟩, ⟨63, 64, 8, 41, 7, 1, false⟩,
   ⟨64, 65, 8, 40, 6, 1, false⟩, ⟨65, 67, 8, 40, 9, 1, false⟩, ⟨67, 69, 8, 40, 8, 1, false⟩,
   ⟨69, 71, 8, 40, 8, 1, false⟩, ⟨71, 73, 8, 40, 7, 1, false⟩, ⟨73, 75, 8, 39, 7, 1, false⟩,
   ⟨75, 77, 8, 39, 7, 1, false⟩, ⟨77, 79, 8, 39, 7, 1, false⟩, ⟨79, 81, 8, 39, 7, 1, false⟩,
   ⟨81, 83, 8, 38, 7, 1, false⟩, ⟨83, 85, 8, 38, 7, 1, false⟩, ⟨85, 87, 8, 38, 7, 1, false⟩,
   ⟨87, 89, 8, 38, 6, 1, false⟩, ⟨89, 91, 8, 37, 6, 1, false⟩, ⟨91, 93, 8, 37, 6, 1, false⟩,
   ⟨93, 95, 8, 37, 6, 1, false⟩, ⟨95, 97, 8, 37, 6, 1, false⟩]
def pcp118_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨97, 99, 8, 36, 6, 1, false⟩, ⟨99, 101, 8, 36, 5, 1, false⟩, ⟨101, 103, 8, 36, 5, 1, false⟩,
   ⟨103, 105, 8, 36, 5, 1, false⟩, ⟨105, 107, 8, 35, 5, 1, false⟩, ⟨107, 111, 8, 35, 9, 1, false⟩,
   ⟨111, 115, 8, 35, 7, 1, false⟩, ⟨115, 119, 8, 34, 6, 1, false⟩, ⟨119, 123, 8, 34, 9, 0, false⟩,
   ⟨123, 127, 8, 33, 6, 0, false⟩, ⟨127, 131, 8, 33, 5, 0, false⟩, ⟨131, 135, 8, 32, 5, 0, false⟩,
   ⟨135, 139, 8, 32, 5, 0, false⟩, ⟨139, 143, 8, 31, 5, 0, false⟩, ⟨143, 147, 8, 31, 5, 0, false⟩,
   ⟨147, 155, 8, 30, 7, 1, false⟩, ⟨155, 163, 8, 29, 6, 0, false⟩, ⟨163, 171, 8, 28, 5, 0, false⟩,
   ⟨171, 179, 8, 27, 5, 0, false⟩, ⟨179, 187, 8, 26, 5, 0, false⟩, ⟨187, 195, 8, 25, 4, 0, false⟩,
   ⟨195, 203, 8, 24, 4, 0, false⟩, ⟨203, 211, 8, 23, 4, 0, false⟩, ⟨211, 219, 8, 22, 4, 0, false⟩,
   ⟨219, 235, 8, 21, 7, 0, false⟩, ⟨235, 251, 8, 19, 5, 0, false⟩, ⟨251, 267, 8, 17, 5, 0, false⟩,
   ⟨267, 283, 8, 15, 5, 0, false⟩, ⟨283, 299, 8, 13, 5, 0, false⟩, ⟨299, 315, 8, 11, 4, 0, false⟩,
   ⟨315, 331, 8, 9, 4, 0, false⟩, ⟨331, 347, 8, 7, 4, 0, false⟩, ⟨347, 363, 8, 5, 4, 0, false⟩,
   ⟨363, 384, 8, 3, 3, 0, false⟩]
def pcp118_od4_s0_boxes : List OddFastBox :=
  pcp118_od4_s0_boxes_c0 ++ pcp118_od4_s0_boxes_c1
private theorem pcp118_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 4 48 1 384 8
      97 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 4 48 1 384 8
      40 8 (pcp118_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_59 <|
  hr
private theorem pcp118_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 4 48 1 384 8
      97 8 pcp118_od4_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od4_s0_93 <|
  checkOddSegFast_nil (by decide)
theorem pcp118_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 4 48 1 384 8
      40 8 pcp118_od4_s0_boxes = true :=
  pcp118_od4_s0_ok_s0 <|
  pcp118_od4_s0_ok_last

theorem pcp118_od4_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 4
        40 8 384 8) :=
  pcp118_oddSeg 4 40 8 (by decide) 384 8 (by decide)
    pcp118_od4_s0_boxes rfl pcp118_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
