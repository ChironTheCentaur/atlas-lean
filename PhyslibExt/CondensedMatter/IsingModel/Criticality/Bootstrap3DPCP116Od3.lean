/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP116Core

/-!
# Parent Odd Continuum Chunk 3 for `[509/1000,1021/2000]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp116_od3_s0_0 :
    pcp116_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od3_s0_1 :
    pcp116_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp116_od3_s0_2 :
    pcp116_odBoxOk 3
      ⟨260, 261, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp116_od3_s0_3 :
    pcp116_odBoxOk 3
      ⟨1044, 1045, 256, 50, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp116_od3_s0_4 :
    pcp116_odBoxOk 3
      ⟨2090, 2091, 512, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp116_od3_s0_5 :
    pcp116_odBoxOk 3
      ⟨4182, 4183, 1024, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp116_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 14, 4, true⟩,
   ⟨260, 261, 64, 44, 14, 4, true⟩, ⟨1044, 1045, 256, 50, 14, 4, true⟩,
   ⟨2090, 2091, 512, 50, 16, 4, true⟩, ⟨4182, 4183, 1024, 50, 17, 5, true⟩]
theorem pcp116_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 3 48 1 4183 1024 128 32 pcp116_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp116_od3_s0 :
    OnRect 1018 1021 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 3
        128 32 4183 1024) :=
  pcp116_oddSeg 3 128 32 (by decide) 4183 1024 (by decide)
    pcp116_od3_s0_boxes rfl pcp116_od3_s0_ok

theorem pcp116_od3_s1_0 :
    pcp116_odBoxOk 3
      ⟨4887, 4889, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_1 :
    pcp116_odBoxOk 3
      ⟨4889, 4893, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_2 :
    pcp116_odBoxOk 3
      ⟨4893, 4901, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_3 :
    pcp116_odBoxOk 3
      ⟨4901, 4917, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_4 :
    pcp116_odBoxOk 3
      ⟨4917, 4949, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_5 :
    pcp116_odBoxOk 3
      ⟨4949, 4981, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_6 :
    pcp116_odBoxOk 3
      ⟨4981, 5013, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_7 :
    pcp116_odBoxOk 3
      ⟨5013, 5045, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_8 :
    pcp116_odBoxOk 3
      ⟨5045, 5077, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_9 :
    pcp116_odBoxOk 3
      ⟨5077, 5141, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_10 :
    pcp116_odBoxOk 3
      ⟨5141, 5205, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_11 :
    pcp116_odBoxOk 3
      ⟨5205, 5269, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_12 :
    pcp116_odBoxOk 3
      ⟨5269, 5333, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_13 :
    pcp116_odBoxOk 3
      ⟨5333, 5397, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_14 :
    pcp116_odBoxOk 3
      ⟨5397, 5461, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_15 :
    pcp116_odBoxOk 3
      ⟨5461, 5525, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_16 :
    pcp116_odBoxOk 3
      ⟨5525, 5589, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_17 :
    pcp116_odBoxOk 3
      ⟨5589, 5653, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_18 :
    pcp116_odBoxOk 3
      ⟨5653, 5781, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_19 :
    pcp116_odBoxOk 3
      ⟨5781, 5909, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_20 :
    pcp116_odBoxOk 3
      ⟨5909, 6037, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_21 :
    pcp116_odBoxOk 3
      ⟨6037, 6165, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_22 :
    pcp116_odBoxOk 3
      ⟨6165, 6293, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_23 :
    pcp116_odBoxOk 3
      ⟨6293, 6421, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_24 :
    pcp116_odBoxOk 3
      ⟨6421, 6549, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_25 :
    pcp116_odBoxOk 3
      ⟨6549, 6677, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_26 :
    pcp116_odBoxOk 3
      ⟨6677, 6805, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_27 :
    pcp116_odBoxOk 3
      ⟨6805, 6933, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_28 :
    pcp116_odBoxOk 3
      ⟨6933, 7061, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_29 :
    pcp116_odBoxOk 3
      ⟨7061, 7189, 1024, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_30 :
    pcp116_odBoxOk 3
      ⟨7189, 7445, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_31 :
    pcp116_odBoxOk 3
      ⟨7445, 7701, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_32 :
    pcp116_odBoxOk 3
      ⟨7701, 7957, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_33 :
    pcp116_odBoxOk 3
      ⟨7957, 8213, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_34 :
    pcp116_odBoxOk 3
      ⟨8213, 8469, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_35 :
    pcp116_odBoxOk 3
      ⟨8469, 8725, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_36 :
    pcp116_odBoxOk 3
      ⟨8725, 8981, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_37 :
    pcp116_odBoxOk 3
      ⟨8981, 9237, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_38 :
    pcp116_odBoxOk 3
      ⟨9237, 9493, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_39 :
    pcp116_odBoxOk 3
      ⟨9493, 9749, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_40 :
    pcp116_odBoxOk 3
      ⟨9749, 10005, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_41 :
    pcp116_odBoxOk 3
      ⟨10005, 10261, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_42 :
    pcp116_odBoxOk 3
      ⟨10261, 10773, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_43 :
    pcp116_odBoxOk 3
      ⟨10773, 11285, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_44 :
    pcp116_odBoxOk 3
      ⟨11285, 11797, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_45 :
    pcp116_odBoxOk 3
      ⟨11797, 12309, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_46 :
    pcp116_odBoxOk 3
      ⟨12309, 12821, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_47 :
    pcp116_odBoxOk 3
      ⟨12821, 13333, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_48 :
    pcp116_odBoxOk 3
      ⟨13333, 13845, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_49 :
    pcp116_odBoxOk 3
      ⟨13845, 14357, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_50 :
    pcp116_odBoxOk 3
      ⟨14357, 14869, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_51 :
    pcp116_odBoxOk 3
      ⟨14869, 15381, 1024, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_52 :
    pcp116_odBoxOk 3
      ⟨15381, 15893, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_53 :
    pcp116_odBoxOk 3
      ⟨15893, 16405, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_54 :
    pcp116_odBoxOk 3
      ⟨16405, 17429, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_55 :
    pcp116_odBoxOk 3
      ⟨17429, 18453, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_56 :
    pcp116_odBoxOk 3
      ⟨18453, 19477, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_57 :
    pcp116_odBoxOk 3
      ⟨19477, 20501, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_58 :
    pcp116_odBoxOk 3
      ⟨20501, 21525, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_59 :
    pcp116_odBoxOk 3
      ⟨21525, 22549, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_60 :
    pcp116_odBoxOk 3
      ⟨22549, 23573, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_61 :
    pcp116_odBoxOk 3
      ⟨23573, 24597, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_62 :
    pcp116_odBoxOk 3
      ⟨24597, 25621, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_63 :
    pcp116_odBoxOk 3
      ⟨25621, 26645, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_64 :
    pcp116_odBoxOk 3
      ⟨26645, 27669, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_65 :
    pcp116_odBoxOk 3
      ⟨27669, 28693, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_66 :
    pcp116_odBoxOk 3
      ⟨28693, 30741, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_67 :
    pcp116_odBoxOk 3
      ⟨30741, 32789, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_68 :
    pcp116_odBoxOk 3
      ⟨32789, 34837, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_69 :
    pcp116_odBoxOk 3
      ⟨34837, 36885, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_70 :
    pcp116_odBoxOk 3
      ⟨36885, 38933, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_71 :
    pcp116_odBoxOk 3
      ⟨38933, 40981, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_72 :
    pcp116_odBoxOk 3
      ⟨40981, 43029, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_73 :
    pcp116_odBoxOk 3
      ⟨43029, 45077, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_74 :
    pcp116_odBoxOk 3
      ⟨90154, 94229, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od3_s1_75 :
    pcp116_odBoxOk 3
      ⟨94229, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp116_od3_s1_boxes : List OddFastBox :=
  [⟨4887, 4889, 1024, 50, 14, 1, false⟩, ⟨4889, 4893, 1024, 50, 13, 1, false⟩,
   ⟨4893, 4901, 1024, 44, 13, 1, false⟩, ⟨4901, 4917, 1024, 44, 13, 1, false⟩,
   ⟨4917, 4949, 1024, 44, 16, 1, false⟩, ⟨4949, 4981, 1024, 44, 12, 1, false⟩,
   ⟨4981, 5013, 1024, 44, 11, 1, false⟩, ⟨5013, 5045, 1024, 44, 11, 1, false⟩,
   ⟨5045, 5077, 1024, 44, 10, 1, false⟩, ⟨5077, 5141, 1024, 44, 13, 1, false⟩,
   ⟨5141, 5205, 1024, 43, 11, 1, false⟩, ⟨5205, 5269, 1024, 43, 10, 1, false⟩,
   ⟨5269, 5333, 1024, 43, 10, 1, false⟩, ⟨5333, 5397, 1024, 43, 9, 1, false⟩,
   ⟨5397, 5461, 1024, 43, 9, 1, false⟩, ⟨5461, 5525, 1024, 43, 9, 1, false⟩,
   ⟨5525, 5589, 1024, 43, 9, 1, false⟩, ⟨5589, 5653, 1024, 43, 8, 1, false⟩,
   ⟨5653, 5781, 1024, 43, 11, 1, false⟩, ⟨5781, 5909, 1024, 43, 9, 1, false⟩,
   ⟨5909, 6037, 1024, 43, 9, 1, false⟩, ⟨6037, 6165, 1024, 43, 8, 1, false⟩,
   ⟨6165, 6293, 1024, 42, 8, 1, false⟩, ⟨6293, 6421, 1024, 42, 8, 1, false⟩,
   ⟨6421, 6549, 1024, 42, 7, 1, false⟩, ⟨6549, 6677, 1024, 42, 7, 1, false⟩,
   ⟨6677, 6805, 1024, 42, 7, 1, false⟩, ⟨6805, 6933, 1024, 42, 7, 1, false⟩,
   ⟨6933, 7061, 1024, 42, 7, 1, false⟩, ⟨7061, 7189, 1024, 42, 6, 1, false⟩,
   ⟨7189, 7445, 1024, 41, 9, 1, false⟩, ⟨7445, 7701, 1024, 41, 8, 1, false⟩,
   ⟨7701, 7957, 1024, 41, 7, 1, false⟩, ⟨7957, 8213, 1024, 41, 7, 1, false⟩,
   ⟨8213, 8469, 1024, 40, 6, 1, false⟩, ⟨8469, 8725, 1024, 40, 6, 1, false⟩,
   ⟨8725, 8981, 1024, 40, 6, 1, false⟩, ⟨8981, 9237, 1024, 40, 6, 1, false⟩,
   ⟨9237, 9493, 1024, 39, 5, 1, false⟩, ⟨9493, 9749, 1024, 39, 5, 1, false⟩,
   ⟨9749, 10005, 1024, 39, 5, 1, false⟩, ⟨10005, 10261, 1024, 39, 5, 1, false⟩,
   ⟨10261, 10773, 1024, 38, 8, 1, false⟩, ⟨10773, 11285, 1024, 38, 7, 1, false⟩,
   ⟨11285, 11797, 1024, 37, 6, 1, false⟩, ⟨11797, 12309, 1024, 37, 5, 1, false⟩,
   ⟨12309, 12821, 1024, 36, 5, 1, false⟩, ⟨12821, 13333, 1024, 36, 5, 1, false⟩,
   ⟨13333, 13845, 1024, 35, 5, 1, false⟩, ⟨13845, 14357, 1024, 35, 5, 1, false⟩,
   ⟨14357, 14869, 1024, 34, 5, 1, false⟩, ⟨14869, 15381, 1024, 34, 4, 1, false⟩,
   ⟨15381, 15893, 1024, 33, 6, 0, false⟩, ⟨15893, 16405, 1024, 33, 5, 0, false⟩,
   ⟨16405, 17429, 1024, 32, 7, 1, false⟩, ⟨17429, 18453, 1024, 31, 6, 1, false⟩,
   ⟨18453, 19477, 1024, 30, 8, 0, false⟩, ⟨19477, 20501, 1024, 29, 6, 0, false⟩,
   ⟨20501, 21525, 1024, 28, 5, 0, false⟩, ⟨21525, 22549, 1024, 27, 5, 0, false⟩,
   ⟨22549, 23573, 1024, 26, 5, 0, false⟩, ⟨23573, 24597, 1024, 25, 4, 0, false⟩,
   ⟨24597, 25621, 1024, 24, 4, 0, false⟩, ⟨25621, 26645, 1024, 23, 4, 0, false⟩,
   ⟨26645, 27669, 1024, 22, 4, 0, false⟩, ⟨27669, 28693, 1024, 21, 4, 0, false⟩,
   ⟨28693, 30741, 1024, 20, 7, 0, false⟩, ⟨30741, 32789, 1024, 18, 5, 0, false⟩,
   ⟨32789, 34837, 1024, 16, 5, 0, false⟩, ⟨34837, 36885, 1024, 14, 5, 0, false⟩,
   ⟨36885, 38933, 1024, 12, 4, 0, false⟩, ⟨38933, 40981, 1024, 10, 4, 0, false⟩,
   ⟨40981, 43029, 1024, 8, 4, 0, false⟩, ⟨43029, 45077, 1024, 6, 4, 0, false⟩,
   ⟨90154, 94229, 2048, 4, 3, 0, false⟩, ⟨94229, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp116_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 3 48 1 98304 2048 4887 1024 pcp116_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od3_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp116_od3_s1 :
    OnRect 1018 1021 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 3
        4887 1024 98304 2048) :=
  pcp116_oddSeg 3 4887 1024 (by decide) 98304 2048 (by decide)
    pcp116_od3_s1_boxes rfl pcp116_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
