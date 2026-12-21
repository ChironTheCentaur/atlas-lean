/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP094Core

/-!
# Parent Odd Continuum Chunk 3 for `[1021/2000,64/125]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp094_od3_s0_0 :
    pcp094_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp094_od3_s0_1 :
    pcp094_odBoxOk 3
      ⟨258, 259, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od3_s0_2 :
    pcp094_odBoxOk 3
      ⟨259, 260, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp094_od3_s0_3 :
    pcp094_odBoxOk 3
      ⟨1040, 1041, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp094_od3_s0_4 :
    pcp094_odBoxOk 3
      ⟨4164, 4165, 1024, 50, 16, 4, true⟩ = true := by
  decide +kernel
def pcp094_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 4, true⟩, ⟨258, 259, 64, 44, 15, 1, true⟩,
   ⟨259, 260, 64, 44, 14, 4, true⟩, ⟨1040, 1041, 256, 50, 15, 4, true⟩,
   ⟨4164, 4165, 1024, 50, 16, 4, true⟩]
theorem pcp094_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 3 48 1 4165 1024 128 32 pcp094_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp094_od3_s0 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 3
        128 32 4165 1024) :=
  pcp094_oddSeg 3 128 32 (by decide) 4165 1024 (by decide)
    pcp094_od3_s0_boxes rfl pcp094_od3_s0_ok

theorem pcp094_od3_s1_0 :
    pcp094_odBoxOk 3
      ⟨4917, 4919, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_1 :
    pcp094_odBoxOk 3
      ⟨4919, 4923, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_2 :
    pcp094_odBoxOk 3
      ⟨4923, 4931, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_3 :
    pcp094_odBoxOk 3
      ⟨4931, 4947, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_4 :
    pcp094_odBoxOk 3
      ⟨4947, 4979, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_5 :
    pcp094_odBoxOk 3
      ⟨4979, 5011, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_6 :
    pcp094_odBoxOk 3
      ⟨5011, 5043, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_7 :
    pcp094_odBoxOk 3
      ⟨5043, 5075, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_8 :
    pcp094_odBoxOk 3
      ⟨5075, 5107, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_9 :
    pcp094_odBoxOk 3
      ⟨5107, 5171, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_10 :
    pcp094_odBoxOk 3
      ⟨5171, 5235, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_11 :
    pcp094_odBoxOk 3
      ⟨5235, 5299, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_12 :
    pcp094_odBoxOk 3
      ⟨5299, 5363, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_13 :
    pcp094_odBoxOk 3
      ⟨5363, 5427, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_14 :
    pcp094_odBoxOk 3
      ⟨5427, 5491, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_15 :
    pcp094_odBoxOk 3
      ⟨5491, 5555, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_16 :
    pcp094_odBoxOk 3
      ⟨5555, 5619, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_17 :
    pcp094_odBoxOk 3
      ⟨5619, 5683, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_18 :
    pcp094_odBoxOk 3
      ⟨5683, 5811, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_19 :
    pcp094_odBoxOk 3
      ⟨5811, 5939, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_20 :
    pcp094_odBoxOk 3
      ⟨5939, 6067, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_21 :
    pcp094_odBoxOk 3
      ⟨6067, 6195, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_22 :
    pcp094_odBoxOk 3
      ⟨6195, 6323, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_23 :
    pcp094_odBoxOk 3
      ⟨6323, 6451, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_24 :
    pcp094_odBoxOk 3
      ⟨6451, 6579, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_25 :
    pcp094_odBoxOk 3
      ⟨6579, 6707, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_26 :
    pcp094_odBoxOk 3
      ⟨6707, 6835, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_27 :
    pcp094_odBoxOk 3
      ⟨6835, 6963, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_28 :
    pcp094_odBoxOk 3
      ⟨6963, 7091, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_29 :
    pcp094_odBoxOk 3
      ⟨7091, 7219, 1024, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_30 :
    pcp094_odBoxOk 3
      ⟨7219, 7475, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_31 :
    pcp094_odBoxOk 3
      ⟨7475, 7731, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_32 :
    pcp094_odBoxOk 3
      ⟨7731, 7987, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_33 :
    pcp094_odBoxOk 3
      ⟨7987, 8243, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_34 :
    pcp094_odBoxOk 3
      ⟨8243, 8499, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_35 :
    pcp094_odBoxOk 3
      ⟨8499, 8755, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_36 :
    pcp094_odBoxOk 3
      ⟨8755, 9011, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_37 :
    pcp094_odBoxOk 3
      ⟨9011, 9267, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_38 :
    pcp094_odBoxOk 3
      ⟨9267, 9523, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_39 :
    pcp094_odBoxOk 3
      ⟨9523, 9779, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_40 :
    pcp094_odBoxOk 3
      ⟨9779, 10035, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_41 :
    pcp094_odBoxOk 3
      ⟨10035, 10291, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_42 :
    pcp094_odBoxOk 3
      ⟨10291, 10803, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_43 :
    pcp094_odBoxOk 3
      ⟨10803, 11315, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_44 :
    pcp094_odBoxOk 3
      ⟨11315, 11827, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_45 :
    pcp094_odBoxOk 3
      ⟨11827, 12339, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_46 :
    pcp094_odBoxOk 3
      ⟨12339, 12851, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_47 :
    pcp094_odBoxOk 3
      ⟨12851, 13363, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_48 :
    pcp094_odBoxOk 3
      ⟨13363, 13875, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_49 :
    pcp094_odBoxOk 3
      ⟨13875, 14387, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_50 :
    pcp094_odBoxOk 3
      ⟨14387, 14899, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_51 :
    pcp094_odBoxOk 3
      ⟨14899, 15411, 1024, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_52 :
    pcp094_odBoxOk 3
      ⟨15411, 15923, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_53 :
    pcp094_odBoxOk 3
      ⟨15923, 16435, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_54 :
    pcp094_odBoxOk 3
      ⟨16435, 17459, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_55 :
    pcp094_odBoxOk 3
      ⟨17459, 18483, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_56 :
    pcp094_odBoxOk 3
      ⟨18483, 19507, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_57 :
    pcp094_odBoxOk 3
      ⟨19507, 20531, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_58 :
    pcp094_odBoxOk 3
      ⟨20531, 21555, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_59 :
    pcp094_odBoxOk 3
      ⟨21555, 22579, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_60 :
    pcp094_odBoxOk 3
      ⟨22579, 23603, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_61 :
    pcp094_odBoxOk 3
      ⟨23603, 24627, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_62 :
    pcp094_odBoxOk 3
      ⟨24627, 25651, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_63 :
    pcp094_odBoxOk 3
      ⟨25651, 26675, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_64 :
    pcp094_odBoxOk 3
      ⟨26675, 27699, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_65 :
    pcp094_odBoxOk 3
      ⟨27699, 28723, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_66 :
    pcp094_odBoxOk 3
      ⟨28723, 30771, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_67 :
    pcp094_odBoxOk 3
      ⟨30771, 32819, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_68 :
    pcp094_odBoxOk 3
      ⟨32819, 34867, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_69 :
    pcp094_odBoxOk 3
      ⟨34867, 36915, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_70 :
    pcp094_odBoxOk 3
      ⟨36915, 38963, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_71 :
    pcp094_odBoxOk 3
      ⟨38963, 41011, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_72 :
    pcp094_odBoxOk 3
      ⟨41011, 43059, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_73 :
    pcp094_odBoxOk 3
      ⟨43059, 45107, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_74 :
    pcp094_odBoxOk 3
      ⟨90214, 94259, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od3_s1_75 :
    pcp094_odBoxOk 3
      ⟨94259, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp094_od3_s1_boxes : List OddFastBox :=
  [⟨4917, 4919, 1024, 50, 13, 1, false⟩, ⟨4919, 4923, 1024, 50, 13, 1, false⟩,
   ⟨4923, 4931, 1024, 44, 12, 1, false⟩, ⟨4931, 4947, 1024, 44, 12, 1, false⟩,
   ⟨4947, 4979, 1024, 44, 13, 1, false⟩, ⟨4979, 5011, 1024, 44, 11, 1, false⟩,
   ⟨5011, 5043, 1024, 44, 11, 1, false⟩, ⟨5043, 5075, 1024, 44, 11, 1, false⟩,
   ⟨5075, 5107, 1024, 44, 10, 1, false⟩, ⟨5107, 5171, 1024, 44, 12, 1, false⟩,
   ⟨5171, 5235, 1024, 43, 11, 1, false⟩, ⟨5235, 5299, 1024, 43, 10, 1, false⟩,
   ⟨5299, 5363, 1024, 43, 10, 1, false⟩, ⟨5363, 5427, 1024, 43, 9, 1, false⟩,
   ⟨5427, 5491, 1024, 43, 9, 1, false⟩, ⟨5491, 5555, 1024, 43, 9, 1, false⟩,
   ⟨5555, 5619, 1024, 43, 9, 1, false⟩, ⟨5619, 5683, 1024, 43, 8, 1, false⟩,
   ⟨5683, 5811, 1024, 43, 11, 1, false⟩, ⟨5811, 5939, 1024, 43, 9, 1, false⟩,
   ⟨5939, 6067, 1024, 43, 9, 1, false⟩, ⟨6067, 6195, 1024, 43, 8, 1, false⟩,
   ⟨6195, 6323, 1024, 42, 8, 1, false⟩, ⟨6323, 6451, 1024, 42, 8, 1, false⟩,
   ⟨6451, 6579, 1024, 42, 7, 1, false⟩, ⟨6579, 6707, 1024, 42, 7, 1, false⟩,
   ⟨6707, 6835, 1024, 42, 7, 1, false⟩, ⟨6835, 6963, 1024, 42, 7, 1, false⟩,
   ⟨6963, 7091, 1024, 42, 7, 1, false⟩, ⟨7091, 7219, 1024, 42, 6, 1, false⟩,
   ⟨7219, 7475, 1024, 41, 9, 1, false⟩, ⟨7475, 7731, 1024, 41, 7, 1, false⟩,
   ⟨7731, 7987, 1024, 41, 7, 1, false⟩, ⟨7987, 8243, 1024, 41, 7, 1, false⟩,
   ⟨8243, 8499, 1024, 40, 6, 1, false⟩, ⟨8499, 8755, 1024, 40, 6, 1, false⟩,
   ⟨8755, 9011, 1024, 40, 6, 1, false⟩, ⟨9011, 9267, 1024, 40, 5, 1, false⟩,
   ⟨9267, 9523, 1024, 39, 5, 1, false⟩, ⟨9523, 9779, 1024, 39, 5, 1, false⟩,
   ⟨9779, 10035, 1024, 39, 5, 1, false⟩, ⟨10035, 10291, 1024, 39, 5, 1, false⟩,
   ⟨10291, 10803, 1024, 38, 8, 1, false⟩, ⟨10803, 11315, 1024, 38, 7, 1, false⟩,
   ⟨11315, 11827, 1024, 37, 6, 1, false⟩, ⟨11827, 12339, 1024, 37, 5, 1, false⟩,
   ⟨12339, 12851, 1024, 36, 5, 1, false⟩, ⟨12851, 13363, 1024, 36, 5, 1, false⟩,
   ⟨13363, 13875, 1024, 35, 5, 1, false⟩, ⟨13875, 14387, 1024, 35, 5, 1, false⟩,
   ⟨14387, 14899, 1024, 34, 5, 1, false⟩, ⟨14899, 15411, 1024, 34, 4, 1, false⟩,
   ⟨15411, 15923, 1024, 33, 5, 0, false⟩, ⟨15923, 16435, 1024, 33, 5, 0, false⟩,
   ⟨16435, 17459, 1024, 32, 7, 1, false⟩, ⟨17459, 18483, 1024, 31, 6, 1, false⟩,
   ⟨18483, 19507, 1024, 30, 8, 0, false⟩, ⟨19507, 20531, 1024, 29, 6, 0, false⟩,
   ⟨20531, 21555, 1024, 28, 5, 0, false⟩, ⟨21555, 22579, 1024, 27, 5, 0, false⟩,
   ⟨22579, 23603, 1024, 26, 5, 0, false⟩, ⟨23603, 24627, 1024, 25, 4, 0, false⟩,
   ⟨24627, 25651, 1024, 24, 4, 0, false⟩, ⟨25651, 26675, 1024, 23, 4, 0, false⟩,
   ⟨26675, 27699, 1024, 22, 4, 0, false⟩, ⟨27699, 28723, 1024, 21, 4, 0, false⟩,
   ⟨28723, 30771, 1024, 20, 7, 0, false⟩, ⟨30771, 32819, 1024, 18, 5, 0, false⟩,
   ⟨32819, 34867, 1024, 16, 5, 0, false⟩, ⟨34867, 36915, 1024, 14, 5, 0, false⟩,
   ⟨36915, 38963, 1024, 12, 4, 0, false⟩, ⟨38963, 41011, 1024, 10, 4, 0, false⟩,
   ⟨41011, 43059, 1024, 8, 4, 0, false⟩, ⟨43059, 45107, 1024, 6, 4, 0, false⟩,
   ⟨90214, 94259, 2048, 4, 3, 0, false⟩, ⟨94259, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp094_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 3 48 1 98304 2048 4917 1024 pcp094_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od3_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp094_od3_s1 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 3
        4917 1024 98304 2048) :=
  pcp094_oddSeg 3 4917 1024 (by decide) 98304 2048 (by decide)
    pcp094_od3_s1_boxes rfl pcp094_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
