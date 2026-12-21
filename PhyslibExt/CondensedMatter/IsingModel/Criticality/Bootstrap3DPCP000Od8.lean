/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od8_s0_0 :
    pcp000_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_1 :
    pcp000_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_2 :
    pcp000_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_3 :
    pcp000_odBoxOk 8
      ⟨75, 76, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_4 :
    pcp000_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_5 :
    pcp000_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_6 :
    pcp000_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_7 :
    pcp000_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_8 :
    pcp000_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_9 :
    pcp000_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_10 :
    pcp000_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_11 :
    pcp000_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_12 :
    pcp000_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_13 :
    pcp000_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_14 :
    pcp000_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_15 :
    pcp000_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_16 :
    pcp000_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_17 :
    pcp000_odBoxOk 8
      ⟨646, 647, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_18 :
    pcp000_odBoxOk 8
      ⟨1294, 1295, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_19 :
    pcp000_odBoxOk 8
      ⟨2590, 2591, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_20 :
    pcp000_odBoxOk 8
      ⟨2591, 2592, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s0_21 :
    pcp000_odBoxOk 8
      ⟨10368, 10369, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
def pcp000_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 8, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 8, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 9, 1, false⟩,
   ⟨158, 159, 16, 39, 11, 1, false⟩, ⟨318, 319, 32, 39, 9, 1, false⟩,
   ⟨319, 320, 32, 39, 9, 1, false⟩, ⟨320, 321, 32, 38, 10, 1, false⟩,
   ⟨321, 322, 32, 38, 11, 1, false⟩, ⟨644, 645, 64, 38, 11, 1, false⟩,
   ⟨645, 646, 64, 38, 11, 1, false⟩, ⟨646, 647, 64, 38, 13, 1, false⟩,
   ⟨1294, 1295, 128, 38, 12, 1, false⟩, ⟨2590, 2591, 256, 44, 13, 1, false⟩,
   ⟨2591, 2592, 256, 44, 14, 1, false⟩, ⟨10368, 10369, 1024, 44, 15, 1, false⟩]
theorem pcp000_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 8 48 1 10369 1024 72 8 pcp000_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od8_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 8
        72 8 10369 1024) :=
  pcp000_oddSeg 8 72 8 (by decide) 10369 1024 (by decide)
    pcp000_od8_s0_boxes rfl pcp000_od8_s0_ok

theorem pcp000_od8_s1_0 :
    pcp000_odBoxOk 8
      ⟨10401, 10403, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_1 :
    pcp000_odBoxOk 8
      ⟨10403, 10407, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_2 :
    pcp000_odBoxOk 8
      ⟨10407, 10415, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_3 :
    pcp000_odBoxOk 8
      ⟨10415, 10431, 1024, 38, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_4 :
    pcp000_odBoxOk 8
      ⟨10431, 10447, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_5 :
    pcp000_odBoxOk 8
      ⟨10447, 10463, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_6 :
    pcp000_odBoxOk 8
      ⟨10463, 10495, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_7 :
    pcp000_odBoxOk 8
      ⟨10495, 10527, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_8 :
    pcp000_odBoxOk 8
      ⟨10527, 10559, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_9 :
    pcp000_odBoxOk 8
      ⟨10559, 10591, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_10 :
    pcp000_odBoxOk 8
      ⟨10591, 10623, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_11 :
    pcp000_odBoxOk 8
      ⟨10623, 10687, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_12 :
    pcp000_odBoxOk 8
      ⟨10687, 10751, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_13 :
    pcp000_odBoxOk 8
      ⟨10751, 10815, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_14 :
    pcp000_odBoxOk 8
      ⟨10815, 10879, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_15 :
    pcp000_odBoxOk 8
      ⟨10879, 10943, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_16 :
    pcp000_odBoxOk 8
      ⟨10943, 11007, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_17 :
    pcp000_odBoxOk 8
      ⟨11007, 11071, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_18 :
    pcp000_odBoxOk 8
      ⟨11071, 11135, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_19 :
    pcp000_odBoxOk 8
      ⟨11135, 11199, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_20 :
    pcp000_odBoxOk 8
      ⟨11199, 11327, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_21 :
    pcp000_odBoxOk 8
      ⟨11327, 11455, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_22 :
    pcp000_odBoxOk 8
      ⟨11455, 11583, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_23 :
    pcp000_odBoxOk 8
      ⟨11583, 11711, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_24 :
    pcp000_odBoxOk 8
      ⟨11711, 11839, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_25 :
    pcp000_odBoxOk 8
      ⟨11839, 11967, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_26 :
    pcp000_odBoxOk 8
      ⟨11967, 12095, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_27 :
    pcp000_odBoxOk 8
      ⟨12095, 12223, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_28 :
    pcp000_odBoxOk 8
      ⟨12223, 12351, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_29 :
    pcp000_odBoxOk 8
      ⟨12351, 12479, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_30 :
    pcp000_odBoxOk 8
      ⟨12479, 12607, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_31 :
    pcp000_odBoxOk 8
      ⟨12607, 12735, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_32 :
    pcp000_odBoxOk 8
      ⟨12735, 12863, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_33 :
    pcp000_odBoxOk 8
      ⟨12863, 12991, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_34 :
    pcp000_odBoxOk 8
      ⟨12991, 13119, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_35 :
    pcp000_odBoxOk 8
      ⟨13119, 13247, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_36 :
    pcp000_odBoxOk 8
      ⟨13247, 13375, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_37 :
    pcp000_odBoxOk 8
      ⟨13375, 13503, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_38 :
    pcp000_odBoxOk 8
      ⟨13503, 13631, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_39 :
    pcp000_odBoxOk 8
      ⟨13631, 13759, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_40 :
    pcp000_odBoxOk 8
      ⟨13759, 13887, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_41 :
    pcp000_odBoxOk 8
      ⟨13887, 14015, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_42 :
    pcp000_odBoxOk 8
      ⟨14015, 14143, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_43 :
    pcp000_odBoxOk 8
      ⟨14143, 14271, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_44 :
    pcp000_odBoxOk 8
      ⟨14271, 14399, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_45 :
    pcp000_odBoxOk 8
      ⟨14399, 14527, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_46 :
    pcp000_odBoxOk 8
      ⟨14527, 14655, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_47 :
    pcp000_odBoxOk 8
      ⟨14655, 14783, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_48 :
    pcp000_odBoxOk 8
      ⟨14783, 15039, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_49 :
    pcp000_odBoxOk 8
      ⟨15039, 15295, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_50 :
    pcp000_odBoxOk 8
      ⟨15295, 15551, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_51 :
    pcp000_odBoxOk 8
      ⟨15551, 15807, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_52 :
    pcp000_odBoxOk 8
      ⟨15807, 16063, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_53 :
    pcp000_odBoxOk 8
      ⟨16063, 16319, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_54 :
    pcp000_odBoxOk 8
      ⟨16319, 16575, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_55 :
    pcp000_odBoxOk 8
      ⟨16575, 16831, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_56 :
    pcp000_odBoxOk 8
      ⟨16831, 17087, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_57 :
    pcp000_odBoxOk 8
      ⟨17087, 17343, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_58 :
    pcp000_odBoxOk 8
      ⟨17343, 17599, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_59 :
    pcp000_odBoxOk 8
      ⟨17599, 18111, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_60 :
    pcp000_odBoxOk 8
      ⟨18111, 18623, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_61 :
    pcp000_odBoxOk 8
      ⟨18623, 19135, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_62 :
    pcp000_odBoxOk 8
      ⟨19135, 19647, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_63 :
    pcp000_odBoxOk 8
      ⟨19647, 20159, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_64 :
    pcp000_odBoxOk 8
      ⟨20159, 20671, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_65 :
    pcp000_odBoxOk 8
      ⟨20671, 21183, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_66 :
    pcp000_odBoxOk 8
      ⟨21183, 21695, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_67 :
    pcp000_odBoxOk 8
      ⟨21695, 22207, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_68 :
    pcp000_odBoxOk 8
      ⟨22207, 22719, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_69 :
    pcp000_odBoxOk 8
      ⟨22719, 23231, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_70 :
    pcp000_odBoxOk 8
      ⟨23231, 24255, 1024, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_71 :
    pcp000_odBoxOk 8
      ⟨24255, 25279, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_72 :
    pcp000_odBoxOk 8
      ⟨25279, 26303, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_73 :
    pcp000_odBoxOk 8
      ⟨26303, 27327, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_74 :
    pcp000_odBoxOk 8
      ⟨27327, 28351, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_75 :
    pcp000_odBoxOk 8
      ⟨28351, 29375, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_76 :
    pcp000_odBoxOk 8
      ⟨29375, 30399, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_77 :
    pcp000_odBoxOk 8
      ⟨30399, 31423, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_78 :
    pcp000_odBoxOk 8
      ⟨31423, 32447, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_79 :
    pcp000_odBoxOk 8
      ⟨32447, 33471, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_80 :
    pcp000_odBoxOk 8
      ⟨33471, 34495, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_81 :
    pcp000_odBoxOk 8
      ⟨34495, 35519, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_82 :
    pcp000_odBoxOk 8
      ⟨35519, 36543, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_83 :
    pcp000_odBoxOk 8
      ⟨36543, 38591, 1024, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_84 :
    pcp000_odBoxOk 8
      ⟨38591, 40639, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_85 :
    pcp000_odBoxOk 8
      ⟨40639, 42687, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_86 :
    pcp000_odBoxOk 8
      ⟨42687, 44735, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_87 :
    pcp000_odBoxOk 8
      ⟨44735, 46783, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od8_s1_88 :
    pcp000_odBoxOk 8
      ⟨46783, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp000_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10401, 10403, 1024, 44, 16, 1, false⟩, ⟨10403, 10407, 1024, 44, 13, 1, false⟩,
   ⟨10407, 10415, 1024, 38, 13, 1, false⟩, ⟨10415, 10431, 1024, 38, 15, 1, false⟩,
   ⟨10431, 10447, 1024, 38, 11, 1, false⟩, ⟨10447, 10463, 1024, 38, 11, 1, false⟩,
   ⟨10463, 10495, 1024, 38, 12, 1, false⟩, ⟨10495, 10527, 1024, 38, 10, 1, false⟩,
   ⟨10527, 10559, 1024, 38, 9, 1, false⟩, ⟨10559, 10591, 1024, 38, 9, 1, false⟩,
   ⟨10591, 10623, 1024, 38, 9, 1, false⟩, ⟨10623, 10687, 1024, 38, 11, 1, false⟩,
   ⟨10687, 10751, 1024, 38, 9, 1, false⟩, ⟨10751, 10815, 1024, 38, 9, 1, false⟩,
   ⟨10815, 10879, 1024, 38, 8, 1, false⟩, ⟨10879, 10943, 1024, 38, 8, 1, false⟩,
   ⟨10943, 11007, 1024, 38, 8, 1, false⟩, ⟨11007, 11071, 1024, 38, 8, 1, false⟩,
   ⟨11071, 11135, 1024, 38, 7, 1, false⟩, ⟨11135, 11199, 1024, 38, 7, 1, false⟩,
   ⟨11199, 11327, 1024, 38, 10, 1, false⟩, ⟨11327, 11455, 1024, 37, 9, 1, false⟩,
   ⟨11455, 11583, 1024, 37, 8, 1, false⟩, ⟨11583, 11711, 1024, 37, 8, 1, false⟩,
   ⟨11711, 11839, 1024, 37, 8, 1, false⟩, ⟨11839, 11967, 1024, 37, 8, 1, false⟩,
   ⟨11967, 12095, 1024, 37, 7, 1, false⟩, ⟨12095, 12223, 1024, 37, 7, 1, false⟩,
   ⟨12223, 12351, 1024, 37, 7, 1, false⟩, ⟨12351, 12479, 1024, 36, 7, 1, false⟩,
   ⟨12479, 12607, 1024, 36, 7, 1, false⟩, ⟨12607, 12735, 1024, 36, 7, 1, false⟩,
   ⟨12735, 12863, 1024, 36, 7, 1, false⟩, ⟨12863, 12991, 1024, 36, 7, 1, false⟩,
   ⟨12991, 13119, 1024, 36, 7, 1, false⟩, ⟨13119, 13247, 1024, 36, 7, 1, false⟩,
   ⟨13247, 13375, 1024, 36, 7, 1, false⟩, ⟨13375, 13503, 1024, 35, 7, 1, false⟩,
   ⟨13503, 13631, 1024, 35, 7, 1, false⟩, ⟨13631, 13759, 1024, 35, 7, 1, false⟩,
   ⟨13759, 13887, 1024, 35, 7, 1, false⟩, ⟨13887, 14015, 1024, 35, 7, 1, false⟩,
   ⟨14015, 14143, 1024, 35, 7, 1, false⟩, ⟨14143, 14271, 1024, 35, 6, 1, false⟩,
   ⟨14271, 14399, 1024, 35, 6, 1, false⟩, ⟨14399, 14527, 1024, 34, 6, 1, false⟩,
   ⟨14527, 14655, 1024, 34, 6, 1, false⟩, ⟨14655, 14783, 1024, 34, 6, 1, false⟩,
   ⟨14783, 15039, 1024, 34, 9, 1, false⟩, ⟨15039, 15295, 1024, 34, 7, 1, false⟩,
   ⟨15295, 15551, 1024, 34, 7, 1, false⟩, ⟨15551, 15807, 1024, 33, 6, 1, false⟩,
   ⟨15807, 16063, 1024, 33, 6, 1, false⟩, ⟨16063, 16319, 1024, 33, 6, 1, false⟩,
   ⟨16319, 16575, 1024, 33, 5, 1, false⟩, ⟨16575, 16831, 1024, 32, 5, 1, false⟩,
   ⟨16831, 17087, 1024, 32, 5, 1, false⟩, ⟨17087, 17343, 1024, 32, 5, 1, false⟩,
   ⟨17343, 17599, 1024, 32, 5, 1, false⟩, ⟨17599, 18111, 1024, 31, 7, 1, false⟩]
def pcp000_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨18111, 18623, 1024, 31, 6, 1, false⟩, ⟨18623, 19135, 1024, 30, 6, 1, false⟩,
   ⟨19135, 19647, 1024, 30, 5, 1, false⟩, ⟨19647, 20159, 1024, 29, 6, 0, false⟩,
   ⟨20159, 20671, 1024, 29, 5, 0, false⟩, ⟨20671, 21183, 1024, 28, 5, 0, false⟩,
   ⟨21183, 21695, 1024, 28, 5, 0, false⟩, ⟨21695, 22207, 1024, 27, 5, 0, false⟩,
   ⟨22207, 22719, 1024, 27, 5, 0, false⟩, ⟨22719, 23231, 1024, 26, 4, 0, false⟩,
   ⟨23231, 24255, 1024, 26, 7, 1, false⟩, ⟨24255, 25279, 1024, 25, 6, 0, false⟩,
   ⟨25279, 26303, 1024, 24, 5, 0, false⟩, ⟨26303, 27327, 1024, 23, 5, 0, false⟩,
   ⟨27327, 28351, 1024, 22, 5, 0, false⟩, ⟨28351, 29375, 1024, 21, 5, 0, false⟩,
   ⟨29375, 30399, 1024, 20, 5, 0, false⟩, ⟨30399, 31423, 1024, 19, 4, 0, false⟩,
   ⟨31423, 32447, 1024, 18, 4, 0, false⟩, ⟨32447, 33471, 1024, 17, 4, 0, false⟩,
   ⟨33471, 34495, 1024, 16, 4, 0, false⟩, ⟨34495, 35519, 1024, 15, 4, 0, false⟩,
   ⟨35519, 36543, 1024, 14, 4, 0, false⟩, ⟨36543, 38591, 1024, 13, 8, 0, false⟩,
   ⟨38591, 40639, 1024, 11, 5, 0, false⟩, ⟨40639, 42687, 1024, 9, 5, 0, false⟩,
   ⟨42687, 44735, 1024, 7, 5, 0, false⟩, ⟨44735, 46783, 1024, 5, 5, 0, false⟩,
   ⟨46783, 49152, 1024, 3, 3, 0, false⟩]
def pcp000_od8_s1_boxes : List OddFastBox :=
  pcp000_od8_s1_boxes_c0 ++ pcp000_od8_s1_boxes_c1
private theorem pcp000_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 8 48 1 49152 1024
      18111 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 8 48 1 49152 1024
      10401 1024 (pcp000_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_59 <|
  hr
private theorem pcp000_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 8 48 1 49152 1024
      18111 1024 pcp000_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od8_s1_88 <|
  checkOddSegFast_nil (by decide)
theorem pcp000_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 8 48 1 49152 1024
      10401 1024 pcp000_od8_s1_boxes = true :=
  pcp000_od8_s1_ok_s0 <|
  pcp000_od8_s1_ok_last

theorem pcp000_od8_s1 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 8
        10401 1024 49152 1024) :=
  pcp000_oddSeg 8 10401 1024 (by decide) 49152 1024 (by decide)
    pcp000_od8_s1_boxes rfl pcp000_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
