/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP094Core

/-!
# Parent Odd Continuum Chunk 8 for `[1021/2000,64/125]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp094_od8_s0_0 :
    pcp094_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_1 :
    pcp094_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_2 :
    pcp094_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_3 :
    pcp094_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_4 :
    pcp094_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_5 :
    pcp094_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_6 :
    pcp094_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_7 :
    pcp094_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_8 :
    pcp094_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_9 :
    pcp094_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_10 :
    pcp094_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_11 :
    pcp094_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_12 :
    pcp094_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_13 :
    pcp094_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_14 :
    pcp094_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_15 :
    pcp094_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_16 :
    pcp094_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_17 :
    pcp094_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_18 :
    pcp094_odBoxOk 8
      ⟨645, 646, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_19 :
    pcp094_odBoxOk 8
      ⟨1292, 1293, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_20 :
    pcp094_odBoxOk 8
      ⟨2586, 2587, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_21 :
    pcp094_odBoxOk 8
      ⟨2587, 2588, 256, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s0_22 :
    pcp094_odBoxOk 8
      ⟨10352, 10353, 1024, 44, 16, 2, false⟩ = true := by
  decide +kernel
def pcp094_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 11, 1, false⟩, ⟨642, 643, 64, 38, 10, 1, false⟩,
   ⟨643, 644, 64, 38, 11, 1, false⟩, ⟨644, 645, 64, 38, 11, 1, false⟩,
   ⟨645, 646, 64, 38, 13, 1, false⟩, ⟨1292, 1293, 128, 38, 13, 1, false⟩,
   ⟨2586, 2587, 256, 44, 13, 1, false⟩, ⟨2587, 2588, 256, 44, 14, 2, false⟩,
   ⟨10352, 10353, 1024, 44, 16, 2, false⟩]
theorem pcp094_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 8 48 1 10353 1024 72 8 pcp094_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp094_od8_s0 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 8
        72 8 10353 1024) :=
  pcp094_oddSeg 8 72 8 (by decide) 10353 1024 (by decide)
    pcp094_od8_s0_boxes rfl pcp094_od8_s0_ok

theorem pcp094_od8_s1_0 :
    pcp094_odBoxOk 8
      ⟨10417, 10419, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_1 :
    pcp094_odBoxOk 8
      ⟨10419, 10423, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_2 :
    pcp094_odBoxOk 8
      ⟨10423, 10431, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_3 :
    pcp094_odBoxOk 8
      ⟨10431, 10447, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_4 :
    pcp094_odBoxOk 8
      ⟨10447, 10463, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_5 :
    pcp094_odBoxOk 8
      ⟨10463, 10495, 1024, 38, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_6 :
    pcp094_odBoxOk 8
      ⟨10495, 10527, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_7 :
    pcp094_odBoxOk 8
      ⟨10527, 10559, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_8 :
    pcp094_odBoxOk 8
      ⟨10559, 10591, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_9 :
    pcp094_odBoxOk 8
      ⟨10591, 10623, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_10 :
    pcp094_odBoxOk 8
      ⟨10623, 10687, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_11 :
    pcp094_odBoxOk 8
      ⟨10687, 10751, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_12 :
    pcp094_odBoxOk 8
      ⟨10751, 10815, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_13 :
    pcp094_odBoxOk 8
      ⟨10815, 10879, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_14 :
    pcp094_odBoxOk 8
      ⟨10879, 10943, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_15 :
    pcp094_odBoxOk 8
      ⟨10943, 11007, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_16 :
    pcp094_odBoxOk 8
      ⟨11007, 11071, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_17 :
    pcp094_odBoxOk 8
      ⟨11071, 11199, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_18 :
    pcp094_odBoxOk 8
      ⟨11199, 11327, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_19 :
    pcp094_odBoxOk 8
      ⟨11327, 11455, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_20 :
    pcp094_odBoxOk 8
      ⟨11455, 11583, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_21 :
    pcp094_odBoxOk 8
      ⟨11583, 11711, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_22 :
    pcp094_odBoxOk 8
      ⟨11711, 11839, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_23 :
    pcp094_odBoxOk 8
      ⟨11839, 11967, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_24 :
    pcp094_odBoxOk 8
      ⟨11967, 12095, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_25 :
    pcp094_odBoxOk 8
      ⟨12095, 12223, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_26 :
    pcp094_odBoxOk 8
      ⟨12223, 12351, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_27 :
    pcp094_odBoxOk 8
      ⟨12351, 12479, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_28 :
    pcp094_odBoxOk 8
      ⟨12479, 12735, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_29 :
    pcp094_odBoxOk 8
      ⟨12735, 12991, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_30 :
    pcp094_odBoxOk 8
      ⟨12991, 13247, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_31 :
    pcp094_odBoxOk 8
      ⟨13247, 13503, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_32 :
    pcp094_odBoxOk 8
      ⟨13503, 13759, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_33 :
    pcp094_odBoxOk 8
      ⟨13759, 14015, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_34 :
    pcp094_odBoxOk 8
      ⟨14015, 14271, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_35 :
    pcp094_odBoxOk 8
      ⟨14271, 14527, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_36 :
    pcp094_odBoxOk 8
      ⟨14527, 14783, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_37 :
    pcp094_odBoxOk 8
      ⟨14783, 15039, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_38 :
    pcp094_odBoxOk 8
      ⟨15039, 15295, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_39 :
    pcp094_odBoxOk 8
      ⟨15295, 15551, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_40 :
    pcp094_odBoxOk 8
      ⟨15551, 15807, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_41 :
    pcp094_odBoxOk 8
      ⟨15807, 16319, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_42 :
    pcp094_odBoxOk 8
      ⟨16319, 16831, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_43 :
    pcp094_odBoxOk 8
      ⟨16831, 17343, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_44 :
    pcp094_odBoxOk 8
      ⟨17343, 17855, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_45 :
    pcp094_odBoxOk 8
      ⟨17855, 18367, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_46 :
    pcp094_odBoxOk 8
      ⟨18367, 18879, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_47 :
    pcp094_odBoxOk 8
      ⟨18879, 19391, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_48 :
    pcp094_odBoxOk 8
      ⟨19391, 19903, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_49 :
    pcp094_odBoxOk 8
      ⟨19903, 20415, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_50 :
    pcp094_odBoxOk 8
      ⟨20415, 21439, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_51 :
    pcp094_odBoxOk 8
      ⟨21439, 22463, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_52 :
    pcp094_odBoxOk 8
      ⟨22463, 23487, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_53 :
    pcp094_odBoxOk 8
      ⟨23487, 24511, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_54 :
    pcp094_odBoxOk 8
      ⟨24511, 25535, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_55 :
    pcp094_odBoxOk 8
      ⟨25535, 26559, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_56 :
    pcp094_odBoxOk 8
      ⟨26559, 27583, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_57 :
    pcp094_odBoxOk 8
      ⟨27583, 28607, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_58 :
    pcp094_odBoxOk 8
      ⟨28607, 29631, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_59 :
    pcp094_odBoxOk 8
      ⟨29631, 31679, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_60 :
    pcp094_odBoxOk 8
      ⟨31679, 33727, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_61 :
    pcp094_odBoxOk 8
      ⟨33727, 35775, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_62 :
    pcp094_odBoxOk 8
      ⟨35775, 37823, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_63 :
    pcp094_odBoxOk 8
      ⟨37823, 39871, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_64 :
    pcp094_odBoxOk 8
      ⟨39871, 41919, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_65 :
    pcp094_odBoxOk 8
      ⟨41919, 43967, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_66 :
    pcp094_odBoxOk 8
      ⟨43967, 46015, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od8_s1_67 :
    pcp094_odBoxOk 8
      ⟨46015, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp094_od8_s1_boxes : List OddFastBox :=
  [⟨10417, 10419, 1024, 44, 13, 1, false⟩, ⟨10419, 10423, 1024, 44, 12, 1, false⟩,
   ⟨10423, 10431, 1024, 38, 12, 1, false⟩, ⟨10431, 10447, 1024, 38, 12, 1, false⟩,
   ⟨10447, 10463, 1024, 38, 11, 1, false⟩, ⟨10463, 10495, 1024, 38, 15, 1, false⟩,
   ⟨10495, 10527, 1024, 38, 11, 1, false⟩, ⟨10527, 10559, 1024, 38, 10, 1, false⟩,
   ⟨10559, 10591, 1024, 38, 9, 1, false⟩, ⟨10591, 10623, 1024, 38, 9, 1, false⟩,
   ⟨10623, 10687, 1024, 38, 10, 1, false⟩, ⟨10687, 10751, 1024, 38, 9, 1, false⟩,
   ⟨10751, 10815, 1024, 38, 9, 1, false⟩, ⟨10815, 10879, 1024, 38, 8, 1, false⟩,
   ⟨10879, 10943, 1024, 38, 8, 1, false⟩, ⟨10943, 11007, 1024, 38, 8, 1, false⟩,
   ⟨11007, 11071, 1024, 38, 7, 1, false⟩, ⟨11071, 11199, 1024, 38, 9, 1, false⟩,
   ⟨11199, 11327, 1024, 38, 8, 1, false⟩, ⟨11327, 11455, 1024, 37, 8, 1, false⟩,
   ⟨11455, 11583, 1024, 37, 7, 1, false⟩, ⟨11583, 11711, 1024, 37, 7, 1, false⟩,
   ⟨11711, 11839, 1024, 37, 7, 1, false⟩, ⟨11839, 11967, 1024, 37, 7, 1, false⟩,
   ⟨11967, 12095, 1024, 37, 7, 1, false⟩, ⟨12095, 12223, 1024, 37, 7, 1, false⟩,
   ⟨12223, 12351, 1024, 37, 6, 1, false⟩, ⟨12351, 12479, 1024, 36, 6, 1, false⟩,
   ⟨12479, 12735, 1024, 36, 10, 1, false⟩, ⟨12735, 12991, 1024, 36, 8, 1, false⟩,
   ⟨12991, 13247, 1024, 36, 7, 1, false⟩, ⟨13247, 13503, 1024, 36, 7, 1, false⟩,
   ⟨13503, 13759, 1024, 35, 7, 1, false⟩, ⟨13759, 14015, 1024, 35, 6, 1, false⟩,
   ⟨14015, 14271, 1024, 35, 6, 1, false⟩, ⟨14271, 14527, 1024, 35, 6, 1, false⟩,
   ⟨14527, 14783, 1024, 34, 6, 1, false⟩, ⟨14783, 15039, 1024, 34, 5, 1, false⟩,
   ⟨15039, 15295, 1024, 34, 5, 1, false⟩, ⟨15295, 15551, 1024, 34, 5, 1, false⟩,
   ⟨15551, 15807, 1024, 33, 5, 1, false⟩, ⟨15807, 16319, 1024, 33, 7, 1, false⟩,
   ⟨16319, 16831, 1024, 33, 6, 1, false⟩, ⟨16831, 17343, 1024, 32, 6, 1, false⟩,
   ⟨17343, 17855, 1024, 32, 5, 1, false⟩, ⟨17855, 18367, 1024, 31, 5, 1, false⟩,
   ⟨18367, 18879, 1024, 31, 5, 1, false⟩, ⟨18879, 19391, 1024, 30, 5, 1, false⟩,
   ⟨19391, 19903, 1024, 30, 5, 1, false⟩, ⟨19903, 20415, 1024, 29, 5, 1, false⟩,
   ⟨20415, 21439, 1024, 29, 7, 1, false⟩, ⟨21439, 22463, 1024, 28, 6, 1, false⟩,
   ⟨22463, 23487, 1024, 27, 5, 1, false⟩, ⟨23487, 24511, 1024, 26, 6, 0, false⟩,
   ⟨24511, 25535, 1024, 25, 5, 0, false⟩, ⟨25535, 26559, 1024, 24, 5, 0, false⟩,
   ⟨26559, 27583, 1024, 23, 5, 0, false⟩, ⟨27583, 28607, 1024, 22, 4, 0, false⟩,
   ⟨28607, 29631, 1024, 21, 4, 0, false⟩, ⟨29631, 31679, 1024, 20, 6, 1, false⟩,
   ⟨31679, 33727, 1024, 18, 6, 0, false⟩, ⟨33727, 35775, 1024, 16, 5, 0, false⟩,
   ⟨35775, 37823, 1024, 14, 5, 0, false⟩, ⟨37823, 39871, 1024, 12, 5, 0, false⟩,
   ⟨39871, 41919, 1024, 10, 4, 0, false⟩, ⟨41919, 43967, 1024, 8, 4, 0, false⟩,
   ⟨43967, 46015, 1024, 6, 4, 0, false⟩, ⟨46015, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp094_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 8 48 1 49152 1024 10417 1024 pcp094_od8_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od8_s1_67 <|
  checkOddSegFast_nil (by decide)

theorem pcp094_od8_s1 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 8
        10417 1024 49152 1024) :=
  pcp094_oddSeg 8 10417 1024 (by decide) 49152 1024 (by decide)
    pcp094_od8_s1_boxes rfl pcp094_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
