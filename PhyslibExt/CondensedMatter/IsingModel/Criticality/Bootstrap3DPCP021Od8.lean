/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od8_s0_0 :
    pcp021_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_1 :
    pcp021_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_2 :
    pcp021_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_3 :
    pcp021_odBoxOk 8
      ⟨75, 76, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_4 :
    pcp021_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_5 :
    pcp021_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_6 :
    pcp021_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_7 :
    pcp021_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_8 :
    pcp021_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_9 :
    pcp021_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_10 :
    pcp021_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_11 :
    pcp021_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_12 :
    pcp021_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_13 :
    pcp021_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_14 :
    pcp021_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_15 :
    pcp021_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_16 :
    pcp021_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_17 :
    pcp021_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_18 :
    pcp021_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_19 :
    pcp021_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_20 :
    pcp021_odBoxOk 8
      ⟨648, 649, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_21 :
    pcp021_odBoxOk 8
      ⟨1298, 1299, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_22 :
    pcp021_odBoxOk 8
      ⟨1299, 1300, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_23 :
    pcp021_odBoxOk 8
      ⟨2600, 2601, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_24 :
    pcp021_odBoxOk 8
      ⟨2601, 2602, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s0_25 :
    pcp021_odBoxOk 8
      ⟨10408, 10409, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
def pcp021_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 10, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 9, 1, false⟩,
   ⟨320, 321, 32, 38, 10, 1, false⟩, ⟨321, 322, 32, 38, 11, 1, false⟩,
   ⟨644, 645, 64, 38, 10, 1, false⟩, ⟨645, 646, 64, 38, 10, 1, false⟩,
   ⟨646, 647, 64, 38, 11, 1, false⟩, ⟨647, 648, 64, 38, 11, 1, false⟩,
   ⟨648, 649, 64, 38, 13, 1, false⟩, ⟨1298, 1299, 128, 38, 12, 1, false⟩,
   ⟨1299, 1300, 128, 38, 13, 1, false⟩, ⟨2600, 2601, 256, 44, 13, 1, false⟩,
   ⟨2601, 2602, 256, 44, 15, 1, false⟩, ⟨10408, 10409, 1024, 44, 17, 1, false⟩]
theorem pcp021_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 8 48 1 10409 1024 72 8 pcp021_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od8_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 8
        72 8 10409 1024) :=
  pcp021_oddSeg 8 72 8 (by decide) 10409 1024 (by decide)
    pcp021_od8_s0_boxes rfl pcp021_od8_s0_ok

theorem pcp021_od8_s1_0 :
    pcp021_odBoxOk 8
      ⟨10441, 10443, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_1 :
    pcp021_odBoxOk 8
      ⟨10443, 10447, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_2 :
    pcp021_odBoxOk 8
      ⟨10447, 10455, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_3 :
    pcp021_odBoxOk 8
      ⟨10455, 10463, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_4 :
    pcp021_odBoxOk 8
      ⟨10463, 10479, 1024, 38, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_5 :
    pcp021_odBoxOk 8
      ⟨10479, 10495, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_6 :
    pcp021_odBoxOk 8
      ⟨10495, 10511, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_7 :
    pcp021_odBoxOk 8
      ⟨10511, 10527, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_8 :
    pcp021_odBoxOk 8
      ⟨10527, 10559, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_9 :
    pcp021_odBoxOk 8
      ⟨10559, 10591, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_10 :
    pcp021_odBoxOk 8
      ⟨10591, 10623, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_11 :
    pcp021_odBoxOk 8
      ⟨10623, 10655, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_12 :
    pcp021_odBoxOk 8
      ⟨10655, 10687, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_13 :
    pcp021_odBoxOk 8
      ⟨10687, 10719, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_14 :
    pcp021_odBoxOk 8
      ⟨10719, 10783, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_15 :
    pcp021_odBoxOk 8
      ⟨10783, 10847, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_16 :
    pcp021_odBoxOk 8
      ⟨10847, 10911, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_17 :
    pcp021_odBoxOk 8
      ⟨10911, 10975, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_18 :
    pcp021_odBoxOk 8
      ⟨10975, 11039, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_19 :
    pcp021_odBoxOk 8
      ⟨11039, 11103, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_20 :
    pcp021_odBoxOk 8
      ⟨11103, 11167, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_21 :
    pcp021_odBoxOk 8
      ⟨11167, 11231, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_22 :
    pcp021_odBoxOk 8
      ⟨11231, 11295, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_23 :
    pcp021_odBoxOk 8
      ⟨11295, 11359, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_24 :
    pcp021_odBoxOk 8
      ⟨11359, 11487, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_25 :
    pcp021_odBoxOk 8
      ⟨11487, 11615, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_26 :
    pcp021_odBoxOk 8
      ⟨11615, 11743, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_27 :
    pcp021_odBoxOk 8
      ⟨11743, 11871, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_28 :
    pcp021_odBoxOk 8
      ⟨11871, 11999, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_29 :
    pcp021_odBoxOk 8
      ⟨11999, 12127, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_30 :
    pcp021_odBoxOk 8
      ⟨12127, 12255, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_31 :
    pcp021_odBoxOk 8
      ⟨12255, 12383, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_32 :
    pcp021_odBoxOk 8
      ⟨12383, 12511, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_33 :
    pcp021_odBoxOk 8
      ⟨12511, 12639, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_34 :
    pcp021_odBoxOk 8
      ⟨12639, 12767, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_35 :
    pcp021_odBoxOk 8
      ⟨12767, 12895, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_36 :
    pcp021_odBoxOk 8
      ⟨12895, 13023, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_37 :
    pcp021_odBoxOk 8
      ⟨13023, 13151, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_38 :
    pcp021_odBoxOk 8
      ⟨13151, 13279, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_39 :
    pcp021_odBoxOk 8
      ⟨13279, 13407, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_40 :
    pcp021_odBoxOk 8
      ⟨13407, 13663, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_41 :
    pcp021_odBoxOk 8
      ⟨13663, 13919, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_42 :
    pcp021_odBoxOk 8
      ⟨13919, 14175, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_43 :
    pcp021_odBoxOk 8
      ⟨14175, 14431, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_44 :
    pcp021_odBoxOk 8
      ⟨14431, 14687, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_45 :
    pcp021_odBoxOk 8
      ⟨14687, 14943, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_46 :
    pcp021_odBoxOk 8
      ⟨14943, 15199, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_47 :
    pcp021_odBoxOk 8
      ⟨15199, 15455, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_48 :
    pcp021_odBoxOk 8
      ⟨15455, 15711, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_49 :
    pcp021_odBoxOk 8
      ⟨15711, 15967, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_50 :
    pcp021_odBoxOk 8
      ⟨15967, 16223, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_51 :
    pcp021_odBoxOk 8
      ⟨16223, 16479, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_52 :
    pcp021_odBoxOk 8
      ⟨16479, 16735, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_53 :
    pcp021_odBoxOk 8
      ⟨16735, 16991, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_54 :
    pcp021_odBoxOk 8
      ⟨16991, 17503, 1024, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_55 :
    pcp021_odBoxOk 8
      ⟨17503, 18015, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_56 :
    pcp021_odBoxOk 8
      ⟨18015, 18527, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_57 :
    pcp021_odBoxOk 8
      ⟨18527, 19039, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_58 :
    pcp021_odBoxOk 8
      ⟨19039, 19551, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_59 :
    pcp021_odBoxOk 8
      ⟨19551, 20063, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_60 :
    pcp021_odBoxOk 8
      ⟨20063, 20575, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_61 :
    pcp021_odBoxOk 8
      ⟨20575, 21087, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_62 :
    pcp021_odBoxOk 8
      ⟨21087, 21599, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_63 :
    pcp021_odBoxOk 8
      ⟨21599, 22111, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_64 :
    pcp021_odBoxOk 8
      ⟨22111, 22623, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_65 :
    pcp021_odBoxOk 8
      ⟨22623, 23135, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_66 :
    pcp021_odBoxOk 8
      ⟨23135, 23647, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_67 :
    pcp021_odBoxOk 8
      ⟨23647, 24671, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_68 :
    pcp021_odBoxOk 8
      ⟨24671, 25695, 1024, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_69 :
    pcp021_odBoxOk 8
      ⟨25695, 26719, 1024, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_70 :
    pcp021_odBoxOk 8
      ⟨26719, 27743, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_71 :
    pcp021_odBoxOk 8
      ⟨27743, 28767, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_72 :
    pcp021_odBoxOk 8
      ⟨28767, 29791, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_73 :
    pcp021_odBoxOk 8
      ⟨29791, 30815, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_74 :
    pcp021_odBoxOk 8
      ⟨30815, 31839, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_75 :
    pcp021_odBoxOk 8
      ⟨31839, 32863, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_76 :
    pcp021_odBoxOk 8
      ⟨32863, 33887, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_77 :
    pcp021_odBoxOk 8
      ⟨33887, 34911, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_78 :
    pcp021_odBoxOk 8
      ⟨34911, 35935, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_79 :
    pcp021_odBoxOk 8
      ⟨35935, 36959, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_80 :
    pcp021_odBoxOk 8
      ⟨36959, 37983, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_81 :
    pcp021_odBoxOk 8
      ⟨37983, 40031, 1024, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_82 :
    pcp021_odBoxOk 8
      ⟨40031, 42079, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_83 :
    pcp021_odBoxOk 8
      ⟨42079, 44127, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_84 :
    pcp021_odBoxOk 8
      ⟨44127, 46175, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_85 :
    pcp021_odBoxOk 8
      ⟨92350, 95327, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od8_s1_86 :
    pcp021_odBoxOk 8
      ⟨95327, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10441, 10443, 1024, 44, 14, 1, false⟩, ⟨10443, 10447, 1024, 44, 13, 1, false⟩,
   ⟨10447, 10455, 1024, 38, 13, 1, false⟩, ⟨10455, 10463, 1024, 38, 12, 1, false⟩,
   ⟨10463, 10479, 1024, 38, 15, 1, false⟩, ⟨10479, 10495, 1024, 38, 11, 1, false⟩,
   ⟨10495, 10511, 1024, 38, 11, 1, false⟩, ⟨10511, 10527, 1024, 38, 10, 1, false⟩,
   ⟨10527, 10559, 1024, 38, 13, 1, false⟩, ⟨10559, 10591, 1024, 38, 10, 1, false⟩,
   ⟨10591, 10623, 1024, 38, 10, 1, false⟩, ⟨10623, 10655, 1024, 38, 9, 1, false⟩,
   ⟨10655, 10687, 1024, 38, 9, 1, false⟩, ⟨10687, 10719, 1024, 38, 9, 1, false⟩,
   ⟨10719, 10783, 1024, 38, 12, 1, false⟩, ⟨10783, 10847, 1024, 38, 9, 1, false⟩,
   ⟨10847, 10911, 1024, 38, 9, 1, false⟩, ⟨10911, 10975, 1024, 38, 8, 1, false⟩,
   ⟨10975, 11039, 1024, 38, 8, 1, false⟩, ⟨11039, 11103, 1024, 38, 8, 1, false⟩,
   ⟨11103, 11167, 1024, 38, 8, 1, false⟩, ⟨11167, 11231, 1024, 38, 7, 1, false⟩,
   ⟨11231, 11295, 1024, 38, 7, 1, false⟩, ⟨11295, 11359, 1024, 37, 7, 1, false⟩,
   ⟨11359, 11487, 1024, 37, 10, 1, false⟩, ⟨11487, 11615, 1024, 37, 8, 1, false⟩,
   ⟨11615, 11743, 1024, 37, 8, 1, false⟩, ⟨11743, 11871, 1024, 37, 8, 1, false⟩,
   ⟨11871, 11999, 1024, 37, 7, 1, false⟩, ⟨11999, 12127, 1024, 37, 7, 1, false⟩,
   ⟨12127, 12255, 1024, 37, 7, 1, false⟩, ⟨12255, 12383, 1024, 37, 7, 1, false⟩,
   ⟨12383, 12511, 1024, 36, 7, 1, false⟩, ⟨12511, 12639, 1024, 36, 7, 1, false⟩,
   ⟨12639, 12767, 1024, 36, 6, 1, false⟩, ⟨12767, 12895, 1024, 36, 6, 1, false⟩,
   ⟨12895, 13023, 1024, 36, 6, 1, false⟩, ⟨13023, 13151, 1024, 36, 6, 1, false⟩,
   ⟨13151, 13279, 1024, 36, 6, 1, false⟩, ⟨13279, 13407, 1024, 36, 6, 1, false⟩,
   ⟨13407, 13663, 1024, 35, 9, 1, false⟩, ⟨13663, 13919, 1024, 35, 7, 1, false⟩,
   ⟨13919, 14175, 1024, 35, 7, 1, false⟩, ⟨14175, 14431, 1024, 35, 7, 1, false⟩,
   ⟨14431, 14687, 1024, 34, 6, 1, false⟩, ⟨14687, 14943, 1024, 34, 6, 1, false⟩,
   ⟨14943, 15199, 1024, 34, 6, 1, false⟩, ⟨15199, 15455, 1024, 34, 6, 1, false⟩,
   ⟨15455, 15711, 1024, 33, 6, 1, false⟩, ⟨15711, 15967, 1024, 33, 5, 1, false⟩,
   ⟨15967, 16223, 1024, 33, 5, 1, false⟩, ⟨16223, 16479, 1024, 33, 5, 1, false⟩,
   ⟨16479, 16735, 1024, 32, 5, 1, false⟩, ⟨16735, 16991, 1024, 32, 5, 1, false⟩,
   ⟨16991, 17503, 1024, 32, 8, 1, false⟩, ⟨17503, 18015, 1024, 31, 7, 1, false⟩,
   ⟨18015, 18527, 1024, 31, 6, 1, false⟩, ⟨18527, 19039, 1024, 30, 6, 1, false⟩,
   ⟨19039, 19551, 1024, 30, 5, 1, false⟩, ⟨19551, 20063, 1024, 29, 5, 1, false⟩]
def pcp021_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨20063, 20575, 1024, 29, 5, 1, false⟩, ⟨20575, 21087, 1024, 28, 5, 1, false⟩,
   ⟨21087, 21599, 1024, 28, 5, 1, false⟩, ⟨21599, 22111, 1024, 27, 6, 0, false⟩,
   ⟨22111, 22623, 1024, 27, 5, 0, false⟩, ⟨22623, 23135, 1024, 26, 5, 0, false⟩,
   ⟨23135, 23647, 1024, 26, 5, 0, false⟩, ⟨23647, 24671, 1024, 25, 7, 1, false⟩,
   ⟨24671, 25695, 1024, 24, 6, 1, false⟩, ⟨25695, 26719, 1024, 23, 7, 0, false⟩,
   ⟨26719, 27743, 1024, 22, 6, 0, false⟩, ⟨27743, 28767, 1024, 21, 5, 0, false⟩,
   ⟨28767, 29791, 1024, 20, 5, 0, false⟩, ⟨29791, 30815, 1024, 19, 5, 0, false⟩,
   ⟨30815, 31839, 1024, 18, 5, 0, false⟩, ⟨31839, 32863, 1024, 17, 5, 0, false⟩,
   ⟨32863, 33887, 1024, 16, 5, 0, false⟩, ⟨33887, 34911, 1024, 15, 4, 0, false⟩,
   ⟨34911, 35935, 1024, 14, 4, 0, false⟩, ⟨35935, 36959, 1024, 13, 4, 0, false⟩,
   ⟨36959, 37983, 1024, 12, 4, 0, false⟩, ⟨37983, 40031, 1024, 11, 8, 0, false⟩,
   ⟨40031, 42079, 1024, 9, 6, 0, false⟩, ⟨42079, 44127, 1024, 7, 5, 0, false⟩,
   ⟨44127, 46175, 1024, 5, 5, 0, false⟩, ⟨92350, 95327, 2048, 3, 3, 0, false⟩,
   ⟨95327, 98304, 2048, 2, 2, 0, false⟩]
def pcp021_od8_s1_boxes : List OddFastBox :=
  pcp021_od8_s1_boxes_c0 ++ pcp021_od8_s1_boxes_c1
private theorem pcp021_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 8 48 1 98304 2048
      20063 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 8 48 1 98304 2048
      10441 1024 (pcp021_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_59 <|
  hr
private theorem pcp021_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 8 48 1 98304 2048
      20063 1024 pcp021_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od8_s1_86 <|
  checkOddSegFast_nil (by decide)
theorem pcp021_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 8 48 1 98304 2048
      10441 1024 pcp021_od8_s1_boxes = true :=
  pcp021_od8_s1_ok_s0 <|
  pcp021_od8_s1_ok_last

theorem pcp021_od8_s1 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 8
        10441 1024 98304 2048) :=
  pcp021_oddSeg 8 10441 1024 (by decide) 98304 2048 (by decide)
    pcp021_od8_s1_boxes rfl pcp021_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
