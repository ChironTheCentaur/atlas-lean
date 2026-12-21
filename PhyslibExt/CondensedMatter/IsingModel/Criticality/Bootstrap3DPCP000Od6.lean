/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od6_s0_0 :
    pcp000_odBoxOk 6
      ⟨56, 57, 8, 41, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_1 :
    pcp000_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_2 :
    pcp000_odBoxOk 6
      ⟨58, 59, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_3 :
    pcp000_odBoxOk 6
      ⟨59, 60, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_4 :
    pcp000_odBoxOk 6
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_5 :
    pcp000_odBoxOk 6
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_6 :
    pcp000_odBoxOk 6
      ⟨122, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_7 :
    pcp000_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_8 :
    pcp000_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_9 :
    pcp000_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_10 :
    pcp000_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_11 :
    pcp000_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_12 :
    pcp000_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_13 :
    pcp000_odBoxOk 6
      ⟨503, 504, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_14 :
    pcp000_odBoxOk 6
      ⟨504, 505, 64, 41, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_15 :
    pcp000_odBoxOk 6
      ⟨1010, 1011, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s0_16 :
    pcp000_odBoxOk 6
      ⟨8088, 8089, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp000_od6_s0_boxes : List OddFastBox :=
  [⟨56, 57, 8, 41, 10, 4, true⟩, ⟨57, 58, 8, 41, 10, 1, true⟩, ⟨58, 59, 8, 41, 10, 1, true⟩,
   ⟨59, 60, 8, 41, 11, 1, true⟩, ⟨120, 121, 16, 41, 9, 1, false⟩,
   ⟨121, 122, 16, 41, 10, 1, false⟩, ⟨122, 123, 16, 41, 11, 1, false⟩,
   ⟨246, 247, 32, 41, 9, 1, false⟩, ⟨247, 248, 32, 41, 10, 1, false⟩,
   ⟨248, 249, 32, 41, 10, 1, false⟩, ⟨249, 250, 32, 41, 11, 1, false⟩,
   ⟨250, 251, 32, 41, 12, 1, false⟩, ⟨502, 503, 64, 41, 11, 1, false⟩,
   ⟨503, 504, 64, 41, 12, 1, false⟩, ⟨504, 505, 64, 41, 17, 1, false⟩,
   ⟨1010, 1011, 128, 41, 16, 1, false⟩, ⟨8088, 8089, 1024, 47, 15, 1, false⟩]
theorem pcp000_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 6 48 1 8089 1024 56 8 pcp000_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od6_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 6
        56 8 8089 1024) :=
  pcp000_oddSeg 6 56 8 (by decide) 8089 1024 (by decide)
    pcp000_od6_s0_boxes rfl pcp000_od6_s0_ok

theorem pcp000_od6_s1_0 :
    pcp000_odBoxOk 6
      ⟨8137, 8139, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_1 :
    pcp000_odBoxOk 6
      ⟨8139, 8143, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_2 :
    pcp000_odBoxOk 6
      ⟨8143, 8151, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_3 :
    pcp000_odBoxOk 6
      ⟨8151, 8167, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_4 :
    pcp000_odBoxOk 6
      ⟨8167, 8183, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_5 :
    pcp000_odBoxOk 6
      ⟨8183, 8215, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_6 :
    pcp000_odBoxOk 6
      ⟨8215, 8247, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_7 :
    pcp000_odBoxOk 6
      ⟨8247, 8279, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_8 :
    pcp000_odBoxOk 6
      ⟨8279, 8311, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_9 :
    pcp000_odBoxOk 6
      ⟨8311, 8375, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_10 :
    pcp000_odBoxOk 6
      ⟨8375, 8439, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_11 :
    pcp000_odBoxOk 6
      ⟨8439, 8503, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_12 :
    pcp000_odBoxOk 6
      ⟨8503, 8567, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_13 :
    pcp000_odBoxOk 6
      ⟨8567, 8631, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_14 :
    pcp000_odBoxOk 6
      ⟨8631, 8695, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_15 :
    pcp000_odBoxOk 6
      ⟨8695, 8823, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_16 :
    pcp000_odBoxOk 6
      ⟨8823, 8951, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_17 :
    pcp000_odBoxOk 6
      ⟨8951, 9079, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_18 :
    pcp000_odBoxOk 6
      ⟨9079, 9207, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_19 :
    pcp000_odBoxOk 6
      ⟨9207, 9335, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_20 :
    pcp000_odBoxOk 6
      ⟨9335, 9463, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_21 :
    pcp000_odBoxOk 6
      ⟨9463, 9591, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_22 :
    pcp000_odBoxOk 6
      ⟨9591, 9719, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_23 :
    pcp000_odBoxOk 6
      ⟨9719, 9847, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_24 :
    pcp000_odBoxOk 6
      ⟨9847, 9975, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_25 :
    pcp000_odBoxOk 6
      ⟨9975, 10103, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_26 :
    pcp000_odBoxOk 6
      ⟨10103, 10231, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_27 :
    pcp000_odBoxOk 6
      ⟨10231, 10359, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_28 :
    pcp000_odBoxOk 6
      ⟨10359, 10487, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_29 :
    pcp000_odBoxOk 6
      ⟨10487, 10615, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_30 :
    pcp000_odBoxOk 6
      ⟨10615, 10743, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_31 :
    pcp000_odBoxOk 6
      ⟨10743, 10871, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_32 :
    pcp000_odBoxOk 6
      ⟨10871, 10999, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_33 :
    pcp000_odBoxOk 6
      ⟨10999, 11127, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_34 :
    pcp000_odBoxOk 6
      ⟨11127, 11255, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_35 :
    pcp000_odBoxOk 6
      ⟨11255, 11383, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_36 :
    pcp000_odBoxOk 6
      ⟨11383, 11511, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_37 :
    pcp000_odBoxOk 6
      ⟨11511, 11639, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_38 :
    pcp000_odBoxOk 6
      ⟨11639, 11767, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_39 :
    pcp000_odBoxOk 6
      ⟨11767, 11831, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_40 :
    pcp000_odBoxOk 6
      ⟨11831, 11895, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_41 :
    pcp000_odBoxOk 6
      ⟨11895, 11959, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_42 :
    pcp000_odBoxOk 6
      ⟨11959, 12023, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_43 :
    pcp000_odBoxOk 6
      ⟨12023, 12087, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_44 :
    pcp000_odBoxOk 6
      ⟨12087, 12151, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_45 :
    pcp000_odBoxOk 6
      ⟨12151, 12215, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_46 :
    pcp000_odBoxOk 6
      ⟨12215, 12279, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_47 :
    pcp000_odBoxOk 6
      ⟨12279, 12343, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_48 :
    pcp000_odBoxOk 6
      ⟨12343, 12375, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_49 :
    pcp000_odBoxOk 6
      ⟨12375, 12407, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_50 :
    pcp000_odBoxOk 6
      ⟨12407, 12439, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_51 :
    pcp000_odBoxOk 6
      ⟨12439, 12471, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_52 :
    pcp000_odBoxOk 6
      ⟨12471, 12503, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_53 :
    pcp000_odBoxOk 6
      ⟨12503, 12535, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_54 :
    pcp000_odBoxOk 6
      ⟨12535, 12567, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_55 :
    pcp000_odBoxOk 6
      ⟨12567, 12599, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_56 :
    pcp000_odBoxOk 6
      ⟨12599, 12631, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_57 :
    pcp000_odBoxOk 6
      ⟨12631, 12663, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_58 :
    pcp000_odBoxOk 6
      ⟨12663, 12695, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_59 :
    pcp000_odBoxOk 6
      ⟨12695, 12759, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_60 :
    pcp000_odBoxOk 6
      ⟨12759, 12823, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_61 :
    pcp000_odBoxOk 6
      ⟨12823, 12887, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_62 :
    pcp000_odBoxOk 6
      ⟨12887, 12951, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_63 :
    pcp000_odBoxOk 6
      ⟨12951, 13015, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_64 :
    pcp000_odBoxOk 6
      ⟨13015, 13079, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_65 :
    pcp000_odBoxOk 6
      ⟨13079, 13143, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_66 :
    pcp000_odBoxOk 6
      ⟨13143, 13271, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_67 :
    pcp000_odBoxOk 6
      ⟨13271, 13399, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_68 :
    pcp000_odBoxOk 6
      ⟨13399, 13527, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_69 :
    pcp000_odBoxOk 6
      ⟨13527, 13655, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_70 :
    pcp000_odBoxOk 6
      ⟨13655, 13783, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_71 :
    pcp000_odBoxOk 6
      ⟨13783, 13911, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_72 :
    pcp000_odBoxOk 6
      ⟨13911, 14039, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_73 :
    pcp000_odBoxOk 6
      ⟨14039, 14167, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_74 :
    pcp000_odBoxOk 6
      ⟨14167, 14423, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_75 :
    pcp000_odBoxOk 6
      ⟨14423, 14679, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_76 :
    pcp000_odBoxOk 6
      ⟨14679, 14935, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_77 :
    pcp000_odBoxOk 6
      ⟨14935, 15191, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_78 :
    pcp000_odBoxOk 6
      ⟨15191, 15447, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_79 :
    pcp000_odBoxOk 6
      ⟨15447, 15703, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_80 :
    pcp000_odBoxOk 6
      ⟨15703, 15959, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_81 :
    pcp000_odBoxOk 6
      ⟨15959, 16215, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_82 :
    pcp000_odBoxOk 6
      ⟨16215, 16471, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_83 :
    pcp000_odBoxOk 6
      ⟨16471, 16727, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_84 :
    pcp000_odBoxOk 6
      ⟨16727, 17239, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_85 :
    pcp000_odBoxOk 6
      ⟨17239, 17751, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_86 :
    pcp000_odBoxOk 6
      ⟨17751, 18263, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_87 :
    pcp000_odBoxOk 6
      ⟨18263, 18775, 1024, 31, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_88 :
    pcp000_odBoxOk 6
      ⟨18775, 19287, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_89 :
    pcp000_odBoxOk 6
      ⟨19287, 19799, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_90 :
    pcp000_odBoxOk 6
      ⟨19799, 20311, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_91 :
    pcp000_odBoxOk 6
      ⟨20311, 20823, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_92 :
    pcp000_odBoxOk 6
      ⟨20823, 21335, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_93 :
    pcp000_odBoxOk 6
      ⟨21335, 21847, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_94 :
    pcp000_odBoxOk 6
      ⟨21847, 22359, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_95 :
    pcp000_odBoxOk 6
      ⟨22359, 23383, 1024, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_96 :
    pcp000_odBoxOk 6
      ⟨23383, 24407, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_97 :
    pcp000_odBoxOk 6
      ⟨24407, 25431, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_98 :
    pcp000_odBoxOk 6
      ⟨25431, 26455, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_99 :
    pcp000_odBoxOk 6
      ⟨26455, 27479, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_100 :
    pcp000_odBoxOk 6
      ⟨27479, 28503, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_101 :
    pcp000_odBoxOk 6
      ⟨28503, 29527, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_102 :
    pcp000_odBoxOk 6
      ⟨29527, 30551, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_103 :
    pcp000_odBoxOk 6
      ⟨30551, 31575, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_104 :
    pcp000_odBoxOk 6
      ⟨31575, 32599, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_105 :
    pcp000_odBoxOk 6
      ⟨32599, 33623, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_106 :
    pcp000_odBoxOk 6
      ⟨33623, 34647, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_107 :
    pcp000_odBoxOk 6
      ⟨34647, 35671, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_108 :
    pcp000_odBoxOk 6
      ⟨35671, 36695, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_109 :
    pcp000_odBoxOk 6
      ⟨36695, 38743, 1024, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_110 :
    pcp000_odBoxOk 6
      ⟨38743, 40791, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_111 :
    pcp000_odBoxOk 6
      ⟨40791, 42839, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_112 :
    pcp000_odBoxOk 6
      ⟨42839, 44887, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_113 :
    pcp000_odBoxOk 6
      ⟨44887, 46935, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od6_s1_114 :
    pcp000_odBoxOk 6
      ⟨46935, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp000_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨8137, 8139, 1024, 47, 12, 1, false⟩, ⟨8139, 8143, 1024, 47, 12, 1, false⟩,
   ⟨8143, 8151, 1024, 41, 12, 1, false⟩, ⟨8151, 8167, 1024, 41, 12, 1, false⟩,
   ⟨8167, 8183, 1024, 41, 11, 1, false⟩, ⟨8183, 8215, 1024, 41, 12, 1, false⟩,
   ⟨8215, 8247, 1024, 40, 11, 1, false⟩, ⟨8247, 8279, 1024, 40, 10, 1, false⟩,
   ⟨8279, 8311, 1024, 40, 9, 1, false⟩, ⟨8311, 8375, 1024, 40, 11, 1, false⟩,
   ⟨8375, 8439, 1024, 40, 10, 1, false⟩, ⟨8439, 8503, 1024, 40, 9, 1, false⟩,
   ⟨8503, 8567, 1024, 40, 9, 1, false⟩, ⟨8567, 8631, 1024, 40, 8, 1, false⟩,
   ⟨8631, 8695, 1024, 40, 8, 1, false⟩, ⟨8695, 8823, 1024, 40, 10, 1, false⟩,
   ⟨8823, 8951, 1024, 40, 9, 1, false⟩, ⟨8951, 9079, 1024, 40, 8, 1, false⟩,
   ⟨9079, 9207, 1024, 40, 8, 1, false⟩, ⟨9207, 9335, 1024, 40, 8, 1, false⟩,
   ⟨9335, 9463, 1024, 39, 7, 1, false⟩, ⟨9463, 9591, 1024, 39, 7, 1, false⟩,
   ⟨9591, 9719, 1024, 39, 7, 1, false⟩, ⟨9719, 9847, 1024, 39, 7, 1, false⟩,
   ⟨9847, 9975, 1024, 39, 7, 1, false⟩, ⟨9975, 10103, 1024, 39, 7, 1, false⟩,
   ⟨10103, 10231, 1024, 39, 7, 1, false⟩, ⟨10231, 10359, 1024, 39, 7, 1, false⟩,
   ⟨10359, 10487, 1024, 38, 7, 1, false⟩, ⟨10487, 10615, 1024, 38, 7, 1, false⟩,
   ⟨10615, 10743, 1024, 38, 7, 1, false⟩, ⟨10743, 10871, 1024, 38, 7, 1, false⟩,
   ⟨10871, 10999, 1024, 38, 7, 1, false⟩, ⟨10999, 11127, 1024, 38, 7, 1, false⟩,
   ⟨11127, 11255, 1024, 38, 7, 1, false⟩, ⟨11255, 11383, 1024, 38, 7, 1, false⟩,
   ⟨11383, 11511, 1024, 37, 8, 1, false⟩, ⟨11511, 11639, 1024, 37, 8, 1, false⟩,
   ⟨11639, 11767, 1024, 37, 9, 1, false⟩, ⟨11767, 11831, 1024, 37, 7, 1, false⟩,
   ⟨11831, 11895, 1024, 37, 7, 1, false⟩, ⟨11895, 11959, 1024, 37, 7, 1, false⟩,
   ⟨11959, 12023, 1024, 37, 8, 1, false⟩, ⟨12023, 12087, 1024, 37, 8, 1, false⟩,
   ⟨12087, 12151, 1024, 37, 8, 1, false⟩, ⟨12151, 12215, 1024, 37, 9, 1, false⟩,
   ⟨12215, 12279, 1024, 37, 9, 1, false⟩, ⟨12279, 12343, 1024, 37, 11, 1, false⟩,
   ⟨12343, 12375, 1024, 36, 9, 1, false⟩, ⟨12375, 12407, 1024, 36, 9, 1, false⟩,
   ⟨12407, 12439, 1024, 36, 9, 1, false⟩, ⟨12439, 12471, 1024, 36, 9, 1, false⟩,
   ⟨12471, 12503, 1024, 36, 9, 1, false⟩, ⟨12503, 12535, 1024, 36, 9, 1, false⟩,
   ⟨12535, 12567, 1024, 36, 9, 1, false⟩, ⟨12567, 12599, 1024, 36, 9, 1, false⟩,
   ⟨12599, 12631, 1024, 36, 9, 1, false⟩, ⟨12631, 12663, 1024, 36, 9, 1, false⟩,
   ⟨12663, 12695, 1024, 36, 9, 1, false⟩, ⟨12695, 12759, 1024, 36, 11, 1, false⟩]
def pcp000_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨12759, 12823, 1024, 36, 9, 1, false⟩, ⟨12823, 12887, 1024, 36, 9, 1, false⟩,
   ⟨12887, 12951, 1024, 36, 8, 1, false⟩, ⟨12951, 13015, 1024, 36, 7, 1, false⟩,
   ⟨13015, 13079, 1024, 36, 7, 1, false⟩, ⟨13079, 13143, 1024, 36, 7, 1, false⟩,
   ⟨13143, 13271, 1024, 36, 9, 1, false⟩, ⟨13271, 13399, 1024, 36, 8, 1, false⟩,
   ⟨13399, 13527, 1024, 35, 7, 1, false⟩, ⟨13527, 13655, 1024, 35, 7, 1, false⟩,
   ⟨13655, 13783, 1024, 35, 7, 1, false⟩, ⟨13783, 13911, 1024, 35, 6, 1, false⟩,
   ⟨13911, 14039, 1024, 35, 6, 1, false⟩, ⟨14039, 14167, 1024, 35, 6, 1, false⟩,
   ⟨14167, 14423, 1024, 35, 8, 1, false⟩, ⟨14423, 14679, 1024, 34, 7, 1, false⟩,
   ⟨14679, 14935, 1024, 34, 6, 1, false⟩, ⟨14935, 15191, 1024, 34, 6, 1, false⟩,
   ⟨15191, 15447, 1024, 34, 6, 1, false⟩, ⟨15447, 15703, 1024, 33, 5, 1, false⟩,
   ⟨15703, 15959, 1024, 33, 5, 1, false⟩, ⟨15959, 16215, 1024, 33, 5, 1, false⟩,
   ⟨16215, 16471, 1024, 33, 5, 1, false⟩, ⟨16471, 16727, 1024, 32, 5, 1, false⟩,
   ⟨16727, 17239, 1024, 32, 7, 1, false⟩, ⟨17239, 17751, 1024, 32, 6, 1, false⟩,
   ⟨17751, 18263, 1024, 31, 5, 1, false⟩, ⟨18263, 18775, 1024, 31, 8, 0, false⟩,
   ⟨18775, 19287, 1024, 30, 6, 0, false⟩, ⟨19287, 19799, 1024, 30, 5, 0, false⟩,
   ⟨19799, 20311, 1024, 29, 5, 0, false⟩, ⟨20311, 20823, 1024, 29, 5, 0, false⟩,
   ⟨20823, 21335, 1024, 28, 5, 0, false⟩, ⟨21335, 21847, 1024, 28, 5, 0, false⟩,
   ⟨21847, 22359, 1024, 27, 4, 0, false⟩, ⟨22359, 23383, 1024, 27, 7, 1, false⟩,
   ⟨23383, 24407, 1024, 26, 6, 0, false⟩, ⟨24407, 25431, 1024, 25, 5, 0, false⟩,
   ⟨25431, 26455, 1024, 24, 5, 0, false⟩, ⟨26455, 27479, 1024, 23, 5, 0, false⟩,
   ⟨27479, 28503, 1024, 22, 5, 0, false⟩, ⟨28503, 29527, 1024, 21, 5, 0, false⟩,
   ⟨29527, 30551, 1024, 20, 4, 0, false⟩, ⟨30551, 31575, 1024, 19, 4, 0, false⟩,
   ⟨31575, 32599, 1024, 18, 4, 0, false⟩, ⟨32599, 33623, 1024, 17, 4, 0, false⟩,
   ⟨33623, 34647, 1024, 16, 4, 0, false⟩, ⟨34647, 35671, 1024, 15, 4, 0, false⟩,
   ⟨35671, 36695, 1024, 14, 4, 0, false⟩, ⟨36695, 38743, 1024, 13, 7, 0, false⟩,
   ⟨38743, 40791, 1024, 11, 5, 0, false⟩, ⟨40791, 42839, 1024, 9, 5, 0, false⟩,
   ⟨42839, 44887, 1024, 7, 5, 0, false⟩, ⟨44887, 46935, 1024, 5, 5, 0, false⟩,
   ⟨46935, 49152, 1024, 3, 3, 0, false⟩]
def pcp000_od6_s1_boxes : List OddFastBox :=
  pcp000_od6_s1_boxes_c0 ++ pcp000_od6_s1_boxes_c1
private theorem pcp000_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 6 48 1 49152 1024
      12759 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 6 48 1 49152 1024
      8137 1024 (pcp000_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_59 <|
  hr
private theorem pcp000_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 6 48 1 49152 1024
      12759 1024 pcp000_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od6_s1_114 <|
  checkOddSegFast_nil (by decide)
theorem pcp000_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 6 48 1 49152 1024
      8137 1024 pcp000_od6_s1_boxes = true :=
  pcp000_od6_s1_ok_s0 <|
  pcp000_od6_s1_ok_last

theorem pcp000_od6_s1 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 6
        8137 1024 49152 1024) :=
  pcp000_oddSeg 6 8137 1024 (by decide) 49152 1024 (by decide)
    pcp000_od6_s1_boxes rfl pcp000_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
