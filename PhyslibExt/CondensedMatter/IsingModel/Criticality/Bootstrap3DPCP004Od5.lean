/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP004Core

/-!
# Parent Odd Continuum Chunk 5 for `[1027/2000,103/200]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp004_od5_s0_0 :
    pcp004_odBoxOk 5
      ⟨48, 49, 8, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_1 :
    pcp004_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_2 :
    pcp004_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_3 :
    pcp004_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_4 :
    pcp004_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_5 :
    pcp004_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_6 :
    pcp004_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_7 :
    pcp004_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_8 :
    pcp004_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_9 :
    pcp004_odBoxOk 5
      ⟨820, 821, 128, 42, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp004_od5_s0_10 :
    pcp004_odBoxOk 5
      ⟨6568, 6569, 1024, 48, 16, 5, true⟩ = true := by
  decide +kernel
def pcp004_od5_s0_boxes : List OddFastBox :=
  [⟨48, 49, 8, 42, 13, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩, ⟨99, 100, 16, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 10, 1, true⟩, ⟨201, 202, 32, 42, 11, 1, true⟩,
   ⟨202, 203, 32, 42, 12, 1, true⟩, ⟨203, 204, 32, 42, 13, 1, true⟩,
   ⟨408, 409, 64, 42, 13, 1, true⟩, ⟨409, 410, 64, 42, 13, 4, true⟩,
   ⟨820, 821, 128, 42, 15, 5, true⟩, ⟨6568, 6569, 1024, 48, 16, 5, true⟩]
theorem pcp004_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 5 48 1 6569 1024 48 8 pcp004_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp004_od5_s0 :
    OnRect 1027 1030 2420 2440 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp004_alpha 48 1 5
        48 8 6569 1024) :=
  pcp004_oddSeg 5 48 8 (by decide) 6569 1024 (by decide)
    pcp004_od5_s0_boxes rfl pcp004_od5_s0_ok

theorem pcp004_od5_s1_0 :
    pcp004_odBoxOk 5
      ⟨6713, 6715, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_1 :
    pcp004_odBoxOk 5
      ⟨6715, 6719, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_2 :
    pcp004_odBoxOk 5
      ⟨6719, 6727, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_3 :
    pcp004_odBoxOk 5
      ⟨6727, 6743, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_4 :
    pcp004_odBoxOk 5
      ⟨6743, 6759, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_5 :
    pcp004_odBoxOk 5
      ⟨6759, 6775, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_6 :
    pcp004_odBoxOk 5
      ⟨6775, 6807, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_7 :
    pcp004_odBoxOk 5
      ⟨6807, 6839, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_8 :
    pcp004_odBoxOk 5
      ⟨6839, 6871, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_9 :
    pcp004_odBoxOk 5
      ⟨6871, 6903, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_10 :
    pcp004_odBoxOk 5
      ⟨6903, 6935, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_11 :
    pcp004_odBoxOk 5
      ⟨6935, 6967, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_12 :
    pcp004_odBoxOk 5
      ⟨6967, 6999, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_13 :
    pcp004_odBoxOk 5
      ⟨6999, 7031, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_14 :
    pcp004_odBoxOk 5
      ⟨7031, 7095, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_15 :
    pcp004_odBoxOk 5
      ⟨7095, 7159, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_16 :
    pcp004_odBoxOk 5
      ⟨7159, 7223, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_17 :
    pcp004_odBoxOk 5
      ⟨7223, 7287, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_18 :
    pcp004_odBoxOk 5
      ⟨7287, 7351, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_19 :
    pcp004_odBoxOk 5
      ⟨7351, 7415, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_20 :
    pcp004_odBoxOk 5
      ⟨7415, 7479, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_21 :
    pcp004_odBoxOk 5
      ⟨7479, 7543, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_22 :
    pcp004_odBoxOk 5
      ⟨7543, 7607, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_23 :
    pcp004_odBoxOk 5
      ⟨7607, 7671, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_24 :
    pcp004_odBoxOk 5
      ⟨7671, 7735, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_25 :
    pcp004_odBoxOk 5
      ⟨7735, 7799, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_26 :
    pcp004_odBoxOk 5
      ⟨7799, 7863, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_27 :
    pcp004_odBoxOk 5
      ⟨7863, 7927, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_28 :
    pcp004_odBoxOk 5
      ⟨7927, 7991, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_29 :
    pcp004_odBoxOk 5
      ⟨7991, 8055, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_30 :
    pcp004_odBoxOk 5
      ⟨8055, 8119, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_31 :
    pcp004_odBoxOk 5
      ⟨8119, 8183, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_32 :
    pcp004_odBoxOk 5
      ⟨8183, 8247, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_33 :
    pcp004_odBoxOk 5
      ⟨8247, 8311, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_34 :
    pcp004_odBoxOk 5
      ⟨8311, 8375, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_35 :
    pcp004_odBoxOk 5
      ⟨8375, 8439, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_36 :
    pcp004_odBoxOk 5
      ⟨8439, 8503, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_37 :
    pcp004_odBoxOk 5
      ⟨8503, 8567, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_38 :
    pcp004_odBoxOk 5
      ⟨8567, 8631, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_39 :
    pcp004_odBoxOk 5
      ⟨8631, 8695, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_40 :
    pcp004_odBoxOk 5
      ⟨8695, 8759, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_41 :
    pcp004_odBoxOk 5
      ⟨8759, 8823, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_42 :
    pcp004_odBoxOk 5
      ⟨8823, 8887, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_43 :
    pcp004_odBoxOk 5
      ⟨8887, 8951, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_44 :
    pcp004_odBoxOk 5
      ⟨8951, 9015, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_45 :
    pcp004_odBoxOk 5
      ⟨9015, 9079, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_46 :
    pcp004_odBoxOk 5
      ⟨9079, 9143, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_47 :
    pcp004_odBoxOk 5
      ⟨9143, 9207, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_48 :
    pcp004_odBoxOk 5
      ⟨9207, 9271, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_49 :
    pcp004_odBoxOk 5
      ⟨9271, 9335, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_50 :
    pcp004_odBoxOk 5
      ⟨9335, 9399, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_51 :
    pcp004_odBoxOk 5
      ⟨9399, 9463, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_52 :
    pcp004_odBoxOk 5
      ⟨9463, 9591, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_53 :
    pcp004_odBoxOk 5
      ⟨9591, 9719, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_54 :
    pcp004_odBoxOk 5
      ⟨9719, 9847, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_55 :
    pcp004_odBoxOk 5
      ⟨9847, 9975, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_56 :
    pcp004_odBoxOk 5
      ⟨9975, 10103, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_57 :
    pcp004_odBoxOk 5
      ⟨10103, 10231, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_58 :
    pcp004_odBoxOk 5
      ⟨10231, 10359, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_59 :
    pcp004_odBoxOk 5
      ⟨10359, 10487, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_60 :
    pcp004_odBoxOk 5
      ⟨10487, 10615, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_61 :
    pcp004_odBoxOk 5
      ⟨10615, 10743, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_62 :
    pcp004_odBoxOk 5
      ⟨10743, 10871, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_63 :
    pcp004_odBoxOk 5
      ⟨10871, 10999, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_64 :
    pcp004_odBoxOk 5
      ⟨10999, 11255, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_65 :
    pcp004_odBoxOk 5
      ⟨11255, 11511, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_66 :
    pcp004_odBoxOk 5
      ⟨11511, 11767, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_67 :
    pcp004_odBoxOk 5
      ⟨11767, 12023, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_68 :
    pcp004_odBoxOk 5
      ⟨12023, 12279, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_69 :
    pcp004_odBoxOk 5
      ⟨12279, 12535, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_70 :
    pcp004_odBoxOk 5
      ⟨12535, 12791, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_71 :
    pcp004_odBoxOk 5
      ⟨12791, 13047, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_72 :
    pcp004_odBoxOk 5
      ⟨13047, 13303, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_73 :
    pcp004_odBoxOk 5
      ⟨13303, 13559, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_74 :
    pcp004_odBoxOk 5
      ⟨13559, 13815, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_75 :
    pcp004_odBoxOk 5
      ⟨13815, 14071, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_76 :
    pcp004_odBoxOk 5
      ⟨14071, 14583, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_77 :
    pcp004_odBoxOk 5
      ⟨14583, 15095, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_78 :
    pcp004_odBoxOk 5
      ⟨15095, 15607, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_79 :
    pcp004_odBoxOk 5
      ⟨15607, 16119, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_80 :
    pcp004_odBoxOk 5
      ⟨16119, 16631, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_81 :
    pcp004_odBoxOk 5
      ⟨16631, 17143, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_82 :
    pcp004_odBoxOk 5
      ⟨17143, 17655, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_83 :
    pcp004_odBoxOk 5
      ⟨17655, 18167, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_84 :
    pcp004_odBoxOk 5
      ⟨18167, 18679, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_85 :
    pcp004_odBoxOk 5
      ⟨18679, 19191, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_86 :
    pcp004_odBoxOk 5
      ⟨19191, 19703, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_87 :
    pcp004_odBoxOk 5
      ⟨19703, 20215, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_88 :
    pcp004_odBoxOk 5
      ⟨20215, 21239, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_89 :
    pcp004_odBoxOk 5
      ⟨21239, 22263, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_90 :
    pcp004_odBoxOk 5
      ⟨22263, 23287, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_91 :
    pcp004_odBoxOk 5
      ⟨23287, 24311, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_92 :
    pcp004_odBoxOk 5
      ⟨24311, 25335, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_93 :
    pcp004_odBoxOk 5
      ⟨25335, 26359, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_94 :
    pcp004_odBoxOk 5
      ⟨26359, 27383, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_95 :
    pcp004_odBoxOk 5
      ⟨27383, 28407, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_96 :
    pcp004_odBoxOk 5
      ⟨28407, 29431, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_97 :
    pcp004_odBoxOk 5
      ⟨29431, 30455, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_98 :
    pcp004_odBoxOk 5
      ⟨30455, 31479, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_99 :
    pcp004_odBoxOk 5
      ⟨31479, 32503, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_100 :
    pcp004_odBoxOk 5
      ⟨32503, 34551, 1024, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_101 :
    pcp004_odBoxOk 5
      ⟨34551, 36599, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_102 :
    pcp004_odBoxOk 5
      ⟨36599, 38647, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_103 :
    pcp004_odBoxOk 5
      ⟨38647, 40695, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_104 :
    pcp004_odBoxOk 5
      ⟨40695, 42743, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_105 :
    pcp004_odBoxOk 5
      ⟨42743, 44791, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_106 :
    pcp004_odBoxOk 5
      ⟨44791, 46839, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od5_s1_107 :
    pcp004_odBoxOk 5
      ⟨46839, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp004_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨6713, 6715, 1024, 48, 14, 1, false⟩, ⟨6715, 6719, 1024, 48, 14, 1, false⟩,
   ⟨6719, 6727, 1024, 42, 14, 1, false⟩, ⟨6727, 6743, 1024, 42, 14, 1, false⟩,
   ⟨6743, 6759, 1024, 42, 12, 1, false⟩, ⟨6759, 6775, 1024, 42, 12, 1, false⟩,
   ⟨6775, 6807, 1024, 42, 14, 1, false⟩, ⟨6807, 6839, 1024, 42, 12, 1, false⟩,
   ⟨6839, 6871, 1024, 42, 11, 1, false⟩, ⟨6871, 6903, 1024, 42, 11, 1, false⟩,
   ⟨6903, 6935, 1024, 42, 10, 1, false⟩, ⟨6935, 6967, 1024, 42, 10, 1, false⟩,
   ⟨6967, 6999, 1024, 42, 10, 1, false⟩, ⟨6999, 7031, 1024, 42, 10, 1, false⟩,
   ⟨7031, 7095, 1024, 42, 12, 1, false⟩, ⟨7095, 7159, 1024, 42, 11, 1, false⟩,
   ⟨7159, 7223, 1024, 42, 10, 1, false⟩, ⟨7223, 7287, 1024, 41, 10, 1, false⟩,
   ⟨7287, 7351, 1024, 41, 10, 1, false⟩, ⟨7351, 7415, 1024, 41, 10, 1, false⟩,
   ⟨7415, 7479, 1024, 41, 10, 1, false⟩, ⟨7479, 7543, 1024, 41, 10, 1, false⟩,
   ⟨7543, 7607, 1024, 41, 10, 1, false⟩, ⟨7607, 7671, 1024, 41, 10, 1, false⟩,
   ⟨7671, 7735, 1024, 41, 10, 1, false⟩, ⟨7735, 7799, 1024, 41, 10, 1, false⟩,
   ⟨7799, 7863, 1024, 41, 10, 1, false⟩, ⟨7863, 7927, 1024, 41, 10, 1, false⟩,
   ⟨7927, 7991, 1024, 41, 10, 1, false⟩, ⟨7991, 8055, 1024, 41, 10, 1, false⟩,
   ⟨8055, 8119, 1024, 41, 11, 1, false⟩, ⟨8119, 8183, 1024, 41, 11, 1, false⟩,
   ⟨8183, 8247, 1024, 41, 12, 1, false⟩, ⟨8247, 8311, 1024, 40, 12, 1, false⟩,
   ⟨8311, 8375, 1024, 40, 13, 1, false⟩, ⟨8375, 8439, 1024, 40, 13, 1, false⟩,
   ⟨8439, 8503, 1024, 40, 12, 1, false⟩, ⟨8503, 8567, 1024, 40, 12, 1, false⟩,
   ⟨8567, 8631, 1024, 40, 11, 1, false⟩, ⟨8631, 8695, 1024, 40, 10, 1, false⟩,
   ⟨8695, 8759, 1024, 40, 10, 1, false⟩, ⟨8759, 8823, 1024, 40, 10, 1, false⟩,
   ⟨8823, 8887, 1024, 40, 9, 1, false⟩, ⟨8887, 8951, 1024, 40, 9, 1, false⟩,
   ⟨8951, 9015, 1024, 40, 9, 1, false⟩, ⟨9015, 9079, 1024, 40, 8, 1, false⟩,
   ⟨9079, 9143, 1024, 40, 8, 1, false⟩, ⟨9143, 9207, 1024, 40, 8, 1, false⟩,
   ⟨9207, 9271, 1024, 40, 8, 1, false⟩, ⟨9271, 9335, 1024, 39, 8, 1, false⟩,
   ⟨9335, 9399, 1024, 39, 7, 1, false⟩, ⟨9399, 9463, 1024, 39, 7, 1, false⟩,
   ⟨9463, 9591, 1024, 39, 10, 1, false⟩, ⟨9591, 9719, 1024, 39, 9, 1, false⟩,
   ⟨9719, 9847, 1024, 39, 8, 1, false⟩, ⟨9847, 9975, 1024, 39, 7, 1, false⟩,
   ⟨9975, 10103, 1024, 39, 7, 1, false⟩, ⟨10103, 10231, 1024, 39, 7, 1, false⟩,
   ⟨10231, 10359, 1024, 39, 7, 1, false⟩, ⟨10359, 10487, 1024, 38, 7, 1, false⟩]
def pcp004_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨10487, 10615, 1024, 38, 7, 1, false⟩, ⟨10615, 10743, 1024, 38, 6, 1, false⟩,
   ⟨10743, 10871, 1024, 38, 6, 1, false⟩, ⟨10871, 10999, 1024, 38, 6, 1, false⟩,
   ⟨10999, 11255, 1024, 38, 9, 1, false⟩, ⟨11255, 11511, 1024, 38, 7, 1, false⟩,
   ⟨11511, 11767, 1024, 37, 7, 1, false⟩, ⟨11767, 12023, 1024, 37, 7, 1, false⟩,
   ⟨12023, 12279, 1024, 37, 6, 1, false⟩, ⟨12279, 12535, 1024, 37, 6, 1, false⟩,
   ⟨12535, 12791, 1024, 36, 6, 1, false⟩, ⟨12791, 13047, 1024, 36, 5, 1, false⟩,
   ⟨13047, 13303, 1024, 36, 5, 1, false⟩, ⟨13303, 13559, 1024, 36, 5, 1, false⟩,
   ⟨13559, 13815, 1024, 35, 5, 1, false⟩, ⟨13815, 14071, 1024, 35, 5, 1, false⟩,
   ⟨14071, 14583, 1024, 35, 8, 1, false⟩, ⟨14583, 15095, 1024, 34, 7, 1, false⟩,
   ⟨15095, 15607, 1024, 34, 6, 1, false⟩, ⟨15607, 16119, 1024, 33, 6, 1, false⟩,
   ⟨16119, 16631, 1024, 33, 5, 1, false⟩, ⟨16631, 17143, 1024, 32, 5, 1, false⟩,
   ⟨17143, 17655, 1024, 32, 5, 1, false⟩, ⟨17655, 18167, 1024, 31, 5, 1, false⟩,
   ⟨18167, 18679, 1024, 31, 5, 1, false⟩, ⟨18679, 19191, 1024, 30, 8, 0, false⟩,
   ⟨19191, 19703, 1024, 30, 6, 0, false⟩, ⟨19703, 20215, 1024, 29, 5, 0, false⟩,
   ⟨20215, 21239, 1024, 29, 7, 1, false⟩, ⟨21239, 22263, 1024, 28, 6, 1, false⟩,
   ⟨22263, 23287, 1024, 27, 6, 1, false⟩, ⟨23287, 24311, 1024, 26, 6, 0, false⟩,
   ⟨24311, 25335, 1024, 25, 5, 0, false⟩, ⟨25335, 26359, 1024, 24, 5, 0, false⟩,
   ⟨26359, 27383, 1024, 23, 5, 0, false⟩, ⟨27383, 28407, 1024, 22, 5, 0, false⟩,
   ⟨28407, 29431, 1024, 21, 4, 0, false⟩, ⟨29431, 30455, 1024, 20, 4, 0, false⟩,
   ⟨30455, 31479, 1024, 19, 4, 0, false⟩, ⟨31479, 32503, 1024, 18, 4, 0, false⟩,
   ⟨32503, 34551, 1024, 17, 7, 1, false⟩, ⟨34551, 36599, 1024, 15, 6, 0, false⟩,
   ⟨36599, 38647, 1024, 13, 6, 0, false⟩, ⟨38647, 40695, 1024, 11, 5, 0, false⟩,
   ⟨40695, 42743, 1024, 9, 5, 0, false⟩, ⟨42743, 44791, 1024, 7, 5, 0, false⟩,
   ⟨44791, 46839, 1024, 5, 4, 0, false⟩, ⟨46839, 49152, 1024, 3, 3, 0, false⟩]
def pcp004_od5_s1_boxes : List OddFastBox :=
  pcp004_od5_s1_boxes_c0 ++ pcp004_od5_s1_boxes_c1
private theorem pcp004_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 5 48 1 49152 1024
      10487 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 5 48 1 49152 1024
      6713 1024 (pcp004_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_59 <|
  hr
private theorem pcp004_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 5 48 1 49152 1024
      10487 1024 pcp004_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od5_s1_107 <|
  checkOddSegFast_nil (by decide)
theorem pcp004_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 5 48 1 49152 1024
      6713 1024 pcp004_od5_s1_boxes = true :=
  pcp004_od5_s1_ok_s0 <|
  pcp004_od5_s1_ok_last

theorem pcp004_od5_s1 :
    OnRect 1027 1030 2420 2440 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp004_alpha 48 1 5
        6713 1024 49152 1024) :=
  pcp004_oddSeg 5 6713 1024 (by decide) 49152 1024 (by decide)
    pcp004_od5_s1_boxes rfl pcp004_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
