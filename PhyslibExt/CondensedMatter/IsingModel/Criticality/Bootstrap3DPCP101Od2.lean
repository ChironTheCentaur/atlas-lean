/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP101Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp101_od2_s0_0 :
    pcp101_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp101_od2_s0_1 :
    pcp101_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od2_s0_2 :
    pcp101_odBoxOk 2
      ⟨102, 103, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od2_s0_3 :
    pcp101_odBoxOk 2
      ⟨206, 207, 64, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od2_s0_4 :
    pcp101_odBoxOk 2
      ⟨414, 415, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od2_s0_5 :
    pcp101_odBoxOk 2
      ⟨3320, 3321, 1024, 51, 14, 4, true⟩ = true := by
  decide +kernel
def pcp101_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 13, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨102, 103, 32, 45, 11, 1, true⟩,
   ⟨206, 207, 64, 45, 12, 1, true⟩, ⟨414, 415, 128, 45, 16, 1, true⟩,
   ⟨3320, 3321, 1024, 51, 14, 4, true⟩]
theorem pcp101_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 2 48 1 3321 1024 24 8 pcp101_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od2_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 2
        24 8 3321 1024) :=
  pcp101_oddSeg 2 24 8 (by decide) 3321 1024 (by decide)
    pcp101_od2_s0_boxes rfl pcp101_od2_s0_ok

theorem pcp101_od2_s1_0 :
    pcp101_odBoxOk 2
      ⟨5177, 5179, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_1 :
    pcp101_odBoxOk 2
      ⟨5179, 5183, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_2 :
    pcp101_odBoxOk 2
      ⟨5183, 5191, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_3 :
    pcp101_odBoxOk 2
      ⟨5191, 5207, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_4 :
    pcp101_odBoxOk 2
      ⟨5207, 5239, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_5 :
    pcp101_odBoxOk 2
      ⟨5239, 5271, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_6 :
    pcp101_odBoxOk 2
      ⟨5271, 5303, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_7 :
    pcp101_odBoxOk 2
      ⟨5303, 5335, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_8 :
    pcp101_odBoxOk 2
      ⟨5335, 5367, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_9 :
    pcp101_odBoxOk 2
      ⟨5367, 5399, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_10 :
    pcp101_odBoxOk 2
      ⟨5399, 5431, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_11 :
    pcp101_odBoxOk 2
      ⟨5431, 5495, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_12 :
    pcp101_odBoxOk 2
      ⟨5495, 5559, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_13 :
    pcp101_odBoxOk 2
      ⟨5559, 5623, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_14 :
    pcp101_odBoxOk 2
      ⟨5623, 5687, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_15 :
    pcp101_odBoxOk 2
      ⟨5687, 5751, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_16 :
    pcp101_odBoxOk 2
      ⟨5751, 5815, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_17 :
    pcp101_odBoxOk 2
      ⟨5815, 5879, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_18 :
    pcp101_odBoxOk 2
      ⟨5879, 5943, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_19 :
    pcp101_odBoxOk 2
      ⟨5943, 6007, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_20 :
    pcp101_odBoxOk 2
      ⟨6007, 6071, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_21 :
    pcp101_odBoxOk 2
      ⟨6071, 6135, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_22 :
    pcp101_odBoxOk 2
      ⟨6135, 6199, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_23 :
    pcp101_odBoxOk 2
      ⟨6199, 6263, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_24 :
    pcp101_odBoxOk 2
      ⟨6263, 6327, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_25 :
    pcp101_odBoxOk 2
      ⟨6327, 6391, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_26 :
    pcp101_odBoxOk 2
      ⟨6391, 6455, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_27 :
    pcp101_odBoxOk 2
      ⟨6455, 6519, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_28 :
    pcp101_odBoxOk 2
      ⟨6519, 6583, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_29 :
    pcp101_odBoxOk 2
      ⟨6583, 6647, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_30 :
    pcp101_odBoxOk 2
      ⟨6647, 6711, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_31 :
    pcp101_odBoxOk 2
      ⟨6711, 6775, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_32 :
    pcp101_odBoxOk 2
      ⟨6775, 6839, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_33 :
    pcp101_odBoxOk 2
      ⟨6839, 6903, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_34 :
    pcp101_odBoxOk 2
      ⟨6903, 6967, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_35 :
    pcp101_odBoxOk 2
      ⟨6967, 7031, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_36 :
    pcp101_odBoxOk 2
      ⟨7031, 7095, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_37 :
    pcp101_odBoxOk 2
      ⟨7095, 7159, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_38 :
    pcp101_odBoxOk 2
      ⟨7159, 7223, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_39 :
    pcp101_odBoxOk 2
      ⟨7223, 7287, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_40 :
    pcp101_odBoxOk 2
      ⟨7287, 7351, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_41 :
    pcp101_odBoxOk 2
      ⟨7351, 7415, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_42 :
    pcp101_odBoxOk 2
      ⟨7415, 7479, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_43 :
    pcp101_odBoxOk 2
      ⟨7479, 7543, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_44 :
    pcp101_odBoxOk 2
      ⟨7543, 7607, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_45 :
    pcp101_odBoxOk 2
      ⟨7607, 7671, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_46 :
    pcp101_odBoxOk 2
      ⟨7671, 7735, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_47 :
    pcp101_odBoxOk 2
      ⟨7735, 7863, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_48 :
    pcp101_odBoxOk 2
      ⟨7863, 7991, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_49 :
    pcp101_odBoxOk 2
      ⟨7991, 8119, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_50 :
    pcp101_odBoxOk 2
      ⟨8119, 8247, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_51 :
    pcp101_odBoxOk 2
      ⟨8247, 8375, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_52 :
    pcp101_odBoxOk 2
      ⟨8375, 8503, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_53 :
    pcp101_odBoxOk 2
      ⟨8503, 8631, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_54 :
    pcp101_odBoxOk 2
      ⟨8631, 8759, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_55 :
    pcp101_odBoxOk 2
      ⟨8759, 8887, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_56 :
    pcp101_odBoxOk 2
      ⟨8887, 9015, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_57 :
    pcp101_odBoxOk 2
      ⟨9015, 9143, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_58 :
    pcp101_odBoxOk 2
      ⟨9143, 9271, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_59 :
    pcp101_odBoxOk 2
      ⟨9271, 9399, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_60 :
    pcp101_odBoxOk 2
      ⟨9399, 9527, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_61 :
    pcp101_odBoxOk 2
      ⟨9527, 9655, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_62 :
    pcp101_odBoxOk 2
      ⟨9655, 9783, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_63 :
    pcp101_odBoxOk 2
      ⟨9783, 9911, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_64 :
    pcp101_odBoxOk 2
      ⟨9911, 10039, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_65 :
    pcp101_odBoxOk 2
      ⟨10039, 10167, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_66 :
    pcp101_odBoxOk 2
      ⟨10167, 10295, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_67 :
    pcp101_odBoxOk 2
      ⟨10295, 10423, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_68 :
    pcp101_odBoxOk 2
      ⟨10423, 10679, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_69 :
    pcp101_odBoxOk 2
      ⟨10679, 10935, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_70 :
    pcp101_odBoxOk 2
      ⟨10935, 11191, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_71 :
    pcp101_odBoxOk 2
      ⟨11191, 11447, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_72 :
    pcp101_odBoxOk 2
      ⟨11447, 11703, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_73 :
    pcp101_odBoxOk 2
      ⟨11703, 11959, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_74 :
    pcp101_odBoxOk 2
      ⟨11959, 12215, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_75 :
    pcp101_odBoxOk 2
      ⟨12215, 12471, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_76 :
    pcp101_odBoxOk 2
      ⟨12471, 12727, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_77 :
    pcp101_odBoxOk 2
      ⟨12727, 12983, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_78 :
    pcp101_odBoxOk 2
      ⟨12983, 13239, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_79 :
    pcp101_odBoxOk 2
      ⟨13239, 13495, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_80 :
    pcp101_odBoxOk 2
      ⟨13495, 13751, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_81 :
    pcp101_odBoxOk 2
      ⟨13751, 14007, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_82 :
    pcp101_odBoxOk 2
      ⟨14007, 14263, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_83 :
    pcp101_odBoxOk 2
      ⟨14263, 14775, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_84 :
    pcp101_odBoxOk 2
      ⟨14775, 15287, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_85 :
    pcp101_odBoxOk 2
      ⟨15287, 15799, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_86 :
    pcp101_odBoxOk 2
      ⟨15799, 16311, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_87 :
    pcp101_odBoxOk 2
      ⟨16311, 16823, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_88 :
    pcp101_odBoxOk 2
      ⟨16823, 17335, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_89 :
    pcp101_odBoxOk 2
      ⟨17335, 17847, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_90 :
    pcp101_odBoxOk 2
      ⟨17847, 18359, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_91 :
    pcp101_odBoxOk 2
      ⟨18359, 18871, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_92 :
    pcp101_odBoxOk 2
      ⟨18871, 19383, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_93 :
    pcp101_odBoxOk 2
      ⟨19383, 19895, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_94 :
    pcp101_odBoxOk 2
      ⟨19895, 20407, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_95 :
    pcp101_odBoxOk 2
      ⟨20407, 20919, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_96 :
    pcp101_odBoxOk 2
      ⟨20919, 21943, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_97 :
    pcp101_odBoxOk 2
      ⟨21943, 22967, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_98 :
    pcp101_odBoxOk 2
      ⟨22967, 23991, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_99 :
    pcp101_odBoxOk 2
      ⟨23991, 25015, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_100 :
    pcp101_odBoxOk 2
      ⟨25015, 26039, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_101 :
    pcp101_odBoxOk 2
      ⟨26039, 27063, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_102 :
    pcp101_odBoxOk 2
      ⟨27063, 28087, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_103 :
    pcp101_odBoxOk 2
      ⟨28087, 29111, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_104 :
    pcp101_odBoxOk 2
      ⟨29111, 30135, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_105 :
    pcp101_odBoxOk 2
      ⟨30135, 31159, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_106 :
    pcp101_odBoxOk 2
      ⟨31159, 32183, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_107 :
    pcp101_odBoxOk 2
      ⟨32183, 33207, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_108 :
    pcp101_odBoxOk 2
      ⟨33207, 34231, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_109 :
    pcp101_odBoxOk 2
      ⟨34231, 36279, 1024, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_110 :
    pcp101_odBoxOk 2
      ⟨36279, 38327, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_111 :
    pcp101_odBoxOk 2
      ⟨38327, 40375, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_112 :
    pcp101_odBoxOk 2
      ⟨40375, 42423, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_113 :
    pcp101_odBoxOk 2
      ⟨42423, 44471, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_114 :
    pcp101_odBoxOk 2
      ⟨44471, 46519, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od2_s1_115 :
    pcp101_odBoxOk 2
      ⟨46519, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp101_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5177, 5179, 1024, 49, 13, 1, false⟩, ⟨5179, 5183, 1024, 49, 13, 1, false⟩,
   ⟨5183, 5191, 1024, 43, 12, 1, false⟩, ⟨5191, 5207, 1024, 43, 12, 1, false⟩,
   ⟨5207, 5239, 1024, 43, 15, 1, false⟩, ⟨5239, 5271, 1024, 43, 12, 1, false⟩,
   ⟨5271, 5303, 1024, 43, 11, 1, false⟩, ⟨5303, 5335, 1024, 43, 11, 1, false⟩,
   ⟨5335, 5367, 1024, 43, 11, 1, false⟩, ⟨5367, 5399, 1024, 43, 10, 1, false⟩,
   ⟨5399, 5431, 1024, 43, 10, 1, false⟩, ⟨5431, 5495, 1024, 43, 14, 1, false⟩,
   ⟨5495, 5559, 1024, 43, 11, 1, false⟩, ⟨5559, 5623, 1024, 43, 11, 1, false⟩,
   ⟨5623, 5687, 1024, 43, 10, 1, false⟩, ⟨5687, 5751, 1024, 43, 10, 1, false⟩,
   ⟨5751, 5815, 1024, 43, 9, 1, false⟩, ⟨5815, 5879, 1024, 43, 9, 1, false⟩,
   ⟨5879, 5943, 1024, 43, 9, 1, false⟩, ⟨5943, 6007, 1024, 43, 9, 1, false⟩,
   ⟨6007, 6071, 1024, 43, 9, 1, false⟩, ⟨6071, 6135, 1024, 43, 9, 1, false⟩,
   ⟨6135, 6199, 1024, 43, 9, 1, false⟩, ⟨6199, 6263, 1024, 42, 9, 1, false⟩,
   ⟨6263, 6327, 1024, 42, 9, 1, false⟩, ⟨6327, 6391, 1024, 42, 9, 1, false⟩,
   ⟨6391, 6455, 1024, 42, 9, 1, false⟩, ⟨6455, 6519, 1024, 42, 9, 1, false⟩,
   ⟨6519, 6583, 1024, 42, 9, 1, false⟩, ⟨6583, 6647, 1024, 42, 9, 1, false⟩,
   ⟨6647, 6711, 1024, 42, 8, 1, false⟩, ⟨6711, 6775, 1024, 42, 8, 1, false⟩,
   ⟨6775, 6839, 1024, 42, 8, 1, false⟩, ⟨6839, 6903, 1024, 42, 8, 1, false⟩,
   ⟨6903, 6967, 1024, 42, 8, 1, false⟩, ⟨6967, 7031, 1024, 42, 8, 1, false⟩,
   ⟨7031, 7095, 1024, 42, 8, 1, false⟩, ⟨7095, 7159, 1024, 42, 8, 1, false⟩,
   ⟨7159, 7223, 1024, 42, 8, 1, false⟩, ⟨7223, 7287, 1024, 41, 7, 1, false⟩,
   ⟨7287, 7351, 1024, 41, 7, 1, false⟩, ⟨7351, 7415, 1024, 41, 7, 1, false⟩,
   ⟨7415, 7479, 1024, 41, 7, 1, false⟩, ⟨7479, 7543, 1024, 41, 7, 1, false⟩,
   ⟨7543, 7607, 1024, 41, 7, 1, false⟩, ⟨7607, 7671, 1024, 41, 7, 1, false⟩,
   ⟨7671, 7735, 1024, 41, 7, 1, false⟩, ⟨7735, 7863, 1024, 41, 11, 1, false⟩,
   ⟨7863, 7991, 1024, 41, 9, 1, false⟩, ⟨7991, 8119, 1024, 41, 9, 1, false⟩,
   ⟨8119, 8247, 1024, 41, 9, 1, false⟩, ⟨8247, 8375, 1024, 40, 8, 1, false⟩,
   ⟨8375, 8503, 1024, 40, 8, 1, false⟩, ⟨8503, 8631, 1024, 40, 8, 1, false⟩,
   ⟨8631, 8759, 1024, 40, 7, 1, false⟩, ⟨8759, 8887, 1024, 40, 7, 1, false⟩,
   ⟨8887, 9015, 1024, 40, 7, 1, false⟩, ⟨9015, 9143, 1024, 40, 7, 1, false⟩,
   ⟨9143, 9271, 1024, 40, 7, 1, false⟩, ⟨9271, 9399, 1024, 39, 7, 1, false⟩]
def pcp101_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨9399, 9527, 1024, 39, 7, 1, false⟩, ⟨9527, 9655, 1024, 39, 7, 1, false⟩,
   ⟨9655, 9783, 1024, 39, 7, 1, false⟩, ⟨9783, 9911, 1024, 39, 6, 1, false⟩,
   ⟨9911, 10039, 1024, 39, 6, 1, false⟩, ⟨10039, 10167, 1024, 39, 6, 1, false⟩,
   ⟨10167, 10295, 1024, 39, 6, 1, false⟩, ⟨10295, 10423, 1024, 38, 6, 1, false⟩,
   ⟨10423, 10679, 1024, 38, 9, 1, false⟩, ⟨10679, 10935, 1024, 38, 7, 1, false⟩,
   ⟨10935, 11191, 1024, 38, 7, 1, false⟩, ⟨11191, 11447, 1024, 38, 7, 1, false⟩,
   ⟨11447, 11703, 1024, 37, 6, 1, false⟩, ⟨11703, 11959, 1024, 37, 6, 1, false⟩,
   ⟨11959, 12215, 1024, 37, 6, 1, false⟩, ⟨12215, 12471, 1024, 37, 5, 1, false⟩,
   ⟨12471, 12727, 1024, 36, 5, 1, false⟩, ⟨12727, 12983, 1024, 36, 5, 1, false⟩,
   ⟨12983, 13239, 1024, 36, 5, 1, false⟩, ⟨13239, 13495, 1024, 36, 5, 1, false⟩,
   ⟨13495, 13751, 1024, 35, 5, 1, false⟩, ⟨13751, 14007, 1024, 35, 5, 1, false⟩,
   ⟨14007, 14263, 1024, 35, 5, 1, false⟩, ⟨14263, 14775, 1024, 35, 7, 1, false⟩,
   ⟨14775, 15287, 1024, 34, 6, 1, false⟩, ⟨15287, 15799, 1024, 34, 6, 1, false⟩,
   ⟨15799, 16311, 1024, 33, 5, 1, false⟩, ⟨16311, 16823, 1024, 33, 5, 1, false⟩,
   ⟨16823, 17335, 1024, 32, 5, 1, false⟩, ⟨17335, 17847, 1024, 32, 5, 1, false⟩,
   ⟨17847, 18359, 1024, 31, 5, 1, false⟩, ⟨18359, 18871, 1024, 31, 5, 1, false⟩,
   ⟨18871, 19383, 1024, 30, 5, 1, false⟩, ⟨19383, 19895, 1024, 30, 4, 1, false⟩,
   ⟨19895, 20407, 1024, 29, 4, 1, false⟩, ⟨20407, 20919, 1024, 29, 6, 0, false⟩,
   ⟨20919, 21943, 1024, 28, 7, 1, false⟩, ⟨21943, 22967, 1024, 27, 6, 1, false⟩,
   ⟨22967, 23991, 1024, 26, 5, 1, false⟩, ⟨23991, 25015, 1024, 25, 6, 0, false⟩,
   ⟨25015, 26039, 1024, 24, 5, 0, false⟩, ⟨26039, 27063, 1024, 23, 5, 0, false⟩,
   ⟨27063, 28087, 1024, 22, 5, 0, false⟩, ⟨28087, 29111, 1024, 21, 5, 0, false⟩,
   ⟨29111, 30135, 1024, 20, 4, 0, false⟩, ⟨30135, 31159, 1024, 19, 4, 0, false⟩,
   ⟨31159, 32183, 1024, 18, 4, 0, false⟩, ⟨32183, 33207, 1024, 17, 4, 0, false⟩,
   ⟨33207, 34231, 1024, 16, 4, 0, false⟩, ⟨34231, 36279, 1024, 15, 6, 1, false⟩,
   ⟨36279, 38327, 1024, 13, 6, 0, false⟩, ⟨38327, 40375, 1024, 11, 5, 0, false⟩,
   ⟨40375, 42423, 1024, 9, 5, 0, false⟩, ⟨42423, 44471, 1024, 7, 5, 0, false⟩,
   ⟨44471, 46519, 1024, 5, 4, 0, false⟩, ⟨46519, 49152, 1024, 3, 3, 0, false⟩]
def pcp101_od2_s1_boxes : List OddFastBox :=
  pcp101_od2_s1_boxes_c0 ++ pcp101_od2_s1_boxes_c1
private theorem pcp101_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 2 48 1 49152 1024
      9399 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 2 48 1 49152 1024
      5177 1024 (pcp101_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_59 <|
  hr
private theorem pcp101_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 2 48 1 49152 1024
      9399 1024 pcp101_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od2_s1_115 <|
  checkOddSegFast_nil (by decide)
theorem pcp101_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 2 48 1 49152 1024
      5177 1024 pcp101_od2_s1_boxes = true :=
  pcp101_od2_s1_ok_s0 <|
  pcp101_od2_s1_ok_last

theorem pcp101_od2_s1 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 2
        5177 1024 49152 1024) :=
  pcp101_oddSeg 2 5177 1024 (by decide) 49152 1024 (by decide)
    pcp101_od2_s1_boxes rfl pcp101_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
