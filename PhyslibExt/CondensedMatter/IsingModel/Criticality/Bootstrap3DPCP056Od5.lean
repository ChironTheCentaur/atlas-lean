/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP056Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[61/50,123/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp056_od5_s0_0 :
    pcp056_odBoxOk 5
      ⟨48, 49, 8, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp056_od5_s0_1 :
    pcp056_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od5_s0_2 :
    pcp056_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od5_s0_3 :
    pcp056_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od5_s0_4 :
    pcp056_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od5_s0_5 :
    pcp056_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od5_s0_6 :
    pcp056_odBoxOk 5
      ⟨810, 811, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od5_s0_7 :
    pcp056_odBoxOk 5
      ⟨811, 812, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp056_od5_s0_8 :
    pcp056_odBoxOk 5
      ⟨6496, 6497, 1024, 48, 15, 4, true⟩ = true := by
  decide +kernel
def pcp056_od5_s0_boxes : List OddFastBox :=
  [⟨48, 49, 8, 42, 13, 4, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩, ⟨99, 100, 16, 42, 12, 1, true⟩,
   ⟨200, 201, 32, 42, 11, 1, true⟩, ⟨201, 202, 32, 42, 12, 1, true⟩,
   ⟨404, 405, 64, 42, 12, 1, true⟩, ⟨810, 811, 128, 42, 13, 1, true⟩,
   ⟨811, 812, 128, 42, 14, 4, true⟩, ⟨6496, 6497, 1024, 48, 15, 4, true⟩]
theorem pcp056_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 5 48 1 6497 1024 48 8 pcp056_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp056_od5_s0 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 5
        48 8 6497 1024) :=
  pcp056_oddSeg 5 48 8 (by decide) 6497 1024 (by decide)
    pcp056_od5_s0_boxes rfl pcp056_od5_s0_ok

theorem pcp056_od5_s1_0 :
    pcp056_odBoxOk 5
      ⟨6769, 6771, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_1 :
    pcp056_odBoxOk 5
      ⟨6771, 6775, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_2 :
    pcp056_odBoxOk 5
      ⟨6775, 6783, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_3 :
    pcp056_odBoxOk 5
      ⟨6783, 6799, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_4 :
    pcp056_odBoxOk 5
      ⟨6799, 6831, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_5 :
    pcp056_odBoxOk 5
      ⟨6831, 6863, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_6 :
    pcp056_odBoxOk 5
      ⟨6863, 6895, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_7 :
    pcp056_odBoxOk 5
      ⟨6895, 6927, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_8 :
    pcp056_odBoxOk 5
      ⟨6927, 6959, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_9 :
    pcp056_odBoxOk 5
      ⟨6959, 6991, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_10 :
    pcp056_odBoxOk 5
      ⟨6991, 7055, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_11 :
    pcp056_odBoxOk 5
      ⟨7055, 7119, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_12 :
    pcp056_odBoxOk 5
      ⟨7119, 7183, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_13 :
    pcp056_odBoxOk 5
      ⟨7183, 7247, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_14 :
    pcp056_odBoxOk 5
      ⟨7247, 7311, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_15 :
    pcp056_odBoxOk 5
      ⟨7311, 7375, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_16 :
    pcp056_odBoxOk 5
      ⟨7375, 7439, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_17 :
    pcp056_odBoxOk 5
      ⟨7439, 7503, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_18 :
    pcp056_odBoxOk 5
      ⟨7503, 7567, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_19 :
    pcp056_odBoxOk 5
      ⟨7567, 7631, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_20 :
    pcp056_odBoxOk 5
      ⟨7631, 7695, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_21 :
    pcp056_odBoxOk 5
      ⟨7695, 7759, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_22 :
    pcp056_odBoxOk 5
      ⟨7759, 7823, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_23 :
    pcp056_odBoxOk 5
      ⟨7823, 7887, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_24 :
    pcp056_odBoxOk 5
      ⟨7887, 7951, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_25 :
    pcp056_odBoxOk 5
      ⟨7951, 8015, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_26 :
    pcp056_odBoxOk 5
      ⟨8015, 8079, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_27 :
    pcp056_odBoxOk 5
      ⟨8079, 8143, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_28 :
    pcp056_odBoxOk 5
      ⟨8143, 8207, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_29 :
    pcp056_odBoxOk 5
      ⟨8207, 8271, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_30 :
    pcp056_odBoxOk 5
      ⟨8271, 8335, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_31 :
    pcp056_odBoxOk 5
      ⟨8335, 8399, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_32 :
    pcp056_odBoxOk 5
      ⟨8399, 8463, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_33 :
    pcp056_odBoxOk 5
      ⟨8463, 8527, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_34 :
    pcp056_odBoxOk 5
      ⟨8527, 8591, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_35 :
    pcp056_odBoxOk 5
      ⟨8591, 8655, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_36 :
    pcp056_odBoxOk 5
      ⟨8655, 8719, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_37 :
    pcp056_odBoxOk 5
      ⟨8719, 8783, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_38 :
    pcp056_odBoxOk 5
      ⟨8783, 8847, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_39 :
    pcp056_odBoxOk 5
      ⟨8847, 8911, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_40 :
    pcp056_odBoxOk 5
      ⟨8911, 8975, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_41 :
    pcp056_odBoxOk 5
      ⟨8975, 9039, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_42 :
    pcp056_odBoxOk 5
      ⟨9039, 9103, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_43 :
    pcp056_odBoxOk 5
      ⟨9103, 9167, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_44 :
    pcp056_odBoxOk 5
      ⟨9167, 9231, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_45 :
    pcp056_odBoxOk 5
      ⟨9231, 9295, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_46 :
    pcp056_odBoxOk 5
      ⟨9295, 9359, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_47 :
    pcp056_odBoxOk 5
      ⟨9359, 9423, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_48 :
    pcp056_odBoxOk 5
      ⟨9423, 9487, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_49 :
    pcp056_odBoxOk 5
      ⟨9487, 9551, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_50 :
    pcp056_odBoxOk 5
      ⟨9551, 9679, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_51 :
    pcp056_odBoxOk 5
      ⟨9679, 9807, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_52 :
    pcp056_odBoxOk 5
      ⟨9807, 9935, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_53 :
    pcp056_odBoxOk 5
      ⟨9935, 10063, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_54 :
    pcp056_odBoxOk 5
      ⟨10063, 10191, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_55 :
    pcp056_odBoxOk 5
      ⟨10191, 10319, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_56 :
    pcp056_odBoxOk 5
      ⟨10319, 10447, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_57 :
    pcp056_odBoxOk 5
      ⟨10447, 10575, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_58 :
    pcp056_odBoxOk 5
      ⟨10575, 10703, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_59 :
    pcp056_odBoxOk 5
      ⟨10703, 10831, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_60 :
    pcp056_odBoxOk 5
      ⟨10831, 10959, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_61 :
    pcp056_odBoxOk 5
      ⟨10959, 11087, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_62 :
    pcp056_odBoxOk 5
      ⟨11087, 11215, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_63 :
    pcp056_odBoxOk 5
      ⟨11215, 11343, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_64 :
    pcp056_odBoxOk 5
      ⟨11343, 11599, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_65 :
    pcp056_odBoxOk 5
      ⟨11599, 11855, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_66 :
    pcp056_odBoxOk 5
      ⟨11855, 12111, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_67 :
    pcp056_odBoxOk 5
      ⟨12111, 12367, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_68 :
    pcp056_odBoxOk 5
      ⟨12367, 12623, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_69 :
    pcp056_odBoxOk 5
      ⟨12623, 12879, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_70 :
    pcp056_odBoxOk 5
      ⟨12879, 13135, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_71 :
    pcp056_odBoxOk 5
      ⟨13135, 13391, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_72 :
    pcp056_odBoxOk 5
      ⟨13391, 13647, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_73 :
    pcp056_odBoxOk 5
      ⟨13647, 13903, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_74 :
    pcp056_odBoxOk 5
      ⟨13903, 14159, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_75 :
    pcp056_odBoxOk 5
      ⟨14159, 14415, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_76 :
    pcp056_odBoxOk 5
      ⟨14415, 14671, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_77 :
    pcp056_odBoxOk 5
      ⟨14671, 15183, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_78 :
    pcp056_odBoxOk 5
      ⟨15183, 15695, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_79 :
    pcp056_odBoxOk 5
      ⟨15695, 16207, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_80 :
    pcp056_odBoxOk 5
      ⟨16207, 16719, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_81 :
    pcp056_odBoxOk 5
      ⟨16719, 17231, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_82 :
    pcp056_odBoxOk 5
      ⟨17231, 17743, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_83 :
    pcp056_odBoxOk 5
      ⟨17743, 18255, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_84 :
    pcp056_odBoxOk 5
      ⟨18255, 18767, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_85 :
    pcp056_odBoxOk 5
      ⟨18767, 19279, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_86 :
    pcp056_odBoxOk 5
      ⟨19279, 19791, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_87 :
    pcp056_odBoxOk 5
      ⟨19791, 20303, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_88 :
    pcp056_odBoxOk 5
      ⟨20303, 20815, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_89 :
    pcp056_odBoxOk 5
      ⟨20815, 21327, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_90 :
    pcp056_odBoxOk 5
      ⟨21327, 22351, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_91 :
    pcp056_odBoxOk 5
      ⟨22351, 23375, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_92 :
    pcp056_odBoxOk 5
      ⟨23375, 24399, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_93 :
    pcp056_odBoxOk 5
      ⟨24399, 25423, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_94 :
    pcp056_odBoxOk 5
      ⟨25423, 26447, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_95 :
    pcp056_odBoxOk 5
      ⟨26447, 27471, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_96 :
    pcp056_odBoxOk 5
      ⟨27471, 28495, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_97 :
    pcp056_odBoxOk 5
      ⟨28495, 29519, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_98 :
    pcp056_odBoxOk 5
      ⟨29519, 30543, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_99 :
    pcp056_odBoxOk 5
      ⟨30543, 31567, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_100 :
    pcp056_odBoxOk 5
      ⟨31567, 32591, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_101 :
    pcp056_odBoxOk 5
      ⟨32591, 33615, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_102 :
    pcp056_odBoxOk 5
      ⟨33615, 34639, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_103 :
    pcp056_odBoxOk 5
      ⟨34639, 35663, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_104 :
    pcp056_odBoxOk 5
      ⟨35663, 37711, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_105 :
    pcp056_odBoxOk 5
      ⟨37711, 39759, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_106 :
    pcp056_odBoxOk 5
      ⟨39759, 41807, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_107 :
    pcp056_odBoxOk 5
      ⟨41807, 43855, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_108 :
    pcp056_odBoxOk 5
      ⟨43855, 45903, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_109 :
    pcp056_odBoxOk 5
      ⟨91806, 95055, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od5_s1_110 :
    pcp056_odBoxOk 5
      ⟨95055, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp056_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨6769, 6771, 1024, 48, 12, 1, false⟩, ⟨6771, 6775, 1024, 48, 12, 1, false⟩,
   ⟨6775, 6783, 1024, 42, 12, 1, false⟩, ⟨6783, 6799, 1024, 42, 12, 1, false⟩,
   ⟨6799, 6831, 1024, 42, 14, 1, false⟩, ⟨6831, 6863, 1024, 42, 11, 1, false⟩,
   ⟨6863, 6895, 1024, 42, 11, 1, false⟩, ⟨6895, 6927, 1024, 42, 10, 1, false⟩,
   ⟨6927, 6959, 1024, 42, 10, 1, false⟩, ⟨6959, 6991, 1024, 42, 10, 1, false⟩,
   ⟨6991, 7055, 1024, 42, 12, 1, false⟩, ⟨7055, 7119, 1024, 42, 11, 1, false⟩,
   ⟨7119, 7183, 1024, 42, 10, 1, false⟩, ⟨7183, 7247, 1024, 41, 10, 1, false⟩,
   ⟨7247, 7311, 1024, 41, 9, 1, false⟩, ⟨7311, 7375, 1024, 41, 9, 1, false⟩,
   ⟨7375, 7439, 1024, 41, 9, 1, false⟩, ⟨7439, 7503, 1024, 41, 9, 1, false⟩,
   ⟨7503, 7567, 1024, 41, 9, 1, false⟩, ⟨7567, 7631, 1024, 41, 9, 1, false⟩,
   ⟨7631, 7695, 1024, 41, 9, 1, false⟩, ⟨7695, 7759, 1024, 41, 9, 1, false⟩,
   ⟨7759, 7823, 1024, 41, 9, 1, false⟩, ⟨7823, 7887, 1024, 41, 8, 1, false⟩,
   ⟨7887, 7951, 1024, 41, 8, 1, false⟩, ⟨7951, 8015, 1024, 41, 8, 1, false⟩,
   ⟨8015, 8079, 1024, 41, 8, 1, false⟩, ⟨8079, 8143, 1024, 41, 8, 1, false⟩,
   ⟨8143, 8207, 1024, 41, 8, 1, false⟩, ⟨8207, 8271, 1024, 40, 8, 1, false⟩,
   ⟨8271, 8335, 1024, 40, 8, 1, false⟩, ⟨8335, 8399, 1024, 40, 8, 1, false⟩,
   ⟨8399, 8463, 1024, 40, 8, 1, false⟩, ⟨8463, 8527, 1024, 40, 8, 1, false⟩,
   ⟨8527, 8591, 1024, 40, 8, 1, false⟩, ⟨8591, 8655, 1024, 40, 8, 1, false⟩,
   ⟨8655, 8719, 1024, 40, 8, 1, false⟩, ⟨8719, 8783, 1024, 40, 8, 1, false⟩,
   ⟨8783, 8847, 1024, 40, 8, 1, false⟩, ⟨8847, 8911, 1024, 40, 8, 1, false⟩,
   ⟨8911, 8975, 1024, 40, 8, 1, false⟩, ⟨8975, 9039, 1024, 40, 8, 1, false⟩,
   ⟨9039, 9103, 1024, 40, 8, 1, false⟩, ⟨9103, 9167, 1024, 40, 8, 1, false⟩,
   ⟨9167, 9231, 1024, 40, 8, 1, false⟩, ⟨9231, 9295, 1024, 39, 7, 1, false⟩,
   ⟨9295, 9359, 1024, 39, 7, 1, false⟩, ⟨9359, 9423, 1024, 39, 7, 1, false⟩,
   ⟨9423, 9487, 1024, 39, 7, 1, false⟩, ⟨9487, 9551, 1024, 39, 7, 1, false⟩,
   ⟨9551, 9679, 1024, 39, 11, 1, false⟩, ⟨9679, 9807, 1024, 39, 9, 1, false⟩,
   ⟨9807, 9935, 1024, 39, 8, 1, false⟩, ⟨9935, 10063, 1024, 39, 8, 1, false⟩,
   ⟨10063, 10191, 1024, 39, 7, 1, false⟩, ⟨10191, 10319, 1024, 39, 7, 1, false⟩,
   ⟨10319, 10447, 1024, 38, 7, 1, false⟩, ⟨10447, 10575, 1024, 38, 7, 1, false⟩,
   ⟨10575, 10703, 1024, 38, 7, 1, false⟩, ⟨10703, 10831, 1024, 38, 6, 1, false⟩]
def pcp056_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨10831, 10959, 1024, 38, 6, 1, false⟩, ⟨10959, 11087, 1024, 38, 6, 1, false⟩,
   ⟨11087, 11215, 1024, 38, 6, 1, false⟩, ⟨11215, 11343, 1024, 38, 6, 1, false⟩,
   ⟨11343, 11599, 1024, 37, 8, 1, false⟩, ⟨11599, 11855, 1024, 37, 7, 1, false⟩,
   ⟨11855, 12111, 1024, 37, 7, 1, false⟩, ⟨12111, 12367, 1024, 37, 6, 1, false⟩,
   ⟨12367, 12623, 1024, 36, 6, 1, false⟩, ⟨12623, 12879, 1024, 36, 6, 1, false⟩,
   ⟨12879, 13135, 1024, 36, 5, 1, false⟩, ⟨13135, 13391, 1024, 36, 5, 1, false⟩,
   ⟨13391, 13647, 1024, 35, 5, 1, false⟩, ⟨13647, 13903, 1024, 35, 5, 1, false⟩,
   ⟨13903, 14159, 1024, 35, 5, 1, false⟩, ⟨14159, 14415, 1024, 35, 5, 1, false⟩,
   ⟨14415, 14671, 1024, 34, 5, 1, false⟩, ⟨14671, 15183, 1024, 34, 7, 1, false⟩,
   ⟨15183, 15695, 1024, 34, 6, 1, false⟩, ⟨15695, 16207, 1024, 33, 6, 1, false⟩,
   ⟨16207, 16719, 1024, 33, 5, 1, false⟩, ⟨16719, 17231, 1024, 32, 5, 1, false⟩,
   ⟨17231, 17743, 1024, 32, 5, 1, false⟩, ⟨17743, 18255, 1024, 31, 5, 1, false⟩,
   ⟨18255, 18767, 1024, 31, 5, 1, false⟩, ⟨18767, 19279, 1024, 30, 5, 1, false⟩,
   ⟨19279, 19791, 1024, 30, 4, 1, false⟩, ⟨19791, 20303, 1024, 29, 6, 0, false⟩,
   ⟨20303, 20815, 1024, 29, 5, 0, false⟩, ⟨20815, 21327, 1024, 28, 5, 0, false⟩,
   ⟨21327, 22351, 1024, 28, 7, 1, false⟩, ⟨22351, 23375, 1024, 27, 6, 1, false⟩,
   ⟨23375, 24399, 1024, 26, 5, 1, false⟩, ⟨24399, 25423, 1024, 25, 6, 0, false⟩,
   ⟨25423, 26447, 1024, 24, 5, 0, false⟩, ⟨26447, 27471, 1024, 23, 5, 0, false⟩,
   ⟨27471, 28495, 1024, 22, 5, 0, false⟩, ⟨28495, 29519, 1024, 21, 5, 0, false⟩,
   ⟨29519, 30543, 1024, 20, 4, 0, false⟩, ⟨30543, 31567, 1024, 19, 4, 0, false⟩,
   ⟨31567, 32591, 1024, 18, 4, 0, false⟩, ⟨32591, 33615, 1024, 17, 4, 0, false⟩,
   ⟨33615, 34639, 1024, 16, 4, 0, false⟩, ⟨34639, 35663, 1024, 15, 4, 0, false⟩,
   ⟨35663, 37711, 1024, 14, 6, 1, false⟩, ⟨37711, 39759, 1024, 12, 6, 0, false⟩,
   ⟨39759, 41807, 1024, 10, 5, 0, false⟩, ⟨41807, 43855, 1024, 8, 5, 0, false⟩,
   ⟨43855, 45903, 1024, 6, 5, 0, false⟩, ⟨91806, 95055, 2048, 4, 3, 0, false⟩,
   ⟨95055, 98304, 2048, 2, 2, 0, false⟩]
def pcp056_od5_s1_boxes : List OddFastBox :=
  pcp056_od5_s1_boxes_c0 ++ pcp056_od5_s1_boxes_c1
private theorem pcp056_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 5 48 1 98304 2048
      10831 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 5 48 1 98304 2048
      6769 1024 (pcp056_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_59 <|
  hr
private theorem pcp056_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 5 48 1 98304 2048
      10831 1024 pcp056_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od5_s1_110 <|
  checkOddSegFast_nil (by decide)
theorem pcp056_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 5 48 1 98304 2048
      6769 1024 pcp056_od5_s1_boxes = true :=
  pcp056_od5_s1_ok_s0 <|
  pcp056_od5_s1_ok_last

theorem pcp056_od5_s1 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 5
        6769 1024 98304 2048) :=
  pcp056_oddSeg 5 6769 1024 (by decide) 98304 2048 (by decide)
    pcp056_od5_s1_boxes rfl pcp056_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
