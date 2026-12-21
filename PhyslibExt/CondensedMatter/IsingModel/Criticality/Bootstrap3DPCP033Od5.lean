/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP033Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp033_od5_s0_0 :
    pcp033_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od5_s0_1 :
    pcp033_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od5_s0_2 :
    pcp033_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od5_s0_3 :
    pcp033_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od5_s0_4 :
    pcp033_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od5_s0_5 :
    pcp033_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od5_s0_6 :
    pcp033_odBoxOk 5
      ⟨810, 811, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od5_s0_7 :
    pcp033_odBoxOk 5
      ⟨811, 812, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od5_s0_8 :
    pcp033_odBoxOk 5
      ⟨6496, 6497, 1024, 48, 17, 4, true⟩ = true := by
  decide +kernel
def pcp033_od5_s0_boxes : List OddFastBox :=
  [⟨48, 49, 8, 42, 12, 4, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩, ⟨99, 100, 16, 42, 12, 1, true⟩,
   ⟨200, 201, 32, 42, 11, 1, true⟩, ⟨201, 202, 32, 42, 12, 1, true⟩,
   ⟨404, 405, 64, 42, 12, 1, true⟩, ⟨810, 811, 128, 42, 12, 1, true⟩,
   ⟨811, 812, 128, 42, 14, 4, true⟩, ⟨6496, 6497, 1024, 48, 17, 4, true⟩]
theorem pcp033_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 5 48 1 6497 1024 48 8 pcp033_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp033_od5_s0 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 5
        48 8 6497 1024) :=
  pcp033_oddSeg 5 48 8 (by decide) 6497 1024 (by decide)
    pcp033_od5_s0_boxes rfl pcp033_od5_s0_ok

theorem pcp033_od5_s1_0 :
    pcp033_odBoxOk 5
      ⟨6785, 6787, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_1 :
    pcp033_odBoxOk 5
      ⟨6787, 6791, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_2 :
    pcp033_odBoxOk 5
      ⟨6791, 6799, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_3 :
    pcp033_odBoxOk 5
      ⟨6799, 6815, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_4 :
    pcp033_odBoxOk 5
      ⟨6815, 6847, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_5 :
    pcp033_odBoxOk 5
      ⟨6847, 6879, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_6 :
    pcp033_odBoxOk 5
      ⟨6879, 6911, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_7 :
    pcp033_odBoxOk 5
      ⟨6911, 6943, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_8 :
    pcp033_odBoxOk 5
      ⟨6943, 6975, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_9 :
    pcp033_odBoxOk 5
      ⟨6975, 7007, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_10 :
    pcp033_odBoxOk 5
      ⟨7007, 7071, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_11 :
    pcp033_odBoxOk 5
      ⟨7071, 7135, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_12 :
    pcp033_odBoxOk 5
      ⟨7135, 7199, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_13 :
    pcp033_odBoxOk 5
      ⟨7199, 7263, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_14 :
    pcp033_odBoxOk 5
      ⟨7263, 7327, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_15 :
    pcp033_odBoxOk 5
      ⟨7327, 7391, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_16 :
    pcp033_odBoxOk 5
      ⟨7391, 7455, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_17 :
    pcp033_odBoxOk 5
      ⟨7455, 7519, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_18 :
    pcp033_odBoxOk 5
      ⟨7519, 7583, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_19 :
    pcp033_odBoxOk 5
      ⟨7583, 7647, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_20 :
    pcp033_odBoxOk 5
      ⟨7647, 7711, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_21 :
    pcp033_odBoxOk 5
      ⟨7711, 7775, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_22 :
    pcp033_odBoxOk 5
      ⟨7775, 7839, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_23 :
    pcp033_odBoxOk 5
      ⟨7839, 7903, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_24 :
    pcp033_odBoxOk 5
      ⟨7903, 7967, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_25 :
    pcp033_odBoxOk 5
      ⟨7967, 8031, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_26 :
    pcp033_odBoxOk 5
      ⟨8031, 8095, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_27 :
    pcp033_odBoxOk 5
      ⟨8095, 8159, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_28 :
    pcp033_odBoxOk 5
      ⟨8159, 8223, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_29 :
    pcp033_odBoxOk 5
      ⟨8223, 8287, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_30 :
    pcp033_odBoxOk 5
      ⟨8287, 8351, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_31 :
    pcp033_odBoxOk 5
      ⟨8351, 8415, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_32 :
    pcp033_odBoxOk 5
      ⟨8415, 8479, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_33 :
    pcp033_odBoxOk 5
      ⟨8479, 8543, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_34 :
    pcp033_odBoxOk 5
      ⟨8543, 8607, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_35 :
    pcp033_odBoxOk 5
      ⟨8607, 8671, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_36 :
    pcp033_odBoxOk 5
      ⟨8671, 8735, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_37 :
    pcp033_odBoxOk 5
      ⟨8735, 8799, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_38 :
    pcp033_odBoxOk 5
      ⟨8799, 8863, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_39 :
    pcp033_odBoxOk 5
      ⟨8863, 8927, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_40 :
    pcp033_odBoxOk 5
      ⟨8927, 8991, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_41 :
    pcp033_odBoxOk 5
      ⟨8991, 9055, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_42 :
    pcp033_odBoxOk 5
      ⟨9055, 9119, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_43 :
    pcp033_odBoxOk 5
      ⟨9119, 9183, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_44 :
    pcp033_odBoxOk 5
      ⟨9183, 9247, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_45 :
    pcp033_odBoxOk 5
      ⟨9247, 9311, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_46 :
    pcp033_odBoxOk 5
      ⟨9311, 9375, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_47 :
    pcp033_odBoxOk 5
      ⟨9375, 9439, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_48 :
    pcp033_odBoxOk 5
      ⟨9439, 9503, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_49 :
    pcp033_odBoxOk 5
      ⟨9503, 9567, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_50 :
    pcp033_odBoxOk 5
      ⟨9567, 9695, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_51 :
    pcp033_odBoxOk 5
      ⟨9695, 9823, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_52 :
    pcp033_odBoxOk 5
      ⟨9823, 9951, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_53 :
    pcp033_odBoxOk 5
      ⟨9951, 10079, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_54 :
    pcp033_odBoxOk 5
      ⟨10079, 10207, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_55 :
    pcp033_odBoxOk 5
      ⟨10207, 10335, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_56 :
    pcp033_odBoxOk 5
      ⟨10335, 10463, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_57 :
    pcp033_odBoxOk 5
      ⟨10463, 10591, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_58 :
    pcp033_odBoxOk 5
      ⟨10591, 10719, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_59 :
    pcp033_odBoxOk 5
      ⟨10719, 10847, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_60 :
    pcp033_odBoxOk 5
      ⟨10847, 10975, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_61 :
    pcp033_odBoxOk 5
      ⟨10975, 11103, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_62 :
    pcp033_odBoxOk 5
      ⟨11103, 11231, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_63 :
    pcp033_odBoxOk 5
      ⟨11231, 11359, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_64 :
    pcp033_odBoxOk 5
      ⟨11359, 11615, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_65 :
    pcp033_odBoxOk 5
      ⟨11615, 11871, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_66 :
    pcp033_odBoxOk 5
      ⟨11871, 12127, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_67 :
    pcp033_odBoxOk 5
      ⟨12127, 12383, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_68 :
    pcp033_odBoxOk 5
      ⟨12383, 12639, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_69 :
    pcp033_odBoxOk 5
      ⟨12639, 12895, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_70 :
    pcp033_odBoxOk 5
      ⟨12895, 13151, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_71 :
    pcp033_odBoxOk 5
      ⟨13151, 13407, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_72 :
    pcp033_odBoxOk 5
      ⟨13407, 13663, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_73 :
    pcp033_odBoxOk 5
      ⟨13663, 13919, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_74 :
    pcp033_odBoxOk 5
      ⟨13919, 14175, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_75 :
    pcp033_odBoxOk 5
      ⟨14175, 14431, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_76 :
    pcp033_odBoxOk 5
      ⟨14431, 14687, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_77 :
    pcp033_odBoxOk 5
      ⟨14687, 15199, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_78 :
    pcp033_odBoxOk 5
      ⟨15199, 15711, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_79 :
    pcp033_odBoxOk 5
      ⟨15711, 16223, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_80 :
    pcp033_odBoxOk 5
      ⟨16223, 16735, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_81 :
    pcp033_odBoxOk 5
      ⟨16735, 17247, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_82 :
    pcp033_odBoxOk 5
      ⟨17247, 17759, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_83 :
    pcp033_odBoxOk 5
      ⟨17759, 18271, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_84 :
    pcp033_odBoxOk 5
      ⟨18271, 18783, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_85 :
    pcp033_odBoxOk 5
      ⟨18783, 19295, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_86 :
    pcp033_odBoxOk 5
      ⟨19295, 19807, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_87 :
    pcp033_odBoxOk 5
      ⟨19807, 20319, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_88 :
    pcp033_odBoxOk 5
      ⟨20319, 20831, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_89 :
    pcp033_odBoxOk 5
      ⟨20831, 21343, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_90 :
    pcp033_odBoxOk 5
      ⟨21343, 22367, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_91 :
    pcp033_odBoxOk 5
      ⟨22367, 23391, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_92 :
    pcp033_odBoxOk 5
      ⟨23391, 24415, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_93 :
    pcp033_odBoxOk 5
      ⟨24415, 25439, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_94 :
    pcp033_odBoxOk 5
      ⟨25439, 26463, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_95 :
    pcp033_odBoxOk 5
      ⟨26463, 27487, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_96 :
    pcp033_odBoxOk 5
      ⟨27487, 28511, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_97 :
    pcp033_odBoxOk 5
      ⟨28511, 29535, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_98 :
    pcp033_odBoxOk 5
      ⟨29535, 30559, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_99 :
    pcp033_odBoxOk 5
      ⟨30559, 31583, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_100 :
    pcp033_odBoxOk 5
      ⟨31583, 32607, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_101 :
    pcp033_odBoxOk 5
      ⟨32607, 33631, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_102 :
    pcp033_odBoxOk 5
      ⟨33631, 34655, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_103 :
    pcp033_odBoxOk 5
      ⟨34655, 35679, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_104 :
    pcp033_odBoxOk 5
      ⟨35679, 37727, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_105 :
    pcp033_odBoxOk 5
      ⟨37727, 39775, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_106 :
    pcp033_odBoxOk 5
      ⟨39775, 41823, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_107 :
    pcp033_odBoxOk 5
      ⟨41823, 43871, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_108 :
    pcp033_odBoxOk 5
      ⟨43871, 45919, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_109 :
    pcp033_odBoxOk 5
      ⟨91838, 95071, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od5_s1_110 :
    pcp033_odBoxOk 5
      ⟨95071, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp033_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨6785, 6787, 1024, 48, 12, 1, false⟩, ⟨6787, 6791, 1024, 48, 12, 1, false⟩,
   ⟨6791, 6799, 1024, 42, 12, 1, false⟩, ⟨6799, 6815, 1024, 42, 12, 1, false⟩,
   ⟨6815, 6847, 1024, 42, 13, 1, false⟩, ⟨6847, 6879, 1024, 42, 11, 1, false⟩,
   ⟨6879, 6911, 1024, 42, 10, 1, false⟩, ⟨6911, 6943, 1024, 42, 10, 1, false⟩,
   ⟨6943, 6975, 1024, 42, 10, 1, false⟩, ⟨6975, 7007, 1024, 42, 10, 1, false⟩,
   ⟨7007, 7071, 1024, 42, 12, 1, false⟩, ⟨7071, 7135, 1024, 42, 11, 1, false⟩,
   ⟨7135, 7199, 1024, 42, 10, 1, false⟩, ⟨7199, 7263, 1024, 41, 10, 1, false⟩,
   ⟨7263, 7327, 1024, 41, 9, 1, false⟩, ⟨7327, 7391, 1024, 41, 9, 1, false⟩,
   ⟨7391, 7455, 1024, 41, 9, 1, false⟩, ⟨7455, 7519, 1024, 41, 9, 1, false⟩,
   ⟨7519, 7583, 1024, 41, 9, 1, false⟩, ⟨7583, 7647, 1024, 41, 9, 1, false⟩,
   ⟨7647, 7711, 1024, 41, 9, 1, false⟩, ⟨7711, 7775, 1024, 41, 9, 1, false⟩,
   ⟨7775, 7839, 1024, 41, 9, 1, false⟩, ⟨7839, 7903, 1024, 41, 9, 1, false⟩,
   ⟨7903, 7967, 1024, 41, 8, 1, false⟩, ⟨7967, 8031, 1024, 41, 8, 1, false⟩,
   ⟨8031, 8095, 1024, 41, 8, 1, false⟩, ⟨8095, 8159, 1024, 41, 8, 1, false⟩,
   ⟨8159, 8223, 1024, 41, 8, 1, false⟩, ⟨8223, 8287, 1024, 40, 8, 1, false⟩,
   ⟨8287, 8351, 1024, 40, 8, 1, false⟩, ⟨8351, 8415, 1024, 40, 8, 1, false⟩,
   ⟨8415, 8479, 1024, 40, 8, 1, false⟩, ⟨8479, 8543, 1024, 40, 8, 1, false⟩,
   ⟨8543, 8607, 1024, 40, 8, 1, false⟩, ⟨8607, 8671, 1024, 40, 8, 1, false⟩,
   ⟨8671, 8735, 1024, 40, 8, 1, false⟩, ⟨8735, 8799, 1024, 40, 8, 1, false⟩,
   ⟨8799, 8863, 1024, 40, 8, 1, false⟩, ⟨8863, 8927, 1024, 40, 8, 1, false⟩,
   ⟨8927, 8991, 1024, 40, 8, 1, false⟩, ⟨8991, 9055, 1024, 40, 8, 1, false⟩,
   ⟨9055, 9119, 1024, 40, 8, 1, false⟩, ⟨9119, 9183, 1024, 40, 8, 1, false⟩,
   ⟨9183, 9247, 1024, 40, 8, 1, false⟩, ⟨9247, 9311, 1024, 39, 7, 1, false⟩,
   ⟨9311, 9375, 1024, 39, 7, 1, false⟩, ⟨9375, 9439, 1024, 39, 7, 1, false⟩,
   ⟨9439, 9503, 1024, 39, 7, 1, false⟩, ⟨9503, 9567, 1024, 39, 7, 1, false⟩,
   ⟨9567, 9695, 1024, 39, 10, 1, false⟩, ⟨9695, 9823, 1024, 39, 9, 1, false⟩,
   ⟨9823, 9951, 1024, 39, 8, 1, false⟩, ⟨9951, 10079, 1024, 39, 7, 1, false⟩,
   ⟨10079, 10207, 1024, 39, 7, 1, false⟩, ⟨10207, 10335, 1024, 39, 7, 1, false⟩,
   ⟨10335, 10463, 1024, 38, 7, 1, false⟩, ⟨10463, 10591, 1024, 38, 7, 1, false⟩,
   ⟨10591, 10719, 1024, 38, 7, 1, false⟩, ⟨10719, 10847, 1024, 38, 6, 1, false⟩]
def pcp033_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨10847, 10975, 1024, 38, 6, 1, false⟩, ⟨10975, 11103, 1024, 38, 6, 1, false⟩,
   ⟨11103, 11231, 1024, 38, 6, 1, false⟩, ⟨11231, 11359, 1024, 38, 5, 1, false⟩,
   ⟨11359, 11615, 1024, 37, 8, 1, false⟩, ⟨11615, 11871, 1024, 37, 7, 1, false⟩,
   ⟨11871, 12127, 1024, 37, 7, 1, false⟩, ⟨12127, 12383, 1024, 37, 6, 1, false⟩,
   ⟨12383, 12639, 1024, 36, 6, 1, false⟩, ⟨12639, 12895, 1024, 36, 6, 1, false⟩,
   ⟨12895, 13151, 1024, 36, 5, 1, false⟩, ⟨13151, 13407, 1024, 36, 5, 1, false⟩,
   ⟨13407, 13663, 1024, 35, 5, 1, false⟩, ⟨13663, 13919, 1024, 35, 5, 1, false⟩,
   ⟨13919, 14175, 1024, 35, 5, 1, false⟩, ⟨14175, 14431, 1024, 35, 5, 1, false⟩,
   ⟨14431, 14687, 1024, 34, 5, 1, false⟩, ⟨14687, 15199, 1024, 34, 7, 1, false⟩,
   ⟨15199, 15711, 1024, 34, 6, 1, false⟩, ⟨15711, 16223, 1024, 33, 6, 1, false⟩,
   ⟨16223, 16735, 1024, 33, 5, 1, false⟩, ⟨16735, 17247, 1024, 32, 5, 1, false⟩,
   ⟨17247, 17759, 1024, 32, 5, 1, false⟩, ⟨17759, 18271, 1024, 31, 5, 1, false⟩,
   ⟨18271, 18783, 1024, 31, 5, 1, false⟩, ⟨18783, 19295, 1024, 30, 5, 1, false⟩,
   ⟨19295, 19807, 1024, 30, 4, 1, false⟩, ⟨19807, 20319, 1024, 29, 6, 0, false⟩,
   ⟨20319, 20831, 1024, 29, 5, 0, false⟩, ⟨20831, 21343, 1024, 28, 5, 0, false⟩,
   ⟨21343, 22367, 1024, 28, 7, 1, false⟩, ⟨22367, 23391, 1024, 27, 6, 1, false⟩,
   ⟨23391, 24415, 1024, 26, 5, 1, false⟩, ⟨24415, 25439, 1024, 25, 6, 0, false⟩,
   ⟨25439, 26463, 1024, 24, 5, 0, false⟩, ⟨26463, 27487, 1024, 23, 5, 0, false⟩,
   ⟨27487, 28511, 1024, 22, 5, 0, false⟩, ⟨28511, 29535, 1024, 21, 5, 0, false⟩,
   ⟨29535, 30559, 1024, 20, 4, 0, false⟩, ⟨30559, 31583, 1024, 19, 4, 0, false⟩,
   ⟨31583, 32607, 1024, 18, 4, 0, false⟩, ⟨32607, 33631, 1024, 17, 4, 0, false⟩,
   ⟨33631, 34655, 1024, 16, 4, 0, false⟩, ⟨34655, 35679, 1024, 15, 4, 0, false⟩,
   ⟨35679, 37727, 1024, 14, 6, 1, false⟩, ⟨37727, 39775, 1024, 12, 6, 0, false⟩,
   ⟨39775, 41823, 1024, 10, 5, 0, false⟩, ⟨41823, 43871, 1024, 8, 5, 0, false⟩,
   ⟨43871, 45919, 1024, 6, 5, 0, false⟩, ⟨91838, 95071, 2048, 4, 3, 0, false⟩,
   ⟨95071, 98304, 2048, 2, 2, 0, false⟩]
def pcp033_od5_s1_boxes : List OddFastBox :=
  pcp033_od5_s1_boxes_c0 ++ pcp033_od5_s1_boxes_c1
private theorem pcp033_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 5 48 1 98304 2048
      10847 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 5 48 1 98304 2048
      6785 1024 (pcp033_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_59 <|
  hr
private theorem pcp033_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 5 48 1 98304 2048
      10847 1024 pcp033_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od5_s1_110 <|
  checkOddSegFast_nil (by decide)
theorem pcp033_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 5 48 1 98304 2048
      6785 1024 pcp033_od5_s1_boxes = true :=
  pcp033_od5_s1_ok_s0 <|
  pcp033_od5_s1_ok_last

theorem pcp033_od5_s1 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 5
        6785 1024 98304 2048) :=
  pcp033_oddSeg 5 6785 1024 (by decide) 98304 2048 (by decide)
    pcp033_od5_s1_boxes rfl pcp033_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
