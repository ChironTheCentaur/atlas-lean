/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP014Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp014_od2_s0_0 :
    pcp014_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od2_s0_1 :
    pcp014_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od2_s0_2 :
    pcp014_odBoxOk 2
      ⟨50, 51, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od2_s0_3 :
    pcp014_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od2_s0_4 :
    pcp014_odBoxOk 2
      ⟨824, 825, 256, 51, 19, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od2_s0_5 :
    pcp014_odBoxOk 2
      ⟨1650, 1651, 512, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od2_s0_6 :
    pcp014_odBoxOk 2
      ⟨3302, 3303, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp014_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 15, 1, true⟩,
   ⟨102, 103, 32, 45, 13, 4, true⟩, ⟨824, 825, 256, 51, 19, 1, true⟩,
   ⟨1650, 1651, 512, 51, 14, 4, true⟩, ⟨3302, 3303, 1024, 51, 16, 4, true⟩]
theorem pcp014_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 2 48 1 3303 1024 48 16 pcp014_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od2_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 2
        48 16 3303 1024) :=
  pcp014_oddSeg 2 48 16 (by decide) 3303 1024 (by decide)
    pcp014_od2_s0_boxes rfl pcp014_od2_s0_ok

theorem pcp014_od2_s1_0 :
    pcp014_odBoxOk 2
      ⟨5575, 5577, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_1 :
    pcp014_odBoxOk 2
      ⟨5577, 5581, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_2 :
    pcp014_odBoxOk 2
      ⟨5581, 5589, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_3 :
    pcp014_odBoxOk 2
      ⟨5589, 5605, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_4 :
    pcp014_odBoxOk 2
      ⟨5605, 5621, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_5 :
    pcp014_odBoxOk 2
      ⟨5621, 5637, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_6 :
    pcp014_odBoxOk 2
      ⟨5637, 5669, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_7 :
    pcp014_odBoxOk 2
      ⟨5669, 5701, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_8 :
    pcp014_odBoxOk 2
      ⟨5701, 5733, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_9 :
    pcp014_odBoxOk 2
      ⟨5733, 5765, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_10 :
    pcp014_odBoxOk 2
      ⟨5765, 5797, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_11 :
    pcp014_odBoxOk 2
      ⟨5797, 5829, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_12 :
    pcp014_odBoxOk 2
      ⟨5829, 5861, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_13 :
    pcp014_odBoxOk 2
      ⟨5861, 5893, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_14 :
    pcp014_odBoxOk 2
      ⟨5893, 5925, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_15 :
    pcp014_odBoxOk 2
      ⟨5925, 5957, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_16 :
    pcp014_odBoxOk 2
      ⟨5957, 5989, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_17 :
    pcp014_odBoxOk 2
      ⟨5989, 6021, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_18 :
    pcp014_odBoxOk 2
      ⟨6021, 6085, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_19 :
    pcp014_odBoxOk 2
      ⟨6085, 6149, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_20 :
    pcp014_odBoxOk 2
      ⟨6149, 6213, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_21 :
    pcp014_odBoxOk 2
      ⟨6213, 6277, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_22 :
    pcp014_odBoxOk 2
      ⟨6277, 6341, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_23 :
    pcp014_odBoxOk 2
      ⟨6341, 6405, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_24 :
    pcp014_odBoxOk 2
      ⟨6405, 6469, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_25 :
    pcp014_odBoxOk 2
      ⟨6469, 6533, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_26 :
    pcp014_odBoxOk 2
      ⟨6533, 6597, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_27 :
    pcp014_odBoxOk 2
      ⟨6597, 6661, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_28 :
    pcp014_odBoxOk 2
      ⟨6661, 6725, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_29 :
    pcp014_odBoxOk 2
      ⟨6725, 6789, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_30 :
    pcp014_odBoxOk 2
      ⟨6789, 6853, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_31 :
    pcp014_odBoxOk 2
      ⟨6853, 6917, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_32 :
    pcp014_odBoxOk 2
      ⟨6917, 6981, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_33 :
    pcp014_odBoxOk 2
      ⟨6981, 7045, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_34 :
    pcp014_odBoxOk 2
      ⟨7045, 7109, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_35 :
    pcp014_odBoxOk 2
      ⟨7109, 7173, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_36 :
    pcp014_odBoxOk 2
      ⟨7173, 7237, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_37 :
    pcp014_odBoxOk 2
      ⟨7237, 7301, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_38 :
    pcp014_odBoxOk 2
      ⟨7301, 7365, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_39 :
    pcp014_odBoxOk 2
      ⟨7365, 7429, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_40 :
    pcp014_odBoxOk 2
      ⟨7429, 7493, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_41 :
    pcp014_odBoxOk 2
      ⟨7493, 7557, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_42 :
    pcp014_odBoxOk 2
      ⟨7557, 7621, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_43 :
    pcp014_odBoxOk 2
      ⟨7621, 7685, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_44 :
    pcp014_odBoxOk 2
      ⟨7685, 7749, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_45 :
    pcp014_odBoxOk 2
      ⟨7749, 7813, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_46 :
    pcp014_odBoxOk 2
      ⟨7813, 7877, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_47 :
    pcp014_odBoxOk 2
      ⟨7877, 7941, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_48 :
    pcp014_odBoxOk 2
      ⟨7941, 8005, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_49 :
    pcp014_odBoxOk 2
      ⟨8005, 8069, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_50 :
    pcp014_odBoxOk 2
      ⟨8069, 8133, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_51 :
    pcp014_odBoxOk 2
      ⟨8133, 8197, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_52 :
    pcp014_odBoxOk 2
      ⟨8197, 8261, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_53 :
    pcp014_odBoxOk 2
      ⟨8261, 8325, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_54 :
    pcp014_odBoxOk 2
      ⟨8325, 8389, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_55 :
    pcp014_odBoxOk 2
      ⟨8389, 8453, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_56 :
    pcp014_odBoxOk 2
      ⟨8453, 8517, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_57 :
    pcp014_odBoxOk 2
      ⟨8517, 8581, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_58 :
    pcp014_odBoxOk 2
      ⟨8581, 8645, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_59 :
    pcp014_odBoxOk 2
      ⟨8645, 8709, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_60 :
    pcp014_odBoxOk 2
      ⟨8709, 8773, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_61 :
    pcp014_odBoxOk 2
      ⟨8773, 8837, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_62 :
    pcp014_odBoxOk 2
      ⟨8837, 8965, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_63 :
    pcp014_odBoxOk 2
      ⟨8965, 9093, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_64 :
    pcp014_odBoxOk 2
      ⟨9093, 9221, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_65 :
    pcp014_odBoxOk 2
      ⟨9221, 9349, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_66 :
    pcp014_odBoxOk 2
      ⟨9349, 9477, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_67 :
    pcp014_odBoxOk 2
      ⟨9477, 9605, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_68 :
    pcp014_odBoxOk 2
      ⟨9605, 9733, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_69 :
    pcp014_odBoxOk 2
      ⟨9733, 9861, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_70 :
    pcp014_odBoxOk 2
      ⟨9861, 9989, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_71 :
    pcp014_odBoxOk 2
      ⟨9989, 10117, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_72 :
    pcp014_odBoxOk 2
      ⟨10117, 10245, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_73 :
    pcp014_odBoxOk 2
      ⟨10245, 10373, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_74 :
    pcp014_odBoxOk 2
      ⟨10373, 10501, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_75 :
    pcp014_odBoxOk 2
      ⟨10501, 10629, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_76 :
    pcp014_odBoxOk 2
      ⟨10629, 10757, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_77 :
    pcp014_odBoxOk 2
      ⟨10757, 10885, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_78 :
    pcp014_odBoxOk 2
      ⟨10885, 11013, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_79 :
    pcp014_odBoxOk 2
      ⟨11013, 11141, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_80 :
    pcp014_odBoxOk 2
      ⟨11141, 11269, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_81 :
    pcp014_odBoxOk 2
      ⟨11269, 11397, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_82 :
    pcp014_odBoxOk 2
      ⟨11397, 11525, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_83 :
    pcp014_odBoxOk 2
      ⟨11525, 11653, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_84 :
    pcp014_odBoxOk 2
      ⟨11653, 11781, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_85 :
    pcp014_odBoxOk 2
      ⟨11781, 12037, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_86 :
    pcp014_odBoxOk 2
      ⟨12037, 12293, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_87 :
    pcp014_odBoxOk 2
      ⟨12293, 12549, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_88 :
    pcp014_odBoxOk 2
      ⟨12549, 12805, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_89 :
    pcp014_odBoxOk 2
      ⟨12805, 13061, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_90 :
    pcp014_odBoxOk 2
      ⟨13061, 13317, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_91 :
    pcp014_odBoxOk 2
      ⟨13317, 13573, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_92 :
    pcp014_odBoxOk 2
      ⟨13573, 13829, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_93 :
    pcp014_odBoxOk 2
      ⟨13829, 14085, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_94 :
    pcp014_odBoxOk 2
      ⟨14085, 14341, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_95 :
    pcp014_odBoxOk 2
      ⟨14341, 14597, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_96 :
    pcp014_odBoxOk 2
      ⟨14597, 14853, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_97 :
    pcp014_odBoxOk 2
      ⟨14853, 15109, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_98 :
    pcp014_odBoxOk 2
      ⟨15109, 15365, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_99 :
    pcp014_odBoxOk 2
      ⟨15365, 15621, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_100 :
    pcp014_odBoxOk 2
      ⟨15621, 15877, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_101 :
    pcp014_odBoxOk 2
      ⟨15877, 16133, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_102 :
    pcp014_odBoxOk 2
      ⟨16133, 16645, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_103 :
    pcp014_odBoxOk 2
      ⟨16645, 17157, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_104 :
    pcp014_odBoxOk 2
      ⟨17157, 17669, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_105 :
    pcp014_odBoxOk 2
      ⟨17669, 18181, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_106 :
    pcp014_odBoxOk 2
      ⟨18181, 18693, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_107 :
    pcp014_odBoxOk 2
      ⟨18693, 19205, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_108 :
    pcp014_odBoxOk 2
      ⟨19205, 19717, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_109 :
    pcp014_odBoxOk 2
      ⟨19717, 20229, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_110 :
    pcp014_odBoxOk 2
      ⟨20229, 20741, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_111 :
    pcp014_odBoxOk 2
      ⟨20741, 21253, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_112 :
    pcp014_odBoxOk 2
      ⟨21253, 21765, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_113 :
    pcp014_odBoxOk 2
      ⟨21765, 22277, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_114 :
    pcp014_odBoxOk 2
      ⟨22277, 22789, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_115 :
    pcp014_odBoxOk 2
      ⟨22789, 23301, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_116 :
    pcp014_odBoxOk 2
      ⟨23301, 23813, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_117 :
    pcp014_odBoxOk 2
      ⟨23813, 24837, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_118 :
    pcp014_odBoxOk 2
      ⟨24837, 25861, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_119 :
    pcp014_odBoxOk 2
      ⟨25861, 26885, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_120 :
    pcp014_odBoxOk 2
      ⟨26885, 27909, 1024, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_121 :
    pcp014_odBoxOk 2
      ⟨27909, 28933, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_122 :
    pcp014_odBoxOk 2
      ⟨28933, 29957, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_123 :
    pcp014_odBoxOk 2
      ⟨29957, 30981, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_124 :
    pcp014_odBoxOk 2
      ⟨30981, 32005, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_125 :
    pcp014_odBoxOk 2
      ⟨32005, 33029, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_126 :
    pcp014_odBoxOk 2
      ⟨33029, 34053, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_127 :
    pcp014_odBoxOk 2
      ⟨34053, 35077, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_128 :
    pcp014_odBoxOk 2
      ⟨35077, 36101, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_129 :
    pcp014_odBoxOk 2
      ⟨36101, 37125, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_130 :
    pcp014_odBoxOk 2
      ⟨37125, 38149, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_131 :
    pcp014_odBoxOk 2
      ⟨38149, 39173, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_132 :
    pcp014_odBoxOk 2
      ⟨39173, 41221, 1024, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_133 :
    pcp014_odBoxOk 2
      ⟨41221, 43269, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_134 :
    pcp014_odBoxOk 2
      ⟨43269, 45317, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_135 :
    pcp014_odBoxOk 2
      ⟨90634, 94469, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od2_s1_136 :
    pcp014_odBoxOk 2
      ⟨94469, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp014_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5575, 5577, 1024, 49, 14, 1, false⟩, ⟨5577, 5581, 1024, 49, 14, 1, false⟩,
   ⟨5581, 5589, 1024, 43, 13, 1, false⟩, ⟨5589, 5605, 1024, 43, 14, 1, false⟩,
   ⟨5605, 5621, 1024, 43, 12, 1, false⟩, ⟨5621, 5637, 1024, 43, 12, 1, false⟩,
   ⟨5637, 5669, 1024, 43, 15, 1, false⟩, ⟨5669, 5701, 1024, 43, 12, 1, false⟩,
   ⟨5701, 5733, 1024, 43, 11, 1, false⟩, ⟨5733, 5765, 1024, 43, 11, 1, false⟩,
   ⟨5765, 5797, 1024, 43, 11, 1, false⟩, ⟨5797, 5829, 1024, 43, 11, 1, false⟩,
   ⟨5829, 5861, 1024, 43, 11, 1, false⟩, ⟨5861, 5893, 1024, 43, 10, 1, false⟩,
   ⟨5893, 5925, 1024, 43, 10, 1, false⟩, ⟨5925, 5957, 1024, 43, 10, 1, false⟩,
   ⟨5957, 5989, 1024, 43, 9, 1, false⟩, ⟨5989, 6021, 1024, 43, 9, 1, false⟩,
   ⟨6021, 6085, 1024, 43, 13, 1, false⟩, ⟨6085, 6149, 1024, 43, 11, 1, false⟩,
   ⟨6149, 6213, 1024, 42, 11, 1, false⟩, ⟨6213, 6277, 1024, 42, 11, 1, false⟩,
   ⟨6277, 6341, 1024, 42, 10, 1, false⟩, ⟨6341, 6405, 1024, 42, 10, 1, false⟩,
   ⟨6405, 6469, 1024, 42, 9, 1, false⟩, ⟨6469, 6533, 1024, 42, 9, 1, false⟩,
   ⟨6533, 6597, 1024, 42, 9, 1, false⟩, ⟨6597, 6661, 1024, 42, 9, 1, false⟩,
   ⟨6661, 6725, 1024, 42, 9, 1, false⟩, ⟨6725, 6789, 1024, 42, 9, 1, false⟩,
   ⟨6789, 6853, 1024, 42, 9, 1, false⟩, ⟨6853, 6917, 1024, 42, 9, 1, false⟩,
   ⟨6917, 6981, 1024, 42, 9, 1, false⟩, ⟨6981, 7045, 1024, 42, 9, 1, false⟩,
   ⟨7045, 7109, 1024, 42, 9, 1, false⟩, ⟨7109, 7173, 1024, 42, 9, 1, false⟩,
   ⟨7173, 7237, 1024, 41, 9, 1, false⟩, ⟨7237, 7301, 1024, 41, 9, 1, false⟩,
   ⟨7301, 7365, 1024, 41, 9, 1, false⟩, ⟨7365, 7429, 1024, 41, 9, 1, false⟩,
   ⟨7429, 7493, 1024, 41, 9, 1, false⟩, ⟨7493, 7557, 1024, 41, 8, 1, false⟩,
   ⟨7557, 7621, 1024, 41, 8, 1, false⟩, ⟨7621, 7685, 1024, 41, 8, 1, false⟩,
   ⟨7685, 7749, 1024, 41, 8, 1, false⟩, ⟨7749, 7813, 1024, 41, 8, 1, false⟩,
   ⟨7813, 7877, 1024, 41, 8, 1, false⟩, ⟨7877, 7941, 1024, 41, 7, 1, false⟩,
   ⟨7941, 8005, 1024, 41, 7, 1, false⟩, ⟨8005, 8069, 1024, 41, 7, 1, false⟩,
   ⟨8069, 8133, 1024, 41, 7, 1, false⟩, ⟨8133, 8197, 1024, 41, 7, 1, false⟩,
   ⟨8197, 8261, 1024, 40, 7, 1, false⟩, ⟨8261, 8325, 1024, 40, 7, 1, false⟩,
   ⟨8325, 8389, 1024, 40, 7, 1, false⟩, ⟨8389, 8453, 1024, 40, 7, 1, false⟩,
   ⟨8453, 8517, 1024, 40, 7, 1, false⟩, ⟨8517, 8581, 1024, 40, 7, 1, false⟩,
   ⟨8581, 8645, 1024, 40, 7, 1, false⟩, ⟨8645, 8709, 1024, 40, 7, 1, false⟩]
def pcp014_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨8709, 8773, 1024, 40, 7, 1, false⟩, ⟨8773, 8837, 1024, 40, 7, 1, false⟩,
   ⟨8837, 8965, 1024, 40, 11, 1, false⟩, ⟨8965, 9093, 1024, 40, 9, 1, false⟩,
   ⟨9093, 9221, 1024, 40, 9, 1, false⟩, ⟨9221, 9349, 1024, 39, 8, 1, false⟩,
   ⟨9349, 9477, 1024, 39, 8, 1, false⟩, ⟨9477, 9605, 1024, 39, 7, 1, false⟩,
   ⟨9605, 9733, 1024, 39, 7, 1, false⟩, ⟨9733, 9861, 1024, 39, 7, 1, false⟩,
   ⟨9861, 9989, 1024, 39, 7, 1, false⟩, ⟨9989, 10117, 1024, 39, 7, 1, false⟩,
   ⟨10117, 10245, 1024, 39, 7, 1, false⟩, ⟨10245, 10373, 1024, 38, 7, 1, false⟩,
   ⟨10373, 10501, 1024, 38, 7, 1, false⟩, ⟨10501, 10629, 1024, 38, 7, 1, false⟩,
   ⟨10629, 10757, 1024, 38, 7, 1, false⟩, ⟨10757, 10885, 1024, 38, 6, 1, false⟩,
   ⟨10885, 11013, 1024, 38, 6, 1, false⟩, ⟨11013, 11141, 1024, 38, 5, 1, false⟩,
   ⟨11141, 11269, 1024, 38, 5, 1, false⟩, ⟨11269, 11397, 1024, 37, 5, 1, false⟩,
   ⟨11397, 11525, 1024, 37, 5, 1, false⟩, ⟨11525, 11653, 1024, 37, 5, 1, false⟩,
   ⟨11653, 11781, 1024, 37, 5, 1, false⟩, ⟨11781, 12037, 1024, 37, 8, 1, false⟩,
   ⟨12037, 12293, 1024, 37, 7, 1, false⟩, ⟨12293, 12549, 1024, 36, 7, 1, false⟩,
   ⟨12549, 12805, 1024, 36, 6, 1, false⟩, ⟨12805, 13061, 1024, 36, 6, 1, false⟩,
   ⟨13061, 13317, 1024, 36, 5, 1, false⟩, ⟨13317, 13573, 1024, 35, 5, 1, false⟩,
   ⟨13573, 13829, 1024, 35, 5, 1, false⟩, ⟨13829, 14085, 1024, 35, 5, 1, false⟩,
   ⟨14085, 14341, 1024, 35, 5, 1, false⟩, ⟨14341, 14597, 1024, 34, 5, 1, false⟩,
   ⟨14597, 14853, 1024, 34, 5, 1, false⟩, ⟨14853, 15109, 1024, 34, 5, 1, false⟩,
   ⟨15109, 15365, 1024, 34, 5, 1, false⟩, ⟨15365, 15621, 1024, 33, 5, 1, false⟩,
   ⟨15621, 15877, 1024, 33, 5, 1, false⟩, ⟨15877, 16133, 1024, 33, 5, 1, false⟩,
   ⟨16133, 16645, 1024, 33, 7, 1, false⟩, ⟨16645, 17157, 1024, 32, 6, 1, false⟩,
   ⟨17157, 17669, 1024, 32, 5, 1, false⟩, ⟨17669, 18181, 1024, 31, 5, 1, false⟩,
   ⟨18181, 18693, 1024, 31, 5, 1, false⟩, ⟨18693, 19205, 1024, 30, 5, 1, false⟩,
   ⟨19205, 19717, 1024, 30, 5, 1, false⟩, ⟨19717, 20229, 1024, 29, 5, 1, false⟩,
   ⟨20229, 20741, 1024, 29, 5, 1, false⟩, ⟨20741, 21253, 1024, 28, 5, 1, false⟩,
   ⟨21253, 21765, 1024, 28, 4, 1, false⟩, ⟨21765, 22277, 1024, 27, 4, 1, false⟩,
   ⟨22277, 22789, 1024, 27, 4, 1, false⟩, ⟨22789, 23301, 1024, 26, 5, 0, false⟩,
   ⟨23301, 23813, 1024, 26, 5, 0, false⟩, ⟨23813, 24837, 1024, 25, 7, 1, false⟩,
   ⟨24837, 25861, 1024, 24, 5, 1, false⟩, ⟨25861, 26885, 1024, 23, 5, 1, false⟩]
def pcp014_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨26885, 27909, 1024, 22, 5, 1, false⟩, ⟨27909, 28933, 1024, 21, 5, 0, false⟩,
   ⟨28933, 29957, 1024, 20, 5, 0, false⟩, ⟨29957, 30981, 1024, 19, 5, 0, false⟩,
   ⟨30981, 32005, 1024, 18, 5, 0, false⟩, ⟨32005, 33029, 1024, 17, 5, 0, false⟩,
   ⟨33029, 34053, 1024, 16, 5, 0, false⟩, ⟨34053, 35077, 1024, 15, 4, 0, false⟩,
   ⟨35077, 36101, 1024, 14, 4, 0, false⟩, ⟨36101, 37125, 1024, 13, 4, 0, false⟩,
   ⟨37125, 38149, 1024, 12, 4, 0, false⟩, ⟨38149, 39173, 1024, 11, 4, 0, false⟩,
   ⟨39173, 41221, 1024, 10, 7, 1, false⟩, ⟨41221, 43269, 1024, 8, 6, 0, false⟩,
   ⟨43269, 45317, 1024, 6, 5, 0, false⟩, ⟨90634, 94469, 2048, 4, 4, 0, false⟩,
   ⟨94469, 98304, 2048, 2, 2, 0, false⟩]
def pcp014_od2_s1_boxes : List OddFastBox :=
  pcp014_od2_s1_boxes_c0 ++ pcp014_od2_s1_boxes_c1 ++ pcp014_od2_s1_boxes_c2
private theorem pcp014_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 2 48 1 98304 2048
      8709 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 2 48 1 98304 2048
      5575 1024 (pcp014_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_59 <|
  hr
private theorem pcp014_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 2 48 1 98304 2048
      26885 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 2 48 1 98304 2048
      8709 1024 (pcp014_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_119 <|
  hr
private theorem pcp014_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 2 48 1 98304 2048
      26885 1024 pcp014_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od2_s1_136 <|
  checkOddSegFast_nil (by decide)
theorem pcp014_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 2 48 1 98304 2048
      5575 1024 pcp014_od2_s1_boxes = true :=
  pcp014_od2_s1_ok_s0 <|
  pcp014_od2_s1_ok_s1 <|
  pcp014_od2_s1_ok_last

theorem pcp014_od2_s1 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 2
        5575 1024 98304 2048) :=
  pcp014_oddSeg 2 5575 1024 (by decide) 98304 2048 (by decide)
    pcp014_od2_s1_boxes rfl pcp014_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
