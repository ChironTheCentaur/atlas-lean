/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_od6_s0_0 :
    pcp029_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_1 :
    pcp029_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_2 :
    pcp029_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_3 :
    pcp029_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_4 :
    pcp029_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_5 :
    pcp029_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_6 :
    pcp029_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_7 :
    pcp029_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_8 :
    pcp029_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_9 :
    pcp029_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_10 :
    pcp029_odBoxOk 6
      ⟨240, 241, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_11 :
    pcp029_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_12 :
    pcp029_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_13 :
    pcp029_odBoxOk 6
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_14 :
    pcp029_odBoxOk 6
      ⟨485, 486, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_15 :
    pcp029_odBoxOk 6
      ⟨972, 973, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_16 :
    pcp029_odBoxOk 6
      ⟨1946, 1947, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s0_17 :
    pcp029_odBoxOk 6
      ⟨7788, 7789, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp029_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩, ⟨114, 115, 16, 41, 9, 1, true⟩,
   ⟨115, 116, 16, 41, 10, 1, true⟩, ⟨116, 117, 16, 41, 10, 1, true⟩,
   ⟨117, 118, 16, 41, 11, 1, true⟩, ⟨236, 237, 32, 41, 9, 1, true⟩,
   ⟨237, 238, 32, 41, 10, 1, true⟩, ⟨238, 239, 32, 41, 10, 1, true⟩,
   ⟨239, 240, 32, 41, 11, 1, true⟩, ⟨240, 241, 32, 41, 13, 1, false⟩,
   ⟨482, 483, 64, 41, 11, 1, false⟩, ⟨483, 484, 64, 41, 11, 1, false⟩,
   ⟨484, 485, 64, 41, 12, 1, false⟩, ⟨485, 486, 64, 41, 13, 1, false⟩,
   ⟨972, 973, 128, 41, 13, 1, false⟩, ⟨1946, 1947, 256, 47, 14, 1, false⟩,
   ⟨7788, 7789, 1024, 47, 15, 1, false⟩]
theorem pcp029_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 6 48 1 7789 1024 112 16 pcp029_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od6_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 6
        112 16 7789 1024) :=
  pcp029_oddSeg 6 112 16 (by decide) 7789 1024 (by decide)
    pcp029_od6_s0_boxes rfl pcp029_od6_s0_ok

theorem pcp029_od6_s1_0 :
    pcp029_odBoxOk 6
      ⟨7981, 7983, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_1 :
    pcp029_odBoxOk 6
      ⟨7983, 7987, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_2 :
    pcp029_odBoxOk 6
      ⟨7987, 7995, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_3 :
    pcp029_odBoxOk 6
      ⟨7995, 8011, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_4 :
    pcp029_odBoxOk 6
      ⟨8011, 8027, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_5 :
    pcp029_odBoxOk 6
      ⟨8027, 8043, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_6 :
    pcp029_odBoxOk 6
      ⟨8043, 8075, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_7 :
    pcp029_odBoxOk 6
      ⟨8075, 8107, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_8 :
    pcp029_odBoxOk 6
      ⟨8107, 8139, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_9 :
    pcp029_odBoxOk 6
      ⟨8139, 8171, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_10 :
    pcp029_odBoxOk 6
      ⟨8171, 8203, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_11 :
    pcp029_odBoxOk 6
      ⟨8203, 8235, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_12 :
    pcp029_odBoxOk 6
      ⟨8235, 8267, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_13 :
    pcp029_odBoxOk 6
      ⟨8267, 8299, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_14 :
    pcp029_odBoxOk 6
      ⟨8299, 8363, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_15 :
    pcp029_odBoxOk 6
      ⟨8363, 8427, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_16 :
    pcp029_odBoxOk 6
      ⟨8427, 8491, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_17 :
    pcp029_odBoxOk 6
      ⟨8491, 8555, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_18 :
    pcp029_odBoxOk 6
      ⟨8555, 8619, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_19 :
    pcp029_odBoxOk 6
      ⟨8619, 8683, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_20 :
    pcp029_odBoxOk 6
      ⟨8683, 8747, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_21 :
    pcp029_odBoxOk 6
      ⟨8747, 8811, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_22 :
    pcp029_odBoxOk 6
      ⟨8811, 8875, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_23 :
    pcp029_odBoxOk 6
      ⟨8875, 8939, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_24 :
    pcp029_odBoxOk 6
      ⟨8939, 9003, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_25 :
    pcp029_odBoxOk 6
      ⟨9003, 9067, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_26 :
    pcp029_odBoxOk 6
      ⟨9067, 9131, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_27 :
    pcp029_odBoxOk 6
      ⟨9131, 9195, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_28 :
    pcp029_odBoxOk 6
      ⟨9195, 9259, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_29 :
    pcp029_odBoxOk 6
      ⟨9259, 9323, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_30 :
    pcp029_odBoxOk 6
      ⟨9323, 9387, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_31 :
    pcp029_odBoxOk 6
      ⟨9387, 9451, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_32 :
    pcp029_odBoxOk 6
      ⟨9451, 9515, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_33 :
    pcp029_odBoxOk 6
      ⟨9515, 9579, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_34 :
    pcp029_odBoxOk 6
      ⟨9579, 9643, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_35 :
    pcp029_odBoxOk 6
      ⟨9643, 9707, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_36 :
    pcp029_odBoxOk 6
      ⟨9707, 9771, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_37 :
    pcp029_odBoxOk 6
      ⟨9771, 9835, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_38 :
    pcp029_odBoxOk 6
      ⟨9835, 9899, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_39 :
    pcp029_odBoxOk 6
      ⟨9899, 9963, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_40 :
    pcp029_odBoxOk 6
      ⟨9963, 10027, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_41 :
    pcp029_odBoxOk 6
      ⟨10027, 10091, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_42 :
    pcp029_odBoxOk 6
      ⟨10091, 10155, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_43 :
    pcp029_odBoxOk 6
      ⟨10155, 10219, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_44 :
    pcp029_odBoxOk 6
      ⟨10219, 10283, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_45 :
    pcp029_odBoxOk 6
      ⟨10283, 10347, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_46 :
    pcp029_odBoxOk 6
      ⟨10347, 10411, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_47 :
    pcp029_odBoxOk 6
      ⟨10411, 10475, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_48 :
    pcp029_odBoxOk 6
      ⟨10475, 10539, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_49 :
    pcp029_odBoxOk 6
      ⟨10539, 10603, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_50 :
    pcp029_odBoxOk 6
      ⟨10603, 10667, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_51 :
    pcp029_odBoxOk 6
      ⟨10667, 10731, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_52 :
    pcp029_odBoxOk 6
      ⟨10731, 10795, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_53 :
    pcp029_odBoxOk 6
      ⟨10795, 10859, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_54 :
    pcp029_odBoxOk 6
      ⟨10859, 10923, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_55 :
    pcp029_odBoxOk 6
      ⟨10923, 10987, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_56 :
    pcp029_odBoxOk 6
      ⟨10987, 11051, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_57 :
    pcp029_odBoxOk 6
      ⟨11051, 11115, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_58 :
    pcp029_odBoxOk 6
      ⟨11115, 11179, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_59 :
    pcp029_odBoxOk 6
      ⟨11179, 11243, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_60 :
    pcp029_odBoxOk 6
      ⟨11243, 11307, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_61 :
    pcp029_odBoxOk 6
      ⟨11307, 11371, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_62 :
    pcp029_odBoxOk 6
      ⟨11371, 11435, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_63 :
    pcp029_odBoxOk 6
      ⟨11435, 11499, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_64 :
    pcp029_odBoxOk 6
      ⟨11499, 11563, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_65 :
    pcp029_odBoxOk 6
      ⟨11563, 11627, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_66 :
    pcp029_odBoxOk 6
      ⟨11627, 11691, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_67 :
    pcp029_odBoxOk 6
      ⟨11691, 11755, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_68 :
    pcp029_odBoxOk 6
      ⟨11755, 11819, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_69 :
    pcp029_odBoxOk 6
      ⟨11819, 11883, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_70 :
    pcp029_odBoxOk 6
      ⟨11883, 11947, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_71 :
    pcp029_odBoxOk 6
      ⟨11947, 12011, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_72 :
    pcp029_odBoxOk 6
      ⟨12011, 12075, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_73 :
    pcp029_odBoxOk 6
      ⟨12075, 12139, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_74 :
    pcp029_odBoxOk 6
      ⟨12139, 12203, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_75 :
    pcp029_odBoxOk 6
      ⟨12203, 12267, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_76 :
    pcp029_odBoxOk 6
      ⟨12267, 12331, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_77 :
    pcp029_odBoxOk 6
      ⟨12331, 12395, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_78 :
    pcp029_odBoxOk 6
      ⟨12395, 12459, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_79 :
    pcp029_odBoxOk 6
      ⟨12459, 12523, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_80 :
    pcp029_odBoxOk 6
      ⟨12523, 12587, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_81 :
    pcp029_odBoxOk 6
      ⟨12587, 12651, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_82 :
    pcp029_odBoxOk 6
      ⟨12651, 12715, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_83 :
    pcp029_odBoxOk 6
      ⟨12715, 12779, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_84 :
    pcp029_odBoxOk 6
      ⟨12779, 12843, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_85 :
    pcp029_odBoxOk 6
      ⟨12843, 12907, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_86 :
    pcp029_odBoxOk 6
      ⟨12907, 12971, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_87 :
    pcp029_odBoxOk 6
      ⟨12971, 13035, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_88 :
    pcp029_odBoxOk 6
      ⟨13035, 13163, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_89 :
    pcp029_odBoxOk 6
      ⟨13163, 13291, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_90 :
    pcp029_odBoxOk 6
      ⟨13291, 13419, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_91 :
    pcp029_odBoxOk 6
      ⟨13419, 13547, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_92 :
    pcp029_odBoxOk 6
      ⟨13547, 13675, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_93 :
    pcp029_odBoxOk 6
      ⟨13675, 13803, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_94 :
    pcp029_odBoxOk 6
      ⟨13803, 13931, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_95 :
    pcp029_odBoxOk 6
      ⟨13931, 14059, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_96 :
    pcp029_odBoxOk 6
      ⟨14059, 14187, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_97 :
    pcp029_odBoxOk 6
      ⟨14187, 14315, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_98 :
    pcp029_odBoxOk 6
      ⟨14315, 14443, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_99 :
    pcp029_odBoxOk 6
      ⟨14443, 14571, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_100 :
    pcp029_odBoxOk 6
      ⟨14571, 14699, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_101 :
    pcp029_odBoxOk 6
      ⟨14699, 14827, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_102 :
    pcp029_odBoxOk 6
      ⟨14827, 14955, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_103 :
    pcp029_odBoxOk 6
      ⟨14955, 15211, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_104 :
    pcp029_odBoxOk 6
      ⟨15211, 15467, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_105 :
    pcp029_odBoxOk 6
      ⟨15467, 15723, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_106 :
    pcp029_odBoxOk 6
      ⟨15723, 15979, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_107 :
    pcp029_odBoxOk 6
      ⟨15979, 16235, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_108 :
    pcp029_odBoxOk 6
      ⟨16235, 16491, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_109 :
    pcp029_odBoxOk 6
      ⟨16491, 16747, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_110 :
    pcp029_odBoxOk 6
      ⟨16747, 17003, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_111 :
    pcp029_odBoxOk 6
      ⟨17003, 17259, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_112 :
    pcp029_odBoxOk 6
      ⟨17259, 17515, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_113 :
    pcp029_odBoxOk 6
      ⟨17515, 17771, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_114 :
    pcp029_odBoxOk 6
      ⟨17771, 18027, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_115 :
    pcp029_odBoxOk 6
      ⟨18027, 18283, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_116 :
    pcp029_odBoxOk 6
      ⟨18283, 18539, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_117 :
    pcp029_odBoxOk 6
      ⟨18539, 18795, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_118 :
    pcp029_odBoxOk 6
      ⟨18795, 19307, 1024, 30, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_119 :
    pcp029_odBoxOk 6
      ⟨19307, 19819, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_120 :
    pcp029_odBoxOk 6
      ⟨19819, 20331, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_121 :
    pcp029_odBoxOk 6
      ⟨20331, 20843, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_122 :
    pcp029_odBoxOk 6
      ⟨20843, 21355, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_123 :
    pcp029_odBoxOk 6
      ⟨21355, 21867, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_124 :
    pcp029_odBoxOk 6
      ⟨21867, 22379, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_125 :
    pcp029_odBoxOk 6
      ⟨22379, 22891, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_126 :
    pcp029_odBoxOk 6
      ⟨22891, 23403, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_127 :
    pcp029_odBoxOk 6
      ⟨23403, 23915, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_128 :
    pcp029_odBoxOk 6
      ⟨23915, 24427, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_129 :
    pcp029_odBoxOk 6
      ⟨24427, 24939, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_130 :
    pcp029_odBoxOk 6
      ⟨24939, 25451, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_131 :
    pcp029_odBoxOk 6
      ⟨25451, 25963, 1024, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_132 :
    pcp029_odBoxOk 6
      ⟨25963, 26475, 1024, 23, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_133 :
    pcp029_odBoxOk 6
      ⟨26475, 26987, 1024, 23, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_134 :
    pcp029_odBoxOk 6
      ⟨26987, 27499, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_135 :
    pcp029_odBoxOk 6
      ⟨27499, 28523, 1024, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_136 :
    pcp029_odBoxOk 6
      ⟨28523, 29547, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_137 :
    pcp029_odBoxOk 6
      ⟨29547, 30571, 1024, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_138 :
    pcp029_odBoxOk 6
      ⟨30571, 31595, 1024, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_139 :
    pcp029_odBoxOk 6
      ⟨31595, 32619, 1024, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_140 :
    pcp029_odBoxOk 6
      ⟨32619, 33643, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_141 :
    pcp029_odBoxOk 6
      ⟨33643, 34667, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_142 :
    pcp029_odBoxOk 6
      ⟨34667, 35691, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_143 :
    pcp029_odBoxOk 6
      ⟨35691, 36715, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_144 :
    pcp029_odBoxOk 6
      ⟨36715, 37739, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_145 :
    pcp029_odBoxOk 6
      ⟨37739, 38763, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_146 :
    pcp029_odBoxOk 6
      ⟨38763, 39787, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_147 :
    pcp029_odBoxOk 6
      ⟨39787, 40811, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_148 :
    pcp029_odBoxOk 6
      ⟨40811, 41835, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_149 :
    pcp029_odBoxOk 6
      ⟨41835, 42859, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_150 :
    pcp029_odBoxOk 6
      ⟨42859, 43883, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_151 :
    pcp029_odBoxOk 6
      ⟨43883, 44907, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_152 :
    pcp029_odBoxOk 6
      ⟨44907, 45931, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_153 :
    pcp029_odBoxOk 6
      ⟨45931, 47979, 1024, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od6_s1_154 :
    pcp029_odBoxOk 6
      ⟨47979, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨7981, 7983, 1024, 47, 13, 1, false⟩, ⟨7983, 7987, 1024, 47, 12, 1, false⟩,
   ⟨7987, 7995, 1024, 41, 12, 1, false⟩, ⟨7995, 8011, 1024, 41, 12, 1, false⟩,
   ⟨8011, 8027, 1024, 41, 11, 1, false⟩, ⟨8027, 8043, 1024, 41, 11, 1, false⟩,
   ⟨8043, 8075, 1024, 41, 13, 1, false⟩, ⟨8075, 8107, 1024, 41, 11, 1, false⟩,
   ⟨8107, 8139, 1024, 41, 10, 1, false⟩, ⟨8139, 8171, 1024, 41, 10, 1, false⟩,
   ⟨8171, 8203, 1024, 41, 9, 1, false⟩, ⟨8203, 8235, 1024, 40, 9, 1, false⟩,
   ⟨8235, 8267, 1024, 40, 9, 1, false⟩, ⟨8267, 8299, 1024, 40, 9, 1, false⟩,
   ⟨8299, 8363, 1024, 40, 11, 1, false⟩, ⟨8363, 8427, 1024, 40, 10, 1, false⟩,
   ⟨8427, 8491, 1024, 40, 9, 1, false⟩, ⟨8491, 8555, 1024, 40, 9, 1, false⟩,
   ⟨8555, 8619, 1024, 40, 9, 1, false⟩, ⟨8619, 8683, 1024, 40, 8, 1, false⟩,
   ⟨8683, 8747, 1024, 40, 8, 1, false⟩, ⟨8747, 8811, 1024, 40, 8, 1, false⟩,
   ⟨8811, 8875, 1024, 40, 8, 1, false⟩, ⟨8875, 8939, 1024, 40, 8, 1, false⟩,
   ⟨8939, 9003, 1024, 40, 8, 1, false⟩, ⟨9003, 9067, 1024, 40, 7, 1, false⟩,
   ⟨9067, 9131, 1024, 40, 7, 1, false⟩, ⟨9131, 9195, 1024, 40, 7, 1, false⟩,
   ⟨9195, 9259, 1024, 40, 7, 1, false⟩, ⟨9259, 9323, 1024, 39, 7, 1, false⟩,
   ⟨9323, 9387, 1024, 39, 7, 1, false⟩, ⟨9387, 9451, 1024, 39, 7, 1, false⟩,
   ⟨9451, 9515, 1024, 39, 7, 1, false⟩, ⟨9515, 9579, 1024, 39, 7, 1, false⟩,
   ⟨9579, 9643, 1024, 39, 7, 1, false⟩, ⟨9643, 9707, 1024, 39, 7, 1, false⟩,
   ⟨9707, 9771, 1024, 39, 7, 1, false⟩, ⟨9771, 9835, 1024, 39, 7, 1, false⟩,
   ⟨9835, 9899, 1024, 39, 7, 1, false⟩, ⟨9899, 9963, 1024, 39, 7, 1, false⟩,
   ⟨9963, 10027, 1024, 39, 7, 1, false⟩, ⟨10027, 10091, 1024, 39, 7, 1, false⟩,
   ⟨10091, 10155, 1024, 39, 7, 1, false⟩, ⟨10155, 10219, 1024, 39, 7, 1, false⟩,
   ⟨10219, 10283, 1024, 39, 7, 1, false⟩, ⟨10283, 10347, 1024, 38, 7, 1, false⟩,
   ⟨10347, 10411, 1024, 38, 7, 1, false⟩, ⟨10411, 10475, 1024, 38, 7, 1, false⟩,
   ⟨10475, 10539, 1024, 38, 7, 1, false⟩, ⟨10539, 10603, 1024, 38, 7, 1, false⟩,
   ⟨10603, 10667, 1024, 38, 7, 1, false⟩, ⟨10667, 10731, 1024, 38, 7, 1, false⟩,
   ⟨10731, 10795, 1024, 38, 7, 1, false⟩, ⟨10795, 10859, 1024, 38, 7, 1, false⟩,
   ⟨10859, 10923, 1024, 38, 7, 1, false⟩, ⟨10923, 10987, 1024, 38, 7, 1, false⟩,
   ⟨10987, 11051, 1024, 38, 7, 1, false⟩, ⟨11051, 11115, 1024, 38, 8, 1, false⟩,
   ⟨11115, 11179, 1024, 38, 8, 1, false⟩, ⟨11179, 11243, 1024, 38, 8, 1, false⟩]
def pcp029_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨11243, 11307, 1024, 38, 8, 1, false⟩, ⟨11307, 11371, 1024, 37, 8, 1, false⟩,
   ⟨11371, 11435, 1024, 37, 9, 1, false⟩, ⟨11435, 11499, 1024, 37, 9, 1, false⟩,
   ⟨11499, 11563, 1024, 37, 9, 1, false⟩, ⟨11563, 11627, 1024, 37, 9, 1, false⟩,
   ⟨11627, 11691, 1024, 37, 9, 1, false⟩, ⟨11691, 11755, 1024, 37, 9, 1, false⟩,
   ⟨11755, 11819, 1024, 37, 9, 1, false⟩, ⟨11819, 11883, 1024, 37, 9, 1, false⟩,
   ⟨11883, 11947, 1024, 37, 10, 1, false⟩, ⟨11947, 12011, 1024, 37, 10, 1, false⟩,
   ⟨12011, 12075, 1024, 37, 9, 1, false⟩, ⟨12075, 12139, 1024, 37, 9, 1, false⟩,
   ⟨12139, 12203, 1024, 37, 9, 1, false⟩, ⟨12203, 12267, 1024, 37, 9, 1, false⟩,
   ⟨12267, 12331, 1024, 37, 9, 1, false⟩, ⟨12331, 12395, 1024, 36, 8, 1, false⟩,
   ⟨12395, 12459, 1024, 36, 8, 1, false⟩, ⟨12459, 12523, 1024, 36, 8, 1, false⟩,
   ⟨12523, 12587, 1024, 36, 7, 1, false⟩, ⟨12587, 12651, 1024, 36, 7, 1, false⟩,
   ⟨12651, 12715, 1024, 36, 7, 1, false⟩, ⟨12715, 12779, 1024, 36, 7, 1, false⟩,
   ⟨12779, 12843, 1024, 36, 7, 1, false⟩, ⟨12843, 12907, 1024, 36, 7, 1, false⟩,
   ⟨12907, 12971, 1024, 36, 7, 1, false⟩, ⟨12971, 13035, 1024, 36, 7, 1, false⟩,
   ⟨13035, 13163, 1024, 36, 11, 1, false⟩, ⟨13163, 13291, 1024, 36, 8, 1, false⟩,
   ⟨13291, 13419, 1024, 36, 7, 1, false⟩, ⟨13419, 13547, 1024, 35, 7, 1, false⟩,
   ⟨13547, 13675, 1024, 35, 7, 1, false⟩, ⟨13675, 13803, 1024, 35, 7, 1, false⟩,
   ⟨13803, 13931, 1024, 35, 7, 1, false⟩, ⟨13931, 14059, 1024, 35, 6, 1, false⟩,
   ⟨14059, 14187, 1024, 35, 6, 1, false⟩, ⟨14187, 14315, 1024, 35, 6, 1, false⟩,
   ⟨14315, 14443, 1024, 35, 6, 1, false⟩, ⟨14443, 14571, 1024, 34, 5, 1, false⟩,
   ⟨14571, 14699, 1024, 34, 5, 1, false⟩, ⟨14699, 14827, 1024, 34, 5, 1, false⟩,
   ⟨14827, 14955, 1024, 34, 5, 1, false⟩, ⟨14955, 15211, 1024, 34, 7, 1, false⟩,
   ⟨15211, 15467, 1024, 34, 7, 1, false⟩, ⟨15467, 15723, 1024, 33, 7, 1, false⟩,
   ⟨15723, 15979, 1024, 33, 6, 1, false⟩, ⟨15979, 16235, 1024, 33, 6, 1, false⟩,
   ⟨16235, 16491, 1024, 33, 5, 1, false⟩, ⟨16491, 16747, 1024, 32, 5, 1, false⟩,
   ⟨16747, 17003, 1024, 32, 5, 1, false⟩, ⟨17003, 17259, 1024, 32, 5, 1, false⟩,
   ⟨17259, 17515, 1024, 32, 5, 1, false⟩, ⟨17515, 17771, 1024, 31, 5, 1, false⟩,
   ⟨17771, 18027, 1024, 31, 5, 1, false⟩, ⟨18027, 18283, 1024, 31, 5, 1, false⟩,
   ⟨18283, 18539, 1024, 31, 5, 1, false⟩, ⟨18539, 18795, 1024, 30, 5, 1, false⟩,
   ⟨18795, 19307, 1024, 30, 9, 1, false⟩, ⟨19307, 19819, 1024, 30, 7, 1, false⟩]
def pcp029_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨19819, 20331, 1024, 29, 6, 1, false⟩, ⟨20331, 20843, 1024, 29, 5, 1, false⟩,
   ⟨20843, 21355, 1024, 28, 5, 1, false⟩, ⟨21355, 21867, 1024, 28, 5, 1, false⟩,
   ⟨21867, 22379, 1024, 27, 5, 1, false⟩, ⟨22379, 22891, 1024, 27, 5, 1, false⟩,
   ⟨22891, 23403, 1024, 26, 5, 1, false⟩, ⟨23403, 23915, 1024, 26, 5, 1, false⟩,
   ⟨23915, 24427, 1024, 25, 5, 1, false⟩, ⟨24427, 24939, 1024, 25, 5, 1, false⟩,
   ⟨24939, 25451, 1024, 24, 5, 1, false⟩, ⟨25451, 25963, 1024, 24, 4, 1, false⟩,
   ⟨25963, 26475, 1024, 23, 4, 1, false⟩, ⟨26475, 26987, 1024, 23, 4, 1, false⟩,
   ⟨26987, 27499, 1024, 22, 6, 0, false⟩, ⟨27499, 28523, 1024, 22, 8, 1, false⟩,
   ⟨28523, 29547, 1024, 21, 6, 1, false⟩, ⟨29547, 30571, 1024, 20, 5, 1, false⟩,
   ⟨30571, 31595, 1024, 19, 5, 1, false⟩, ⟨31595, 32619, 1024, 18, 5, 1, false⟩,
   ⟨32619, 33643, 1024, 17, 6, 0, false⟩, ⟨33643, 34667, 1024, 16, 5, 0, false⟩,
   ⟨34667, 35691, 1024, 15, 5, 0, false⟩, ⟨35691, 36715, 1024, 14, 5, 0, false⟩,
   ⟨36715, 37739, 1024, 13, 5, 0, false⟩, ⟨37739, 38763, 1024, 12, 5, 0, false⟩,
   ⟨38763, 39787, 1024, 11, 5, 0, false⟩, ⟨39787, 40811, 1024, 10, 5, 0, false⟩,
   ⟨40811, 41835, 1024, 9, 4, 0, false⟩, ⟨41835, 42859, 1024, 8, 4, 0, false⟩,
   ⟨42859, 43883, 1024, 7, 4, 0, false⟩, ⟨43883, 44907, 1024, 6, 4, 0, false⟩,
   ⟨44907, 45931, 1024, 5, 4, 0, false⟩, ⟨45931, 47979, 1024, 4, 4, 1, false⟩,
   ⟨47979, 49152, 1024, 2, 2, 0, false⟩]
def pcp029_od6_s1_boxes : List OddFastBox :=
  pcp029_od6_s1_boxes_c0 ++ pcp029_od6_s1_boxes_c1 ++ pcp029_od6_s1_boxes_c2
private theorem pcp029_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 6 48 1 49152 1024
      11243 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 6 48 1 49152 1024
      7981 1024 (pcp029_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_59 <|
  hr
private theorem pcp029_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 6 48 1 49152 1024
      19819 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 6 48 1 49152 1024
      11243 1024 (pcp029_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_119 <|
  hr
private theorem pcp029_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 6 48 1 49152 1024
      19819 1024 pcp029_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od6_s1_154 <|
  checkOddSegFast_nil (by decide)
theorem pcp029_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 6 48 1 49152 1024
      7981 1024 pcp029_od6_s1_boxes = true :=
  pcp029_od6_s1_ok_s0 <|
  pcp029_od6_s1_ok_s1 <|
  pcp029_od6_s1_ok_last

theorem pcp029_od6_s1 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 6
        7981 1024 49152 1024) :=
  pcp029_oddSeg 6 7981 1024 (by decide) 49152 1024 (by decide)
    pcp029_od6_s1_boxes rfl pcp029_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
