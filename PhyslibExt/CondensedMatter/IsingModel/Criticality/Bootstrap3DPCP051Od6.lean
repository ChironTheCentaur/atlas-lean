/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP051Core

/-!
# Parent Odd Continuum Chunk 6 for `[1027/2000,103/200]x[2739/2000,10991/8000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp051_od6_s0_0 :
    pcp051_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_1 :
    pcp051_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_2 :
    pcp051_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_3 :
    pcp051_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_4 :
    pcp051_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_5 :
    pcp051_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_6 :
    pcp051_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_7 :
    pcp051_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_8 :
    pcp051_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_9 :
    pcp051_odBoxOk 6
      ⟨243, 244, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_10 :
    pcp051_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_11 :
    pcp051_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_12 :
    pcp051_odBoxOk 6
      ⟨490, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_13 :
    pcp051_odBoxOk 6
      ⟨491, 492, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_14 :
    pcp051_odBoxOk 6
      ⟨984, 985, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_15 :
    pcp051_odBoxOk 6
      ⟨1970, 1971, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_16 :
    pcp051_odBoxOk 6
      ⟨3942, 3943, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s0_17 :
    pcp051_odBoxOk 6
      ⟨7886, 7887, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp051_od6_s0_boxes : List OddFastBox :=
  [⟨56, 57, 8, 41, 9, 1, true⟩, ⟨57, 58, 8, 41, 11, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩,
   ⟨117, 118, 16, 41, 9, 1, true⟩, ⟨118, 119, 16, 41, 10, 1, true⟩,
   ⟨119, 120, 16, 41, 11, 1, true⟩, ⟨240, 241, 32, 41, 10, 1, false⟩,
   ⟨241, 242, 32, 41, 10, 1, false⟩, ⟨242, 243, 32, 41, 11, 1, false⟩,
   ⟨243, 244, 32, 41, 12, 1, false⟩, ⟨488, 489, 64, 41, 11, 1, false⟩,
   ⟨489, 490, 64, 41, 11, 1, false⟩, ⟨490, 491, 64, 41, 12, 1, false⟩,
   ⟨491, 492, 64, 41, 14, 1, false⟩, ⟨984, 985, 128, 41, 13, 1, false⟩,
   ⟨1970, 1971, 256, 47, 14, 1, false⟩, ⟨3942, 3943, 512, 47, 15, 1, false⟩,
   ⟨7886, 7887, 1024, 47, 15, 1, false⟩]
theorem pcp051_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 6 48 1 7887 1024 56 8 pcp051_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od6_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 6
        56 8 7887 1024) :=
  pcp051_oddSeg 6 56 8 (by decide) 7887 1024 (by decide)
    pcp051_od6_s0_boxes rfl pcp051_od6_s0_ok

theorem pcp051_od6_s1_0 :
    pcp051_odBoxOk 6
      ⟨7951, 7953, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_1 :
    pcp051_odBoxOk 6
      ⟨7953, 7957, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_2 :
    pcp051_odBoxOk 6
      ⟨7957, 7965, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_3 :
    pcp051_odBoxOk 6
      ⟨7965, 7981, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_4 :
    pcp051_odBoxOk 6
      ⟨7981, 7997, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_5 :
    pcp051_odBoxOk 6
      ⟨7997, 8029, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_6 :
    pcp051_odBoxOk 6
      ⟨8029, 8061, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_7 :
    pcp051_odBoxOk 6
      ⟨8061, 8093, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_8 :
    pcp051_odBoxOk 6
      ⟨8093, 8125, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_9 :
    pcp051_odBoxOk 6
      ⟨8125, 8189, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_10 :
    pcp051_odBoxOk 6
      ⟨8189, 8253, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_11 :
    pcp051_odBoxOk 6
      ⟨8253, 8317, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_12 :
    pcp051_odBoxOk 6
      ⟨8317, 8381, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_13 :
    pcp051_odBoxOk 6
      ⟨8381, 8445, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_14 :
    pcp051_odBoxOk 6
      ⟨8445, 8509, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_15 :
    pcp051_odBoxOk 6
      ⟨8509, 8573, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_16 :
    pcp051_odBoxOk 6
      ⟨8573, 8637, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_17 :
    pcp051_odBoxOk 6
      ⟨8637, 8765, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_18 :
    pcp051_odBoxOk 6
      ⟨8765, 8893, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_19 :
    pcp051_odBoxOk 6
      ⟨8893, 9021, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_20 :
    pcp051_odBoxOk 6
      ⟨9021, 9149, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_21 :
    pcp051_odBoxOk 6
      ⟨9149, 9277, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_22 :
    pcp051_odBoxOk 6
      ⟨9277, 9405, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_23 :
    pcp051_odBoxOk 6
      ⟨9405, 9533, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_24 :
    pcp051_odBoxOk 6
      ⟨9533, 9661, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_25 :
    pcp051_odBoxOk 6
      ⟨9661, 9789, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_26 :
    pcp051_odBoxOk 6
      ⟨9789, 9917, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_27 :
    pcp051_odBoxOk 6
      ⟨9917, 10045, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_28 :
    pcp051_odBoxOk 6
      ⟨10045, 10173, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_29 :
    pcp051_odBoxOk 6
      ⟨10173, 10301, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_30 :
    pcp051_odBoxOk 6
      ⟨10301, 10429, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_31 :
    pcp051_odBoxOk 6
      ⟨10429, 10557, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_32 :
    pcp051_odBoxOk 6
      ⟨10557, 10685, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_33 :
    pcp051_odBoxOk 6
      ⟨10685, 10813, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_34 :
    pcp051_odBoxOk 6
      ⟨10813, 10941, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_35 :
    pcp051_odBoxOk 6
      ⟨10941, 11069, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_36 :
    pcp051_odBoxOk 6
      ⟨11069, 11197, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_37 :
    pcp051_odBoxOk 6
      ⟨11197, 11325, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_38 :
    pcp051_odBoxOk 6
      ⟨11325, 11389, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_39 :
    pcp051_odBoxOk 6
      ⟨11389, 11453, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_40 :
    pcp051_odBoxOk 6
      ⟨11453, 11517, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_41 :
    pcp051_odBoxOk 6
      ⟨11517, 11581, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_42 :
    pcp051_odBoxOk 6
      ⟨11581, 11645, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_43 :
    pcp051_odBoxOk 6
      ⟨11645, 11709, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_44 :
    pcp051_odBoxOk 6
      ⟨11709, 11773, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_45 :
    pcp051_odBoxOk 6
      ⟨11773, 11837, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_46 :
    pcp051_odBoxOk 6
      ⟨11837, 11901, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_47 :
    pcp051_odBoxOk 6
      ⟨11901, 11965, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_48 :
    pcp051_odBoxOk 6
      ⟨11965, 12029, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_49 :
    pcp051_odBoxOk 6
      ⟨12029, 12093, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_50 :
    pcp051_odBoxOk 6
      ⟨12093, 12157, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_51 :
    pcp051_odBoxOk 6
      ⟨12157, 12221, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_52 :
    pcp051_odBoxOk 6
      ⟨12221, 12285, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_53 :
    pcp051_odBoxOk 6
      ⟨12285, 12349, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_54 :
    pcp051_odBoxOk 6
      ⟨12349, 12413, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_55 :
    pcp051_odBoxOk 6
      ⟨12413, 12477, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_56 :
    pcp051_odBoxOk 6
      ⟨12477, 12541, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_57 :
    pcp051_odBoxOk 6
      ⟨12541, 12605, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_58 :
    pcp051_odBoxOk 6
      ⟨12605, 12733, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_59 :
    pcp051_odBoxOk 6
      ⟨12733, 12861, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_60 :
    pcp051_odBoxOk 6
      ⟨12861, 12989, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_61 :
    pcp051_odBoxOk 6
      ⟨12989, 13117, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_62 :
    pcp051_odBoxOk 6
      ⟨13117, 13245, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_63 :
    pcp051_odBoxOk 6
      ⟨13245, 13373, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_64 :
    pcp051_odBoxOk 6
      ⟨13373, 13501, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_65 :
    pcp051_odBoxOk 6
      ⟨13501, 13757, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_66 :
    pcp051_odBoxOk 6
      ⟨13757, 14013, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_67 :
    pcp051_odBoxOk 6
      ⟨14013, 14269, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_68 :
    pcp051_odBoxOk 6
      ⟨14269, 14525, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_69 :
    pcp051_odBoxOk 6
      ⟨14525, 14781, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_70 :
    pcp051_odBoxOk 6
      ⟨14781, 15037, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_71 :
    pcp051_odBoxOk 6
      ⟨15037, 15293, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_72 :
    pcp051_odBoxOk 6
      ⟨15293, 15549, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_73 :
    pcp051_odBoxOk 6
      ⟨15549, 16061, 1024, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_74 :
    pcp051_odBoxOk 6
      ⟨16061, 16573, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_75 :
    pcp051_odBoxOk 6
      ⟨16573, 17085, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_76 :
    pcp051_odBoxOk 6
      ⟨17085, 17597, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_77 :
    pcp051_odBoxOk 6
      ⟨17597, 18109, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_78 :
    pcp051_odBoxOk 6
      ⟨18109, 18621, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_79 :
    pcp051_odBoxOk 6
      ⟨18621, 19133, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_80 :
    pcp051_odBoxOk 6
      ⟨19133, 19645, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_81 :
    pcp051_odBoxOk 6
      ⟨19645, 20669, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_82 :
    pcp051_odBoxOk 6
      ⟨20669, 21693, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_83 :
    pcp051_odBoxOk 6
      ⟨21693, 22717, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_84 :
    pcp051_odBoxOk 6
      ⟨22717, 23741, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_85 :
    pcp051_odBoxOk 6
      ⟨23741, 24765, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_86 :
    pcp051_odBoxOk 6
      ⟨24765, 25789, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_87 :
    pcp051_odBoxOk 6
      ⟨25789, 26813, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_88 :
    pcp051_odBoxOk 6
      ⟨26813, 27837, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_89 :
    pcp051_odBoxOk 6
      ⟨27837, 28861, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_90 :
    pcp051_odBoxOk 6
      ⟨28861, 30909, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_91 :
    pcp051_odBoxOk 6
      ⟨30909, 32957, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_92 :
    pcp051_odBoxOk 6
      ⟨32957, 35005, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_93 :
    pcp051_odBoxOk 6
      ⟨35005, 37053, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_94 :
    pcp051_odBoxOk 6
      ⟨37053, 39101, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_95 :
    pcp051_odBoxOk 6
      ⟨39101, 41149, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_96 :
    pcp051_odBoxOk 6
      ⟨41149, 43197, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_97 :
    pcp051_odBoxOk 6
      ⟨43197, 45245, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_98 :
    pcp051_odBoxOk 6
      ⟨90490, 94397, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od6_s1_99 :
    pcp051_odBoxOk 6
      ⟨94397, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp051_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨7951, 7953, 1024, 47, 12, 1, false⟩, ⟨7953, 7957, 1024, 47, 12, 1, false⟩,
   ⟨7957, 7965, 1024, 41, 12, 1, false⟩, ⟨7965, 7981, 1024, 41, 12, 1, false⟩,
   ⟨7981, 7997, 1024, 41, 11, 1, false⟩, ⟨7997, 8029, 1024, 41, 13, 1, false⟩,
   ⟨8029, 8061, 1024, 41, 11, 1, false⟩, ⟨8061, 8093, 1024, 41, 10, 1, false⟩,
   ⟨8093, 8125, 1024, 41, 10, 1, false⟩, ⟨8125, 8189, 1024, 41, 13, 1, false⟩,
   ⟨8189, 8253, 1024, 41, 10, 1, false⟩, ⟨8253, 8317, 1024, 40, 9, 1, false⟩,
   ⟨8317, 8381, 1024, 40, 9, 1, false⟩, ⟨8381, 8445, 1024, 40, 9, 1, false⟩,
   ⟨8445, 8509, 1024, 40, 8, 1, false⟩, ⟨8509, 8573, 1024, 40, 8, 1, false⟩,
   ⟨8573, 8637, 1024, 40, 8, 1, false⟩, ⟨8637, 8765, 1024, 40, 10, 1, false⟩,
   ⟨8765, 8893, 1024, 40, 9, 1, false⟩, ⟨8893, 9021, 1024, 40, 8, 1, false⟩,
   ⟨9021, 9149, 1024, 40, 8, 1, false⟩, ⟨9149, 9277, 1024, 40, 8, 1, false⟩,
   ⟨9277, 9405, 1024, 39, 8, 1, false⟩, ⟨9405, 9533, 1024, 39, 7, 1, false⟩,
   ⟨9533, 9661, 1024, 39, 7, 1, false⟩, ⟨9661, 9789, 1024, 39, 7, 1, false⟩,
   ⟨9789, 9917, 1024, 39, 7, 1, false⟩, ⟨9917, 10045, 1024, 39, 7, 1, false⟩,
   ⟨10045, 10173, 1024, 39, 7, 1, false⟩, ⟨10173, 10301, 1024, 39, 7, 1, false⟩,
   ⟨10301, 10429, 1024, 38, 7, 1, false⟩, ⟨10429, 10557, 1024, 38, 7, 1, false⟩,
   ⟨10557, 10685, 1024, 38, 7, 1, false⟩, ⟨10685, 10813, 1024, 38, 8, 1, false⟩,
   ⟨10813, 10941, 1024, 38, 8, 1, false⟩, ⟨10941, 11069, 1024, 38, 8, 1, false⟩,
   ⟨11069, 11197, 1024, 38, 9, 1, false⟩, ⟨11197, 11325, 1024, 38, 9, 1, false⟩,
   ⟨11325, 11389, 1024, 37, 7, 1, false⟩, ⟨11389, 11453, 1024, 37, 7, 1, false⟩,
   ⟨11453, 11517, 1024, 37, 7, 1, false⟩, ⟨11517, 11581, 1024, 37, 8, 1, false⟩,
   ⟨11581, 11645, 1024, 37, 8, 1, false⟩, ⟨11645, 11709, 1024, 37, 8, 1, false⟩,
   ⟨11709, 11773, 1024, 37, 9, 1, false⟩, ⟨11773, 11837, 1024, 37, 9, 1, false⟩,
   ⟨11837, 11901, 1024, 37, 9, 1, false⟩, ⟨11901, 11965, 1024, 37, 9, 1, false⟩,
   ⟨11965, 12029, 1024, 37, 9, 1, false⟩, ⟨12029, 12093, 1024, 37, 9, 1, false⟩,
   ⟨12093, 12157, 1024, 37, 9, 1, false⟩, ⟨12157, 12221, 1024, 37, 9, 1, false⟩,
   ⟨12221, 12285, 1024, 37, 9, 1, false⟩, ⟨12285, 12349, 1024, 37, 8, 1, false⟩,
   ⟨12349, 12413, 1024, 36, 8, 1, false⟩, ⟨12413, 12477, 1024, 36, 7, 1, false⟩,
   ⟨12477, 12541, 1024, 36, 7, 1, false⟩, ⟨12541, 12605, 1024, 36, 7, 1, false⟩,
   ⟨12605, 12733, 1024, 36, 9, 1, false⟩, ⟨12733, 12861, 1024, 36, 8, 1, false⟩]
def pcp051_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨12861, 12989, 1024, 36, 7, 1, false⟩, ⟨12989, 13117, 1024, 36, 7, 1, false⟩,
   ⟨13117, 13245, 1024, 36, 7, 1, false⟩, ⟨13245, 13373, 1024, 36, 7, 1, false⟩,
   ⟨13373, 13501, 1024, 35, 6, 1, false⟩, ⟨13501, 13757, 1024, 35, 9, 1, false⟩,
   ⟨13757, 14013, 1024, 35, 7, 1, false⟩, ⟨14013, 14269, 1024, 35, 7, 1, false⟩,
   ⟨14269, 14525, 1024, 35, 6, 1, false⟩, ⟨14525, 14781, 1024, 34, 6, 1, false⟩,
   ⟨14781, 15037, 1024, 34, 6, 1, false⟩, ⟨15037, 15293, 1024, 34, 5, 1, false⟩,
   ⟨15293, 15549, 1024, 34, 5, 1, false⟩, ⟨15549, 16061, 1024, 33, 8, 1, false⟩,
   ⟨16061, 16573, 1024, 33, 7, 1, false⟩, ⟨16573, 17085, 1024, 32, 6, 1, false⟩,
   ⟨17085, 17597, 1024, 32, 6, 1, false⟩, ⟨17597, 18109, 1024, 31, 5, 1, false⟩,
   ⟨18109, 18621, 1024, 31, 5, 1, false⟩, ⟨18621, 19133, 1024, 30, 5, 1, false⟩,
   ⟨19133, 19645, 1024, 30, 5, 1, false⟩, ⟨19645, 20669, 1024, 29, 8, 1, false⟩,
   ⟨20669, 21693, 1024, 28, 6, 1, false⟩, ⟨21693, 22717, 1024, 27, 6, 1, false⟩,
   ⟨22717, 23741, 1024, 26, 6, 0, false⟩, ⟨23741, 24765, 1024, 25, 5, 0, false⟩,
   ⟨24765, 25789, 1024, 24, 5, 0, false⟩, ⟨25789, 26813, 1024, 23, 5, 0, false⟩,
   ⟨26813, 27837, 1024, 22, 5, 0, false⟩, ⟨27837, 28861, 1024, 21, 4, 0, false⟩,
   ⟨28861, 30909, 1024, 20, 7, 1, false⟩, ⟨30909, 32957, 1024, 18, 6, 0, false⟩,
   ⟨32957, 35005, 1024, 16, 5, 0, false⟩, ⟨35005, 37053, 1024, 14, 5, 0, false⟩,
   ⟨37053, 39101, 1024, 12, 5, 0, false⟩, ⟨39101, 41149, 1024, 10, 5, 0, false⟩,
   ⟨41149, 43197, 1024, 8, 5, 0, false⟩, ⟨43197, 45245, 1024, 6, 4, 0, false⟩,
   ⟨90490, 94397, 2048, 4, 4, 0, false⟩, ⟨94397, 98304, 2048, 2, 2, 0, false⟩]
def pcp051_od6_s1_boxes : List OddFastBox :=
  pcp051_od6_s1_boxes_c0 ++ pcp051_od6_s1_boxes_c1
private theorem pcp051_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 6 48 1 98304 2048
      12861 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 6 48 1 98304 2048
      7951 1024 (pcp051_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_59 <|
  hr
private theorem pcp051_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 6 48 1 98304 2048
      12861 1024 pcp051_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od6_s1_99 <|
  checkOddSegFast_nil (by decide)
theorem pcp051_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 6 48 1 98304 2048
      7951 1024 pcp051_od6_s1_boxes = true :=
  pcp051_od6_s1_ok_s0 <|
  pcp051_od6_s1_ok_last

theorem pcp051_od6_s1 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 6
        7951 1024 98304 2048) :=
  pcp051_oddSeg 6 7951 1024 (by decide) 98304 2048 (by decide)
    pcp051_od6_s1_boxes rfl pcp051_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
