/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP044Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[537/400,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp044_od8_s0_0 :
    pcp044_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_1 :
    pcp044_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_2 :
    pcp044_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_3 :
    pcp044_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_4 :
    pcp044_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_5 :
    pcp044_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_6 :
    pcp044_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_7 :
    pcp044_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_8 :
    pcp044_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_9 :
    pcp044_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_10 :
    pcp044_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_11 :
    pcp044_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_12 :
    pcp044_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_13 :
    pcp044_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_14 :
    pcp044_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_15 :
    pcp044_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_16 :
    pcp044_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_17 :
    pcp044_odBoxOk 8
      ⟨644, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_18 :
    pcp044_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_19 :
    pcp044_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_20 :
    pcp044_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_21 :
    pcp044_odBoxOk 8
      ⟨1296, 1297, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_22 :
    pcp044_odBoxOk 8
      ⟨1297, 1298, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_23 :
    pcp044_odBoxOk 8
      ⟨2596, 2597, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_24 :
    pcp044_odBoxOk 8
      ⟨5194, 5195, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s0_25 :
    pcp044_odBoxOk 8
      ⟨10390, 10391, 1024, 44, 15, 2, false⟩ = true := by
  decide +kernel
def pcp044_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 4, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨150, 151, 16, 39, 7, 1, true⟩, ⟨151, 152, 16, 39, 7, 1, true⟩,
   ⟨152, 153, 16, 39, 7, 1, false⟩, ⟨153, 154, 16, 39, 7, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 8, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 9, 1, false⟩,
   ⟨316, 317, 32, 39, 8, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 9, 1, false⟩,
   ⟨320, 321, 32, 38, 9, 1, false⟩, ⟨321, 322, 32, 38, 10, 1, false⟩,
   ⟨644, 645, 64, 38, 9, 1, false⟩, ⟨645, 646, 64, 38, 10, 1, false⟩,
   ⟨646, 647, 64, 38, 11, 1, false⟩, ⟨647, 648, 64, 38, 11, 1, false⟩,
   ⟨1296, 1297, 128, 38, 11, 1, false⟩, ⟨1297, 1298, 128, 38, 12, 1, false⟩,
   ⟨2596, 2597, 256, 44, 13, 1, false⟩, ⟨5194, 5195, 512, 44, 14, 1, false⟩,
   ⟨10390, 10391, 1024, 44, 15, 2, false⟩]
theorem pcp044_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 8 48 1 10391 1024 72 8 pcp044_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od8_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 8
        72 8 10391 1024) :=
  pcp044_oddSeg 8 72 8 (by decide) 10391 1024 (by decide)
    pcp044_od8_s0_boxes rfl pcp044_od8_s0_ok

theorem pcp044_od8_s1_0 :
    pcp044_odBoxOk 8
      ⟨10519, 10521, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_1 :
    pcp044_odBoxOk 8
      ⟨10521, 10525, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_2 :
    pcp044_odBoxOk 8
      ⟨10525, 10533, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_3 :
    pcp044_odBoxOk 8
      ⟨10533, 10549, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_4 :
    pcp044_odBoxOk 8
      ⟨10549, 10565, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_5 :
    pcp044_odBoxOk 8
      ⟨10565, 10581, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_6 :
    pcp044_odBoxOk 8
      ⟨10581, 10613, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_7 :
    pcp044_odBoxOk 8
      ⟨10613, 10645, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_8 :
    pcp044_odBoxOk 8
      ⟨10645, 10677, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_9 :
    pcp044_odBoxOk 8
      ⟨10677, 10709, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_10 :
    pcp044_odBoxOk 8
      ⟨10709, 10741, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_11 :
    pcp044_odBoxOk 8
      ⟨10741, 10773, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_12 :
    pcp044_odBoxOk 8
      ⟨10773, 10837, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_13 :
    pcp044_odBoxOk 8
      ⟨10837, 10901, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_14 :
    pcp044_odBoxOk 8
      ⟨10901, 10965, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_15 :
    pcp044_odBoxOk 8
      ⟨10965, 11029, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_16 :
    pcp044_odBoxOk 8
      ⟨11029, 11093, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_17 :
    pcp044_odBoxOk 8
      ⟨11093, 11157, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_18 :
    pcp044_odBoxOk 8
      ⟨11157, 11221, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_19 :
    pcp044_odBoxOk 8
      ⟨11221, 11285, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_20 :
    pcp044_odBoxOk 8
      ⟨11285, 11349, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_21 :
    pcp044_odBoxOk 8
      ⟨11349, 11413, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_22 :
    pcp044_odBoxOk 8
      ⟨11413, 11541, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_23 :
    pcp044_odBoxOk 8
      ⟨11541, 11669, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_24 :
    pcp044_odBoxOk 8
      ⟨11669, 11797, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_25 :
    pcp044_odBoxOk 8
      ⟨11797, 11925, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_26 :
    pcp044_odBoxOk 8
      ⟨11925, 12053, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_27 :
    pcp044_odBoxOk 8
      ⟨12053, 12181, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_28 :
    pcp044_odBoxOk 8
      ⟨12181, 12309, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_29 :
    pcp044_odBoxOk 8
      ⟨12309, 12437, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_30 :
    pcp044_odBoxOk 8
      ⟨12437, 12565, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_31 :
    pcp044_odBoxOk 8
      ⟨12565, 12693, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_32 :
    pcp044_odBoxOk 8
      ⟨12693, 12821, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_33 :
    pcp044_odBoxOk 8
      ⟨12821, 12949, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_34 :
    pcp044_odBoxOk 8
      ⟨12949, 13077, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_35 :
    pcp044_odBoxOk 8
      ⟨13077, 13205, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_36 :
    pcp044_odBoxOk 8
      ⟨13205, 13333, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_37 :
    pcp044_odBoxOk 8
      ⟨13333, 13461, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_38 :
    pcp044_odBoxOk 8
      ⟨13461, 13589, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_39 :
    pcp044_odBoxOk 8
      ⟨13589, 13717, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_40 :
    pcp044_odBoxOk 8
      ⟨13717, 13845, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_41 :
    pcp044_odBoxOk 8
      ⟨13845, 13973, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_42 :
    pcp044_odBoxOk 8
      ⟨13973, 14101, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_43 :
    pcp044_odBoxOk 8
      ⟨14101, 14357, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_44 :
    pcp044_odBoxOk 8
      ⟨14357, 14613, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_45 :
    pcp044_odBoxOk 8
      ⟨14613, 14869, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_46 :
    pcp044_odBoxOk 8
      ⟨14869, 15125, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_47 :
    pcp044_odBoxOk 8
      ⟨15125, 15381, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_48 :
    pcp044_odBoxOk 8
      ⟨15381, 15637, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_49 :
    pcp044_odBoxOk 8
      ⟨15637, 15893, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_50 :
    pcp044_odBoxOk 8
      ⟨15893, 16149, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_51 :
    pcp044_odBoxOk 8
      ⟨16149, 16405, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_52 :
    pcp044_odBoxOk 8
      ⟨16405, 16661, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_53 :
    pcp044_odBoxOk 8
      ⟨16661, 16917, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_54 :
    pcp044_odBoxOk 8
      ⟨16917, 17173, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_55 :
    pcp044_odBoxOk 8
      ⟨17173, 17429, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_56 :
    pcp044_odBoxOk 8
      ⟨17429, 17685, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_57 :
    pcp044_odBoxOk 8
      ⟨17685, 17941, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_58 :
    pcp044_odBoxOk 8
      ⟨17941, 18197, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_59 :
    pcp044_odBoxOk 8
      ⟨18197, 18453, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_60 :
    pcp044_odBoxOk 8
      ⟨18453, 18709, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_61 :
    pcp044_odBoxOk 8
      ⟨18709, 18965, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_62 :
    pcp044_odBoxOk 8
      ⟨18965, 19221, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_63 :
    pcp044_odBoxOk 8
      ⟨19221, 19477, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_64 :
    pcp044_odBoxOk 8
      ⟨19477, 19989, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_65 :
    pcp044_odBoxOk 8
      ⟨19989, 20501, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_66 :
    pcp044_odBoxOk 8
      ⟨20501, 21013, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_67 :
    pcp044_odBoxOk 8
      ⟨21013, 21525, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_68 :
    pcp044_odBoxOk 8
      ⟨21525, 22037, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_69 :
    pcp044_odBoxOk 8
      ⟨22037, 22549, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_70 :
    pcp044_odBoxOk 8
      ⟨22549, 23061, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_71 :
    pcp044_odBoxOk 8
      ⟨23061, 23573, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_72 :
    pcp044_odBoxOk 8
      ⟨23573, 24085, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_73 :
    pcp044_odBoxOk 8
      ⟨24085, 24597, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_74 :
    pcp044_odBoxOk 8
      ⟨24597, 25109, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_75 :
    pcp044_odBoxOk 8
      ⟨25109, 25621, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_76 :
    pcp044_odBoxOk 8
      ⟨25621, 26133, 1024, 23, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_77 :
    pcp044_odBoxOk 8
      ⟨26133, 26645, 1024, 23, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_78 :
    pcp044_odBoxOk 8
      ⟨26645, 27157, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_79 :
    pcp044_odBoxOk 8
      ⟨27157, 28181, 1024, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_80 :
    pcp044_odBoxOk 8
      ⟨28181, 29205, 1024, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_81 :
    pcp044_odBoxOk 8
      ⟨29205, 30229, 1024, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_82 :
    pcp044_odBoxOk 8
      ⟨30229, 31253, 1024, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_83 :
    pcp044_odBoxOk 8
      ⟨31253, 32277, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_84 :
    pcp044_odBoxOk 8
      ⟨32277, 33301, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_85 :
    pcp044_odBoxOk 8
      ⟨33301, 34325, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_86 :
    pcp044_odBoxOk 8
      ⟨34325, 35349, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_87 :
    pcp044_odBoxOk 8
      ⟨35349, 36373, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_88 :
    pcp044_odBoxOk 8
      ⟨36373, 37397, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_89 :
    pcp044_odBoxOk 8
      ⟨37397, 38421, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_90 :
    pcp044_odBoxOk 8
      ⟨38421, 39445, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_91 :
    pcp044_odBoxOk 8
      ⟨39445, 40469, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_92 :
    pcp044_odBoxOk 8
      ⟨40469, 41493, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_93 :
    pcp044_odBoxOk 8
      ⟨41493, 43541, 1024, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_94 :
    pcp044_odBoxOk 8
      ⟨43541, 45589, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_95 :
    pcp044_odBoxOk 8
      ⟨91178, 94741, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od8_s1_96 :
    pcp044_odBoxOk 8
      ⟨94741, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp044_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10519, 10521, 1024, 44, 11, 1, false⟩, ⟨10521, 10525, 1024, 44, 11, 1, false⟩,
   ⟨10525, 10533, 1024, 38, 11, 1, false⟩, ⟨10533, 10549, 1024, 38, 11, 1, false⟩,
   ⟨10549, 10565, 1024, 38, 10, 1, false⟩, ⟨10565, 10581, 1024, 38, 10, 1, false⟩,
   ⟨10581, 10613, 1024, 38, 11, 1, false⟩, ⟨10613, 10645, 1024, 38, 9, 1, false⟩,
   ⟨10645, 10677, 1024, 38, 9, 1, false⟩, ⟨10677, 10709, 1024, 38, 9, 1, false⟩,
   ⟨10709, 10741, 1024, 38, 9, 1, false⟩, ⟨10741, 10773, 1024, 38, 8, 1, false⟩,
   ⟨10773, 10837, 1024, 38, 11, 1, false⟩, ⟨10837, 10901, 1024, 38, 9, 1, false⟩,
   ⟨10901, 10965, 1024, 38, 8, 1, false⟩, ⟨10965, 11029, 1024, 38, 8, 1, false⟩,
   ⟨11029, 11093, 1024, 38, 7, 1, false⟩, ⟨11093, 11157, 1024, 38, 7, 1, false⟩,
   ⟨11157, 11221, 1024, 38, 7, 1, false⟩, ⟨11221, 11285, 1024, 38, 7, 1, false⟩,
   ⟨11285, 11349, 1024, 37, 7, 1, false⟩, ⟨11349, 11413, 1024, 37, 7, 1, false⟩,
   ⟨11413, 11541, 1024, 37, 11, 1, false⟩, ⟨11541, 11669, 1024, 37, 8, 1, false⟩,
   ⟨11669, 11797, 1024, 37, 7, 1, false⟩, ⟨11797, 11925, 1024, 37, 7, 1, false⟩,
   ⟨11925, 12053, 1024, 37, 7, 1, false⟩, ⟨12053, 12181, 1024, 37, 7, 1, false⟩,
   ⟨12181, 12309, 1024, 37, 7, 1, false⟩, ⟨12309, 12437, 1024, 36, 7, 1, false⟩,
   ⟨12437, 12565, 1024, 36, 7, 1, false⟩, ⟨12565, 12693, 1024, 36, 6, 1, false⟩,
   ⟨12693, 12821, 1024, 36, 6, 1, false⟩, ⟨12821, 12949, 1024, 36, 6, 1, false⟩,
   ⟨12949, 13077, 1024, 36, 6, 1, false⟩, ⟨13077, 13205, 1024, 36, 6, 1, false⟩,
   ⟨13205, 13333, 1024, 36, 5, 1, false⟩, ⟨13333, 13461, 1024, 35, 5, 1, false⟩,
   ⟨13461, 13589, 1024, 35, 5, 1, false⟩, ⟨13589, 13717, 1024, 35, 5, 1, false⟩,
   ⟨13717, 13845, 1024, 35, 5, 1, false⟩, ⟨13845, 13973, 1024, 35, 5, 1, false⟩,
   ⟨13973, 14101, 1024, 35, 5, 1, false⟩, ⟨14101, 14357, 1024, 35, 9, 1, false⟩,
   ⟨14357, 14613, 1024, 34, 7, 1, false⟩, ⟨14613, 14869, 1024, 34, 7, 1, false⟩,
   ⟨14869, 15125, 1024, 34, 7, 1, false⟩, ⟨15125, 15381, 1024, 34, 7, 1, false⟩,
   ⟨15381, 15637, 1024, 33, 6, 1, false⟩, ⟨15637, 15893, 1024, 33, 6, 1, false⟩,
   ⟨15893, 16149, 1024, 33, 6, 1, false⟩, ⟨16149, 16405, 1024, 33, 5, 1, false⟩,
   ⟨16405, 16661, 1024, 32, 5, 1, false⟩, ⟨16661, 16917, 1024, 32, 5, 1, false⟩,
   ⟨16917, 17173, 1024, 32, 5, 1, false⟩, ⟨17173, 17429, 1024, 32, 5, 1, false⟩,
   ⟨17429, 17685, 1024, 31, 5, 1, false⟩, ⟨17685, 17941, 1024, 31, 5, 1, false⟩,
   ⟨17941, 18197, 1024, 31, 5, 1, false⟩, ⟨18197, 18453, 1024, 31, 5, 1, false⟩]
def pcp044_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨18453, 18709, 1024, 30, 5, 1, false⟩, ⟨18709, 18965, 1024, 30, 5, 1, false⟩,
   ⟨18965, 19221, 1024, 30, 5, 1, false⟩, ⟨19221, 19477, 1024, 30, 5, 1, false⟩,
   ⟨19477, 19989, 1024, 29, 7, 1, false⟩, ⟨19989, 20501, 1024, 29, 6, 1, false⟩,
   ⟨20501, 21013, 1024, 28, 5, 1, false⟩, ⟨21013, 21525, 1024, 28, 5, 1, false⟩,
   ⟨21525, 22037, 1024, 27, 5, 1, false⟩, ⟨22037, 22549, 1024, 27, 5, 1, false⟩,
   ⟨22549, 23061, 1024, 26, 5, 1, false⟩, ⟨23061, 23573, 1024, 26, 5, 1, false⟩,
   ⟨23573, 24085, 1024, 25, 5, 1, false⟩, ⟨24085, 24597, 1024, 25, 5, 1, false⟩,
   ⟨24597, 25109, 1024, 24, 5, 1, false⟩, ⟨25109, 25621, 1024, 24, 5, 1, false⟩,
   ⟨25621, 26133, 1024, 23, 4, 1, false⟩, ⟨26133, 26645, 1024, 23, 4, 1, false⟩,
   ⟨26645, 27157, 1024, 22, 6, 0, false⟩, ⟨27157, 28181, 1024, 22, 7, 1, false⟩,
   ⟨28181, 29205, 1024, 21, 5, 1, false⟩, ⟨29205, 30229, 1024, 20, 5, 1, false⟩,
   ⟨30229, 31253, 1024, 19, 5, 1, false⟩, ⟨31253, 32277, 1024, 18, 5, 0, false⟩,
   ⟨32277, 33301, 1024, 17, 5, 0, false⟩, ⟨33301, 34325, 1024, 16, 5, 0, false⟩,
   ⟨34325, 35349, 1024, 15, 5, 0, false⟩, ⟨35349, 36373, 1024, 14, 5, 0, false⟩,
   ⟨36373, 37397, 1024, 13, 5, 0, false⟩, ⟨37397, 38421, 1024, 12, 4, 0, false⟩,
   ⟨38421, 39445, 1024, 11, 4, 0, false⟩, ⟨39445, 40469, 1024, 10, 4, 0, false⟩,
   ⟨40469, 41493, 1024, 9, 4, 0, false⟩, ⟨41493, 43541, 1024, 8, 7, 1, false⟩,
   ⟨43541, 45589, 1024, 6, 5, 0, false⟩, ⟨91178, 94741, 2048, 4, 4, 0, false⟩,
   ⟨94741, 98304, 2048, 2, 2, 0, false⟩]
def pcp044_od8_s1_boxes : List OddFastBox :=
  pcp044_od8_s1_boxes_c0 ++ pcp044_od8_s1_boxes_c1
private theorem pcp044_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 8 48 1 98304 2048
      18453 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 8 48 1 98304 2048
      10519 1024 (pcp044_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_59 <|
  hr
private theorem pcp044_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 8 48 1 98304 2048
      18453 1024 pcp044_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od8_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp044_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 8 48 1 98304 2048
      10519 1024 pcp044_od8_s1_boxes = true :=
  pcp044_od8_s1_ok_s0 <|
  pcp044_od8_s1_ok_last

theorem pcp044_od8_s1 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 8
        10519 1024 98304 2048) :=
  pcp044_oddSeg 8 10519 1024 (by decide) 98304 2048 (by decide)
    pcp044_od8_s1_boxes rfl pcp044_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
