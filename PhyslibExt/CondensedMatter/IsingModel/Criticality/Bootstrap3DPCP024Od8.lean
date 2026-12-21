/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP024Core

/-!
# Parent Odd Continuum Chunk 8 for `[517/1000,5177/10000]x[1397/1000,699/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp024_od8_s0_0 :
    pcp024_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_1 :
    pcp024_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_2 :
    pcp024_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_3 :
    pcp024_odBoxOk 8
      ⟨75, 76, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_4 :
    pcp024_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_5 :
    pcp024_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_6 :
    pcp024_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_7 :
    pcp024_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_8 :
    pcp024_odBoxOk 8
      ⟨156, 157, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_9 :
    pcp024_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_10 :
    pcp024_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_11 :
    pcp024_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_12 :
    pcp024_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_13 :
    pcp024_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_14 :
    pcp024_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_15 :
    pcp024_odBoxOk 8
      ⟨320, 321, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_16 :
    pcp024_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_17 :
    pcp024_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_18 :
    pcp024_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_19 :
    pcp024_odBoxOk 8
      ⟨645, 646, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_20 :
    pcp024_odBoxOk 8
      ⟨1292, 1293, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_21 :
    pcp024_odBoxOk 8
      ⟨1293, 1294, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_22 :
    pcp024_odBoxOk 8
      ⟨1294, 1295, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_23 :
    pcp024_odBoxOk 8
      ⟨2590, 2591, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_24 :
    pcp024_odBoxOk 8
      ⟨2591, 2592, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_25 :
    pcp024_odBoxOk 8
      ⟨5184, 5185, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s0_26 :
    pcp024_odBoxOk 8
      ⟨10370, 10371, 1024, 44, 18, 2, false⟩ = true := by
  decide +kernel
def pcp024_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨75, 76, 8, 39, 11, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 10, 1, false⟩, ⟨314, 315, 32, 39, 9, 1, false⟩,
   ⟨315, 316, 32, 39, 9, 1, false⟩, ⟨316, 317, 32, 39, 9, 1, false⟩,
   ⟨317, 318, 32, 39, 9, 1, false⟩, ⟨318, 319, 32, 39, 10, 1, false⟩,
   ⟨319, 320, 32, 39, 11, 1, false⟩, ⟨320, 321, 32, 38, 13, 1, false⟩,
   ⟨642, 643, 64, 38, 10, 1, false⟩, ⟨643, 644, 64, 38, 11, 1, false⟩,
   ⟨644, 645, 64, 38, 11, 1, false⟩, ⟨645, 646, 64, 38, 13, 1, false⟩,
   ⟨1292, 1293, 128, 38, 12, 1, false⟩, ⟨1293, 1294, 128, 38, 12, 1, false⟩,
   ⟨1294, 1295, 128, 38, 14, 1, false⟩, ⟨2590, 2591, 256, 44, 13, 1, false⟩,
   ⟨2591, 2592, 256, 44, 15, 1, false⟩, ⟨5184, 5185, 512, 44, 15, 1, false⟩,
   ⟨10370, 10371, 1024, 44, 18, 2, false⟩]
theorem pcp024_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 8 48 1 10371 1024 72 8 pcp024_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od8_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 8
        72 8 10371 1024) :=
  pcp024_oddSeg 8 72 8 (by decide) 10371 1024 (by decide)
    pcp024_od8_s0_boxes rfl pcp024_od8_s0_ok

theorem pcp024_od8_s1_0 :
    pcp024_odBoxOk 8
      ⟨10387, 10389, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_1 :
    pcp024_odBoxOk 8
      ⟨10389, 10393, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_2 :
    pcp024_odBoxOk 8
      ⟨10393, 10401, 1024, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_3 :
    pcp024_odBoxOk 8
      ⟨10401, 10409, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_4 :
    pcp024_odBoxOk 8
      ⟨10409, 10417, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_5 :
    pcp024_odBoxOk 8
      ⟨10417, 10433, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_6 :
    pcp024_odBoxOk 8
      ⟨10433, 10449, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_7 :
    pcp024_odBoxOk 8
      ⟨10449, 10465, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_8 :
    pcp024_odBoxOk 8
      ⟨10465, 10481, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_9 :
    pcp024_odBoxOk 8
      ⟨10481, 10497, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_10 :
    pcp024_odBoxOk 8
      ⟨10497, 10529, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_11 :
    pcp024_odBoxOk 8
      ⟨10529, 10561, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_12 :
    pcp024_odBoxOk 8
      ⟨10561, 10593, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_13 :
    pcp024_odBoxOk 8
      ⟨10593, 10625, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_14 :
    pcp024_odBoxOk 8
      ⟨10625, 10657, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_15 :
    pcp024_odBoxOk 8
      ⟨10657, 10689, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_16 :
    pcp024_odBoxOk 8
      ⟨10689, 10721, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_17 :
    pcp024_odBoxOk 8
      ⟨10721, 10785, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_18 :
    pcp024_odBoxOk 8
      ⟨10785, 10849, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_19 :
    pcp024_odBoxOk 8
      ⟨10849, 10913, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_20 :
    pcp024_odBoxOk 8
      ⟨10913, 10977, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_21 :
    pcp024_odBoxOk 8
      ⟨10977, 11041, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_22 :
    pcp024_odBoxOk 8
      ⟨11041, 11105, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_23 :
    pcp024_odBoxOk 8
      ⟨11105, 11169, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_24 :
    pcp024_odBoxOk 8
      ⟨11169, 11233, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_25 :
    pcp024_odBoxOk 8
      ⟨11233, 11297, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_26 :
    pcp024_odBoxOk 8
      ⟨11297, 11361, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_27 :
    pcp024_odBoxOk 8
      ⟨11361, 11425, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_28 :
    pcp024_odBoxOk 8
      ⟨11425, 11489, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_29 :
    pcp024_odBoxOk 8
      ⟨11489, 11553, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_30 :
    pcp024_odBoxOk 8
      ⟨11553, 11617, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_31 :
    pcp024_odBoxOk 8
      ⟨11617, 11681, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_32 :
    pcp024_odBoxOk 8
      ⟨11681, 11745, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_33 :
    pcp024_odBoxOk 8
      ⟨11745, 11873, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_34 :
    pcp024_odBoxOk 8
      ⟨11873, 12001, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_35 :
    pcp024_odBoxOk 8
      ⟨12001, 12129, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_36 :
    pcp024_odBoxOk 8
      ⟨12129, 12257, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_37 :
    pcp024_odBoxOk 8
      ⟨12257, 12385, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_38 :
    pcp024_odBoxOk 8
      ⟨12385, 12513, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_39 :
    pcp024_odBoxOk 8
      ⟨12513, 12641, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_40 :
    pcp024_odBoxOk 8
      ⟨12641, 12769, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_41 :
    pcp024_odBoxOk 8
      ⟨12769, 12897, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_42 :
    pcp024_odBoxOk 8
      ⟨12897, 13025, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_43 :
    pcp024_odBoxOk 8
      ⟨13025, 13153, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_44 :
    pcp024_odBoxOk 8
      ⟨13153, 13281, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_45 :
    pcp024_odBoxOk 8
      ⟨13281, 13409, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_46 :
    pcp024_odBoxOk 8
      ⟨13409, 13537, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_47 :
    pcp024_odBoxOk 8
      ⟨13537, 13665, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_48 :
    pcp024_odBoxOk 8
      ⟨13665, 13793, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_49 :
    pcp024_odBoxOk 8
      ⟨13793, 13921, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_50 :
    pcp024_odBoxOk 8
      ⟨13921, 14049, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_51 :
    pcp024_odBoxOk 8
      ⟨14049, 14177, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_52 :
    pcp024_odBoxOk 8
      ⟨14177, 14305, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_53 :
    pcp024_odBoxOk 8
      ⟨14305, 14433, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_54 :
    pcp024_odBoxOk 8
      ⟨14433, 14561, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_55 :
    pcp024_odBoxOk 8
      ⟨14561, 14689, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_56 :
    pcp024_odBoxOk 8
      ⟨14689, 14945, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_57 :
    pcp024_odBoxOk 8
      ⟨14945, 15201, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_58 :
    pcp024_odBoxOk 8
      ⟨15201, 15457, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_59 :
    pcp024_odBoxOk 8
      ⟨15457, 15713, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_60 :
    pcp024_odBoxOk 8
      ⟨15713, 15969, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_61 :
    pcp024_odBoxOk 8
      ⟨15969, 16225, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_62 :
    pcp024_odBoxOk 8
      ⟨16225, 16481, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_63 :
    pcp024_odBoxOk 8
      ⟨16481, 16737, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_64 :
    pcp024_odBoxOk 8
      ⟨16737, 16993, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_65 :
    pcp024_odBoxOk 8
      ⟨16993, 17249, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_66 :
    pcp024_odBoxOk 8
      ⟨17249, 17505, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_67 :
    pcp024_odBoxOk 8
      ⟨17505, 17761, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_68 :
    pcp024_odBoxOk 8
      ⟨17761, 18017, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_69 :
    pcp024_odBoxOk 8
      ⟨18017, 18529, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_70 :
    pcp024_odBoxOk 8
      ⟨18529, 19041, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_71 :
    pcp024_odBoxOk 8
      ⟨19041, 19553, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_72 :
    pcp024_odBoxOk 8
      ⟨19553, 20065, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_73 :
    pcp024_odBoxOk 8
      ⟨20065, 20577, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_74 :
    pcp024_odBoxOk 8
      ⟨20577, 21089, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_75 :
    pcp024_odBoxOk 8
      ⟨21089, 21601, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_76 :
    pcp024_odBoxOk 8
      ⟨21601, 22113, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_77 :
    pcp024_odBoxOk 8
      ⟨22113, 22625, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_78 :
    pcp024_odBoxOk 8
      ⟨22625, 23137, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_79 :
    pcp024_odBoxOk 8
      ⟨23137, 23649, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_80 :
    pcp024_odBoxOk 8
      ⟨23649, 24161, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_81 :
    pcp024_odBoxOk 8
      ⟨24161, 24673, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_82 :
    pcp024_odBoxOk 8
      ⟨24673, 25697, 1024, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_83 :
    pcp024_odBoxOk 8
      ⟨25697, 26721, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_84 :
    pcp024_odBoxOk 8
      ⟨26721, 27745, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_85 :
    pcp024_odBoxOk 8
      ⟨27745, 28769, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_86 :
    pcp024_odBoxOk 8
      ⟨28769, 29793, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_87 :
    pcp024_odBoxOk 8
      ⟨29793, 30817, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_88 :
    pcp024_odBoxOk 8
      ⟨30817, 31841, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_89 :
    pcp024_odBoxOk 8
      ⟨31841, 32865, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_90 :
    pcp024_odBoxOk 8
      ⟨32865, 33889, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_91 :
    pcp024_odBoxOk 8
      ⟨33889, 34913, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_92 :
    pcp024_odBoxOk 8
      ⟨34913, 35937, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_93 :
    pcp024_odBoxOk 8
      ⟨35937, 36961, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_94 :
    pcp024_odBoxOk 8
      ⟨36961, 37985, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_95 :
    pcp024_odBoxOk 8
      ⟨37985, 39009, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_96 :
    pcp024_odBoxOk 8
      ⟨39009, 40033, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_97 :
    pcp024_odBoxOk 8
      ⟨40033, 42081, 1024, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_98 :
    pcp024_odBoxOk 8
      ⟨42081, 44129, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_99 :
    pcp024_odBoxOk 8
      ⟨44129, 46177, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_100 :
    pcp024_odBoxOk 8
      ⟨92354, 95329, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od8_s1_101 :
    pcp024_odBoxOk 8
      ⟨95329, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10387, 10389, 1024, 44, 13, 1, false⟩, ⟨10389, 10393, 1024, 44, 13, 1, false⟩,
   ⟨10393, 10401, 1024, 38, 14, 1, false⟩, ⟨10401, 10409, 1024, 38, 13, 1, false⟩,
   ⟨10409, 10417, 1024, 38, 12, 1, false⟩, ⟨10417, 10433, 1024, 38, 13, 1, false⟩,
   ⟨10433, 10449, 1024, 38, 11, 1, false⟩, ⟨10449, 10465, 1024, 38, 11, 1, false⟩,
   ⟨10465, 10481, 1024, 38, 10, 1, false⟩, ⟨10481, 10497, 1024, 38, 10, 1, false⟩,
   ⟨10497, 10529, 1024, 38, 11, 1, false⟩, ⟨10529, 10561, 1024, 38, 10, 1, false⟩,
   ⟨10561, 10593, 1024, 38, 10, 1, false⟩, ⟨10593, 10625, 1024, 38, 9, 1, false⟩,
   ⟨10625, 10657, 1024, 38, 9, 1, false⟩, ⟨10657, 10689, 1024, 38, 9, 1, false⟩,
   ⟨10689, 10721, 1024, 38, 9, 1, false⟩, ⟨10721, 10785, 1024, 38, 11, 1, false⟩,
   ⟨10785, 10849, 1024, 38, 9, 1, false⟩, ⟨10849, 10913, 1024, 38, 9, 1, false⟩,
   ⟨10913, 10977, 1024, 38, 9, 1, false⟩, ⟨10977, 11041, 1024, 38, 8, 1, false⟩,
   ⟨11041, 11105, 1024, 38, 8, 1, false⟩, ⟨11105, 11169, 1024, 38, 8, 1, false⟩,
   ⟨11169, 11233, 1024, 38, 8, 1, false⟩, ⟨11233, 11297, 1024, 38, 7, 1, false⟩,
   ⟨11297, 11361, 1024, 37, 7, 1, false⟩, ⟨11361, 11425, 1024, 37, 7, 1, false⟩,
   ⟨11425, 11489, 1024, 37, 7, 1, false⟩, ⟨11489, 11553, 1024, 37, 7, 1, false⟩,
   ⟨11553, 11617, 1024, 37, 7, 1, false⟩, ⟨11617, 11681, 1024, 37, 7, 1, false⟩,
   ⟨11681, 11745, 1024, 37, 7, 1, false⟩, ⟨11745, 11873, 1024, 37, 10, 1, false⟩,
   ⟨11873, 12001, 1024, 37, 9, 1, false⟩, ⟨12001, 12129, 1024, 37, 9, 1, false⟩,
   ⟨12129, 12257, 1024, 37, 8, 1, false⟩, ⟨12257, 12385, 1024, 37, 8, 1, false⟩,
   ⟨12385, 12513, 1024, 36, 8, 1, false⟩, ⟨12513, 12641, 1024, 36, 7, 1, false⟩,
   ⟨12641, 12769, 1024, 36, 7, 1, false⟩, ⟨12769, 12897, 1024, 36, 7, 1, false⟩,
   ⟨12897, 13025, 1024, 36, 7, 1, false⟩, ⟨13025, 13153, 1024, 36, 7, 1, false⟩,
   ⟨13153, 13281, 1024, 36, 7, 1, false⟩, ⟨13281, 13409, 1024, 36, 7, 1, false⟩,
   ⟨13409, 13537, 1024, 35, 7, 1, false⟩, ⟨13537, 13665, 1024, 35, 7, 1, false⟩,
   ⟨13665, 13793, 1024, 35, 7, 1, false⟩, ⟨13793, 13921, 1024, 35, 6, 1, false⟩,
   ⟨13921, 14049, 1024, 35, 6, 1, false⟩, ⟨14049, 14177, 1024, 35, 6, 1, false⟩,
   ⟨14177, 14305, 1024, 35, 6, 1, false⟩, ⟨14305, 14433, 1024, 35, 6, 1, false⟩,
   ⟨14433, 14561, 1024, 34, 6, 1, false⟩, ⟨14561, 14689, 1024, 34, 5, 1, false⟩,
   ⟨14689, 14945, 1024, 34, 8, 1, false⟩, ⟨14945, 15201, 1024, 34, 7, 1, false⟩,
   ⟨15201, 15457, 1024, 34, 7, 1, false⟩, ⟨15457, 15713, 1024, 33, 6, 1, false⟩]
def pcp024_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨15713, 15969, 1024, 33, 6, 1, false⟩, ⟨15969, 16225, 1024, 33, 6, 1, false⟩,
   ⟨16225, 16481, 1024, 33, 5, 1, false⟩, ⟨16481, 16737, 1024, 32, 5, 1, false⟩,
   ⟨16737, 16993, 1024, 32, 5, 1, false⟩, ⟨16993, 17249, 1024, 32, 7, 0, false⟩,
   ⟨17249, 17505, 1024, 32, 6, 0, false⟩, ⟨17505, 17761, 1024, 31, 5, 0, false⟩,
   ⟨17761, 18017, 1024, 31, 5, 0, false⟩, ⟨18017, 18529, 1024, 31, 7, 1, false⟩,
   ⟨18529, 19041, 1024, 30, 6, 1, false⟩, ⟨19041, 19553, 1024, 30, 7, 0, false⟩,
   ⟨19553, 20065, 1024, 29, 6, 0, false⟩, ⟨20065, 20577, 1024, 29, 5, 0, false⟩,
   ⟨20577, 21089, 1024, 28, 5, 0, false⟩, ⟨21089, 21601, 1024, 28, 5, 0, false⟩,
   ⟨21601, 22113, 1024, 27, 5, 0, false⟩, ⟨22113, 22625, 1024, 27, 5, 0, false⟩,
   ⟨22625, 23137, 1024, 26, 5, 0, false⟩, ⟨23137, 23649, 1024, 26, 5, 0, false⟩,
   ⟨23649, 24161, 1024, 25, 5, 0, false⟩, ⟨24161, 24673, 1024, 25, 4, 0, false⟩,
   ⟨24673, 25697, 1024, 24, 8, 1, false⟩, ⟨25697, 26721, 1024, 23, 6, 0, false⟩,
   ⟨26721, 27745, 1024, 22, 5, 0, false⟩, ⟨27745, 28769, 1024, 21, 5, 0, false⟩,
   ⟨28769, 29793, 1024, 20, 5, 0, false⟩, ⟨29793, 30817, 1024, 19, 5, 0, false⟩,
   ⟨30817, 31841, 1024, 18, 5, 0, false⟩, ⟨31841, 32865, 1024, 17, 5, 0, false⟩,
   ⟨32865, 33889, 1024, 16, 5, 0, false⟩, ⟨33889, 34913, 1024, 15, 5, 0, false⟩,
   ⟨34913, 35937, 1024, 14, 4, 0, false⟩, ⟨35937, 36961, 1024, 13, 4, 0, false⟩,
   ⟨36961, 37985, 1024, 12, 4, 0, false⟩, ⟨37985, 39009, 1024, 11, 4, 0, false⟩,
   ⟨39009, 40033, 1024, 10, 4, 0, false⟩, ⟨40033, 42081, 1024, 9, 7, 0, false⟩,
   ⟨42081, 44129, 1024, 7, 5, 0, false⟩, ⟨44129, 46177, 1024, 5, 5, 0, false⟩,
   ⟨92354, 95329, 2048, 3, 3, 0, false⟩, ⟨95329, 98304, 2048, 2, 2, 0, false⟩]
def pcp024_od8_s1_boxes : List OddFastBox :=
  pcp024_od8_s1_boxes_c0 ++ pcp024_od8_s1_boxes_c1
private theorem pcp024_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 8 48 1 98304 2048
      15713 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 8 48 1 98304 2048
      10387 1024 (pcp024_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_59 <|
  hr
private theorem pcp024_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 8 48 1 98304 2048
      15713 1024 pcp024_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od8_s1_101 <|
  checkOddSegFast_nil (by decide)
theorem pcp024_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 8 48 1 98304 2048
      10387 1024 pcp024_od8_s1_boxes = true :=
  pcp024_od8_s1_ok_s0 <|
  pcp024_od8_s1_ok_last

theorem pcp024_od8_s1 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 8
        10387 1024 98304 2048) :=
  pcp024_oddSeg 8 10387 1024 (by decide) 98304 2048 (by decide)
    pcp024_od8_s1_boxes rfl pcp024_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
