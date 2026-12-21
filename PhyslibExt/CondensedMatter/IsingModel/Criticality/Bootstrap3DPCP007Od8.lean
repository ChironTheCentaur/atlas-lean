/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP007Core

/-!
# Parent Odd Continuum Chunk 8 for `[517/1000,5177/10000]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp007_od8_s0_0 :
    pcp007_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_1 :
    pcp007_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_2 :
    pcp007_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_3 :
    pcp007_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_4 :
    pcp007_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_5 :
    pcp007_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_6 :
    pcp007_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_7 :
    pcp007_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_8 :
    pcp007_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_9 :
    pcp007_odBoxOk 8
      ⟨156, 157, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_10 :
    pcp007_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_11 :
    pcp007_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_12 :
    pcp007_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_13 :
    pcp007_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_14 :
    pcp007_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_15 :
    pcp007_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_16 :
    pcp007_odBoxOk 8
      ⟨320, 321, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_17 :
    pcp007_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_18 :
    pcp007_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_19 :
    pcp007_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_20 :
    pcp007_odBoxOk 8
      ⟨645, 646, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_21 :
    pcp007_odBoxOk 8
      ⟨1292, 1293, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_22 :
    pcp007_odBoxOk 8
      ⟨1293, 1294, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_23 :
    pcp007_odBoxOk 8
      ⟨1294, 1295, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_24 :
    pcp007_odBoxOk 8
      ⟨2590, 2591, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_25 :
    pcp007_odBoxOk 8
      ⟨2591, 2592, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_26 :
    pcp007_odBoxOk 8
      ⟨5184, 5185, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s0_27 :
    pcp007_odBoxOk 8
      ⟨10370, 10371, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
def pcp007_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 1, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨150, 151, 16, 39, 8, 1, true⟩, ⟨151, 152, 16, 39, 8, 1, true⟩,
   ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 9, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 10, 1, false⟩, ⟨314, 315, 32, 39, 9, 1, false⟩,
   ⟨315, 316, 32, 39, 9, 1, false⟩, ⟨316, 317, 32, 39, 9, 1, false⟩,
   ⟨317, 318, 32, 39, 9, 1, false⟩, ⟨318, 319, 32, 39, 10, 1, false⟩,
   ⟨319, 320, 32, 39, 11, 1, false⟩, ⟨320, 321, 32, 38, 13, 1, false⟩,
   ⟨642, 643, 64, 38, 10, 1, false⟩, ⟨643, 644, 64, 38, 11, 1, false⟩,
   ⟨644, 645, 64, 38, 11, 1, false⟩, ⟨645, 646, 64, 38, 13, 1, false⟩,
   ⟨1292, 1293, 128, 38, 12, 1, false⟩, ⟨1293, 1294, 128, 38, 12, 1, false⟩,
   ⟨1294, 1295, 128, 38, 13, 1, false⟩, ⟨2590, 2591, 256, 44, 13, 1, false⟩,
   ⟨2591, 2592, 256, 44, 14, 1, false⟩, ⟨5184, 5185, 512, 44, 15, 1, false⟩,
   ⟨10370, 10371, 1024, 44, 15, 1, false⟩]
theorem pcp007_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 8 48 1 10371 1024 72 8 pcp007_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od8_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 8
        72 8 10371 1024) :=
  pcp007_oddSeg 8 72 8 (by decide) 10371 1024 (by decide)
    pcp007_od8_s0_boxes rfl pcp007_od8_s0_ok

theorem pcp007_od8_s1_0 :
    pcp007_odBoxOk 8
      ⟨10387, 10389, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_1 :
    pcp007_odBoxOk 8
      ⟨10389, 10393, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_2 :
    pcp007_odBoxOk 8
      ⟨10393, 10401, 1024, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_3 :
    pcp007_odBoxOk 8
      ⟨10401, 10409, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_4 :
    pcp007_odBoxOk 8
      ⟨10409, 10417, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_5 :
    pcp007_odBoxOk 8
      ⟨10417, 10433, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_6 :
    pcp007_odBoxOk 8
      ⟨10433, 10449, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_7 :
    pcp007_odBoxOk 8
      ⟨10449, 10465, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_8 :
    pcp007_odBoxOk 8
      ⟨10465, 10481, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_9 :
    pcp007_odBoxOk 8
      ⟨10481, 10497, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_10 :
    pcp007_odBoxOk 8
      ⟨10497, 10529, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_11 :
    pcp007_odBoxOk 8
      ⟨10529, 10561, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_12 :
    pcp007_odBoxOk 8
      ⟨10561, 10593, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_13 :
    pcp007_odBoxOk 8
      ⟨10593, 10625, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_14 :
    pcp007_odBoxOk 8
      ⟨10625, 10657, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_15 :
    pcp007_odBoxOk 8
      ⟨10657, 10689, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_16 :
    pcp007_odBoxOk 8
      ⟨10689, 10721, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_17 :
    pcp007_odBoxOk 8
      ⟨10721, 10785, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_18 :
    pcp007_odBoxOk 8
      ⟨10785, 10849, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_19 :
    pcp007_odBoxOk 8
      ⟨10849, 10913, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_20 :
    pcp007_odBoxOk 8
      ⟨10913, 10977, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_21 :
    pcp007_odBoxOk 8
      ⟨10977, 11041, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_22 :
    pcp007_odBoxOk 8
      ⟨11041, 11105, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_23 :
    pcp007_odBoxOk 8
      ⟨11105, 11169, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_24 :
    pcp007_odBoxOk 8
      ⟨11169, 11233, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_25 :
    pcp007_odBoxOk 8
      ⟨11233, 11297, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_26 :
    pcp007_odBoxOk 8
      ⟨11297, 11361, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_27 :
    pcp007_odBoxOk 8
      ⟨11361, 11425, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_28 :
    pcp007_odBoxOk 8
      ⟨11425, 11489, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_29 :
    pcp007_odBoxOk 8
      ⟨11489, 11553, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_30 :
    pcp007_odBoxOk 8
      ⟨11553, 11617, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_31 :
    pcp007_odBoxOk 8
      ⟨11617, 11681, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_32 :
    pcp007_odBoxOk 8
      ⟨11681, 11745, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_33 :
    pcp007_odBoxOk 8
      ⟨11745, 11809, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_34 :
    pcp007_odBoxOk 8
      ⟨11809, 11937, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_35 :
    pcp007_odBoxOk 8
      ⟨11937, 12065, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_36 :
    pcp007_odBoxOk 8
      ⟨12065, 12193, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_37 :
    pcp007_odBoxOk 8
      ⟨12193, 12321, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_38 :
    pcp007_odBoxOk 8
      ⟨12321, 12449, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_39 :
    pcp007_odBoxOk 8
      ⟨12449, 12577, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_40 :
    pcp007_odBoxOk 8
      ⟨12577, 12705, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_41 :
    pcp007_odBoxOk 8
      ⟨12705, 12833, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_42 :
    pcp007_odBoxOk 8
      ⟨12833, 12961, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_43 :
    pcp007_odBoxOk 8
      ⟨12961, 13089, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_44 :
    pcp007_odBoxOk 8
      ⟨13089, 13217, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_45 :
    pcp007_odBoxOk 8
      ⟨13217, 13345, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_46 :
    pcp007_odBoxOk 8
      ⟨13345, 13473, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_47 :
    pcp007_odBoxOk 8
      ⟨13473, 13601, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_48 :
    pcp007_odBoxOk 8
      ⟨13601, 13729, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_49 :
    pcp007_odBoxOk 8
      ⟨13729, 13857, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_50 :
    pcp007_odBoxOk 8
      ⟨13857, 13985, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_51 :
    pcp007_odBoxOk 8
      ⟨13985, 14113, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_52 :
    pcp007_odBoxOk 8
      ⟨14113, 14241, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_53 :
    pcp007_odBoxOk 8
      ⟨14241, 14369, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_54 :
    pcp007_odBoxOk 8
      ⟨14369, 14497, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_55 :
    pcp007_odBoxOk 8
      ⟨14497, 14625, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_56 :
    pcp007_odBoxOk 8
      ⟨14625, 14753, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_57 :
    pcp007_odBoxOk 8
      ⟨14753, 14881, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_58 :
    pcp007_odBoxOk 8
      ⟨14881, 15009, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_59 :
    pcp007_odBoxOk 8
      ⟨15009, 15137, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_60 :
    pcp007_odBoxOk 8
      ⟨15137, 15265, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_61 :
    pcp007_odBoxOk 8
      ⟨15265, 15521, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_62 :
    pcp007_odBoxOk 8
      ⟨15521, 15777, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_63 :
    pcp007_odBoxOk 8
      ⟨15777, 16033, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_64 :
    pcp007_odBoxOk 8
      ⟨16033, 16289, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_65 :
    pcp007_odBoxOk 8
      ⟨16289, 16545, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_66 :
    pcp007_odBoxOk 8
      ⟨16545, 16801, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_67 :
    pcp007_odBoxOk 8
      ⟨16801, 17057, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_68 :
    pcp007_odBoxOk 8
      ⟨17057, 17313, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_69 :
    pcp007_odBoxOk 8
      ⟨17313, 17569, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_70 :
    pcp007_odBoxOk 8
      ⟨17569, 17825, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_71 :
    pcp007_odBoxOk 8
      ⟨17825, 18081, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_72 :
    pcp007_odBoxOk 8
      ⟨18081, 18337, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_73 :
    pcp007_odBoxOk 8
      ⟨18337, 18593, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_74 :
    pcp007_odBoxOk 8
      ⟨18593, 18849, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_75 :
    pcp007_odBoxOk 8
      ⟨18849, 19361, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_76 :
    pcp007_odBoxOk 8
      ⟨19361, 19873, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_77 :
    pcp007_odBoxOk 8
      ⟨19873, 20385, 1024, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_78 :
    pcp007_odBoxOk 8
      ⟨20385, 20897, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_79 :
    pcp007_odBoxOk 8
      ⟨20897, 21409, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_80 :
    pcp007_odBoxOk 8
      ⟨21409, 21921, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_81 :
    pcp007_odBoxOk 8
      ⟨21921, 22433, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_82 :
    pcp007_odBoxOk 8
      ⟨22433, 22945, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_83 :
    pcp007_odBoxOk 8
      ⟨22945, 23457, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_84 :
    pcp007_odBoxOk 8
      ⟨23457, 23969, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_85 :
    pcp007_odBoxOk 8
      ⟨23969, 24481, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_86 :
    pcp007_odBoxOk 8
      ⟨24481, 24993, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_87 :
    pcp007_odBoxOk 8
      ⟨24993, 25505, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_88 :
    pcp007_odBoxOk 8
      ⟨25505, 26017, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_89 :
    pcp007_odBoxOk 8
      ⟨26017, 26529, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_90 :
    pcp007_odBoxOk 8
      ⟨26529, 27553, 1024, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_91 :
    pcp007_odBoxOk 8
      ⟨27553, 28577, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_92 :
    pcp007_odBoxOk 8
      ⟨28577, 29601, 1024, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_93 :
    pcp007_odBoxOk 8
      ⟨29601, 30625, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_94 :
    pcp007_odBoxOk 8
      ⟨30625, 31649, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_95 :
    pcp007_odBoxOk 8
      ⟨31649, 32673, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_96 :
    pcp007_odBoxOk 8
      ⟨32673, 33697, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_97 :
    pcp007_odBoxOk 8
      ⟨33697, 34721, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_98 :
    pcp007_odBoxOk 8
      ⟨34721, 35745, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_99 :
    pcp007_odBoxOk 8
      ⟨35745, 36769, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_100 :
    pcp007_odBoxOk 8
      ⟨36769, 37793, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_101 :
    pcp007_odBoxOk 8
      ⟨37793, 38817, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_102 :
    pcp007_odBoxOk 8
      ⟨38817, 39841, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_103 :
    pcp007_odBoxOk 8
      ⟨39841, 40865, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_104 :
    pcp007_odBoxOk 8
      ⟨40865, 41889, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_105 :
    pcp007_odBoxOk 8
      ⟨41889, 42913, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_106 :
    pcp007_odBoxOk 8
      ⟨42913, 43937, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_107 :
    pcp007_odBoxOk 8
      ⟨43937, 45985, 1024, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_108 :
    pcp007_odBoxOk 8
      ⟨91970, 95137, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od8_s1_109 :
    pcp007_odBoxOk 8
      ⟨95137, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10387, 10389, 1024, 44, 13, 1, false⟩, ⟨10389, 10393, 1024, 44, 13, 1, false⟩,
   ⟨10393, 10401, 1024, 38, 14, 1, false⟩, ⟨10401, 10409, 1024, 38, 13, 1, false⟩,
   ⟨10409, 10417, 1024, 38, 12, 1, false⟩, ⟨10417, 10433, 1024, 38, 13, 1, false⟩,
   ⟨10433, 10449, 1024, 38, 11, 1, false⟩, ⟨10449, 10465, 1024, 38, 11, 1, false⟩,
   ⟨10465, 10481, 1024, 38, 10, 1, false⟩, ⟨10481, 10497, 1024, 38, 10, 1, false⟩,
   ⟨10497, 10529, 1024, 38, 12, 1, false⟩, ⟨10529, 10561, 1024, 38, 10, 1, false⟩,
   ⟨10561, 10593, 1024, 38, 10, 1, false⟩, ⟨10593, 10625, 1024, 38, 9, 1, false⟩,
   ⟨10625, 10657, 1024, 38, 9, 1, false⟩, ⟨10657, 10689, 1024, 38, 9, 1, false⟩,
   ⟨10689, 10721, 1024, 38, 9, 1, false⟩, ⟨10721, 10785, 1024, 38, 11, 1, false⟩,
   ⟨10785, 10849, 1024, 38, 9, 1, false⟩, ⟨10849, 10913, 1024, 38, 9, 1, false⟩,
   ⟨10913, 10977, 1024, 38, 9, 1, false⟩, ⟨10977, 11041, 1024, 38, 8, 1, false⟩,
   ⟨11041, 11105, 1024, 38, 8, 1, false⟩, ⟨11105, 11169, 1024, 38, 8, 1, false⟩,
   ⟨11169, 11233, 1024, 38, 8, 1, false⟩, ⟨11233, 11297, 1024, 38, 8, 1, false⟩,
   ⟨11297, 11361, 1024, 37, 7, 1, false⟩, ⟨11361, 11425, 1024, 37, 7, 1, false⟩,
   ⟨11425, 11489, 1024, 37, 7, 1, false⟩, ⟨11489, 11553, 1024, 37, 7, 1, false⟩,
   ⟨11553, 11617, 1024, 37, 7, 1, false⟩, ⟨11617, 11681, 1024, 37, 7, 1, false⟩,
   ⟨11681, 11745, 1024, 37, 7, 1, false⟩, ⟨11745, 11809, 1024, 37, 7, 1, false⟩,
   ⟨11809, 11937, 1024, 37, 10, 1, false⟩, ⟨11937, 12065, 1024, 37, 9, 1, false⟩,
   ⟨12065, 12193, 1024, 37, 9, 1, false⟩, ⟨12193, 12321, 1024, 37, 8, 1, false⟩,
   ⟨12321, 12449, 1024, 36, 8, 1, false⟩, ⟨12449, 12577, 1024, 36, 8, 1, false⟩,
   ⟨12577, 12705, 1024, 36, 8, 1, false⟩, ⟨12705, 12833, 1024, 36, 8, 1, false⟩,
   ⟨12833, 12961, 1024, 36, 8, 1, false⟩, ⟨12961, 13089, 1024, 36, 8, 1, false⟩,
   ⟨13089, 13217, 1024, 36, 7, 1, false⟩, ⟨13217, 13345, 1024, 36, 7, 1, false⟩,
   ⟨13345, 13473, 1024, 35, 7, 1, false⟩, ⟨13473, 13601, 1024, 35, 7, 1, false⟩,
   ⟨13601, 13729, 1024, 35, 7, 1, false⟩, ⟨13729, 13857, 1024, 35, 7, 1, false⟩,
   ⟨13857, 13985, 1024, 35, 7, 1, false⟩, ⟨13985, 14113, 1024, 35, 7, 1, false⟩,
   ⟨14113, 14241, 1024, 35, 7, 1, false⟩, ⟨14241, 14369, 1024, 35, 7, 1, false⟩,
   ⟨14369, 14497, 1024, 34, 6, 1, false⟩, ⟨14497, 14625, 1024, 34, 6, 1, false⟩,
   ⟨14625, 14753, 1024, 34, 6, 1, false⟩, ⟨14753, 14881, 1024, 34, 6, 1, false⟩,
   ⟨14881, 15009, 1024, 34, 6, 1, false⟩, ⟨15009, 15137, 1024, 34, 6, 1, false⟩]
def pcp007_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨15137, 15265, 1024, 34, 6, 1, false⟩, ⟨15265, 15521, 1024, 34, 9, 1, false⟩,
   ⟨15521, 15777, 1024, 33, 7, 1, false⟩, ⟨15777, 16033, 1024, 33, 7, 1, false⟩,
   ⟨16033, 16289, 1024, 33, 7, 1, false⟩, ⟨16289, 16545, 1024, 33, 6, 1, false⟩,
   ⟨16545, 16801, 1024, 32, 6, 1, false⟩, ⟨16801, 17057, 1024, 32, 6, 1, false⟩,
   ⟨17057, 17313, 1024, 32, 5, 1, false⟩, ⟨17313, 17569, 1024, 32, 5, 1, false⟩,
   ⟨17569, 17825, 1024, 31, 5, 1, false⟩, ⟨17825, 18081, 1024, 31, 7, 0, false⟩,
   ⟨18081, 18337, 1024, 31, 6, 0, false⟩, ⟨18337, 18593, 1024, 31, 5, 0, false⟩,
   ⟨18593, 18849, 1024, 30, 5, 0, false⟩, ⟨18849, 19361, 1024, 30, 7, 1, false⟩,
   ⟨19361, 19873, 1024, 30, 6, 1, false⟩, ⟨19873, 20385, 1024, 29, 7, 0, false⟩,
   ⟨20385, 20897, 1024, 29, 6, 0, false⟩, ⟨20897, 21409, 1024, 28, 6, 0, false⟩,
   ⟨21409, 21921, 1024, 28, 5, 0, false⟩, ⟨21921, 22433, 1024, 27, 5, 0, false⟩,
   ⟨22433, 22945, 1024, 27, 5, 0, false⟩, ⟨22945, 23457, 1024, 26, 5, 0, false⟩,
   ⟨23457, 23969, 1024, 26, 5, 0, false⟩, ⟨23969, 24481, 1024, 25, 5, 0, false⟩,
   ⟨24481, 24993, 1024, 25, 5, 0, false⟩, ⟨24993, 25505, 1024, 24, 5, 0, false⟩,
   ⟨25505, 26017, 1024, 24, 5, 0, false⟩, ⟨26017, 26529, 1024, 23, 5, 0, false⟩,
   ⟨26529, 27553, 1024, 23, 7, 1, false⟩, ⟨27553, 28577, 1024, 22, 6, 0, false⟩,
   ⟨28577, 29601, 1024, 21, 6, 0, false⟩, ⟨29601, 30625, 1024, 20, 5, 0, false⟩,
   ⟨30625, 31649, 1024, 19, 5, 0, false⟩, ⟨31649, 32673, 1024, 18, 5, 0, false⟩,
   ⟨32673, 33697, 1024, 17, 5, 0, false⟩, ⟨33697, 34721, 1024, 16, 5, 0, false⟩,
   ⟨34721, 35745, 1024, 15, 5, 0, false⟩, ⟨35745, 36769, 1024, 14, 5, 0, false⟩,
   ⟨36769, 37793, 1024, 13, 5, 0, false⟩, ⟨37793, 38817, 1024, 12, 5, 0, false⟩,
   ⟨38817, 39841, 1024, 11, 4, 0, false⟩, ⟨39841, 40865, 1024, 10, 4, 0, false⟩,
   ⟨40865, 41889, 1024, 9, 4, 0, false⟩, ⟨41889, 42913, 1024, 8, 4, 0, false⟩,
   ⟨42913, 43937, 1024, 7, 4, 0, false⟩, ⟨43937, 45985, 1024, 6, 6, 0, false⟩,
   ⟨91970, 95137, 2048, 4, 4, 0, false⟩, ⟨95137, 98304, 2048, 2, 2, 0, false⟩]
def pcp007_od8_s1_boxes : List OddFastBox :=
  pcp007_od8_s1_boxes_c0 ++ pcp007_od8_s1_boxes_c1
private theorem pcp007_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 8 48 1 98304 2048
      15137 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 8 48 1 98304 2048
      10387 1024 (pcp007_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_59 <|
  hr
private theorem pcp007_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 8 48 1 98304 2048
      15137 1024 pcp007_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od8_s1_109 <|
  checkOddSegFast_nil (by decide)
theorem pcp007_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 8 48 1 98304 2048
      10387 1024 pcp007_od8_s1_boxes = true :=
  pcp007_od8_s1_ok_s0 <|
  pcp007_od8_s1_ok_last

theorem pcp007_od8_s1 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 8
        10387 1024 98304 2048) :=
  pcp007_oddSeg 8 10387 1024 (by decide) 98304 2048 (by decide)
    pcp007_od8_s1_boxes rfl pcp007_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
