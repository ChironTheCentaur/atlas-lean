/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_od8_s0_0 :
    pcp029_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_1 :
    pcp029_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_2 :
    pcp029_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_3 :
    pcp029_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_4 :
    pcp029_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_5 :
    pcp029_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_6 :
    pcp029_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_7 :
    pcp029_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_8 :
    pcp029_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_9 :
    pcp029_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_10 :
    pcp029_odBoxOk 8
      ⟨157, 158, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_11 :
    pcp029_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_12 :
    pcp029_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_13 :
    pcp029_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_14 :
    pcp029_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_15 :
    pcp029_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_16 :
    pcp029_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_17 :
    pcp029_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_18 :
    pcp029_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_19 :
    pcp029_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_20 :
    pcp029_odBoxOk 8
      ⟨647, 648, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_21 :
    pcp029_odBoxOk 8
      ⟨1296, 1297, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_22 :
    pcp029_odBoxOk 8
      ⟨2594, 2595, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_23 :
    pcp029_odBoxOk 8
      ⟨5190, 5191, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s0_24 :
    pcp029_odBoxOk 8
      ⟨10382, 10383, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
def pcp029_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 1, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨150, 151, 16, 39, 7, 1, true⟩, ⟨151, 152, 16, 39, 7, 1, true⟩,
   ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 11, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 9, 1, false⟩,
   ⟨320, 321, 32, 38, 10, 1, false⟩, ⟨321, 322, 32, 38, 11, 1, false⟩,
   ⟨644, 645, 64, 38, 10, 1, false⟩, ⟨645, 646, 64, 38, 10, 1, false⟩,
   ⟨646, 647, 64, 38, 11, 1, false⟩, ⟨647, 648, 64, 38, 13, 1, false⟩,
   ⟨1296, 1297, 128, 38, 12, 1, false⟩, ⟨2594, 2595, 256, 44, 12, 1, false⟩,
   ⟨5190, 5191, 512, 44, 13, 1, false⟩, ⟨10382, 10383, 1024, 44, 13, 1, false⟩]
theorem pcp029_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 8 48 1 10383 1024 72 8 pcp029_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od8_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 8
        72 8 10383 1024) :=
  pcp029_oddSeg 8 72 8 (by decide) 10383 1024 (by decide)
    pcp029_od8_s0_boxes rfl pcp029_od8_s0_ok

theorem pcp029_od8_s1_0 :
    pcp029_odBoxOk 8
      ⟨10495, 10497, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_1 :
    pcp029_odBoxOk 8
      ⟨10497, 10501, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_2 :
    pcp029_odBoxOk 8
      ⟨10501, 10509, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_3 :
    pcp029_odBoxOk 8
      ⟨10509, 10525, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_4 :
    pcp029_odBoxOk 8
      ⟨10525, 10541, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_5 :
    pcp029_odBoxOk 8
      ⟨10541, 10557, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_6 :
    pcp029_odBoxOk 8
      ⟨10557, 10573, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_7 :
    pcp029_odBoxOk 8
      ⟨10573, 10605, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_8 :
    pcp029_odBoxOk 8
      ⟨10605, 10637, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_9 :
    pcp029_odBoxOk 8
      ⟨10637, 10669, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_10 :
    pcp029_odBoxOk 8
      ⟨10669, 10701, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_11 :
    pcp029_odBoxOk 8
      ⟨10701, 10733, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_12 :
    pcp029_odBoxOk 8
      ⟨10733, 10765, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_13 :
    pcp029_odBoxOk 8
      ⟨10765, 10797, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_14 :
    pcp029_odBoxOk 8
      ⟨10797, 10861, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_15 :
    pcp029_odBoxOk 8
      ⟨10861, 10925, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_16 :
    pcp029_odBoxOk 8
      ⟨10925, 10989, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_17 :
    pcp029_odBoxOk 8
      ⟨10989, 11053, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_18 :
    pcp029_odBoxOk 8
      ⟨11053, 11117, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_19 :
    pcp029_odBoxOk 8
      ⟨11117, 11181, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_20 :
    pcp029_odBoxOk 8
      ⟨11181, 11245, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_21 :
    pcp029_odBoxOk 8
      ⟨11245, 11309, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_22 :
    pcp029_odBoxOk 8
      ⟨11309, 11373, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_23 :
    pcp029_odBoxOk 8
      ⟨11373, 11437, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_24 :
    pcp029_odBoxOk 8
      ⟨11437, 11501, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_25 :
    pcp029_odBoxOk 8
      ⟨11501, 11565, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_26 :
    pcp029_odBoxOk 8
      ⟨11565, 11693, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_27 :
    pcp029_odBoxOk 8
      ⟨11693, 11821, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_28 :
    pcp029_odBoxOk 8
      ⟨11821, 11949, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_29 :
    pcp029_odBoxOk 8
      ⟨11949, 12077, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_30 :
    pcp029_odBoxOk 8
      ⟨12077, 12205, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_31 :
    pcp029_odBoxOk 8
      ⟨12205, 12333, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_32 :
    pcp029_odBoxOk 8
      ⟨12333, 12461, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_33 :
    pcp029_odBoxOk 8
      ⟨12461, 12589, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_34 :
    pcp029_odBoxOk 8
      ⟨12589, 12717, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_35 :
    pcp029_odBoxOk 8
      ⟨12717, 12845, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_36 :
    pcp029_odBoxOk 8
      ⟨12845, 12973, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_37 :
    pcp029_odBoxOk 8
      ⟨12973, 13101, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_38 :
    pcp029_odBoxOk 8
      ⟨13101, 13229, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_39 :
    pcp029_odBoxOk 8
      ⟨13229, 13357, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_40 :
    pcp029_odBoxOk 8
      ⟨13357, 13485, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_41 :
    pcp029_odBoxOk 8
      ⟨13485, 13613, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_42 :
    pcp029_odBoxOk 8
      ⟨13613, 13741, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_43 :
    pcp029_odBoxOk 8
      ⟨13741, 13869, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_44 :
    pcp029_odBoxOk 8
      ⟨13869, 13997, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_45 :
    pcp029_odBoxOk 8
      ⟨13997, 14125, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_46 :
    pcp029_odBoxOk 8
      ⟨14125, 14381, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_47 :
    pcp029_odBoxOk 8
      ⟨14381, 14637, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_48 :
    pcp029_odBoxOk 8
      ⟨14637, 14893, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_49 :
    pcp029_odBoxOk 8
      ⟨14893, 15149, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_50 :
    pcp029_odBoxOk 8
      ⟨15149, 15405, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_51 :
    pcp029_odBoxOk 8
      ⟨15405, 15661, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_52 :
    pcp029_odBoxOk 8
      ⟨15661, 15917, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_53 :
    pcp029_odBoxOk 8
      ⟨15917, 16173, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_54 :
    pcp029_odBoxOk 8
      ⟨16173, 16429, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_55 :
    pcp029_odBoxOk 8
      ⟨16429, 16685, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_56 :
    pcp029_odBoxOk 8
      ⟨16685, 16941, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_57 :
    pcp029_odBoxOk 8
      ⟨16941, 17197, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_58 :
    pcp029_odBoxOk 8
      ⟨17197, 17453, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_59 :
    pcp029_odBoxOk 8
      ⟨17453, 17709, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_60 :
    pcp029_odBoxOk 8
      ⟨17709, 17965, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_61 :
    pcp029_odBoxOk 8
      ⟨17965, 18221, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_62 :
    pcp029_odBoxOk 8
      ⟨18221, 18477, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_63 :
    pcp029_odBoxOk 8
      ⟨18477, 18733, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_64 :
    pcp029_odBoxOk 8
      ⟨18733, 18989, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_65 :
    pcp029_odBoxOk 8
      ⟨18989, 19501, 1024, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_66 :
    pcp029_odBoxOk 8
      ⟨19501, 20013, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_67 :
    pcp029_odBoxOk 8
      ⟨20013, 20525, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_68 :
    pcp029_odBoxOk 8
      ⟨20525, 21037, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_69 :
    pcp029_odBoxOk 8
      ⟨21037, 21549, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_70 :
    pcp029_odBoxOk 8
      ⟨21549, 22061, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_71 :
    pcp029_odBoxOk 8
      ⟨22061, 22573, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_72 :
    pcp029_odBoxOk 8
      ⟨22573, 23085, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_73 :
    pcp029_odBoxOk 8
      ⟨23085, 23597, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_74 :
    pcp029_odBoxOk 8
      ⟨23597, 24109, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_75 :
    pcp029_odBoxOk 8
      ⟨24109, 24621, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_76 :
    pcp029_odBoxOk 8
      ⟨24621, 25133, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_77 :
    pcp029_odBoxOk 8
      ⟨25133, 25645, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_78 :
    pcp029_odBoxOk 8
      ⟨25645, 26157, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_79 :
    pcp029_odBoxOk 8
      ⟨26157, 26669, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_80 :
    pcp029_odBoxOk 8
      ⟨26669, 27181, 1024, 22, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_81 :
    pcp029_odBoxOk 8
      ⟨27181, 27693, 1024, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_82 :
    pcp029_odBoxOk 8
      ⟨27693, 28205, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_83 :
    pcp029_odBoxOk 8
      ⟨28205, 29229, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_84 :
    pcp029_odBoxOk 8
      ⟨29229, 30253, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_85 :
    pcp029_odBoxOk 8
      ⟨30253, 31277, 1024, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_86 :
    pcp029_odBoxOk 8
      ⟨31277, 32301, 1024, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_87 :
    pcp029_odBoxOk 8
      ⟨32301, 33325, 1024, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_88 :
    pcp029_odBoxOk 8
      ⟨33325, 34349, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_89 :
    pcp029_odBoxOk 8
      ⟨34349, 35373, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_90 :
    pcp029_odBoxOk 8
      ⟨35373, 36397, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_91 :
    pcp029_odBoxOk 8
      ⟨36397, 37421, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_92 :
    pcp029_odBoxOk 8
      ⟨37421, 38445, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_93 :
    pcp029_odBoxOk 8
      ⟨38445, 39469, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_94 :
    pcp029_odBoxOk 8
      ⟨39469, 40493, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_95 :
    pcp029_odBoxOk 8
      ⟨40493, 41517, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_96 :
    pcp029_odBoxOk 8
      ⟨41517, 42541, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_97 :
    pcp029_odBoxOk 8
      ⟨42541, 43565, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_98 :
    pcp029_odBoxOk 8
      ⟨43565, 44589, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_99 :
    pcp029_odBoxOk 8
      ⟨44589, 45613, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_100 :
    pcp029_odBoxOk 8
      ⟨45613, 46637, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_101 :
    pcp029_odBoxOk 8
      ⟨46637, 48685, 1024, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od8_s1_102 :
    pcp029_odBoxOk 8
      ⟨48685, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp029_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10495, 10497, 1024, 44, 13, 1, false⟩, ⟨10497, 10501, 1024, 44, 12, 1, false⟩,
   ⟨10501, 10509, 1024, 38, 12, 1, false⟩, ⟨10509, 10525, 1024, 38, 13, 1, false⟩,
   ⟨10525, 10541, 1024, 38, 11, 1, false⟩, ⟨10541, 10557, 1024, 38, 10, 1, false⟩,
   ⟨10557, 10573, 1024, 38, 10, 1, false⟩, ⟨10573, 10605, 1024, 38, 12, 1, false⟩,
   ⟨10605, 10637, 1024, 38, 10, 1, false⟩, ⟨10637, 10669, 1024, 38, 9, 1, false⟩,
   ⟨10669, 10701, 1024, 38, 9, 1, false⟩, ⟨10701, 10733, 1024, 38, 9, 1, false⟩,
   ⟨10733, 10765, 1024, 38, 9, 1, false⟩, ⟨10765, 10797, 1024, 38, 8, 1, false⟩,
   ⟨10797, 10861, 1024, 38, 11, 1, false⟩, ⟨10861, 10925, 1024, 38, 9, 1, false⟩,
   ⟨10925, 10989, 1024, 38, 9, 1, false⟩, ⟨10989, 11053, 1024, 38, 8, 1, false⟩,
   ⟨11053, 11117, 1024, 38, 8, 1, false⟩, ⟨11117, 11181, 1024, 38, 7, 1, false⟩,
   ⟨11181, 11245, 1024, 38, 7, 1, false⟩, ⟨11245, 11309, 1024, 38, 7, 1, false⟩,
   ⟨11309, 11373, 1024, 37, 7, 1, false⟩, ⟨11373, 11437, 1024, 37, 7, 1, false⟩,
   ⟨11437, 11501, 1024, 37, 7, 1, false⟩, ⟨11501, 11565, 1024, 37, 7, 1, false⟩,
   ⟨11565, 11693, 1024, 37, 9, 1, false⟩, ⟨11693, 11821, 1024, 37, 8, 1, false⟩,
   ⟨11821, 11949, 1024, 37, 7, 1, false⟩, ⟨11949, 12077, 1024, 37, 7, 1, false⟩,
   ⟨12077, 12205, 1024, 37, 7, 1, false⟩, ⟨12205, 12333, 1024, 37, 7, 1, false⟩,
   ⟨12333, 12461, 1024, 36, 7, 1, false⟩, ⟨12461, 12589, 1024, 36, 7, 1, false⟩,
   ⟨12589, 12717, 1024, 36, 7, 1, false⟩, ⟨12717, 12845, 1024, 36, 7, 1, false⟩,
   ⟨12845, 12973, 1024, 36, 6, 1, false⟩, ⟨12973, 13101, 1024, 36, 6, 1, false⟩,
   ⟨13101, 13229, 1024, 36, 6, 1, false⟩, ⟨13229, 13357, 1024, 36, 6, 1, false⟩,
   ⟨13357, 13485, 1024, 35, 6, 1, false⟩, ⟨13485, 13613, 1024, 35, 6, 1, false⟩,
   ⟨13613, 13741, 1024, 35, 5, 1, false⟩, ⟨13741, 13869, 1024, 35, 5, 1, false⟩,
   ⟨13869, 13997, 1024, 35, 5, 1, false⟩, ⟨13997, 14125, 1024, 35, 5, 1, false⟩,
   ⟨14125, 14381, 1024, 35, 9, 1, false⟩, ⟨14381, 14637, 1024, 34, 7, 1, false⟩,
   ⟨14637, 14893, 1024, 34, 7, 1, false⟩, ⟨14893, 15149, 1024, 34, 7, 1, false⟩,
   ⟨15149, 15405, 1024, 34, 6, 1, false⟩, ⟨15405, 15661, 1024, 33, 6, 1, false⟩,
   ⟨15661, 15917, 1024, 33, 6, 1, false⟩, ⟨15917, 16173, 1024, 33, 5, 1, false⟩,
   ⟨16173, 16429, 1024, 33, 5, 1, false⟩, ⟨16429, 16685, 1024, 32, 5, 1, false⟩,
   ⟨16685, 16941, 1024, 32, 5, 1, false⟩, ⟨16941, 17197, 1024, 32, 5, 1, false⟩,
   ⟨17197, 17453, 1024, 32, 5, 1, false⟩, ⟨17453, 17709, 1024, 31, 5, 1, false⟩]
def pcp029_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨17709, 17965, 1024, 31, 5, 1, false⟩, ⟨17965, 18221, 1024, 31, 5, 1, false⟩,
   ⟨18221, 18477, 1024, 31, 5, 1, false⟩, ⟨18477, 18733, 1024, 30, 5, 1, false⟩,
   ⟨18733, 18989, 1024, 30, 5, 1, false⟩, ⟨18989, 19501, 1024, 30, 8, 1, false⟩,
   ⟨19501, 20013, 1024, 29, 7, 1, false⟩, ⟨20013, 20525, 1024, 29, 6, 1, false⟩,
   ⟨20525, 21037, 1024, 28, 5, 1, false⟩, ⟨21037, 21549, 1024, 28, 5, 1, false⟩,
   ⟨21549, 22061, 1024, 27, 5, 1, false⟩, ⟨22061, 22573, 1024, 27, 5, 1, false⟩,
   ⟨22573, 23085, 1024, 26, 5, 1, false⟩, ⟨23085, 23597, 1024, 26, 5, 1, false⟩,
   ⟨23597, 24109, 1024, 25, 5, 1, false⟩, ⟨24109, 24621, 1024, 25, 5, 1, false⟩,
   ⟨24621, 25133, 1024, 24, 5, 1, false⟩, ⟨25133, 25645, 1024, 24, 5, 1, false⟩,
   ⟨25645, 26157, 1024, 23, 5, 1, false⟩, ⟨26157, 26669, 1024, 23, 5, 1, false⟩,
   ⟨26669, 27181, 1024, 22, 4, 1, false⟩, ⟨27181, 27693, 1024, 22, 7, 0, false⟩,
   ⟨27693, 28205, 1024, 21, 5, 0, false⟩, ⟨28205, 29229, 1024, 21, 7, 1, false⟩,
   ⟨29229, 30253, 1024, 20, 6, 1, false⟩, ⟨30253, 31277, 1024, 19, 5, 1, false⟩,
   ⟨31277, 32301, 1024, 18, 5, 1, false⟩, ⟨32301, 33325, 1024, 17, 7, 0, false⟩,
   ⟨33325, 34349, 1024, 16, 6, 0, false⟩, ⟨34349, 35373, 1024, 15, 5, 0, false⟩,
   ⟨35373, 36397, 1024, 14, 5, 0, false⟩, ⟨36397, 37421, 1024, 13, 5, 0, false⟩,
   ⟨37421, 38445, 1024, 12, 5, 0, false⟩, ⟨38445, 39469, 1024, 11, 5, 0, false⟩,
   ⟨39469, 40493, 1024, 10, 5, 0, false⟩, ⟨40493, 41517, 1024, 9, 5, 0, false⟩,
   ⟨41517, 42541, 1024, 8, 4, 0, false⟩, ⟨42541, 43565, 1024, 7, 4, 0, false⟩,
   ⟨43565, 44589, 1024, 6, 4, 0, false⟩, ⟨44589, 45613, 1024, 5, 4, 0, false⟩,
   ⟨45613, 46637, 1024, 4, 3, 0, false⟩, ⟨46637, 48685, 1024, 3, 3, 1, false⟩,
   ⟨48685, 49152, 1024, 1, 1, 0, false⟩]
def pcp029_od8_s1_boxes : List OddFastBox :=
  pcp029_od8_s1_boxes_c0 ++ pcp029_od8_s1_boxes_c1
private theorem pcp029_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 8 48 1 49152 1024
      17709 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 8 48 1 49152 1024
      10495 1024 (pcp029_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_59 <|
  hr
private theorem pcp029_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 8 48 1 49152 1024
      17709 1024 pcp029_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od8_s1_102 <|
  checkOddSegFast_nil (by decide)
theorem pcp029_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 8 48 1 49152 1024
      10495 1024 pcp029_od8_s1_boxes = true :=
  pcp029_od8_s1_ok_s0 <|
  pcp029_od8_s1_ok_last

theorem pcp029_od8_s1 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 8
        10495 1024 49152 1024) :=
  pcp029_oddSeg 8 10495 1024 (by decide) 49152 1024 (by decide)
    pcp029_od8_s1_boxes rfl pcp029_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
