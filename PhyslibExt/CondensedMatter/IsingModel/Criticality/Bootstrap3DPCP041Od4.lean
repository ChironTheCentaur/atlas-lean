/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP041Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,4111/8000]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp041_od4_s0_0 :
    pcp041_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_1 :
    pcp041_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_2 :
    pcp041_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_3 :
    pcp041_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_4 :
    pcp041_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_5 :
    pcp041_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_6 :
    pcp041_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_7 :
    pcp041_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_8 :
    pcp041_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_9 :
    pcp041_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_10 :
    pcp041_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_11 :
    pcp041_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_12 :
    pcp041_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_13 :
    pcp041_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_14 :
    pcp041_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_15 :
    pcp041_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_16 :
    pcp041_odBoxOk 4
      ⟨384, 385, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_17 :
    pcp041_odBoxOk 4
      ⟨770, 771, 128, 42, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s0_18 :
    pcp041_odBoxOk 4
      ⟨6168, 6169, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
def pcp041_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 9, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 9, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨382, 383, 64, 43, 11, 1, false⟩,
   ⟨383, 384, 64, 43, 12, 1, false⟩, ⟨384, 385, 64, 42, 14, 1, false⟩,
   ⟨770, 771, 128, 42, 16, 2, false⟩, ⟨6168, 6169, 1024, 48, 16, 2, false⟩]
theorem pcp041_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 4 48 1 6169 1024 40 8 pcp041_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp041_od4_s0 :
    OnRect 4096 4111 10640 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp041_alpha 48 1 4
        40 8 6169 1024) :=
  pcp041_oddSeg 4 40 8 (by decide) 6169 1024 (by decide)
    pcp041_od4_s0_boxes rfl pcp041_od4_s0_ok

theorem pcp041_od4_s1_0 :
    pcp041_odBoxOk 4
      ⟨6281, 6283, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_1 :
    pcp041_odBoxOk 4
      ⟨6283, 6287, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_2 :
    pcp041_odBoxOk 4
      ⟨6287, 6295, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_3 :
    pcp041_odBoxOk 4
      ⟨6295, 6311, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_4 :
    pcp041_odBoxOk 4
      ⟨6311, 6327, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_5 :
    pcp041_odBoxOk 4
      ⟨6327, 6359, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_6 :
    pcp041_odBoxOk 4
      ⟨6359, 6391, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_7 :
    pcp041_odBoxOk 4
      ⟨6391, 6423, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_8 :
    pcp041_odBoxOk 4
      ⟨6423, 6455, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_9 :
    pcp041_odBoxOk 4
      ⟨6455, 6519, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_10 :
    pcp041_odBoxOk 4
      ⟨6519, 6583, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_11 :
    pcp041_odBoxOk 4
      ⟨6583, 6647, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_12 :
    pcp041_odBoxOk 4
      ⟨6647, 6711, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_13 :
    pcp041_odBoxOk 4
      ⟨6711, 6775, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_14 :
    pcp041_odBoxOk 4
      ⟨6775, 6839, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_15 :
    pcp041_odBoxOk 4
      ⟨6839, 6903, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_16 :
    pcp041_odBoxOk 4
      ⟨6903, 6967, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_17 :
    pcp041_odBoxOk 4
      ⟨6967, 7095, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_18 :
    pcp041_odBoxOk 4
      ⟨7095, 7223, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_19 :
    pcp041_odBoxOk 4
      ⟨7223, 7351, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_20 :
    pcp041_odBoxOk 4
      ⟨7351, 7479, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_21 :
    pcp041_odBoxOk 4
      ⟨7479, 7607, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_22 :
    pcp041_odBoxOk 4
      ⟨7607, 7735, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_23 :
    pcp041_odBoxOk 4
      ⟨7735, 7863, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_24 :
    pcp041_odBoxOk 4
      ⟨7863, 7991, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_25 :
    pcp041_odBoxOk 4
      ⟨7991, 8119, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_26 :
    pcp041_odBoxOk 4
      ⟨8119, 8247, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_27 :
    pcp041_odBoxOk 4
      ⟨8247, 8375, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_28 :
    pcp041_odBoxOk 4
      ⟨8375, 8503, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_29 :
    pcp041_odBoxOk 4
      ⟨8503, 8631, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_30 :
    pcp041_odBoxOk 4
      ⟨8631, 8759, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_31 :
    pcp041_odBoxOk 4
      ⟨8759, 8887, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_32 :
    pcp041_odBoxOk 4
      ⟨8887, 9015, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_33 :
    pcp041_odBoxOk 4
      ⟨9015, 9143, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_34 :
    pcp041_odBoxOk 4
      ⟨9143, 9271, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_35 :
    pcp041_odBoxOk 4
      ⟨9271, 9399, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_36 :
    pcp041_odBoxOk 4
      ⟨9399, 9527, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_37 :
    pcp041_odBoxOk 4
      ⟨9527, 9655, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_38 :
    pcp041_odBoxOk 4
      ⟨9655, 9783, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_39 :
    pcp041_odBoxOk 4
      ⟨9783, 9911, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_40 :
    pcp041_odBoxOk 4
      ⟨9911, 10039, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_41 :
    pcp041_odBoxOk 4
      ⟨10039, 10167, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_42 :
    pcp041_odBoxOk 4
      ⟨10167, 10295, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_43 :
    pcp041_odBoxOk 4
      ⟨10295, 10423, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_44 :
    pcp041_odBoxOk 4
      ⟨10423, 10551, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_45 :
    pcp041_odBoxOk 4
      ⟨10551, 10679, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_46 :
    pcp041_odBoxOk 4
      ⟨10679, 10807, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_47 :
    pcp041_odBoxOk 4
      ⟨10807, 11063, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_48 :
    pcp041_odBoxOk 4
      ⟨11063, 11319, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_49 :
    pcp041_odBoxOk 4
      ⟨11319, 11575, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_50 :
    pcp041_odBoxOk 4
      ⟨11575, 11831, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_51 :
    pcp041_odBoxOk 4
      ⟨11831, 12087, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_52 :
    pcp041_odBoxOk 4
      ⟨12087, 12343, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_53 :
    pcp041_odBoxOk 4
      ⟨12343, 12599, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_54 :
    pcp041_odBoxOk 4
      ⟨12599, 12855, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_55 :
    pcp041_odBoxOk 4
      ⟨12855, 13111, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_56 :
    pcp041_odBoxOk 4
      ⟨13111, 13367, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_57 :
    pcp041_odBoxOk 4
      ⟨13367, 13623, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_58 :
    pcp041_odBoxOk 4
      ⟨13623, 13879, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_59 :
    pcp041_odBoxOk 4
      ⟨13879, 14135, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_60 :
    pcp041_odBoxOk 4
      ⟨14135, 14391, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_61 :
    pcp041_odBoxOk 4
      ⟨14391, 14647, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_62 :
    pcp041_odBoxOk 4
      ⟨14647, 14903, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_63 :
    pcp041_odBoxOk 4
      ⟨14903, 15159, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_64 :
    pcp041_odBoxOk 4
      ⟨15159, 15415, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_65 :
    pcp041_odBoxOk 4
      ⟨15415, 15927, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_66 :
    pcp041_odBoxOk 4
      ⟨15927, 16439, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_67 :
    pcp041_odBoxOk 4
      ⟨16439, 16951, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_68 :
    pcp041_odBoxOk 4
      ⟨16951, 17463, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_69 :
    pcp041_odBoxOk 4
      ⟨17463, 17975, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_70 :
    pcp041_odBoxOk 4
      ⟨17975, 18487, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_71 :
    pcp041_odBoxOk 4
      ⟨18487, 18999, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_72 :
    pcp041_odBoxOk 4
      ⟨18999, 19511, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_73 :
    pcp041_odBoxOk 4
      ⟨19511, 20023, 1024, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_74 :
    pcp041_odBoxOk 4
      ⟨20023, 20535, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_75 :
    pcp041_odBoxOk 4
      ⟨20535, 21047, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_76 :
    pcp041_odBoxOk 4
      ⟨21047, 21559, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_77 :
    pcp041_odBoxOk 4
      ⟨21559, 22071, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_78 :
    pcp041_odBoxOk 4
      ⟨22071, 23095, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_79 :
    pcp041_odBoxOk 4
      ⟨23095, 24119, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_80 :
    pcp041_odBoxOk 4
      ⟨24119, 25143, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_81 :
    pcp041_odBoxOk 4
      ⟨25143, 26167, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_82 :
    pcp041_odBoxOk 4
      ⟨26167, 27191, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_83 :
    pcp041_odBoxOk 4
      ⟨27191, 28215, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_84 :
    pcp041_odBoxOk 4
      ⟨28215, 29239, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_85 :
    pcp041_odBoxOk 4
      ⟨29239, 30263, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_86 :
    pcp041_odBoxOk 4
      ⟨30263, 31287, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_87 :
    pcp041_odBoxOk 4
      ⟨31287, 32311, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_88 :
    pcp041_odBoxOk 4
      ⟨32311, 33335, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_89 :
    pcp041_odBoxOk 4
      ⟨33335, 34359, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_90 :
    pcp041_odBoxOk 4
      ⟨34359, 36407, 1024, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_91 :
    pcp041_odBoxOk 4
      ⟨36407, 38455, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_92 :
    pcp041_odBoxOk 4
      ⟨38455, 40503, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_93 :
    pcp041_odBoxOk 4
      ⟨40503, 42551, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_94 :
    pcp041_odBoxOk 4
      ⟨42551, 44599, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_95 :
    pcp041_odBoxOk 4
      ⟨44599, 46647, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od4_s1_96 :
    pcp041_odBoxOk 4
      ⟨46647, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp041_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6281, 6283, 1024, 48, 12, 1, false⟩, ⟨6283, 6287, 1024, 48, 12, 1, false⟩,
   ⟨6287, 6295, 1024, 42, 12, 1, false⟩, ⟨6295, 6311, 1024, 42, 12, 1, false⟩,
   ⟨6311, 6327, 1024, 42, 11, 1, false⟩, ⟨6327, 6359, 1024, 42, 12, 1, false⟩,
   ⟨6359, 6391, 1024, 42, 11, 1, false⟩, ⟨6391, 6423, 1024, 42, 10, 1, false⟩,
   ⟨6423, 6455, 1024, 42, 10, 1, false⟩, ⟨6455, 6519, 1024, 42, 14, 1, false⟩,
   ⟨6519, 6583, 1024, 42, 10, 1, false⟩, ⟨6583, 6647, 1024, 42, 9, 1, false⟩,
   ⟨6647, 6711, 1024, 42, 9, 1, false⟩, ⟨6711, 6775, 1024, 42, 9, 1, false⟩,
   ⟨6775, 6839, 1024, 42, 8, 1, false⟩, ⟨6839, 6903, 1024, 42, 8, 1, false⟩,
   ⟨6903, 6967, 1024, 42, 7, 1, false⟩, ⟨6967, 7095, 1024, 42, 11, 1, false⟩,
   ⟨7095, 7223, 1024, 42, 9, 1, false⟩, ⟨7223, 7351, 1024, 41, 8, 1, false⟩,
   ⟨7351, 7479, 1024, 41, 8, 1, false⟩, ⟨7479, 7607, 1024, 41, 7, 1, false⟩,
   ⟨7607, 7735, 1024, 41, 7, 1, false⟩, ⟨7735, 7863, 1024, 41, 7, 1, false⟩,
   ⟨7863, 7991, 1024, 41, 7, 1, false⟩, ⟨7991, 8119, 1024, 41, 7, 1, false⟩,
   ⟨8119, 8247, 1024, 41, 7, 1, false⟩, ⟨8247, 8375, 1024, 40, 7, 1, false⟩,
   ⟨8375, 8503, 1024, 40, 7, 1, false⟩, ⟨8503, 8631, 1024, 40, 7, 1, false⟩,
   ⟨8631, 8759, 1024, 40, 7, 1, false⟩, ⟨8759, 8887, 1024, 40, 7, 1, false⟩,
   ⟨8887, 9015, 1024, 40, 7, 1, false⟩, ⟨9015, 9143, 1024, 40, 7, 1, false⟩,
   ⟨9143, 9271, 1024, 40, 6, 1, false⟩, ⟨9271, 9399, 1024, 39, 6, 1, false⟩,
   ⟨9399, 9527, 1024, 39, 6, 1, false⟩, ⟨9527, 9655, 1024, 39, 6, 1, false⟩,
   ⟨9655, 9783, 1024, 39, 6, 1, false⟩, ⟨9783, 9911, 1024, 39, 6, 1, false⟩,
   ⟨9911, 10039, 1024, 39, 6, 1, false⟩, ⟨10039, 10167, 1024, 39, 6, 1, false⟩,
   ⟨10167, 10295, 1024, 39, 6, 1, false⟩, ⟨10295, 10423, 1024, 38, 6, 1, false⟩,
   ⟨10423, 10551, 1024, 38, 6, 1, false⟩, ⟨10551, 10679, 1024, 38, 6, 1, false⟩,
   ⟨10679, 10807, 1024, 38, 5, 1, false⟩, ⟨10807, 11063, 1024, 38, 10, 1, false⟩,
   ⟨11063, 11319, 1024, 38, 8, 1, false⟩, ⟨11319, 11575, 1024, 37, 7, 1, false⟩,
   ⟨11575, 11831, 1024, 37, 7, 1, false⟩, ⟨11831, 12087, 1024, 37, 7, 1, false⟩,
   ⟨12087, 12343, 1024, 37, 7, 1, false⟩, ⟨12343, 12599, 1024, 36, 6, 1, false⟩,
   ⟨12599, 12855, 1024, 36, 6, 1, false⟩, ⟨12855, 13111, 1024, 36, 6, 1, false⟩,
   ⟨13111, 13367, 1024, 36, 5, 1, false⟩, ⟨13367, 13623, 1024, 35, 5, 1, false⟩,
   ⟨13623, 13879, 1024, 35, 5, 1, false⟩, ⟨13879, 14135, 1024, 35, 5, 1, false⟩]
def pcp041_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨14135, 14391, 1024, 35, 5, 1, false⟩, ⟨14391, 14647, 1024, 34, 5, 1, false⟩,
   ⟨14647, 14903, 1024, 34, 5, 1, false⟩, ⟨14903, 15159, 1024, 34, 5, 1, false⟩,
   ⟨15159, 15415, 1024, 34, 5, 1, false⟩, ⟨15415, 15927, 1024, 33, 7, 1, false⟩,
   ⟨15927, 16439, 1024, 33, 6, 1, false⟩, ⟨16439, 16951, 1024, 32, 6, 1, false⟩,
   ⟨16951, 17463, 1024, 32, 5, 1, false⟩, ⟨17463, 17975, 1024, 31, 5, 1, false⟩,
   ⟨17975, 18487, 1024, 31, 5, 1, false⟩, ⟨18487, 18999, 1024, 30, 5, 1, false⟩,
   ⟨18999, 19511, 1024, 30, 5, 1, false⟩, ⟨19511, 20023, 1024, 29, 7, 0, false⟩,
   ⟨20023, 20535, 1024, 29, 5, 0, false⟩, ⟨20535, 21047, 1024, 28, 5, 0, false⟩,
   ⟨21047, 21559, 1024, 28, 5, 0, false⟩, ⟨21559, 22071, 1024, 27, 5, 0, false⟩,
   ⟨22071, 23095, 1024, 27, 6, 1, false⟩, ⟨23095, 24119, 1024, 26, 5, 1, false⟩,
   ⟨24119, 25143, 1024, 25, 6, 0, false⟩, ⟨25143, 26167, 1024, 24, 5, 0, false⟩,
   ⟨26167, 27191, 1024, 23, 5, 0, false⟩, ⟨27191, 28215, 1024, 22, 5, 0, false⟩,
   ⟨28215, 29239, 1024, 21, 5, 0, false⟩, ⟨29239, 30263, 1024, 20, 4, 0, false⟩,
   ⟨30263, 31287, 1024, 19, 4, 0, false⟩, ⟨31287, 32311, 1024, 18, 4, 0, false⟩,
   ⟨32311, 33335, 1024, 17, 4, 0, false⟩, ⟨33335, 34359, 1024, 16, 4, 0, false⟩,
   ⟨34359, 36407, 1024, 15, 7, 1, false⟩, ⟨36407, 38455, 1024, 13, 6, 0, false⟩,
   ⟨38455, 40503, 1024, 11, 5, 0, false⟩, ⟨40503, 42551, 1024, 9, 5, 0, false⟩,
   ⟨42551, 44599, 1024, 7, 5, 0, false⟩, ⟨44599, 46647, 1024, 5, 4, 0, false⟩,
   ⟨46647, 49152, 1024, 3, 3, 0, false⟩]
def pcp041_od4_s1_boxes : List OddFastBox :=
  pcp041_od4_s1_boxes_c0 ++ pcp041_od4_s1_boxes_c1
private theorem pcp041_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 4 48 1 49152 1024
      14135 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 4 48 1 49152 1024
      6281 1024 (pcp041_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_59 <|
  hr
private theorem pcp041_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 4 48 1 49152 1024
      14135 1024 pcp041_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od4_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp041_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 4 48 1 49152 1024
      6281 1024 pcp041_od4_s1_boxes = true :=
  pcp041_od4_s1_ok_s0 <|
  pcp041_od4_s1_ok_last

theorem pcp041_od4_s1 :
    OnRect 4096 4111 10640 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp041_alpha 48 1 4
        6281 1024 49152 1024) :=
  pcp041_oddSeg 4 6281 1024 (by decide) 49152 1024 (by decide)
    pcp041_od4_s1_boxes rfl pcp041_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
