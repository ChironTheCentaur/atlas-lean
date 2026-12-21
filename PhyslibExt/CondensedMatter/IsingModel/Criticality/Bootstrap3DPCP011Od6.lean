/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP011Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,324/625]x[2793/2000,559/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp011_od6_s0_0 :
    pcp011_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_1 :
    pcp011_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_2 :
    pcp011_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_3 :
    pcp011_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_4 :
    pcp011_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_5 :
    pcp011_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_6 :
    pcp011_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_7 :
    pcp011_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_8 :
    pcp011_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_9 :
    pcp011_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_10 :
    pcp011_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_11 :
    pcp011_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_12 :
    pcp011_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_13 :
    pcp011_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_14 :
    pcp011_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_15 :
    pcp011_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_16 :
    pcp011_odBoxOk 6
      ⟨250, 251, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_17 :
    pcp011_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_18 :
    pcp011_odBoxOk 6
      ⟨503, 504, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_19 :
    pcp011_odBoxOk 6
      ⟨504, 505, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_20 :
    pcp011_odBoxOk 6
      ⟨1010, 1011, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_21 :
    pcp011_odBoxOk 6
      ⟨1011, 1012, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_22 :
    pcp011_odBoxOk 6
      ⟨1012, 1013, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_23 :
    pcp011_odBoxOk 6
      ⟨2026, 2027, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s0_24 :
    pcp011_odBoxOk 6
      ⟨8108, 8109, 1024, 47, 16, 1, false⟩ = true := by
  decide +kernel
def pcp011_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 13, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩,
   ⟨114, 115, 16, 41, 9, 1, true⟩, ⟨115, 116, 16, 41, 9, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩,
   ⟨117, 118, 16, 41, 9, 1, true⟩, ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 11, 1, false⟩, ⟨121, 122, 16, 41, 11, 1, false⟩,
   ⟨244, 245, 32, 41, 9, 1, false⟩, ⟨245, 246, 32, 41, 9, 1, false⟩,
   ⟨246, 247, 32, 41, 10, 1, false⟩, ⟨247, 248, 32, 41, 10, 1, false⟩,
   ⟨248, 249, 32, 41, 11, 1, false⟩, ⟨249, 250, 32, 41, 11, 1, false⟩,
   ⟨250, 251, 32, 41, 14, 1, false⟩, ⟨502, 503, 64, 41, 11, 1, false⟩,
   ⟨503, 504, 64, 41, 12, 1, false⟩, ⟨504, 505, 64, 41, 13, 1, false⟩,
   ⟨1010, 1011, 128, 41, 13, 1, false⟩, ⟨1011, 1012, 128, 41, 13, 1, false⟩,
   ⟨1012, 1013, 128, 41, 15, 1, false⟩, ⟨2026, 2027, 256, 47, 15, 1, false⟩,
   ⟨8108, 8109, 1024, 47, 16, 1, false⟩]
theorem pcp011_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 6 48 1 8109 1024 112 16 pcp011_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od6_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 6
        112 16 8109 1024) :=
  pcp011_oddSeg 6 112 16 (by decide) 8109 1024 (by decide)
    pcp011_od6_s0_boxes rfl pcp011_od6_s0_ok

theorem pcp011_od6_s1_0 :
    pcp011_odBoxOk 6
      ⟨8141, 8143, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_1 :
    pcp011_odBoxOk 6
      ⟨8143, 8147, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_2 :
    pcp011_odBoxOk 6
      ⟨8147, 8155, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_3 :
    pcp011_odBoxOk 6
      ⟨8155, 8171, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_4 :
    pcp011_odBoxOk 6
      ⟨8171, 8187, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_5 :
    pcp011_odBoxOk 6
      ⟨8187, 8203, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_6 :
    pcp011_odBoxOk 6
      ⟨8203, 8219, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_7 :
    pcp011_odBoxOk 6
      ⟨8219, 8251, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_8 :
    pcp011_odBoxOk 6
      ⟨8251, 8283, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_9 :
    pcp011_odBoxOk 6
      ⟨8283, 8315, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_10 :
    pcp011_odBoxOk 6
      ⟨8315, 8347, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_11 :
    pcp011_odBoxOk 6
      ⟨8347, 8379, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_12 :
    pcp011_odBoxOk 6
      ⟨8379, 8443, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_13 :
    pcp011_odBoxOk 6
      ⟨8443, 8507, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_14 :
    pcp011_odBoxOk 6
      ⟨8507, 8571, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_15 :
    pcp011_odBoxOk 6
      ⟨8571, 8635, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_16 :
    pcp011_odBoxOk 6
      ⟨8635, 8699, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_17 :
    pcp011_odBoxOk 6
      ⟨8699, 8763, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_18 :
    pcp011_odBoxOk 6
      ⟨8763, 8827, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_19 :
    pcp011_odBoxOk 6
      ⟨8827, 8891, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_20 :
    pcp011_odBoxOk 6
      ⟨8891, 8955, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_21 :
    pcp011_odBoxOk 6
      ⟨8955, 9083, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_22 :
    pcp011_odBoxOk 6
      ⟨9083, 9211, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_23 :
    pcp011_odBoxOk 6
      ⟨9211, 9339, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_24 :
    pcp011_odBoxOk 6
      ⟨9339, 9467, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_25 :
    pcp011_odBoxOk 6
      ⟨9467, 9595, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_26 :
    pcp011_odBoxOk 6
      ⟨9595, 9723, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_27 :
    pcp011_odBoxOk 6
      ⟨9723, 9851, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_28 :
    pcp011_odBoxOk 6
      ⟨9851, 9979, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_29 :
    pcp011_odBoxOk 6
      ⟨9979, 10107, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_30 :
    pcp011_odBoxOk 6
      ⟨10107, 10235, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_31 :
    pcp011_odBoxOk 6
      ⟨10235, 10363, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_32 :
    pcp011_odBoxOk 6
      ⟨10363, 10491, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_33 :
    pcp011_odBoxOk 6
      ⟨10491, 10619, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_34 :
    pcp011_odBoxOk 6
      ⟨10619, 10747, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_35 :
    pcp011_odBoxOk 6
      ⟨10747, 10875, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_36 :
    pcp011_odBoxOk 6
      ⟨10875, 11003, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_37 :
    pcp011_odBoxOk 6
      ⟨11003, 11131, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_38 :
    pcp011_odBoxOk 6
      ⟨11131, 11259, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_39 :
    pcp011_odBoxOk 6
      ⟨11259, 11387, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_40 :
    pcp011_odBoxOk 6
      ⟨11387, 11451, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_41 :
    pcp011_odBoxOk 6
      ⟨11451, 11515, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_42 :
    pcp011_odBoxOk 6
      ⟨11515, 11579, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_43 :
    pcp011_odBoxOk 6
      ⟨11579, 11643, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_44 :
    pcp011_odBoxOk 6
      ⟨11643, 11707, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_45 :
    pcp011_odBoxOk 6
      ⟨11707, 11771, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_46 :
    pcp011_odBoxOk 6
      ⟨11771, 11835, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_47 :
    pcp011_odBoxOk 6
      ⟨11835, 11899, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_48 :
    pcp011_odBoxOk 6
      ⟨11899, 11963, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_49 :
    pcp011_odBoxOk 6
      ⟨11963, 12027, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_50 :
    pcp011_odBoxOk 6
      ⟨12027, 12091, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_51 :
    pcp011_odBoxOk 6
      ⟨12091, 12155, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_52 :
    pcp011_odBoxOk 6
      ⟨12155, 12187, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_53 :
    pcp011_odBoxOk 6
      ⟨12187, 12219, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_54 :
    pcp011_odBoxOk 6
      ⟨12219, 12251, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_55 :
    pcp011_odBoxOk 6
      ⟨12251, 12283, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_56 :
    pcp011_odBoxOk 6
      ⟨12283, 12315, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_57 :
    pcp011_odBoxOk 6
      ⟨12315, 12347, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_58 :
    pcp011_odBoxOk 6
      ⟨12347, 12379, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_59 :
    pcp011_odBoxOk 6
      ⟨12379, 12411, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_60 :
    pcp011_odBoxOk 6
      ⟨12411, 12427, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_61 :
    pcp011_odBoxOk 6
      ⟨12427, 12443, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_62 :
    pcp011_odBoxOk 6
      ⟨12443, 12459, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_63 :
    pcp011_odBoxOk 6
      ⟨12459, 12475, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_64 :
    pcp011_odBoxOk 6
      ⟨12475, 12491, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_65 :
    pcp011_odBoxOk 6
      ⟨12491, 12507, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_66 :
    pcp011_odBoxOk 6
      ⟨12507, 12523, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_67 :
    pcp011_odBoxOk 6
      ⟨12523, 12539, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_68 :
    pcp011_odBoxOk 6
      ⟨12539, 12555, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_69 :
    pcp011_odBoxOk 6
      ⟨12555, 12571, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_70 :
    pcp011_odBoxOk 6
      ⟨12571, 12587, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_71 :
    pcp011_odBoxOk 6
      ⟨12587, 12619, 1024, 36, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_72 :
    pcp011_odBoxOk 6
      ⟨12619, 12651, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_73 :
    pcp011_odBoxOk 6
      ⟨12651, 12683, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_74 :
    pcp011_odBoxOk 6
      ⟨12683, 12715, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_75 :
    pcp011_odBoxOk 6
      ⟨12715, 12747, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_76 :
    pcp011_odBoxOk 6
      ⟨12747, 12779, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_77 :
    pcp011_odBoxOk 6
      ⟨12779, 12811, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_78 :
    pcp011_odBoxOk 6
      ⟨12811, 12875, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_79 :
    pcp011_odBoxOk 6
      ⟨12875, 12939, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_80 :
    pcp011_odBoxOk 6
      ⟨12939, 13003, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_81 :
    pcp011_odBoxOk 6
      ⟨13003, 13067, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_82 :
    pcp011_odBoxOk 6
      ⟨13067, 13131, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_83 :
    pcp011_odBoxOk 6
      ⟨13131, 13195, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_84 :
    pcp011_odBoxOk 6
      ⟨13195, 13259, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_85 :
    pcp011_odBoxOk 6
      ⟨13259, 13323, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_86 :
    pcp011_odBoxOk 6
      ⟨13323, 13451, 1024, 35, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_87 :
    pcp011_odBoxOk 6
      ⟨13451, 13579, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_88 :
    pcp011_odBoxOk 6
      ⟨13579, 13707, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_89 :
    pcp011_odBoxOk 6
      ⟨13707, 13835, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_90 :
    pcp011_odBoxOk 6
      ⟨13835, 13963, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_91 :
    pcp011_odBoxOk 6
      ⟨13963, 14091, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_92 :
    pcp011_odBoxOk 6
      ⟨14091, 14219, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_93 :
    pcp011_odBoxOk 6
      ⟨14219, 14347, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_94 :
    pcp011_odBoxOk 6
      ⟨14347, 14475, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_95 :
    pcp011_odBoxOk 6
      ⟨14475, 14603, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_96 :
    pcp011_odBoxOk 6
      ⟨14603, 14859, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_97 :
    pcp011_odBoxOk 6
      ⟨14859, 15115, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_98 :
    pcp011_odBoxOk 6
      ⟨15115, 15371, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_99 :
    pcp011_odBoxOk 6
      ⟨15371, 15627, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_100 :
    pcp011_odBoxOk 6
      ⟨15627, 15883, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_101 :
    pcp011_odBoxOk 6
      ⟨15883, 16139, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_102 :
    pcp011_odBoxOk 6
      ⟨16139, 16395, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_103 :
    pcp011_odBoxOk 6
      ⟨16395, 16651, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_104 :
    pcp011_odBoxOk 6
      ⟨16651, 16907, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_105 :
    pcp011_odBoxOk 6
      ⟨16907, 17163, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_106 :
    pcp011_odBoxOk 6
      ⟨17163, 17419, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_107 :
    pcp011_odBoxOk 6
      ⟨17419, 17675, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_108 :
    pcp011_odBoxOk 6
      ⟨17675, 18187, 1024, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_109 :
    pcp011_odBoxOk 6
      ⟨18187, 18699, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_110 :
    pcp011_odBoxOk 6
      ⟨18699, 19211, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_111 :
    pcp011_odBoxOk 6
      ⟨19211, 19723, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_112 :
    pcp011_odBoxOk 6
      ⟨19723, 20235, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_113 :
    pcp011_odBoxOk 6
      ⟨20235, 20747, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_114 :
    pcp011_odBoxOk 6
      ⟨20747, 21259, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_115 :
    pcp011_odBoxOk 6
      ⟨21259, 21771, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_116 :
    pcp011_odBoxOk 6
      ⟨21771, 22283, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_117 :
    pcp011_odBoxOk 6
      ⟨22283, 22795, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_118 :
    pcp011_odBoxOk 6
      ⟨22795, 23307, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_119 :
    pcp011_odBoxOk 6
      ⟨23307, 23819, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_120 :
    pcp011_odBoxOk 6
      ⟨23819, 24331, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_121 :
    pcp011_odBoxOk 6
      ⟨24331, 24843, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_122 :
    pcp011_odBoxOk 6
      ⟨24843, 25867, 1024, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_123 :
    pcp011_odBoxOk 6
      ⟨25867, 26891, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_124 :
    pcp011_odBoxOk 6
      ⟨26891, 27915, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_125 :
    pcp011_odBoxOk 6
      ⟨27915, 28939, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_126 :
    pcp011_odBoxOk 6
      ⟨28939, 29963, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_127 :
    pcp011_odBoxOk 6
      ⟨29963, 30987, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_128 :
    pcp011_odBoxOk 6
      ⟨30987, 32011, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_129 :
    pcp011_odBoxOk 6
      ⟨32011, 33035, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_130 :
    pcp011_odBoxOk 6
      ⟨33035, 34059, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_131 :
    pcp011_odBoxOk 6
      ⟨34059, 35083, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_132 :
    pcp011_odBoxOk 6
      ⟨35083, 36107, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_133 :
    pcp011_odBoxOk 6
      ⟨36107, 37131, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_134 :
    pcp011_odBoxOk 6
      ⟨37131, 38155, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_135 :
    pcp011_odBoxOk 6
      ⟨38155, 39179, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_136 :
    pcp011_odBoxOk 6
      ⟨39179, 40203, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_137 :
    pcp011_odBoxOk 6
      ⟨40203, 42251, 1024, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_138 :
    pcp011_odBoxOk 6
      ⟨42251, 44299, 1024, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_139 :
    pcp011_odBoxOk 6
      ⟨44299, 46347, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_140 :
    pcp011_odBoxOk 6
      ⟨92694, 95499, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od6_s1_141 :
    pcp011_odBoxOk 6
      ⟨95499, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp011_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨8141, 8143, 1024, 47, 13, 1, false⟩, ⟨8143, 8147, 1024, 47, 13, 1, false⟩,
   ⟨8147, 8155, 1024, 41, 13, 1, false⟩, ⟨8155, 8171, 1024, 41, 13, 1, false⟩,
   ⟨8171, 8187, 1024, 41, 12, 1, false⟩, ⟨8187, 8203, 1024, 41, 11, 1, false⟩,
   ⟨8203, 8219, 1024, 40, 11, 1, false⟩, ⟨8219, 8251, 1024, 40, 12, 1, false⟩,
   ⟨8251, 8283, 1024, 40, 11, 1, false⟩, ⟨8283, 8315, 1024, 40, 10, 1, false⟩,
   ⟨8315, 8347, 1024, 40, 10, 1, false⟩, ⟨8347, 8379, 1024, 40, 9, 1, false⟩,
   ⟨8379, 8443, 1024, 40, 11, 1, false⟩, ⟨8443, 8507, 1024, 40, 10, 1, false⟩,
   ⟨8507, 8571, 1024, 40, 9, 1, false⟩, ⟨8571, 8635, 1024, 40, 9, 1, false⟩,
   ⟨8635, 8699, 1024, 40, 9, 1, false⟩, ⟨8699, 8763, 1024, 40, 8, 1, false⟩,
   ⟨8763, 8827, 1024, 40, 8, 1, false⟩, ⟨8827, 8891, 1024, 40, 8, 1, false⟩,
   ⟨8891, 8955, 1024, 40, 8, 1, false⟩, ⟨8955, 9083, 1024, 40, 11, 1, false⟩,
   ⟨9083, 9211, 1024, 40, 9, 1, false⟩, ⟨9211, 9339, 1024, 40, 9, 1, false⟩,
   ⟨9339, 9467, 1024, 39, 8, 1, false⟩, ⟨9467, 9595, 1024, 39, 8, 1, false⟩,
   ⟨9595, 9723, 1024, 39, 8, 1, false⟩, ⟨9723, 9851, 1024, 39, 8, 1, false⟩,
   ⟨9851, 9979, 1024, 39, 8, 1, false⟩, ⟨9979, 10107, 1024, 39, 8, 1, false⟩,
   ⟨10107, 10235, 1024, 39, 7, 1, false⟩, ⟨10235, 10363, 1024, 39, 7, 1, false⟩,
   ⟨10363, 10491, 1024, 38, 7, 1, false⟩, ⟨10491, 10619, 1024, 38, 8, 1, false⟩,
   ⟨10619, 10747, 1024, 38, 8, 1, false⟩, ⟨10747, 10875, 1024, 38, 8, 1, false⟩,
   ⟨10875, 11003, 1024, 38, 8, 1, false⟩, ⟨11003, 11131, 1024, 38, 8, 1, false⟩,
   ⟨11131, 11259, 1024, 38, 9, 1, false⟩, ⟨11259, 11387, 1024, 38, 9, 1, false⟩,
   ⟨11387, 11451, 1024, 37, 7, 1, false⟩, ⟨11451, 11515, 1024, 37, 7, 1, false⟩,
   ⟨11515, 11579, 1024, 37, 7, 1, false⟩, ⟨11579, 11643, 1024, 37, 7, 1, false⟩,
   ⟨11643, 11707, 1024, 37, 7, 1, false⟩, ⟨11707, 11771, 1024, 37, 7, 1, false⟩,
   ⟨11771, 11835, 1024, 37, 8, 1, false⟩, ⟨11835, 11899, 1024, 37, 8, 1, false⟩,
   ⟨11899, 11963, 1024, 37, 8, 1, false⟩, ⟨11963, 12027, 1024, 37, 9, 1, false⟩,
   ⟨12027, 12091, 1024, 37, 9, 1, false⟩, ⟨12091, 12155, 1024, 37, 10, 1, false⟩,
   ⟨12155, 12187, 1024, 37, 8, 1, false⟩, ⟨12187, 12219, 1024, 37, 9, 1, false⟩,
   ⟨12219, 12251, 1024, 37, 9, 1, false⟩, ⟨12251, 12283, 1024, 37, 9, 1, false⟩,
   ⟨12283, 12315, 1024, 37, 9, 1, false⟩, ⟨12315, 12347, 1024, 36, 9, 1, false⟩,
   ⟨12347, 12379, 1024, 36, 10, 1, false⟩, ⟨12379, 12411, 1024, 36, 11, 1, false⟩]
def pcp011_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨12411, 12427, 1024, 36, 9, 1, false⟩, ⟨12427, 12443, 1024, 36, 10, 1, false⟩,
   ⟨12443, 12459, 1024, 36, 10, 1, false⟩, ⟨12459, 12475, 1024, 36, 10, 1, false⟩,
   ⟨12475, 12491, 1024, 36, 10, 1, false⟩, ⟨12491, 12507, 1024, 36, 10, 1, false⟩,
   ⟨12507, 12523, 1024, 36, 10, 1, false⟩, ⟨12523, 12539, 1024, 36, 10, 1, false⟩,
   ⟨12539, 12555, 1024, 36, 10, 1, false⟩, ⟨12555, 12571, 1024, 36, 10, 1, false⟩,
   ⟨12571, 12587, 1024, 36, 9, 1, false⟩, ⟨12587, 12619, 1024, 36, 12, 1, false⟩,
   ⟨12619, 12651, 1024, 36, 10, 1, false⟩, ⟨12651, 12683, 1024, 36, 9, 1, false⟩,
   ⟨12683, 12715, 1024, 36, 9, 1, false⟩, ⟨12715, 12747, 1024, 36, 9, 1, false⟩,
   ⟨12747, 12779, 1024, 36, 9, 1, false⟩, ⟨12779, 12811, 1024, 36, 8, 1, false⟩,
   ⟨12811, 12875, 1024, 36, 11, 1, false⟩, ⟨12875, 12939, 1024, 36, 9, 1, false⟩,
   ⟨12939, 13003, 1024, 36, 8, 1, false⟩, ⟨13003, 13067, 1024, 36, 8, 1, false⟩,
   ⟨13067, 13131, 1024, 36, 7, 1, false⟩, ⟨13131, 13195, 1024, 36, 7, 1, false⟩,
   ⟨13195, 13259, 1024, 36, 7, 1, false⟩, ⟨13259, 13323, 1024, 36, 7, 1, false⟩,
   ⟨13323, 13451, 1024, 35, 11, 1, false⟩, ⟨13451, 13579, 1024, 35, 8, 1, false⟩,
   ⟨13579, 13707, 1024, 35, 7, 1, false⟩, ⟨13707, 13835, 1024, 35, 7, 1, false⟩,
   ⟨13835, 13963, 1024, 35, 7, 1, false⟩, ⟨13963, 14091, 1024, 35, 7, 1, false⟩,
   ⟨14091, 14219, 1024, 35, 6, 1, false⟩, ⟨14219, 14347, 1024, 35, 6, 1, false⟩,
   ⟨14347, 14475, 1024, 34, 6, 1, false⟩, ⟨14475, 14603, 1024, 34, 6, 1, false⟩,
   ⟨14603, 14859, 1024, 34, 9, 1, false⟩, ⟨14859, 15115, 1024, 34, 7, 1, false⟩,
   ⟨15115, 15371, 1024, 34, 7, 1, false⟩, ⟨15371, 15627, 1024, 33, 6, 1, false⟩,
   ⟨15627, 15883, 1024, 33, 6, 1, false⟩, ⟨15883, 16139, 1024, 33, 6, 1, false⟩,
   ⟨16139, 16395, 1024, 33, 5, 1, false⟩, ⟨16395, 16651, 1024, 32, 5, 1, false⟩,
   ⟨16651, 16907, 1024, 32, 5, 1, false⟩, ⟨16907, 17163, 1024, 32, 5, 1, false⟩,
   ⟨17163, 17419, 1024, 32, 7, 0, false⟩, ⟨17419, 17675, 1024, 31, 6, 0, false⟩,
   ⟨17675, 18187, 1024, 31, 8, 1, false⟩, ⟨18187, 18699, 1024, 31, 6, 1, false⟩,
   ⟨18699, 19211, 1024, 30, 6, 1, false⟩, ⟨19211, 19723, 1024, 30, 6, 0, false⟩,
   ⟨19723, 20235, 1024, 29, 6, 0, false⟩, ⟨20235, 20747, 1024, 29, 5, 0, false⟩,
   ⟨20747, 21259, 1024, 28, 5, 0, false⟩, ⟨21259, 21771, 1024, 28, 5, 0, false⟩,
   ⟨21771, 22283, 1024, 27, 5, 0, false⟩, ⟨22283, 22795, 1024, 27, 5, 0, false⟩,
   ⟨22795, 23307, 1024, 26, 5, 0, false⟩, ⟨23307, 23819, 1024, 26, 5, 0, false⟩]
def pcp011_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨23819, 24331, 1024, 25, 5, 0, false⟩, ⟨24331, 24843, 1024, 25, 4, 0, false⟩,
   ⟨24843, 25867, 1024, 24, 7, 1, false⟩, ⟨25867, 26891, 1024, 23, 6, 0, false⟩,
   ⟨26891, 27915, 1024, 22, 6, 0, false⟩, ⟨27915, 28939, 1024, 21, 5, 0, false⟩,
   ⟨28939, 29963, 1024, 20, 5, 0, false⟩, ⟨29963, 30987, 1024, 19, 5, 0, false⟩,
   ⟨30987, 32011, 1024, 18, 5, 0, false⟩, ⟨32011, 33035, 1024, 17, 5, 0, false⟩,
   ⟨33035, 34059, 1024, 16, 5, 0, false⟩, ⟨34059, 35083, 1024, 15, 5, 0, false⟩,
   ⟨35083, 36107, 1024, 14, 4, 0, false⟩, ⟨36107, 37131, 1024, 13, 4, 0, false⟩,
   ⟨37131, 38155, 1024, 12, 4, 0, false⟩, ⟨38155, 39179, 1024, 11, 4, 0, false⟩,
   ⟨39179, 40203, 1024, 10, 4, 0, false⟩, ⟨40203, 42251, 1024, 9, 7, 1, false⟩,
   ⟨42251, 44299, 1024, 7, 6, 0, false⟩, ⟨44299, 46347, 1024, 5, 5, 0, false⟩,
   ⟨92694, 95499, 2048, 3, 3, 0, false⟩, ⟨95499, 98304, 2048, 2, 2, 0, false⟩]
def pcp011_od6_s1_boxes : List OddFastBox :=
  pcp011_od6_s1_boxes_c0 ++ pcp011_od6_s1_boxes_c1 ++ pcp011_od6_s1_boxes_c2
private theorem pcp011_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 6 48 1 98304 2048
      12411 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 6 48 1 98304 2048
      8141 1024 (pcp011_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_59 <|
  hr
private theorem pcp011_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 6 48 1 98304 2048
      23819 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 6 48 1 98304 2048
      12411 1024 (pcp011_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_119 <|
  hr
private theorem pcp011_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 6 48 1 98304 2048
      23819 1024 pcp011_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od6_s1_141 <|
  checkOddSegFast_nil (by decide)
theorem pcp011_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 6 48 1 98304 2048
      8141 1024 pcp011_od6_s1_boxes = true :=
  pcp011_od6_s1_ok_s0 <|
  pcp011_od6_s1_ok_s1 <|
  pcp011_od6_s1_ok_last

theorem pcp011_od6_s1 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 6
        8141 1024 98304 2048) :=
  pcp011_oddSeg 6 8141 1024 (by decide) 98304 2048 (by decide)
    pcp011_od6_s1_boxes rfl pcp011_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
