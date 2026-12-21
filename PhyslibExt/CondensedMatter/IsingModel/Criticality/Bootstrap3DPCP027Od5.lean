/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP027Core

/-!
# Parent Odd Continuum Chunk 5 for `[1027/2000,103/200]x[2199/1600,69/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp027_od5_s0_0 :
    pcp027_odBoxOk 5
      ⟨96, 97, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_1 :
    pcp027_odBoxOk 5
      ⟨194, 195, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_2 :
    pcp027_odBoxOk 5
      ⟨195, 196, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_3 :
    pcp027_odBoxOk 5
      ⟨196, 197, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_4 :
    pcp027_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_5 :
    pcp027_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_6 :
    pcp027_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_7 :
    pcp027_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_8 :
    pcp027_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_9 :
    pcp027_odBoxOk 5
      ⟨202, 203, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_10 :
    pcp027_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_11 :
    pcp027_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_12 :
    pcp027_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_13 :
    pcp027_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_14 :
    pcp027_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_15 :
    pcp027_odBoxOk 5
      ⟨411, 412, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_16 :
    pcp027_odBoxOk 5
      ⟨824, 825, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_17 :
    pcp027_odBoxOk 5
      ⟨825, 826, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_18 :
    pcp027_odBoxOk 5
      ⟨826, 827, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_19 :
    pcp027_odBoxOk 5
      ⟨1654, 1655, 256, 48, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od5_s0_20 :
    pcp027_odBoxOk 5
      ⟨6620, 6621, 1024, 48, 15, 5, true⟩ = true := by
  decide +kernel
def pcp027_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 12, 1, true⟩, ⟨194, 195, 32, 42, 10, 1, true⟩,
   ⟨195, 196, 32, 42, 11, 1, true⟩, ⟨196, 197, 32, 42, 11, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 11, 1, true⟩,
   ⟨199, 200, 32, 42, 11, 1, true⟩, ⟨200, 201, 32, 42, 12, 1, true⟩,
   ⟨201, 202, 32, 42, 12, 1, true⟩, ⟨202, 203, 32, 42, 13, 1, true⟩,
   ⟨406, 407, 64, 42, 12, 1, true⟩, ⟨407, 408, 64, 42, 12, 1, true⟩,
   ⟨408, 409, 64, 42, 12, 1, true⟩, ⟨409, 410, 64, 42, 12, 1, true⟩,
   ⟨410, 411, 64, 42, 13, 1, true⟩, ⟨411, 412, 64, 42, 15, 1, true⟩,
   ⟨824, 825, 128, 42, 14, 1, true⟩, ⟨825, 826, 128, 42, 16, 1, true⟩,
   ⟨826, 827, 128, 42, 14, 4, true⟩, ⟨1654, 1655, 256, 48, 16, 4, true⟩,
   ⟨6620, 6621, 1024, 48, 15, 5, true⟩]
theorem pcp027_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 5 48 1 6621 1024 96 16 pcp027_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od5_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 5
        96 16 6621 1024) :=
  pcp027_oddSeg 5 96 16 (by decide) 6621 1024 (by decide)
    pcp027_od5_s0_boxes rfl pcp027_od5_s0_ok

theorem pcp027_od5_s1_0 :
    pcp027_odBoxOk 5
      ⟨7085, 7087, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_1 :
    pcp027_odBoxOk 5
      ⟨7087, 7091, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_2 :
    pcp027_odBoxOk 5
      ⟨7091, 7099, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_3 :
    pcp027_odBoxOk 5
      ⟨7099, 7115, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_4 :
    pcp027_odBoxOk 5
      ⟨7115, 7131, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_5 :
    pcp027_odBoxOk 5
      ⟨7131, 7147, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_6 :
    pcp027_odBoxOk 5
      ⟨7147, 7163, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_7 :
    pcp027_odBoxOk 5
      ⟨7163, 7179, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_8 :
    pcp027_odBoxOk 5
      ⟨7179, 7195, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_9 :
    pcp027_odBoxOk 5
      ⟨7195, 7227, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_10 :
    pcp027_odBoxOk 5
      ⟨7227, 7259, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_11 :
    pcp027_odBoxOk 5
      ⟨7259, 7291, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_12 :
    pcp027_odBoxOk 5
      ⟨7291, 7323, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_13 :
    pcp027_odBoxOk 5
      ⟨7323, 7355, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_14 :
    pcp027_odBoxOk 5
      ⟨7355, 7387, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_15 :
    pcp027_odBoxOk 5
      ⟨7387, 7419, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_16 :
    pcp027_odBoxOk 5
      ⟨7419, 7451, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_17 :
    pcp027_odBoxOk 5
      ⟨7451, 7483, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_18 :
    pcp027_odBoxOk 5
      ⟨7483, 7515, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_19 :
    pcp027_odBoxOk 5
      ⟨7515, 7547, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_20 :
    pcp027_odBoxOk 5
      ⟨7547, 7611, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_21 :
    pcp027_odBoxOk 5
      ⟨7611, 7675, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_22 :
    pcp027_odBoxOk 5
      ⟨7675, 7739, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_23 :
    pcp027_odBoxOk 5
      ⟨7739, 7803, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_24 :
    pcp027_odBoxOk 5
      ⟨7803, 7867, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_25 :
    pcp027_odBoxOk 5
      ⟨7867, 7931, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_26 :
    pcp027_odBoxOk 5
      ⟨7931, 7995, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_27 :
    pcp027_odBoxOk 5
      ⟨7995, 8059, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_28 :
    pcp027_odBoxOk 5
      ⟨8059, 8123, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_29 :
    pcp027_odBoxOk 5
      ⟨8123, 8187, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_30 :
    pcp027_odBoxOk 5
      ⟨8187, 8251, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_31 :
    pcp027_odBoxOk 5
      ⟨8251, 8315, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_32 :
    pcp027_odBoxOk 5
      ⟨8315, 8379, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_33 :
    pcp027_odBoxOk 5
      ⟨8379, 8507, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_34 :
    pcp027_odBoxOk 5
      ⟨8507, 8635, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_35 :
    pcp027_odBoxOk 5
      ⟨8635, 8763, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_36 :
    pcp027_odBoxOk 5
      ⟨8763, 8891, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_37 :
    pcp027_odBoxOk 5
      ⟨8891, 9019, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_38 :
    pcp027_odBoxOk 5
      ⟨9019, 9147, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_39 :
    pcp027_odBoxOk 5
      ⟨9147, 9275, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_40 :
    pcp027_odBoxOk 5
      ⟨9275, 9403, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_41 :
    pcp027_odBoxOk 5
      ⟨9403, 9531, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_42 :
    pcp027_odBoxOk 5
      ⟨9531, 9659, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_43 :
    pcp027_odBoxOk 5
      ⟨9659, 9787, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_44 :
    pcp027_odBoxOk 5
      ⟨9787, 10043, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_45 :
    pcp027_odBoxOk 5
      ⟨10043, 10299, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_46 :
    pcp027_odBoxOk 5
      ⟨10299, 10555, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_47 :
    pcp027_odBoxOk 5
      ⟨10555, 10811, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_48 :
    pcp027_odBoxOk 5
      ⟨10811, 11067, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_49 :
    pcp027_odBoxOk 5
      ⟨11067, 11323, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_50 :
    pcp027_odBoxOk 5
      ⟨11323, 11579, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_51 :
    pcp027_odBoxOk 5
      ⟨11579, 11835, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_52 :
    pcp027_odBoxOk 5
      ⟨11835, 12091, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_53 :
    pcp027_odBoxOk 5
      ⟨12091, 12347, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_54 :
    pcp027_odBoxOk 5
      ⟨12347, 12603, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_55 :
    pcp027_odBoxOk 5
      ⟨12603, 13115, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_56 :
    pcp027_odBoxOk 5
      ⟨13115, 13627, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_57 :
    pcp027_odBoxOk 5
      ⟨13627, 14139, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_58 :
    pcp027_odBoxOk 5
      ⟨14139, 14651, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_59 :
    pcp027_odBoxOk 5
      ⟨14651, 15163, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_60 :
    pcp027_odBoxOk 5
      ⟨15163, 15675, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_61 :
    pcp027_odBoxOk 5
      ⟨15675, 16187, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_62 :
    pcp027_odBoxOk 5
      ⟨16187, 16699, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_63 :
    pcp027_odBoxOk 5
      ⟨16699, 17211, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_64 :
    pcp027_odBoxOk 5
      ⟨17211, 17723, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_65 :
    pcp027_odBoxOk 5
      ⟨17723, 18235, 1024, 31, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_66 :
    pcp027_odBoxOk 5
      ⟨18235, 19259, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_67 :
    pcp027_odBoxOk 5
      ⟨19259, 20283, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_68 :
    pcp027_odBoxOk 5
      ⟨20283, 21307, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_69 :
    pcp027_odBoxOk 5
      ⟨21307, 22331, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_70 :
    pcp027_odBoxOk 5
      ⟨22331, 23355, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_71 :
    pcp027_odBoxOk 5
      ⟨23355, 24379, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_72 :
    pcp027_odBoxOk 5
      ⟨24379, 25403, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_73 :
    pcp027_odBoxOk 5
      ⟨25403, 26427, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_74 :
    pcp027_odBoxOk 5
      ⟨26427, 27451, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_75 :
    pcp027_odBoxOk 5
      ⟨27451, 28475, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_76 :
    pcp027_odBoxOk 5
      ⟨28475, 30523, 1024, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_77 :
    pcp027_odBoxOk 5
      ⟨30523, 32571, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_78 :
    pcp027_odBoxOk 5
      ⟨32571, 34619, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_79 :
    pcp027_odBoxOk 5
      ⟨34619, 36667, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_80 :
    pcp027_odBoxOk 5
      ⟨36667, 38715, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_81 :
    pcp027_odBoxOk 5
      ⟨38715, 40763, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_82 :
    pcp027_odBoxOk 5
      ⟨40763, 42811, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_83 :
    pcp027_odBoxOk 5
      ⟨42811, 44859, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_84 :
    pcp027_odBoxOk 5
      ⟨44859, 46907, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od5_s1_85 :
    pcp027_odBoxOk 5
      ⟨46907, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp027_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7085, 7087, 1024, 48, 13, 1, false⟩, ⟨7087, 7091, 1024, 48, 13, 1, false⟩,
   ⟨7091, 7099, 1024, 42, 13, 1, false⟩, ⟨7099, 7115, 1024, 42, 14, 1, false⟩,
   ⟨7115, 7131, 1024, 42, 13, 1, false⟩, ⟨7131, 7147, 1024, 42, 12, 1, false⟩,
   ⟨7147, 7163, 1024, 42, 12, 1, false⟩, ⟨7163, 7179, 1024, 42, 11, 1, false⟩,
   ⟨7179, 7195, 1024, 41, 11, 1, false⟩, ⟨7195, 7227, 1024, 41, 14, 1, false⟩,
   ⟨7227, 7259, 1024, 41, 12, 1, false⟩, ⟨7259, 7291, 1024, 41, 11, 1, false⟩,
   ⟨7291, 7323, 1024, 41, 11, 1, false⟩, ⟨7323, 7355, 1024, 41, 11, 1, false⟩,
   ⟨7355, 7387, 1024, 41, 10, 1, false⟩, ⟨7387, 7419, 1024, 41, 10, 1, false⟩,
   ⟨7419, 7451, 1024, 41, 10, 1, false⟩, ⟨7451, 7483, 1024, 41, 10, 1, false⟩,
   ⟨7483, 7515, 1024, 41, 10, 1, false⟩, ⟨7515, 7547, 1024, 41, 9, 1, false⟩,
   ⟨7547, 7611, 1024, 41, 14, 1, false⟩, ⟨7611, 7675, 1024, 41, 11, 1, false⟩,
   ⟨7675, 7739, 1024, 41, 10, 1, false⟩, ⟨7739, 7803, 1024, 41, 10, 1, false⟩,
   ⟨7803, 7867, 1024, 41, 9, 1, false⟩, ⟨7867, 7931, 1024, 41, 9, 1, false⟩,
   ⟨7931, 7995, 1024, 41, 9, 1, false⟩, ⟨7995, 8059, 1024, 41, 8, 1, false⟩,
   ⟨8059, 8123, 1024, 41, 8, 1, false⟩, ⟨8123, 8187, 1024, 41, 8, 1, false⟩,
   ⟨8187, 8251, 1024, 41, 8, 1, false⟩, ⟨8251, 8315, 1024, 40, 8, 1, false⟩,
   ⟨8315, 8379, 1024, 40, 8, 1, false⟩, ⟨8379, 8507, 1024, 40, 10, 1, false⟩,
   ⟨8507, 8635, 1024, 40, 9, 1, false⟩, ⟨8635, 8763, 1024, 40, 8, 1, false⟩,
   ⟨8763, 8891, 1024, 40, 8, 1, false⟩, ⟨8891, 9019, 1024, 40, 7, 1, false⟩,
   ⟨9019, 9147, 1024, 40, 7, 1, false⟩, ⟨9147, 9275, 1024, 40, 7, 1, false⟩,
   ⟨9275, 9403, 1024, 39, 7, 1, false⟩, ⟨9403, 9531, 1024, 39, 6, 1, false⟩,
   ⟨9531, 9659, 1024, 39, 6, 1, false⟩, ⟨9659, 9787, 1024, 39, 6, 1, false⟩,
   ⟨9787, 10043, 1024, 39, 9, 1, false⟩, ⟨10043, 10299, 1024, 39, 7, 1, false⟩,
   ⟨10299, 10555, 1024, 38, 7, 1, false⟩, ⟨10555, 10811, 1024, 38, 6, 1, false⟩,
   ⟨10811, 11067, 1024, 38, 6, 1, false⟩, ⟨11067, 11323, 1024, 38, 6, 1, false⟩,
   ⟨11323, 11579, 1024, 37, 6, 1, false⟩, ⟨11579, 11835, 1024, 37, 5, 1, false⟩,
   ⟨11835, 12091, 1024, 37, 5, 1, false⟩, ⟨12091, 12347, 1024, 37, 5, 1, false⟩,
   ⟨12347, 12603, 1024, 36, 5, 1, false⟩, ⟨12603, 13115, 1024, 36, 8, 1, false⟩,
   ⟨13115, 13627, 1024, 36, 6, 1, false⟩, ⟨13627, 14139, 1024, 35, 6, 1, false⟩,
   ⟨14139, 14651, 1024, 35, 6, 1, false⟩, ⟨14651, 15163, 1024, 34, 7, 0, false⟩]
def pcp027_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨15163, 15675, 1024, 34, 6, 0, false⟩, ⟨15675, 16187, 1024, 33, 5, 0, false⟩,
   ⟨16187, 16699, 1024, 33, 5, 0, false⟩, ⟨16699, 17211, 1024, 32, 5, 0, false⟩,
   ⟨17211, 17723, 1024, 32, 5, 0, false⟩, ⟨17723, 18235, 1024, 31, 4, 0, false⟩,
   ⟨18235, 19259, 1024, 31, 6, 1, false⟩, ⟨19259, 20283, 1024, 30, 6, 0, false⟩,
   ⟨20283, 21307, 1024, 29, 6, 0, false⟩, ⟨21307, 22331, 1024, 28, 5, 0, false⟩,
   ⟨22331, 23355, 1024, 27, 5, 0, false⟩, ⟨23355, 24379, 1024, 26, 5, 0, false⟩,
   ⟨24379, 25403, 1024, 25, 5, 0, false⟩, ⟨25403, 26427, 1024, 24, 4, 0, false⟩,
   ⟨26427, 27451, 1024, 23, 4, 0, false⟩, ⟨27451, 28475, 1024, 22, 4, 0, false⟩,
   ⟨28475, 30523, 1024, 21, 7, 0, false⟩, ⟨30523, 32571, 1024, 19, 6, 0, false⟩,
   ⟨32571, 34619, 1024, 17, 5, 0, false⟩, ⟨34619, 36667, 1024, 15, 5, 0, false⟩,
   ⟨36667, 38715, 1024, 13, 5, 0, false⟩, ⟨38715, 40763, 1024, 11, 5, 0, false⟩,
   ⟨40763, 42811, 1024, 9, 4, 0, false⟩, ⟨42811, 44859, 1024, 7, 4, 0, false⟩,
   ⟨44859, 46907, 1024, 5, 4, 0, false⟩, ⟨46907, 49152, 1024, 3, 3, 0, false⟩]
def pcp027_od5_s1_boxes : List OddFastBox :=
  pcp027_od5_s1_boxes_c0 ++ pcp027_od5_s1_boxes_c1
private theorem pcp027_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 5 48 1 49152 1024
      15163 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 5 48 1 49152 1024
      7085 1024 (pcp027_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_59 <|
  hr
private theorem pcp027_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 5 48 1 49152 1024
      15163 1024 pcp027_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od5_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp027_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 5 48 1 49152 1024
      7085 1024 pcp027_od5_s1_boxes = true :=
  pcp027_od5_s1_ok_s0 <|
  pcp027_od5_s1_ok_last

theorem pcp027_od5_s1 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 5
        7085 1024 49152 1024) :=
  pcp027_oddSeg 5 7085 1024 (by decide) 49152 1024 (by decide)
    pcp027_od5_s1_boxes rfl pcp027_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
