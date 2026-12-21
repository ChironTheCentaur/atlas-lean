/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP014Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp014_od4_s0_0 :
    pcp014_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_1 :
    pcp014_odBoxOk 4
      ⟨81, 82, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_2 :
    pcp014_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_3 :
    pcp014_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_4 :
    pcp014_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_5 :
    pcp014_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_6 :
    pcp014_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_7 :
    pcp014_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_8 :
    pcp014_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_9 :
    pcp014_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_10 :
    pcp014_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_11 :
    pcp014_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_12 :
    pcp014_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_13 :
    pcp014_odBoxOk 4
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_14 :
    pcp014_odBoxOk 4
      ⟨364, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_15 :
    pcp014_odBoxOk 4
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_16 :
    pcp014_odBoxOk 4
      ⟨732, 733, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_17 :
    pcp014_odBoxOk 4
      ⟨1466, 1467, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_18 :
    pcp014_odBoxOk 4
      ⟨1467, 1468, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s0_19 :
    pcp014_odBoxOk 4
      ⟨5872, 5873, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
def pcp014_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 11, 4, true⟩, ⟨81, 82, 16, 43, 11, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 10, 1, false⟩,
   ⟨177, 178, 32, 43, 10, 1, false⟩, ⟨178, 179, 32, 43, 10, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 11, 1, false⟩,
   ⟨181, 182, 32, 43, 12, 1, false⟩, ⟨364, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 366, 64, 43, 12, 1, false⟩, ⟨732, 733, 128, 43, 12, 1, false⟩,
   ⟨1466, 1467, 256, 49, 13, 1, false⟩, ⟨1467, 1468, 256, 49, 14, 1, false⟩,
   ⟨5872, 5873, 1024, 49, 16, 1, false⟩]
theorem pcp014_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 4 48 1 5873 1024 80 16 pcp014_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od4_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 4
        80 16 5873 1024) :=
  pcp014_oddSeg 4 80 16 (by decide) 5873 1024 (by decide)
    pcp014_od4_s0_boxes rfl pcp014_od4_s0_ok

theorem pcp014_od4_s1_0 :
    pcp014_odBoxOk 4
      ⟨6529, 6531, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_1 :
    pcp014_odBoxOk 4
      ⟨6531, 6535, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_2 :
    pcp014_odBoxOk 4
      ⟨6535, 6543, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_3 :
    pcp014_odBoxOk 4
      ⟨6543, 6559, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_4 :
    pcp014_odBoxOk 4
      ⟨6559, 6575, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_5 :
    pcp014_odBoxOk 4
      ⟨6575, 6607, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_6 :
    pcp014_odBoxOk 4
      ⟨6607, 6639, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_7 :
    pcp014_odBoxOk 4
      ⟨6639, 6671, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_8 :
    pcp014_odBoxOk 4
      ⟨6671, 6703, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_9 :
    pcp014_odBoxOk 4
      ⟨6703, 6735, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_10 :
    pcp014_odBoxOk 4
      ⟨6735, 6767, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_11 :
    pcp014_odBoxOk 4
      ⟨6767, 6799, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_12 :
    pcp014_odBoxOk 4
      ⟨6799, 6863, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_13 :
    pcp014_odBoxOk 4
      ⟨6863, 6927, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_14 :
    pcp014_odBoxOk 4
      ⟨6927, 6991, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_15 :
    pcp014_odBoxOk 4
      ⟨6991, 7055, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_16 :
    pcp014_odBoxOk 4
      ⟨7055, 7119, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_17 :
    pcp014_odBoxOk 4
      ⟨7119, 7183, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_18 :
    pcp014_odBoxOk 4
      ⟨7183, 7247, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_19 :
    pcp014_odBoxOk 4
      ⟨7247, 7311, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_20 :
    pcp014_odBoxOk 4
      ⟨7311, 7375, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_21 :
    pcp014_odBoxOk 4
      ⟨7375, 7439, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_22 :
    pcp014_odBoxOk 4
      ⟨7439, 7503, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_23 :
    pcp014_odBoxOk 4
      ⟨7503, 7567, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_24 :
    pcp014_odBoxOk 4
      ⟨7567, 7631, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_25 :
    pcp014_odBoxOk 4
      ⟨7631, 7695, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_26 :
    pcp014_odBoxOk 4
      ⟨7695, 7759, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_27 :
    pcp014_odBoxOk 4
      ⟨7759, 7823, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_28 :
    pcp014_odBoxOk 4
      ⟨7823, 7887, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_29 :
    pcp014_odBoxOk 4
      ⟨7887, 7951, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_30 :
    pcp014_odBoxOk 4
      ⟨7951, 8015, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_31 :
    pcp014_odBoxOk 4
      ⟨8015, 8079, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_32 :
    pcp014_odBoxOk 4
      ⟨8079, 8207, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_33 :
    pcp014_odBoxOk 4
      ⟨8207, 8335, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_34 :
    pcp014_odBoxOk 4
      ⟨8335, 8463, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_35 :
    pcp014_odBoxOk 4
      ⟨8463, 8591, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_36 :
    pcp014_odBoxOk 4
      ⟨8591, 8719, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_37 :
    pcp014_odBoxOk 4
      ⟨8719, 8847, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_38 :
    pcp014_odBoxOk 4
      ⟨8847, 8975, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_39 :
    pcp014_odBoxOk 4
      ⟨8975, 9103, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_40 :
    pcp014_odBoxOk 4
      ⟨9103, 9231, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_41 :
    pcp014_odBoxOk 4
      ⟨9231, 9359, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_42 :
    pcp014_odBoxOk 4
      ⟨9359, 9487, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_43 :
    pcp014_odBoxOk 4
      ⟨9487, 9615, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_44 :
    pcp014_odBoxOk 4
      ⟨9615, 9743, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_45 :
    pcp014_odBoxOk 4
      ⟨9743, 9871, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_46 :
    pcp014_odBoxOk 4
      ⟨9871, 9999, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_47 :
    pcp014_odBoxOk 4
      ⟨9999, 10127, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_48 :
    pcp014_odBoxOk 4
      ⟨10127, 10255, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_49 :
    pcp014_odBoxOk 4
      ⟨10255, 10383, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_50 :
    pcp014_odBoxOk 4
      ⟨10383, 10511, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_51 :
    pcp014_odBoxOk 4
      ⟨10511, 10639, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_52 :
    pcp014_odBoxOk 4
      ⟨10639, 10767, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_53 :
    pcp014_odBoxOk 4
      ⟨10767, 10895, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_54 :
    pcp014_odBoxOk 4
      ⟨10895, 11023, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_55 :
    pcp014_odBoxOk 4
      ⟨11023, 11151, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_56 :
    pcp014_odBoxOk 4
      ⟨11151, 11279, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_57 :
    pcp014_odBoxOk 4
      ⟨11279, 11407, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_58 :
    pcp014_odBoxOk 4
      ⟨11407, 11535, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_59 :
    pcp014_odBoxOk 4
      ⟨11535, 11663, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_60 :
    pcp014_odBoxOk 4
      ⟨11663, 11791, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_61 :
    pcp014_odBoxOk 4
      ⟨11791, 11919, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_62 :
    pcp014_odBoxOk 4
      ⟨11919, 12047, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_63 :
    pcp014_odBoxOk 4
      ⟨12047, 12175, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_64 :
    pcp014_odBoxOk 4
      ⟨12175, 12303, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_65 :
    pcp014_odBoxOk 4
      ⟨12303, 12431, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_66 :
    pcp014_odBoxOk 4
      ⟨12431, 12559, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_67 :
    pcp014_odBoxOk 4
      ⟨12559, 12687, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_68 :
    pcp014_odBoxOk 4
      ⟨12687, 12815, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_69 :
    pcp014_odBoxOk 4
      ⟨12815, 13071, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_70 :
    pcp014_odBoxOk 4
      ⟨13071, 13327, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_71 :
    pcp014_odBoxOk 4
      ⟨13327, 13583, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_72 :
    pcp014_odBoxOk 4
      ⟨13583, 13839, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_73 :
    pcp014_odBoxOk 4
      ⟨13839, 14095, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_74 :
    pcp014_odBoxOk 4
      ⟨14095, 14351, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_75 :
    pcp014_odBoxOk 4
      ⟨14351, 14607, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_76 :
    pcp014_odBoxOk 4
      ⟨14607, 14863, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_77 :
    pcp014_odBoxOk 4
      ⟨14863, 15119, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_78 :
    pcp014_odBoxOk 4
      ⟨15119, 15375, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_79 :
    pcp014_odBoxOk 4
      ⟨15375, 15631, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_80 :
    pcp014_odBoxOk 4
      ⟨15631, 15887, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_81 :
    pcp014_odBoxOk 4
      ⟨15887, 16143, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_82 :
    pcp014_odBoxOk 4
      ⟨16143, 16399, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_83 :
    pcp014_odBoxOk 4
      ⟨16399, 16655, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_84 :
    pcp014_odBoxOk 4
      ⟨16655, 16911, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_85 :
    pcp014_odBoxOk 4
      ⟨16911, 17167, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_86 :
    pcp014_odBoxOk 4
      ⟨17167, 17679, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_87 :
    pcp014_odBoxOk 4
      ⟨17679, 18191, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_88 :
    pcp014_odBoxOk 4
      ⟨18191, 18703, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_89 :
    pcp014_odBoxOk 4
      ⟨18703, 19215, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_90 :
    pcp014_odBoxOk 4
      ⟨19215, 19727, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_91 :
    pcp014_odBoxOk 4
      ⟨19727, 20239, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_92 :
    pcp014_odBoxOk 4
      ⟨20239, 20751, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_93 :
    pcp014_odBoxOk 4
      ⟨20751, 21263, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_94 :
    pcp014_odBoxOk 4
      ⟨21263, 21775, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_95 :
    pcp014_odBoxOk 4
      ⟨21775, 22287, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_96 :
    pcp014_odBoxOk 4
      ⟨22287, 22799, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_97 :
    pcp014_odBoxOk 4
      ⟨22799, 23311, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_98 :
    pcp014_odBoxOk 4
      ⟨23311, 23823, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_99 :
    pcp014_odBoxOk 4
      ⟨23823, 24335, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_100 :
    pcp014_odBoxOk 4
      ⟨24335, 24847, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_101 :
    pcp014_odBoxOk 4
      ⟨24847, 25871, 1024, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_102 :
    pcp014_odBoxOk 4
      ⟨25871, 26895, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_103 :
    pcp014_odBoxOk 4
      ⟨26895, 27919, 1024, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_104 :
    pcp014_odBoxOk 4
      ⟨27919, 28943, 1024, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_105 :
    pcp014_odBoxOk 4
      ⟨28943, 29967, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_106 :
    pcp014_odBoxOk 4
      ⟨29967, 30991, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_107 :
    pcp014_odBoxOk 4
      ⟨30991, 32015, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_108 :
    pcp014_odBoxOk 4
      ⟨32015, 33039, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_109 :
    pcp014_odBoxOk 4
      ⟨33039, 34063, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_110 :
    pcp014_odBoxOk 4
      ⟨34063, 35087, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_111 :
    pcp014_odBoxOk 4
      ⟨35087, 36111, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_112 :
    pcp014_odBoxOk 4
      ⟨36111, 37135, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_113 :
    pcp014_odBoxOk 4
      ⟨37135, 38159, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_114 :
    pcp014_odBoxOk 4
      ⟨38159, 39183, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_115 :
    pcp014_odBoxOk 4
      ⟨39183, 40207, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_116 :
    pcp014_odBoxOk 4
      ⟨40207, 42255, 1024, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_117 :
    pcp014_odBoxOk 4
      ⟨42255, 44303, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_118 :
    pcp014_odBoxOk 4
      ⟨44303, 46351, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_119 :
    pcp014_odBoxOk 4
      ⟨92702, 95503, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od4_s1_120 :
    pcp014_odBoxOk 4
      ⟨95503, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp014_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6529, 6531, 1024, 48, 14, 1, false⟩, ⟨6531, 6535, 1024, 48, 13, 1, false⟩,
   ⟨6535, 6543, 1024, 42, 12, 1, false⟩, ⟨6543, 6559, 1024, 42, 12, 1, false⟩,
   ⟨6559, 6575, 1024, 42, 11, 1, false⟩, ⟨6575, 6607, 1024, 42, 12, 1, false⟩,
   ⟨6607, 6639, 1024, 42, 11, 1, false⟩, ⟨6639, 6671, 1024, 42, 10, 1, false⟩,
   ⟨6671, 6703, 1024, 42, 9, 1, false⟩, ⟨6703, 6735, 1024, 42, 9, 1, false⟩,
   ⟨6735, 6767, 1024, 42, 9, 1, false⟩, ⟨6767, 6799, 1024, 42, 9, 1, false⟩,
   ⟨6799, 6863, 1024, 42, 11, 1, false⟩, ⟨6863, 6927, 1024, 42, 10, 1, false⟩,
   ⟨6927, 6991, 1024, 42, 9, 1, false⟩, ⟨6991, 7055, 1024, 42, 9, 1, false⟩,
   ⟨7055, 7119, 1024, 42, 9, 1, false⟩, ⟨7119, 7183, 1024, 42, 9, 1, false⟩,
   ⟨7183, 7247, 1024, 41, 9, 1, false⟩, ⟨7247, 7311, 1024, 41, 8, 1, false⟩,
   ⟨7311, 7375, 1024, 41, 8, 1, false⟩, ⟨7375, 7439, 1024, 41, 8, 1, false⟩,
   ⟨7439, 7503, 1024, 41, 7, 1, false⟩, ⟨7503, 7567, 1024, 41, 7, 1, false⟩,
   ⟨7567, 7631, 1024, 41, 7, 1, false⟩, ⟨7631, 7695, 1024, 41, 7, 1, false⟩,
   ⟨7695, 7759, 1024, 41, 7, 1, false⟩, ⟨7759, 7823, 1024, 41, 7, 1, false⟩,
   ⟨7823, 7887, 1024, 41, 7, 1, false⟩, ⟨7887, 7951, 1024, 41, 7, 1, false⟩,
   ⟨7951, 8015, 1024, 41, 7, 1, false⟩, ⟨8015, 8079, 1024, 41, 7, 1, false⟩,
   ⟨8079, 8207, 1024, 41, 11, 1, false⟩, ⟨8207, 8335, 1024, 40, 9, 1, false⟩,
   ⟨8335, 8463, 1024, 40, 9, 1, false⟩, ⟨8463, 8591, 1024, 40, 9, 1, false⟩,
   ⟨8591, 8719, 1024, 40, 9, 1, false⟩, ⟨8719, 8847, 1024, 40, 8, 1, false⟩,
   ⟨8847, 8975, 1024, 40, 8, 1, false⟩, ⟨8975, 9103, 1024, 40, 8, 1, false⟩,
   ⟨9103, 9231, 1024, 40, 7, 1, false⟩, ⟨9231, 9359, 1024, 39, 7, 1, false⟩,
   ⟨9359, 9487, 1024, 39, 7, 1, false⟩, ⟨9487, 9615, 1024, 39, 7, 1, false⟩,
   ⟨9615, 9743, 1024, 39, 7, 1, false⟩, ⟨9743, 9871, 1024, 39, 7, 1, false⟩,
   ⟨9871, 9999, 1024, 39, 7, 1, false⟩, ⟨9999, 10127, 1024, 39, 7, 1, false⟩,
   ⟨10127, 10255, 1024, 39, 7, 1, false⟩, ⟨10255, 10383, 1024, 38, 7, 1, false⟩,
   ⟨10383, 10511, 1024, 38, 7, 1, false⟩, ⟨10511, 10639, 1024, 38, 7, 1, false⟩,
   ⟨10639, 10767, 1024, 38, 7, 1, false⟩, ⟨10767, 10895, 1024, 38, 7, 1, false⟩,
   ⟨10895, 11023, 1024, 38, 7, 1, false⟩, ⟨11023, 11151, 1024, 38, 7, 1, false⟩,
   ⟨11151, 11279, 1024, 38, 7, 1, false⟩, ⟨11279, 11407, 1024, 37, 7, 1, false⟩,
   ⟨11407, 11535, 1024, 37, 6, 1, false⟩, ⟨11535, 11663, 1024, 37, 6, 1, false⟩]
def pcp014_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨11663, 11791, 1024, 37, 6, 1, false⟩, ⟨11791, 11919, 1024, 37, 6, 1, false⟩,
   ⟨11919, 12047, 1024, 37, 5, 1, false⟩, ⟨12047, 12175, 1024, 37, 5, 1, false⟩,
   ⟨12175, 12303, 1024, 37, 5, 1, false⟩, ⟨12303, 12431, 1024, 36, 5, 1, false⟩,
   ⟨12431, 12559, 1024, 36, 5, 1, false⟩, ⟨12559, 12687, 1024, 36, 5, 1, false⟩,
   ⟨12687, 12815, 1024, 36, 5, 1, false⟩, ⟨12815, 13071, 1024, 36, 8, 1, false⟩,
   ⟨13071, 13327, 1024, 36, 7, 1, false⟩, ⟨13327, 13583, 1024, 35, 7, 1, false⟩,
   ⟨13583, 13839, 1024, 35, 6, 1, false⟩, ⟨13839, 14095, 1024, 35, 6, 1, false⟩,
   ⟨14095, 14351, 1024, 35, 5, 1, false⟩, ⟨14351, 14607, 1024, 34, 5, 1, false⟩,
   ⟨14607, 14863, 1024, 34, 5, 1, false⟩, ⟨14863, 15119, 1024, 34, 5, 1, false⟩,
   ⟨15119, 15375, 1024, 34, 5, 1, false⟩, ⟨15375, 15631, 1024, 33, 5, 1, false⟩,
   ⟨15631, 15887, 1024, 33, 5, 1, false⟩, ⟨15887, 16143, 1024, 33, 5, 1, false⟩,
   ⟨16143, 16399, 1024, 33, 5, 1, false⟩, ⟨16399, 16655, 1024, 32, 5, 1, false⟩,
   ⟨16655, 16911, 1024, 32, 5, 1, false⟩, ⟨16911, 17167, 1024, 32, 5, 1, false⟩,
   ⟨17167, 17679, 1024, 32, 7, 1, false⟩, ⟨17679, 18191, 1024, 31, 6, 1, false⟩,
   ⟨18191, 18703, 1024, 31, 5, 1, false⟩, ⟨18703, 19215, 1024, 30, 5, 1, false⟩,
   ⟨19215, 19727, 1024, 30, 5, 1, false⟩, ⟨19727, 20239, 1024, 29, 5, 1, false⟩,
   ⟨20239, 20751, 1024, 29, 5, 1, false⟩, ⟨20751, 21263, 1024, 28, 5, 1, false⟩,
   ⟨21263, 21775, 1024, 28, 5, 1, false⟩, ⟨21775, 22287, 1024, 27, 5, 1, false⟩,
   ⟨22287, 22799, 1024, 27, 4, 1, false⟩, ⟨22799, 23311, 1024, 26, 4, 1, false⟩,
   ⟨23311, 23823, 1024, 26, 4, 1, false⟩, ⟨23823, 24335, 1024, 25, 5, 0, false⟩,
   ⟨24335, 24847, 1024, 25, 5, 0, false⟩, ⟨24847, 25871, 1024, 24, 7, 1, false⟩,
   ⟨25871, 26895, 1024, 23, 5, 1, false⟩, ⟨26895, 27919, 1024, 22, 5, 1, false⟩,
   ⟨27919, 28943, 1024, 21, 7, 0, false⟩, ⟨28943, 29967, 1024, 20, 5, 0, false⟩,
   ⟨29967, 30991, 1024, 19, 5, 0, false⟩, ⟨30991, 32015, 1024, 18, 5, 0, false⟩,
   ⟨32015, 33039, 1024, 17, 5, 0, false⟩, ⟨33039, 34063, 1024, 16, 5, 0, false⟩,
   ⟨34063, 35087, 1024, 15, 4, 0, false⟩, ⟨35087, 36111, 1024, 14, 4, 0, false⟩,
   ⟨36111, 37135, 1024, 13, 4, 0, false⟩, ⟨37135, 38159, 1024, 12, 4, 0, false⟩,
   ⟨38159, 39183, 1024, 11, 4, 0, false⟩, ⟨39183, 40207, 1024, 10, 4, 0, false⟩,
   ⟨40207, 42255, 1024, 9, 6, 1, false⟩, ⟨42255, 44303, 1024, 7, 5, 0, false⟩,
   ⟨44303, 46351, 1024, 5, 5, 0, false⟩, ⟨92702, 95503, 2048, 3, 3, 0, false⟩]
def pcp014_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨95503, 98304, 2048, 2, 2, 0, false⟩]
def pcp014_od4_s1_boxes : List OddFastBox :=
  pcp014_od4_s1_boxes_c0 ++ pcp014_od4_s1_boxes_c1 ++ pcp014_od4_s1_boxes_c2
private theorem pcp014_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 4 48 1 98304 2048
      11663 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 4 48 1 98304 2048
      6529 1024 (pcp014_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_59 <|
  hr
private theorem pcp014_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 4 48 1 98304 2048
      95503 2048 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 4 48 1 98304 2048
      11663 1024 (pcp014_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_119 <|
  hr
private theorem pcp014_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 4 48 1 98304 2048
      95503 2048 pcp014_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od4_s1_120 <|
  checkOddSegFast_nil (by decide)
theorem pcp014_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 4 48 1 98304 2048
      6529 1024 pcp014_od4_s1_boxes = true :=
  pcp014_od4_s1_ok_s0 <|
  pcp014_od4_s1_ok_s1 <|
  pcp014_od4_s1_ok_last

theorem pcp014_od4_s1 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 4
        6529 1024 98304 2048) :=
  pcp014_oddSeg 4 6529 1024 (by decide) 98304 2048 (by decide)
    pcp014_od4_s1_boxes rfl pcp014_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
