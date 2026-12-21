/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od6_s0_0 :
    pcp021_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_1 :
    pcp021_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_2 :
    pcp021_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_3 :
    pcp021_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_4 :
    pcp021_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_5 :
    pcp021_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_6 :
    pcp021_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_7 :
    pcp021_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_8 :
    pcp021_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_9 :
    pcp021_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_10 :
    pcp021_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_11 :
    pcp021_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_12 :
    pcp021_odBoxOk 6
      ⟨244, 245, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_13 :
    pcp021_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_14 :
    pcp021_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_15 :
    pcp021_odBoxOk 6
      ⟨492, 493, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_16 :
    pcp021_odBoxOk 6
      ⟨493, 494, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_17 :
    pcp021_odBoxOk 6
      ⟨988, 989, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_18 :
    pcp021_odBoxOk 6
      ⟨989, 990, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_19 :
    pcp021_odBoxOk 6
      ⟨3960, 3961, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s0_20 :
    pcp021_odBoxOk 6
      ⟨7922, 7923, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp021_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩, ⟨114, 115, 16, 41, 9, 1, true⟩,
   ⟨115, 116, 16, 41, 9, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩, ⟨117, 118, 16, 41, 9, 1, true⟩,
   ⟨118, 119, 16, 41, 10, 1, true⟩, ⟨119, 120, 16, 41, 11, 1, true⟩,
   ⟨240, 241, 32, 41, 10, 1, false⟩, ⟨241, 242, 32, 41, 10, 1, false⟩,
   ⟨242, 243, 32, 41, 11, 1, false⟩, ⟨243, 244, 32, 41, 11, 1, false⟩,
   ⟨244, 245, 32, 41, 13, 1, false⟩, ⟨490, 491, 64, 41, 11, 1, false⟩,
   ⟨491, 492, 64, 41, 11, 1, false⟩, ⟨492, 493, 64, 41, 12, 1, false⟩,
   ⟨493, 494, 64, 41, 14, 1, false⟩, ⟨988, 989, 128, 41, 13, 1, false⟩,
   ⟨989, 990, 128, 41, 15, 1, false⟩, ⟨3960, 3961, 512, 47, 14, 1, false⟩,
   ⟨7922, 7923, 1024, 47, 15, 1, false⟩]
theorem pcp021_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 6 48 1 7923 1024 112 16 pcp021_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od6_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 6
        112 16 7923 1024) :=
  pcp021_oddSeg 6 112 16 (by decide) 7923 1024 (by decide)
    pcp021_od6_s0_boxes rfl pcp021_od6_s0_ok

theorem pcp021_od6_s1_0 :
    pcp021_odBoxOk 6
      ⟨7987, 7989, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_1 :
    pcp021_odBoxOk 6
      ⟨7989, 7993, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_2 :
    pcp021_odBoxOk 6
      ⟨7993, 8001, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_3 :
    pcp021_odBoxOk 6
      ⟨8001, 8017, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_4 :
    pcp021_odBoxOk 6
      ⟨8017, 8033, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_5 :
    pcp021_odBoxOk 6
      ⟨8033, 8049, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_6 :
    pcp021_odBoxOk 6
      ⟨8049, 8065, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_7 :
    pcp021_odBoxOk 6
      ⟨8065, 8097, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_8 :
    pcp021_odBoxOk 6
      ⟨8097, 8129, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_9 :
    pcp021_odBoxOk 6
      ⟨8129, 8161, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_10 :
    pcp021_odBoxOk 6
      ⟨8161, 8193, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_11 :
    pcp021_odBoxOk 6
      ⟨8193, 8225, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_12 :
    pcp021_odBoxOk 6
      ⟨8225, 8257, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_13 :
    pcp021_odBoxOk 6
      ⟨8257, 8321, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_14 :
    pcp021_odBoxOk 6
      ⟨8321, 8385, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_15 :
    pcp021_odBoxOk 6
      ⟨8385, 8449, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_16 :
    pcp021_odBoxOk 6
      ⟨8449, 8513, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_17 :
    pcp021_odBoxOk 6
      ⟨8513, 8577, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_18 :
    pcp021_odBoxOk 6
      ⟨8577, 8641, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_19 :
    pcp021_odBoxOk 6
      ⟨8641, 8705, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_20 :
    pcp021_odBoxOk 6
      ⟨8705, 8769, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_21 :
    pcp021_odBoxOk 6
      ⟨8769, 8833, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_22 :
    pcp021_odBoxOk 6
      ⟨8833, 8897, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_23 :
    pcp021_odBoxOk 6
      ⟨8897, 9025, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_24 :
    pcp021_odBoxOk 6
      ⟨9025, 9153, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_25 :
    pcp021_odBoxOk 6
      ⟨9153, 9281, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_26 :
    pcp021_odBoxOk 6
      ⟨9281, 9409, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_27 :
    pcp021_odBoxOk 6
      ⟨9409, 9537, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_28 :
    pcp021_odBoxOk 6
      ⟨9537, 9665, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_29 :
    pcp021_odBoxOk 6
      ⟨9665, 9793, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_30 :
    pcp021_odBoxOk 6
      ⟨9793, 9921, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_31 :
    pcp021_odBoxOk 6
      ⟨9921, 10049, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_32 :
    pcp021_odBoxOk 6
      ⟨10049, 10177, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_33 :
    pcp021_odBoxOk 6
      ⟨10177, 10305, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_34 :
    pcp021_odBoxOk 6
      ⟨10305, 10433, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_35 :
    pcp021_odBoxOk 6
      ⟨10433, 10561, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_36 :
    pcp021_odBoxOk 6
      ⟨10561, 10689, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_37 :
    pcp021_odBoxOk 6
      ⟨10689, 10817, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_38 :
    pcp021_odBoxOk 6
      ⟨10817, 10945, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_39 :
    pcp021_odBoxOk 6
      ⟨10945, 11073, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_40 :
    pcp021_odBoxOk 6
      ⟨11073, 11137, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_41 :
    pcp021_odBoxOk 6
      ⟨11137, 11201, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_42 :
    pcp021_odBoxOk 6
      ⟨11201, 11265, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_43 :
    pcp021_odBoxOk 6
      ⟨11265, 11329, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_44 :
    pcp021_odBoxOk 6
      ⟨11329, 11393, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_45 :
    pcp021_odBoxOk 6
      ⟨11393, 11457, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_46 :
    pcp021_odBoxOk 6
      ⟨11457, 11521, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_47 :
    pcp021_odBoxOk 6
      ⟨11521, 11585, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_48 :
    pcp021_odBoxOk 6
      ⟨11585, 11649, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_49 :
    pcp021_odBoxOk 6
      ⟨11649, 11713, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_50 :
    pcp021_odBoxOk 6
      ⟨11713, 11777, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_51 :
    pcp021_odBoxOk 6
      ⟨11777, 11841, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_52 :
    pcp021_odBoxOk 6
      ⟨11841, 11905, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_53 :
    pcp021_odBoxOk 6
      ⟨11905, 11969, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_54 :
    pcp021_odBoxOk 6
      ⟨11969, 12033, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_55 :
    pcp021_odBoxOk 6
      ⟨12033, 12097, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_56 :
    pcp021_odBoxOk 6
      ⟨12097, 12161, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_57 :
    pcp021_odBoxOk 6
      ⟨12161, 12225, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_58 :
    pcp021_odBoxOk 6
      ⟨12225, 12289, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_59 :
    pcp021_odBoxOk 6
      ⟨12289, 12353, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_60 :
    pcp021_odBoxOk 6
      ⟨12353, 12417, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_61 :
    pcp021_odBoxOk 6
      ⟨12417, 12481, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_62 :
    pcp021_odBoxOk 6
      ⟨12481, 12545, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_63 :
    pcp021_odBoxOk 6
      ⟨12545, 12609, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_64 :
    pcp021_odBoxOk 6
      ⟨12609, 12673, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_65 :
    pcp021_odBoxOk 6
      ⟨12673, 12737, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_66 :
    pcp021_odBoxOk 6
      ⟨12737, 12801, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_67 :
    pcp021_odBoxOk 6
      ⟨12801, 12865, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_68 :
    pcp021_odBoxOk 6
      ⟨12865, 12993, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_69 :
    pcp021_odBoxOk 6
      ⟨12993, 13121, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_70 :
    pcp021_odBoxOk 6
      ⟨13121, 13249, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_71 :
    pcp021_odBoxOk 6
      ⟨13249, 13377, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_72 :
    pcp021_odBoxOk 6
      ⟨13377, 13505, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_73 :
    pcp021_odBoxOk 6
      ⟨13505, 13633, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_74 :
    pcp021_odBoxOk 6
      ⟨13633, 13761, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_75 :
    pcp021_odBoxOk 6
      ⟨13761, 13889, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_76 :
    pcp021_odBoxOk 6
      ⟨13889, 14017, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_77 :
    pcp021_odBoxOk 6
      ⟨14017, 14145, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_78 :
    pcp021_odBoxOk 6
      ⟨14145, 14401, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_79 :
    pcp021_odBoxOk 6
      ⟨14401, 14657, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_80 :
    pcp021_odBoxOk 6
      ⟨14657, 14913, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_81 :
    pcp021_odBoxOk 6
      ⟨14913, 15169, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_82 :
    pcp021_odBoxOk 6
      ⟨15169, 15425, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_83 :
    pcp021_odBoxOk 6
      ⟨15425, 15681, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_84 :
    pcp021_odBoxOk 6
      ⟨15681, 15937, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_85 :
    pcp021_odBoxOk 6
      ⟨15937, 16193, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_86 :
    pcp021_odBoxOk 6
      ⟨16193, 16449, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_87 :
    pcp021_odBoxOk 6
      ⟨16449, 16705, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_88 :
    pcp021_odBoxOk 6
      ⟨16705, 16961, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_89 :
    pcp021_odBoxOk 6
      ⟨16961, 17217, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_90 :
    pcp021_odBoxOk 6
      ⟨17217, 17729, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_91 :
    pcp021_odBoxOk 6
      ⟨17729, 18241, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_92 :
    pcp021_odBoxOk 6
      ⟨18241, 18753, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_93 :
    pcp021_odBoxOk 6
      ⟨18753, 19265, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_94 :
    pcp021_odBoxOk 6
      ⟨19265, 19777, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_95 :
    pcp021_odBoxOk 6
      ⟨19777, 20289, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_96 :
    pcp021_odBoxOk 6
      ⟨20289, 20801, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_97 :
    pcp021_odBoxOk 6
      ⟨20801, 21313, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_98 :
    pcp021_odBoxOk 6
      ⟨21313, 21825, 1024, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_99 :
    pcp021_odBoxOk 6
      ⟨21825, 22337, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_100 :
    pcp021_odBoxOk 6
      ⟨22337, 22849, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_101 :
    pcp021_odBoxOk 6
      ⟨22849, 23361, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_102 :
    pcp021_odBoxOk 6
      ⟨23361, 23873, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_103 :
    pcp021_odBoxOk 6
      ⟨23873, 24897, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_104 :
    pcp021_odBoxOk 6
      ⟨24897, 25921, 1024, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_105 :
    pcp021_odBoxOk 6
      ⟨25921, 26945, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_106 :
    pcp021_odBoxOk 6
      ⟨26945, 27969, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_107 :
    pcp021_odBoxOk 6
      ⟨27969, 28993, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_108 :
    pcp021_odBoxOk 6
      ⟨28993, 30017, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_109 :
    pcp021_odBoxOk 6
      ⟨30017, 31041, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_110 :
    pcp021_odBoxOk 6
      ⟨31041, 32065, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_111 :
    pcp021_odBoxOk 6
      ⟨32065, 33089, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_112 :
    pcp021_odBoxOk 6
      ⟨33089, 34113, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_113 :
    pcp021_odBoxOk 6
      ⟨34113, 35137, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_114 :
    pcp021_odBoxOk 6
      ⟨35137, 36161, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_115 :
    pcp021_odBoxOk 6
      ⟨36161, 37185, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_116 :
    pcp021_odBoxOk 6
      ⟨37185, 39233, 1024, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_117 :
    pcp021_odBoxOk 6
      ⟨39233, 41281, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_118 :
    pcp021_odBoxOk 6
      ⟨41281, 43329, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_119 :
    pcp021_odBoxOk 6
      ⟨43329, 45377, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_120 :
    pcp021_odBoxOk 6
      ⟨90754, 94529, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od6_s1_121 :
    pcp021_odBoxOk 6
      ⟨94529, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨7987, 7989, 1024, 47, 13, 1, false⟩, ⟨7989, 7993, 1024, 47, 13, 1, false⟩,
   ⟨7993, 8001, 1024, 41, 13, 1, false⟩, ⟨8001, 8017, 1024, 41, 13, 1, false⟩,
   ⟨8017, 8033, 1024, 41, 12, 1, false⟩, ⟨8033, 8049, 1024, 41, 11, 1, false⟩,
   ⟨8049, 8065, 1024, 41, 11, 1, false⟩, ⟨8065, 8097, 1024, 41, 12, 1, false⟩,
   ⟨8097, 8129, 1024, 41, 11, 1, false⟩, ⟨8129, 8161, 1024, 41, 10, 1, false⟩,
   ⟨8161, 8193, 1024, 41, 10, 1, false⟩, ⟨8193, 8225, 1024, 40, 9, 1, false⟩,
   ⟨8225, 8257, 1024, 40, 9, 1, false⟩, ⟨8257, 8321, 1024, 40, 11, 1, false⟩,
   ⟨8321, 8385, 1024, 40, 10, 1, false⟩, ⟨8385, 8449, 1024, 40, 9, 1, false⟩,
   ⟨8449, 8513, 1024, 40, 9, 1, false⟩, ⟨8513, 8577, 1024, 40, 9, 1, false⟩,
   ⟨8577, 8641, 1024, 40, 8, 1, false⟩, ⟨8641, 8705, 1024, 40, 8, 1, false⟩,
   ⟨8705, 8769, 1024, 40, 8, 1, false⟩, ⟨8769, 8833, 1024, 40, 8, 1, false⟩,
   ⟨8833, 8897, 1024, 40, 8, 1, false⟩, ⟨8897, 9025, 1024, 40, 11, 1, false⟩,
   ⟨9025, 9153, 1024, 40, 9, 1, false⟩, ⟨9153, 9281, 1024, 40, 9, 1, false⟩,
   ⟨9281, 9409, 1024, 39, 9, 1, false⟩, ⟨9409, 9537, 1024, 39, 8, 1, false⟩,
   ⟨9537, 9665, 1024, 39, 8, 1, false⟩, ⟨9665, 9793, 1024, 39, 8, 1, false⟩,
   ⟨9793, 9921, 1024, 39, 8, 1, false⟩, ⟨9921, 10049, 1024, 39, 8, 1, false⟩,
   ⟨10049, 10177, 1024, 39, 8, 1, false⟩, ⟨10177, 10305, 1024, 39, 8, 1, false⟩,
   ⟨10305, 10433, 1024, 38, 8, 1, false⟩, ⟨10433, 10561, 1024, 38, 8, 1, false⟩,
   ⟨10561, 10689, 1024, 38, 8, 1, false⟩, ⟨10689, 10817, 1024, 38, 9, 1, false⟩,
   ⟨10817, 10945, 1024, 38, 9, 1, false⟩, ⟨10945, 11073, 1024, 38, 11, 1, false⟩,
   ⟨11073, 11137, 1024, 38, 7, 1, false⟩, ⟨11137, 11201, 1024, 38, 7, 1, false⟩,
   ⟨11201, 11265, 1024, 38, 7, 1, false⟩, ⟨11265, 11329, 1024, 37, 7, 1, false⟩,
   ⟨11329, 11393, 1024, 37, 7, 1, false⟩, ⟨11393, 11457, 1024, 37, 8, 1, false⟩,
   ⟨11457, 11521, 1024, 37, 8, 1, false⟩, ⟨11521, 11585, 1024, 37, 8, 1, false⟩,
   ⟨11585, 11649, 1024, 37, 8, 1, false⟩, ⟨11649, 11713, 1024, 37, 8, 1, false⟩,
   ⟨11713, 11777, 1024, 37, 9, 1, false⟩, ⟨11777, 11841, 1024, 37, 9, 1, false⟩,
   ⟨11841, 11905, 1024, 37, 9, 1, false⟩, ⟨11905, 11969, 1024, 37, 9, 1, false⟩,
   ⟨11969, 12033, 1024, 37, 9, 1, false⟩, ⟨12033, 12097, 1024, 37, 9, 1, false⟩,
   ⟨12097, 12161, 1024, 37, 9, 1, false⟩, ⟨12161, 12225, 1024, 37, 9, 1, false⟩,
   ⟨12225, 12289, 1024, 37, 9, 1, false⟩, ⟨12289, 12353, 1024, 36, 9, 1, false⟩]
def pcp021_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨12353, 12417, 1024, 36, 8, 1, false⟩, ⟨12417, 12481, 1024, 36, 8, 1, false⟩,
   ⟨12481, 12545, 1024, 36, 8, 1, false⟩, ⟨12545, 12609, 1024, 36, 7, 1, false⟩,
   ⟨12609, 12673, 1024, 36, 7, 1, false⟩, ⟨12673, 12737, 1024, 36, 7, 1, false⟩,
   ⟨12737, 12801, 1024, 36, 7, 1, false⟩, ⟨12801, 12865, 1024, 36, 7, 1, false⟩,
   ⟨12865, 12993, 1024, 36, 9, 1, false⟩, ⟨12993, 13121, 1024, 36, 8, 1, false⟩,
   ⟨13121, 13249, 1024, 36, 7, 1, false⟩, ⟨13249, 13377, 1024, 36, 7, 1, false⟩,
   ⟨13377, 13505, 1024, 35, 7, 1, false⟩, ⟨13505, 13633, 1024, 35, 7, 1, false⟩,
   ⟨13633, 13761, 1024, 35, 6, 1, false⟩, ⟨13761, 13889, 1024, 35, 6, 1, false⟩,
   ⟨13889, 14017, 1024, 35, 6, 1, false⟩, ⟨14017, 14145, 1024, 35, 6, 1, false⟩,
   ⟨14145, 14401, 1024, 35, 9, 1, false⟩, ⟨14401, 14657, 1024, 34, 7, 1, false⟩,
   ⟨14657, 14913, 1024, 34, 7, 1, false⟩, ⟨14913, 15169, 1024, 34, 6, 1, false⟩,
   ⟨15169, 15425, 1024, 34, 6, 1, false⟩, ⟨15425, 15681, 1024, 33, 6, 1, false⟩,
   ⟨15681, 15937, 1024, 33, 5, 1, false⟩, ⟨15937, 16193, 1024, 33, 5, 1, false⟩,
   ⟨16193, 16449, 1024, 33, 5, 1, false⟩, ⟨16449, 16705, 1024, 32, 5, 1, false⟩,
   ⟨16705, 16961, 1024, 32, 5, 1, false⟩, ⟨16961, 17217, 1024, 32, 5, 1, false⟩,
   ⟨17217, 17729, 1024, 32, 7, 1, false⟩, ⟨17729, 18241, 1024, 31, 6, 1, false⟩,
   ⟨18241, 18753, 1024, 31, 6, 1, false⟩, ⟨18753, 19265, 1024, 30, 5, 1, false⟩,
   ⟨19265, 19777, 1024, 30, 5, 1, false⟩, ⟨19777, 20289, 1024, 29, 5, 1, false⟩,
   ⟨20289, 20801, 1024, 29, 5, 1, false⟩, ⟨20801, 21313, 1024, 28, 5, 1, false⟩,
   ⟨21313, 21825, 1024, 28, 7, 0, false⟩, ⟨21825, 22337, 1024, 27, 6, 0, false⟩,
   ⟨22337, 22849, 1024, 27, 5, 0, false⟩, ⟨22849, 23361, 1024, 26, 5, 0, false⟩,
   ⟨23361, 23873, 1024, 26, 5, 0, false⟩, ⟨23873, 24897, 1024, 25, 7, 1, false⟩,
   ⟨24897, 25921, 1024, 24, 6, 1, false⟩, ⟨25921, 26945, 1024, 23, 6, 0, false⟩,
   ⟨26945, 27969, 1024, 22, 6, 0, false⟩, ⟨27969, 28993, 1024, 21, 5, 0, false⟩,
   ⟨28993, 30017, 1024, 20, 5, 0, false⟩, ⟨30017, 31041, 1024, 19, 5, 0, false⟩,
   ⟨31041, 32065, 1024, 18, 5, 0, false⟩, ⟨32065, 33089, 1024, 17, 5, 0, false⟩,
   ⟨33089, 34113, 1024, 16, 4, 0, false⟩, ⟨34113, 35137, 1024, 15, 4, 0, false⟩,
   ⟨35137, 36161, 1024, 14, 4, 0, false⟩, ⟨36161, 37185, 1024, 13, 4, 0, false⟩,
   ⟨37185, 39233, 1024, 12, 7, 1, false⟩, ⟨39233, 41281, 1024, 10, 6, 0, false⟩,
   ⟨41281, 43329, 1024, 8, 6, 0, false⟩, ⟨43329, 45377, 1024, 6, 5, 0, false⟩]
def pcp021_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨90754, 94529, 2048, 4, 4, 0, false⟩, ⟨94529, 98304, 2048, 2, 2, 0, false⟩]
def pcp021_od6_s1_boxes : List OddFastBox :=
  pcp021_od6_s1_boxes_c0 ++ pcp021_od6_s1_boxes_c1 ++ pcp021_od6_s1_boxes_c2
private theorem pcp021_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 6 48 1 98304 2048
      12353 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 6 48 1 98304 2048
      7987 1024 (pcp021_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_59 <|
  hr
private theorem pcp021_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 6 48 1 98304 2048
      45377 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 6 48 1 98304 2048
      12353 1024 (pcp021_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_119 <|
  hr
private theorem pcp021_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 6 48 1 98304 2048
      45377 1024 pcp021_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od6_s1_121 <|
  checkOddSegFast_nil (by decide)
theorem pcp021_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 6 48 1 98304 2048
      7987 1024 pcp021_od6_s1_boxes = true :=
  pcp021_od6_s1_ok_s0 <|
  pcp021_od6_s1_ok_s1 <|
  pcp021_od6_s1_ok_last

theorem pcp021_od6_s1 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 6
        7987 1024 98304 2048) :=
  pcp021_oddSeg 6 7987 1024 (by decide) 98304 2048 (by decide)
    pcp021_od6_s1_boxes rfl pcp021_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
