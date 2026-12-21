/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP067Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[2481/2000,2499/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp067_od4_s0_0 :
    pcp067_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_1 :
    pcp067_odBoxOk 4
      ⟨41, 42, 8, 43, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_2 :
    pcp067_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_3 :
    pcp067_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_4 :
    pcp067_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_5 :
    pcp067_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_6 :
    pcp067_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_7 :
    pcp067_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_8 :
    pcp067_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_9 :
    pcp067_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_10 :
    pcp067_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_11 :
    pcp067_odBoxOk 4
      ⟨181, 182, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_12 :
    pcp067_odBoxOk 4
      ⟨182, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_13 :
    pcp067_odBoxOk 4
      ⟨183, 184, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_14 :
    pcp067_odBoxOk 4
      ⟨368, 369, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_15 :
    pcp067_odBoxOk 4
      ⟨369, 370, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_16 :
    pcp067_odBoxOk 4
      ⟨370, 371, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_17 :
    pcp067_odBoxOk 4
      ⟨371, 372, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_18 :
    pcp067_odBoxOk 4
      ⟨744, 745, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_19 :
    pcp067_odBoxOk 4
      ⟨745, 746, 128, 43, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_20 :
    pcp067_odBoxOk 4
      ⟨2984, 2985, 512, 49, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s0_21 :
    pcp067_odBoxOk 4
      ⟨5970, 5971, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp067_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 14, 4, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩,
   ⟨85, 86, 16, 43, 10, 1, true⟩, ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩,
   ⟨176, 177, 32, 43, 10, 1, false⟩, ⟨177, 178, 32, 43, 10, 1, false⟩,
   ⟨178, 179, 32, 43, 11, 1, false⟩, ⟨179, 180, 32, 43, 11, 1, false⟩,
   ⟨180, 181, 32, 43, 11, 1, false⟩, ⟨181, 182, 32, 43, 11, 1, false⟩,
   ⟨182, 183, 32, 43, 12, 1, false⟩, ⟨183, 184, 32, 43, 13, 1, false⟩,
   ⟨368, 369, 64, 43, 12, 1, false⟩, ⟨369, 370, 64, 43, 13, 1, false⟩,
   ⟨370, 371, 64, 43, 13, 1, false⟩, ⟨371, 372, 64, 43, 15, 1, false⟩,
   ⟨744, 745, 128, 43, 15, 1, false⟩, ⟨745, 746, 128, 43, 17, 2, false⟩,
   ⟨2984, 2985, 512, 49, 16, 2, false⟩, ⟨5970, 5971, 1024, 49, 17, 2, false⟩]
theorem pcp067_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 4 48 1 5971 1024 40 8 pcp067_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp067_od4_s0 :
    OnRect 5170 5184 12405 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 4
        40 8 5971 1024) :=
  pcp067_oddSeg 4 40 8 (by decide) 5971 1024 (by decide)
    pcp067_od4_s0_boxes rfl pcp067_od4_s0_ok

theorem pcp067_od4_s1_0 :
    pcp067_odBoxOk 4
      ⟨6051, 6053, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_1 :
    pcp067_odBoxOk 4
      ⟨6053, 6057, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_2 :
    pcp067_odBoxOk 4
      ⟨6057, 6065, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_3 :
    pcp067_odBoxOk 4
      ⟨6065, 6081, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_4 :
    pcp067_odBoxOk 4
      ⟨6081, 6097, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_5 :
    pcp067_odBoxOk 4
      ⟨6097, 6129, 1024, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_6 :
    pcp067_odBoxOk 4
      ⟨6129, 6161, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_7 :
    pcp067_odBoxOk 4
      ⟨6161, 6193, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_8 :
    pcp067_odBoxOk 4
      ⟨6193, 6225, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_9 :
    pcp067_odBoxOk 4
      ⟨6225, 6257, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_10 :
    pcp067_odBoxOk 4
      ⟨6257, 6321, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_11 :
    pcp067_odBoxOk 4
      ⟨6321, 6385, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_12 :
    pcp067_odBoxOk 4
      ⟨6385, 6449, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_13 :
    pcp067_odBoxOk 4
      ⟨6449, 6513, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_14 :
    pcp067_odBoxOk 4
      ⟨6513, 6577, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_15 :
    pcp067_odBoxOk 4
      ⟨6577, 6641, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_16 :
    pcp067_odBoxOk 4
      ⟨6641, 6769, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_17 :
    pcp067_odBoxOk 4
      ⟨6769, 6897, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_18 :
    pcp067_odBoxOk 4
      ⟨6897, 7025, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_19 :
    pcp067_odBoxOk 4
      ⟨7025, 7153, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_20 :
    pcp067_odBoxOk 4
      ⟨7153, 7281, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_21 :
    pcp067_odBoxOk 4
      ⟨7281, 7409, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_22 :
    pcp067_odBoxOk 4
      ⟨7409, 7537, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_23 :
    pcp067_odBoxOk 4
      ⟨7537, 7665, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_24 :
    pcp067_odBoxOk 4
      ⟨7665, 7793, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_25 :
    pcp067_odBoxOk 4
      ⟨7793, 8049, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_26 :
    pcp067_odBoxOk 4
      ⟨8049, 8305, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_27 :
    pcp067_odBoxOk 4
      ⟨8305, 8561, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_28 :
    pcp067_odBoxOk 4
      ⟨8561, 8817, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_29 :
    pcp067_odBoxOk 4
      ⟨8817, 9073, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_30 :
    pcp067_odBoxOk 4
      ⟨9073, 9329, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_31 :
    pcp067_odBoxOk 4
      ⟨9329, 9585, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_32 :
    pcp067_odBoxOk 4
      ⟨9585, 9841, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_33 :
    pcp067_odBoxOk 4
      ⟨9841, 10097, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_34 :
    pcp067_odBoxOk 4
      ⟨10097, 10353, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_35 :
    pcp067_odBoxOk 4
      ⟨10353, 10609, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_36 :
    pcp067_odBoxOk 4
      ⟨10609, 11121, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_37 :
    pcp067_odBoxOk 4
      ⟨11121, 11633, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_38 :
    pcp067_odBoxOk 4
      ⟨11633, 12145, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_39 :
    pcp067_odBoxOk 4
      ⟨12145, 12657, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_40 :
    pcp067_odBoxOk 4
      ⟨12657, 13169, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_41 :
    pcp067_odBoxOk 4
      ⟨13169, 13681, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_42 :
    pcp067_odBoxOk 4
      ⟨13681, 14193, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_43 :
    pcp067_odBoxOk 4
      ⟨14193, 14705, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_44 :
    pcp067_odBoxOk 4
      ⟨14705, 15217, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_45 :
    pcp067_odBoxOk 4
      ⟨15217, 15729, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_46 :
    pcp067_odBoxOk 4
      ⟨15729, 16753, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_47 :
    pcp067_odBoxOk 4
      ⟨16753, 17777, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_48 :
    pcp067_odBoxOk 4
      ⟨17777, 18801, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_49 :
    pcp067_odBoxOk 4
      ⟨18801, 19825, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_50 :
    pcp067_odBoxOk 4
      ⟨19825, 20849, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_51 :
    pcp067_odBoxOk 4
      ⟨20849, 21873, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_52 :
    pcp067_odBoxOk 4
      ⟨21873, 22897, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_53 :
    pcp067_odBoxOk 4
      ⟨22897, 23921, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_54 :
    pcp067_odBoxOk 4
      ⟨23921, 24945, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_55 :
    pcp067_odBoxOk 4
      ⟨24945, 26993, 1024, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_56 :
    pcp067_odBoxOk 4
      ⟨26993, 29041, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_57 :
    pcp067_odBoxOk 4
      ⟨29041, 31089, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_58 :
    pcp067_odBoxOk 4
      ⟨31089, 33137, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_59 :
    pcp067_odBoxOk 4
      ⟨33137, 35185, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_60 :
    pcp067_odBoxOk 4
      ⟨35185, 37233, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_61 :
    pcp067_odBoxOk 4
      ⟨37233, 39281, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_62 :
    pcp067_odBoxOk 4
      ⟨39281, 41329, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_63 :
    pcp067_odBoxOk 4
      ⟨41329, 43377, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_64 :
    pcp067_odBoxOk 4
      ⟨43377, 47473, 1024, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od4_s1_65 :
    pcp067_odBoxOk 4
      ⟨47473, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp067_od4_s1_boxes : List OddFastBox :=
  [⟨6051, 6053, 1024, 49, 15, 1, false⟩, ⟨6053, 6057, 1024, 49, 15, 1, false⟩,
   ⟨6057, 6065, 1024, 43, 15, 1, false⟩, ⟨6065, 6081, 1024, 43, 15, 1, false⟩,
   ⟨6081, 6097, 1024, 43, 13, 1, false⟩, ⟨6097, 6129, 1024, 43, 15, 2, false⟩,
   ⟨6129, 6161, 1024, 43, 12, 1, false⟩, ⟨6161, 6193, 1024, 42, 11, 1, false⟩,
   ⟨6193, 6225, 1024, 42, 11, 1, false⟩, ⟨6225, 6257, 1024, 42, 10, 1, false⟩,
   ⟨6257, 6321, 1024, 42, 12, 1, false⟩, ⟨6321, 6385, 1024, 42, 11, 1, false⟩,
   ⟨6385, 6449, 1024, 42, 10, 1, false⟩, ⟨6449, 6513, 1024, 42, 9, 1, false⟩,
   ⟨6513, 6577, 1024, 42, 9, 1, false⟩, ⟨6577, 6641, 1024, 42, 9, 1, false⟩,
   ⟨6641, 6769, 1024, 42, 11, 1, false⟩, ⟨6769, 6897, 1024, 42, 9, 1, false⟩,
   ⟨6897, 7025, 1024, 42, 9, 1, false⟩, ⟨7025, 7153, 1024, 42, 8, 1, false⟩,
   ⟨7153, 7281, 1024, 42, 8, 1, false⟩, ⟨7281, 7409, 1024, 41, 7, 1, false⟩,
   ⟨7409, 7537, 1024, 41, 7, 1, false⟩, ⟨7537, 7665, 1024, 41, 7, 1, false⟩,
   ⟨7665, 7793, 1024, 41, 7, 1, false⟩, ⟨7793, 8049, 1024, 41, 9, 1, false⟩,
   ⟨8049, 8305, 1024, 41, 8, 1, false⟩, ⟨8305, 8561, 1024, 40, 7, 1, false⟩,
   ⟨8561, 8817, 1024, 40, 7, 1, false⟩, ⟨8817, 9073, 1024, 40, 7, 1, false⟩,
   ⟨9073, 9329, 1024, 40, 6, 1, false⟩, ⟨9329, 9585, 1024, 39, 6, 1, false⟩,
   ⟨9585, 9841, 1024, 39, 6, 1, false⟩, ⟨9841, 10097, 1024, 39, 5, 1, false⟩,
   ⟨10097, 10353, 1024, 39, 5, 1, false⟩, ⟨10353, 10609, 1024, 38, 5, 1, false⟩,
   ⟨10609, 11121, 1024, 38, 8, 1, false⟩, ⟨11121, 11633, 1024, 38, 7, 1, false⟩,
   ⟨11633, 12145, 1024, 37, 6, 1, false⟩, ⟨12145, 12657, 1024, 37, 6, 1, false⟩,
   ⟨12657, 13169, 1024, 36, 5, 1, false⟩, ⟨13169, 13681, 1024, 36, 5, 1, false⟩,
   ⟨13681, 14193, 1024, 35, 5, 1, false⟩, ⟨14193, 14705, 1024, 35, 5, 1, false⟩,
   ⟨14705, 15217, 1024, 34, 5, 1, false⟩, ⟨15217, 15729, 1024, 34, 6, 0, false⟩,
   ⟨15729, 16753, 1024, 33, 7, 1, false⟩, ⟨16753, 17777, 1024, 32, 6, 1, false⟩,
   ⟨17777, 18801, 1024, 31, 6, 0, false⟩, ⟨18801, 19825, 1024, 30, 5, 0, false⟩,
   ⟨19825, 20849, 1024, 29, 5, 0, false⟩, ⟨20849, 21873, 1024, 28, 5, 0, false⟩,
   ⟨21873, 22897, 1024, 27, 4, 0, false⟩, ⟨22897, 23921, 1024, 26, 4, 0, false⟩,
   ⟨23921, 24945, 1024, 25, 4, 0, false⟩, ⟨24945, 26993, 1024, 24, 6, 1, false⟩,
   ⟨26993, 29041, 1024, 22, 6, 0, false⟩, ⟨29041, 31089, 1024, 20, 5, 0, false⟩,
   ⟨31089, 33137, 1024, 18, 5, 0, false⟩, ⟨33137, 35185, 1024, 16, 5, 0, false⟩,
   ⟨35185, 37233, 1024, 14, 4, 0, false⟩, ⟨37233, 39281, 1024, 12, 4, 0, false⟩,
   ⟨39281, 41329, 1024, 10, 4, 0, false⟩, ⟨41329, 43377, 1024, 8, 4, 0, false⟩,
   ⟨43377, 47473, 1024, 6, 6, 0, false⟩, ⟨47473, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp067_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 4 48 1 49152 1024 6051 1024 pcp067_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od4_s1_65 <|
  checkOddSegFast_nil (by decide)

theorem pcp067_od4_s1 :
    OnRect 5170 5184 12405 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 4
        6051 1024 49152 1024) :=
  pcp067_oddSeg 4 6051 1024 (by decide) 49152 1024 (by decide)
    pcp067_od4_s1_boxes rfl pcp067_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
