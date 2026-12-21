/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP051Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[2739/2000,10991/8000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp051_od4_s0_0 :
    pcp051_odBoxOk 4
      ⟨80, 81, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_1 :
    pcp051_odBoxOk 4
      ⟨81, 83, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_2 :
    pcp051_odBoxOk 4
      ⟨83, 85, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_3 :
    pcp051_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_4 :
    pcp051_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_5 :
    pcp051_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_6 :
    pcp051_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_7 :
    pcp051_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_8 :
    pcp051_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_9 :
    pcp051_odBoxOk 4
      ⟨92, 93, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_10 :
    pcp051_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_11 :
    pcp051_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_12 :
    pcp051_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_13 :
    pcp051_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_14 :
    pcp051_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_15 :
    pcp051_odBoxOk 4
      ⟨191, 192, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_16 :
    pcp051_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_17 :
    pcp051_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_18 :
    pcp051_odBoxOk 4
      ⟨386, 387, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_19 :
    pcp051_odBoxOk 4
      ⟨774, 775, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_20 :
    pcp051_odBoxOk 4
      ⟨3100, 3101, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s0_21 :
    pcp051_odBoxOk 4
      ⟨6202, 6203, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
def pcp051_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 9, 1, true⟩, ⟨81, 83, 16, 43, 12, 1, true⟩, ⟨83, 85, 16, 43, 11, 1, true⟩,
   ⟨85, 87, 16, 43, 12, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨92, 93, 16, 43, 13, 1, false⟩, ⟨186, 187, 32, 43, 10, 1, false⟩,
   ⟨187, 188, 32, 43, 11, 1, false⟩, ⟨188, 189, 32, 43, 11, 1, false⟩,
   ⟨189, 190, 32, 43, 11, 1, false⟩, ⟨190, 191, 32, 43, 12, 1, false⟩,
   ⟨191, 192, 32, 43, 14, 1, false⟩, ⟨384, 385, 64, 42, 12, 1, false⟩,
   ⟨385, 386, 64, 42, 13, 1, false⟩, ⟨386, 387, 64, 42, 16, 1, false⟩,
   ⟨774, 775, 128, 42, 15, 1, false⟩, ⟨3100, 3101, 512, 48, 15, 1, false⟩,
   ⟨6202, 6203, 1024, 48, 17, 2, false⟩]
theorem pcp051_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 4 48 1 6203 1024 80 16 pcp051_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od4_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 4
        80 16 6203 1024) :=
  pcp051_oddSeg 4 80 16 (by decide) 6203 1024 (by decide)
    pcp051_od4_s0_boxes rfl pcp051_od4_s0_ok

theorem pcp051_od4_s1_0 :
    pcp051_odBoxOk 4
      ⟨6299, 6301, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_1 :
    pcp051_odBoxOk 4
      ⟨6301, 6305, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_2 :
    pcp051_odBoxOk 4
      ⟨6305, 6313, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_3 :
    pcp051_odBoxOk 4
      ⟨6313, 6329, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_4 :
    pcp051_odBoxOk 4
      ⟨6329, 6345, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_5 :
    pcp051_odBoxOk 4
      ⟨6345, 6361, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_6 :
    pcp051_odBoxOk 4
      ⟨6361, 6393, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_7 :
    pcp051_odBoxOk 4
      ⟨6393, 6425, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_8 :
    pcp051_odBoxOk 4
      ⟨6425, 6457, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_9 :
    pcp051_odBoxOk 4
      ⟨6457, 6489, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_10 :
    pcp051_odBoxOk 4
      ⟨6489, 6521, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_11 :
    pcp051_odBoxOk 4
      ⟨6521, 6585, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_12 :
    pcp051_odBoxOk 4
      ⟨6585, 6649, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_13 :
    pcp051_odBoxOk 4
      ⟨6649, 6713, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_14 :
    pcp051_odBoxOk 4
      ⟨6713, 6777, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_15 :
    pcp051_odBoxOk 4
      ⟨6777, 6841, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_16 :
    pcp051_odBoxOk 4
      ⟨6841, 6905, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_17 :
    pcp051_odBoxOk 4
      ⟨6905, 6969, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_18 :
    pcp051_odBoxOk 4
      ⟨6969, 7033, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_19 :
    pcp051_odBoxOk 4
      ⟨7033, 7097, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_20 :
    pcp051_odBoxOk 4
      ⟨7097, 7225, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_21 :
    pcp051_odBoxOk 4
      ⟨7225, 7353, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_22 :
    pcp051_odBoxOk 4
      ⟨7353, 7481, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_23 :
    pcp051_odBoxOk 4
      ⟨7481, 7609, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_24 :
    pcp051_odBoxOk 4
      ⟨7609, 7737, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_25 :
    pcp051_odBoxOk 4
      ⟨7737, 7865, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_26 :
    pcp051_odBoxOk 4
      ⟨7865, 7993, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_27 :
    pcp051_odBoxOk 4
      ⟨7993, 8121, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_28 :
    pcp051_odBoxOk 4
      ⟨8121, 8249, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_29 :
    pcp051_odBoxOk 4
      ⟨8249, 8377, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_30 :
    pcp051_odBoxOk 4
      ⟨8377, 8505, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_31 :
    pcp051_odBoxOk 4
      ⟨8505, 8633, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_32 :
    pcp051_odBoxOk 4
      ⟨8633, 8761, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_33 :
    pcp051_odBoxOk 4
      ⟨8761, 8889, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_34 :
    pcp051_odBoxOk 4
      ⟨8889, 9017, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_35 :
    pcp051_odBoxOk 4
      ⟨9017, 9145, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_36 :
    pcp051_odBoxOk 4
      ⟨9145, 9273, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_37 :
    pcp051_odBoxOk 4
      ⟨9273, 9401, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_38 :
    pcp051_odBoxOk 4
      ⟨9401, 9529, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_39 :
    pcp051_odBoxOk 4
      ⟨9529, 9657, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_40 :
    pcp051_odBoxOk 4
      ⟨9657, 9785, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_41 :
    pcp051_odBoxOk 4
      ⟨9785, 9913, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_42 :
    pcp051_odBoxOk 4
      ⟨9913, 10041, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_43 :
    pcp051_odBoxOk 4
      ⟨10041, 10169, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_44 :
    pcp051_odBoxOk 4
      ⟨10169, 10297, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_45 :
    pcp051_odBoxOk 4
      ⟨10297, 10425, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_46 :
    pcp051_odBoxOk 4
      ⟨10425, 10553, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_47 :
    pcp051_odBoxOk 4
      ⟨10553, 10681, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_48 :
    pcp051_odBoxOk 4
      ⟨10681, 10809, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_49 :
    pcp051_odBoxOk 4
      ⟨10809, 10937, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_50 :
    pcp051_odBoxOk 4
      ⟨10937, 11065, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_51 :
    pcp051_odBoxOk 4
      ⟨11065, 11193, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_52 :
    pcp051_odBoxOk 4
      ⟨11193, 11321, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_53 :
    pcp051_odBoxOk 4
      ⟨11321, 11449, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_54 :
    pcp051_odBoxOk 4
      ⟨11449, 11577, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_55 :
    pcp051_odBoxOk 4
      ⟨11577, 11705, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_56 :
    pcp051_odBoxOk 4
      ⟨11705, 11833, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_57 :
    pcp051_odBoxOk 4
      ⟨11833, 11961, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_58 :
    pcp051_odBoxOk 4
      ⟨11961, 12089, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_59 :
    pcp051_odBoxOk 4
      ⟨12089, 12345, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_60 :
    pcp051_odBoxOk 4
      ⟨12345, 12601, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_61 :
    pcp051_odBoxOk 4
      ⟨12601, 12857, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_62 :
    pcp051_odBoxOk 4
      ⟨12857, 13113, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_63 :
    pcp051_odBoxOk 4
      ⟨13113, 13369, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_64 :
    pcp051_odBoxOk 4
      ⟨13369, 13625, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_65 :
    pcp051_odBoxOk 4
      ⟨13625, 13881, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_66 :
    pcp051_odBoxOk 4
      ⟨13881, 14137, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_67 :
    pcp051_odBoxOk 4
      ⟨14137, 14393, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_68 :
    pcp051_odBoxOk 4
      ⟨14393, 14649, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_69 :
    pcp051_odBoxOk 4
      ⟨14649, 15161, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_70 :
    pcp051_odBoxOk 4
      ⟨15161, 15673, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_71 :
    pcp051_odBoxOk 4
      ⟨15673, 16185, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_72 :
    pcp051_odBoxOk 4
      ⟨16185, 16697, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_73 :
    pcp051_odBoxOk 4
      ⟨16697, 17209, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_74 :
    pcp051_odBoxOk 4
      ⟨17209, 17721, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_75 :
    pcp051_odBoxOk 4
      ⟨17721, 18233, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_76 :
    pcp051_odBoxOk 4
      ⟨18233, 18745, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_77 :
    pcp051_odBoxOk 4
      ⟨18745, 19257, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_78 :
    pcp051_odBoxOk 4
      ⟨19257, 20281, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_79 :
    pcp051_odBoxOk 4
      ⟨20281, 21305, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_80 :
    pcp051_odBoxOk 4
      ⟨21305, 22329, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_81 :
    pcp051_odBoxOk 4
      ⟨22329, 23353, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_82 :
    pcp051_odBoxOk 4
      ⟨23353, 24377, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_83 :
    pcp051_odBoxOk 4
      ⟨24377, 25401, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_84 :
    pcp051_odBoxOk 4
      ⟨25401, 26425, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_85 :
    pcp051_odBoxOk 4
      ⟨26425, 27449, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_86 :
    pcp051_odBoxOk 4
      ⟨27449, 28473, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_87 :
    pcp051_odBoxOk 4
      ⟨28473, 30521, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_88 :
    pcp051_odBoxOk 4
      ⟨30521, 32569, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_89 :
    pcp051_odBoxOk 4
      ⟨32569, 34617, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_90 :
    pcp051_odBoxOk 4
      ⟨34617, 36665, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_91 :
    pcp051_odBoxOk 4
      ⟨36665, 38713, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_92 :
    pcp051_odBoxOk 4
      ⟨38713, 40761, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_93 :
    pcp051_odBoxOk 4
      ⟨40761, 42809, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_94 :
    pcp051_odBoxOk 4
      ⟨42809, 44857, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_95 :
    pcp051_odBoxOk 4
      ⟨44857, 46905, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od4_s1_96 :
    pcp051_odBoxOk 4
      ⟨46905, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp051_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6299, 6301, 1024, 48, 14, 1, false⟩, ⟨6301, 6305, 1024, 48, 14, 1, false⟩,
   ⟨6305, 6313, 1024, 42, 13, 1, false⟩, ⟨6313, 6329, 1024, 42, 13, 1, false⟩,
   ⟨6329, 6345, 1024, 42, 12, 1, false⟩, ⟨6345, 6361, 1024, 42, 12, 1, false⟩,
   ⟨6361, 6393, 1024, 42, 13, 1, false⟩, ⟨6393, 6425, 1024, 42, 11, 1, false⟩,
   ⟨6425, 6457, 1024, 42, 11, 1, false⟩, ⟨6457, 6489, 1024, 42, 11, 1, false⟩,
   ⟨6489, 6521, 1024, 42, 10, 1, false⟩, ⟨6521, 6585, 1024, 42, 13, 1, false⟩,
   ⟨6585, 6649, 1024, 42, 11, 1, false⟩, ⟨6649, 6713, 1024, 42, 10, 1, false⟩,
   ⟨6713, 6777, 1024, 42, 9, 1, false⟩, ⟨6777, 6841, 1024, 42, 9, 1, false⟩,
   ⟨6841, 6905, 1024, 42, 9, 1, false⟩, ⟨6905, 6969, 1024, 42, 9, 1, false⟩,
   ⟨6969, 7033, 1024, 42, 8, 1, false⟩, ⟨7033, 7097, 1024, 42, 8, 1, false⟩,
   ⟨7097, 7225, 1024, 42, 11, 1, false⟩, ⟨7225, 7353, 1024, 41, 10, 1, false⟩,
   ⟨7353, 7481, 1024, 41, 9, 1, false⟩, ⟨7481, 7609, 1024, 41, 9, 1, false⟩,
   ⟨7609, 7737, 1024, 41, 9, 1, false⟩, ⟨7737, 7865, 1024, 41, 8, 1, false⟩,
   ⟨7865, 7993, 1024, 41, 8, 1, false⟩, ⟨7993, 8121, 1024, 41, 8, 1, false⟩,
   ⟨8121, 8249, 1024, 41, 8, 1, false⟩, ⟨8249, 8377, 1024, 40, 8, 1, false⟩,
   ⟨8377, 8505, 1024, 40, 8, 1, false⟩, ⟨8505, 8633, 1024, 40, 8, 1, false⟩,
   ⟨8633, 8761, 1024, 40, 7, 1, false⟩, ⟨8761, 8889, 1024, 40, 7, 1, false⟩,
   ⟨8889, 9017, 1024, 40, 7, 1, false⟩, ⟨9017, 9145, 1024, 40, 7, 1, false⟩,
   ⟨9145, 9273, 1024, 40, 8, 1, false⟩, ⟨9273, 9401, 1024, 39, 8, 1, false⟩,
   ⟨9401, 9529, 1024, 39, 8, 1, false⟩, ⟨9529, 9657, 1024, 39, 8, 1, false⟩,
   ⟨9657, 9785, 1024, 39, 8, 1, false⟩, ⟨9785, 9913, 1024, 39, 8, 1, false⟩,
   ⟨9913, 10041, 1024, 39, 8, 1, false⟩, ⟨10041, 10169, 1024, 39, 8, 1, false⟩,
   ⟨10169, 10297, 1024, 39, 8, 1, false⟩, ⟨10297, 10425, 1024, 38, 8, 1, false⟩,
   ⟨10425, 10553, 1024, 38, 8, 1, false⟩, ⟨10553, 10681, 1024, 38, 8, 1, false⟩,
   ⟨10681, 10809, 1024, 38, 8, 1, false⟩, ⟨10809, 10937, 1024, 38, 7, 1, false⟩,
   ⟨10937, 11065, 1024, 38, 7, 1, false⟩, ⟨11065, 11193, 1024, 38, 7, 1, false⟩,
   ⟨11193, 11321, 1024, 38, 7, 1, false⟩, ⟨11321, 11449, 1024, 37, 7, 1, false⟩,
   ⟨11449, 11577, 1024, 37, 7, 1, false⟩, ⟨11577, 11705, 1024, 37, 7, 1, false⟩,
   ⟨11705, 11833, 1024, 37, 7, 1, false⟩, ⟨11833, 11961, 1024, 37, 6, 1, false⟩,
   ⟨11961, 12089, 1024, 37, 6, 1, false⟩, ⟨12089, 12345, 1024, 37, 8, 1, false⟩]
def pcp051_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨12345, 12601, 1024, 36, 7, 1, false⟩, ⟨12601, 12857, 1024, 36, 7, 1, false⟩,
   ⟨12857, 13113, 1024, 36, 7, 1, false⟩, ⟨13113, 13369, 1024, 36, 6, 1, false⟩,
   ⟨13369, 13625, 1024, 35, 6, 1, false⟩, ⟨13625, 13881, 1024, 35, 5, 1, false⟩,
   ⟨13881, 14137, 1024, 35, 5, 1, false⟩, ⟨14137, 14393, 1024, 35, 5, 1, false⟩,
   ⟨14393, 14649, 1024, 34, 5, 1, false⟩, ⟨14649, 15161, 1024, 34, 7, 1, false⟩,
   ⟨15161, 15673, 1024, 34, 6, 1, false⟩, ⟨15673, 16185, 1024, 33, 6, 1, false⟩,
   ⟨16185, 16697, 1024, 33, 5, 1, false⟩, ⟨16697, 17209, 1024, 32, 5, 1, false⟩,
   ⟨17209, 17721, 1024, 32, 5, 1, false⟩, ⟨17721, 18233, 1024, 31, 5, 1, false⟩,
   ⟨18233, 18745, 1024, 31, 5, 1, false⟩, ⟨18745, 19257, 1024, 30, 5, 1, false⟩,
   ⟨19257, 20281, 1024, 30, 7, 1, false⟩, ⟨20281, 21305, 1024, 29, 6, 1, false⟩,
   ⟨21305, 22329, 1024, 28, 5, 1, false⟩, ⟨22329, 23353, 1024, 27, 6, 0, false⟩,
   ⟨23353, 24377, 1024, 26, 5, 0, false⟩, ⟨24377, 25401, 1024, 25, 5, 0, false⟩,
   ⟨25401, 26425, 1024, 24, 5, 0, false⟩, ⟨26425, 27449, 1024, 23, 5, 0, false⟩,
   ⟨27449, 28473, 1024, 22, 4, 0, false⟩, ⟨28473, 30521, 1024, 21, 7, 1, false⟩,
   ⟨30521, 32569, 1024, 19, 6, 0, false⟩, ⟨32569, 34617, 1024, 17, 5, 0, false⟩,
   ⟨34617, 36665, 1024, 15, 5, 0, false⟩, ⟨36665, 38713, 1024, 13, 5, 0, false⟩,
   ⟨38713, 40761, 1024, 11, 5, 0, false⟩, ⟨40761, 42809, 1024, 9, 5, 0, false⟩,
   ⟨42809, 44857, 1024, 7, 4, 0, false⟩, ⟨44857, 46905, 1024, 5, 4, 0, false⟩,
   ⟨46905, 49152, 1024, 3, 3, 0, false⟩]
def pcp051_od4_s1_boxes : List OddFastBox :=
  pcp051_od4_s1_boxes_c0 ++ pcp051_od4_s1_boxes_c1
private theorem pcp051_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 4 48 1 49152 1024
      12345 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 4 48 1 49152 1024
      6299 1024 (pcp051_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_59 <|
  hr
private theorem pcp051_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 4 48 1 49152 1024
      12345 1024 pcp051_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od4_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp051_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 4 48 1 49152 1024
      6299 1024 pcp051_od4_s1_boxes = true :=
  pcp051_od4_s1_ok_s0 <|
  pcp051_od4_s1_ok_last

theorem pcp051_od4_s1 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 4
        6299 1024 49152 1024) :=
  pcp051_oddSeg 4 6299 1024 (by decide) 49152 1024 (by decide)
    pcp051_od4_s1_boxes rfl pcp051_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
