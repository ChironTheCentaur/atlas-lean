/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP078Core

/-!
# Parent Odd Continuum Chunk 3 for `[1021/2000,64/125]x[103/80,519/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp078_od3_s0_0 :
    pcp078_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od3_s0_1 :
    pcp078_odBoxOk 3
      ⟨129, 130, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od3_s0_2 :
    pcp078_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp078_od3_s0_3 :
    pcp078_odBoxOk 3
      ⟨262, 263, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od3_s0_4 :
    pcp078_odBoxOk 3
      ⟨263, 264, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp078_od3_s0_5 :
    pcp078_odBoxOk 3
      ⟨528, 529, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp078_od3_s0_6 :
    pcp078_odBoxOk 3
      ⟨1058, 1059, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp078_od3_s0_7 :
    pcp078_odBoxOk 3
      ⟨4236, 4237, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp078_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 15, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 4, true⟩, ⟨262, 263, 64, 44, 15, 1, true⟩,
   ⟨263, 264, 64, 44, 14, 4, true⟩, ⟨528, 529, 128, 44, 14, 4, true⟩,
   ⟨1058, 1059, 256, 50, 16, 4, true⟩, ⟨4236, 4237, 1024, 50, 16, 5, true⟩]
theorem pcp078_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 3 48 1 4237 1024 128 32 pcp078_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp078_od3_s0 :
    OnRect 1021 1024 2575 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 3
        128 32 4237 1024) :=
  pcp078_oddSeg 3 128 32 (by decide) 4237 1024 (by decide)
    pcp078_od3_s0_boxes rfl pcp078_od3_s0_ok

theorem pcp078_od3_s1_0 :
    pcp078_odBoxOk 3
      ⟨5021, 5023, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_1 :
    pcp078_odBoxOk 3
      ⟨5023, 5027, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_2 :
    pcp078_odBoxOk 3
      ⟨5027, 5035, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_3 :
    pcp078_odBoxOk 3
      ⟨5035, 5051, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_4 :
    pcp078_odBoxOk 3
      ⟨5051, 5083, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_5 :
    pcp078_odBoxOk 3
      ⟨5083, 5115, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_6 :
    pcp078_odBoxOk 3
      ⟨5115, 5147, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_7 :
    pcp078_odBoxOk 3
      ⟨5147, 5179, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_8 :
    pcp078_odBoxOk 3
      ⟨5179, 5211, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_9 :
    pcp078_odBoxOk 3
      ⟨5211, 5275, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_10 :
    pcp078_odBoxOk 3
      ⟨5275, 5339, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_11 :
    pcp078_odBoxOk 3
      ⟨5339, 5403, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_12 :
    pcp078_odBoxOk 3
      ⟨5403, 5467, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_13 :
    pcp078_odBoxOk 3
      ⟨5467, 5531, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_14 :
    pcp078_odBoxOk 3
      ⟨5531, 5595, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_15 :
    pcp078_odBoxOk 3
      ⟨5595, 5659, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_16 :
    pcp078_odBoxOk 3
      ⟨5659, 5723, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_17 :
    pcp078_odBoxOk 3
      ⟨5723, 5787, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_18 :
    pcp078_odBoxOk 3
      ⟨5787, 5915, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_19 :
    pcp078_odBoxOk 3
      ⟨5915, 6043, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_20 :
    pcp078_odBoxOk 3
      ⟨6043, 6171, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_21 :
    pcp078_odBoxOk 3
      ⟨6171, 6299, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_22 :
    pcp078_odBoxOk 3
      ⟨6299, 6427, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_23 :
    pcp078_odBoxOk 3
      ⟨6427, 6555, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_24 :
    pcp078_odBoxOk 3
      ⟨6555, 6683, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_25 :
    pcp078_odBoxOk 3
      ⟨6683, 6811, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_26 :
    pcp078_odBoxOk 3
      ⟨6811, 6939, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_27 :
    pcp078_odBoxOk 3
      ⟨6939, 7067, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_28 :
    pcp078_odBoxOk 3
      ⟨7067, 7195, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_29 :
    pcp078_odBoxOk 3
      ⟨7195, 7323, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_30 :
    pcp078_odBoxOk 3
      ⟨7323, 7579, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_31 :
    pcp078_odBoxOk 3
      ⟨7579, 7835, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_32 :
    pcp078_odBoxOk 3
      ⟨7835, 8091, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_33 :
    pcp078_odBoxOk 3
      ⟨8091, 8347, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_34 :
    pcp078_odBoxOk 3
      ⟨8347, 8603, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_35 :
    pcp078_odBoxOk 3
      ⟨8603, 8859, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_36 :
    pcp078_odBoxOk 3
      ⟨8859, 9115, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_37 :
    pcp078_odBoxOk 3
      ⟨9115, 9371, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_38 :
    pcp078_odBoxOk 3
      ⟨9371, 9627, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_39 :
    pcp078_odBoxOk 3
      ⟨9627, 9883, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_40 :
    pcp078_odBoxOk 3
      ⟨9883, 10139, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_41 :
    pcp078_odBoxOk 3
      ⟨10139, 10395, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_42 :
    pcp078_odBoxOk 3
      ⟨10395, 10907, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_43 :
    pcp078_odBoxOk 3
      ⟨10907, 11419, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_44 :
    pcp078_odBoxOk 3
      ⟨11419, 11931, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_45 :
    pcp078_odBoxOk 3
      ⟨11931, 12443, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_46 :
    pcp078_odBoxOk 3
      ⟨12443, 12955, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_47 :
    pcp078_odBoxOk 3
      ⟨12955, 13467, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_48 :
    pcp078_odBoxOk 3
      ⟨13467, 13979, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_49 :
    pcp078_odBoxOk 3
      ⟨13979, 14491, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_50 :
    pcp078_odBoxOk 3
      ⟨14491, 15003, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_51 :
    pcp078_odBoxOk 3
      ⟨15003, 15515, 1024, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_52 :
    pcp078_odBoxOk 3
      ⟨15515, 16027, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_53 :
    pcp078_odBoxOk 3
      ⟨16027, 16539, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_54 :
    pcp078_odBoxOk 3
      ⟨16539, 17563, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_55 :
    pcp078_odBoxOk 3
      ⟨17563, 18587, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_56 :
    pcp078_odBoxOk 3
      ⟨18587, 19611, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_57 :
    pcp078_odBoxOk 3
      ⟨19611, 20635, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_58 :
    pcp078_odBoxOk 3
      ⟨20635, 21659, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_59 :
    pcp078_odBoxOk 3
      ⟨21659, 22683, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_60 :
    pcp078_odBoxOk 3
      ⟨22683, 23707, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_61 :
    pcp078_odBoxOk 3
      ⟨23707, 24731, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_62 :
    pcp078_odBoxOk 3
      ⟨24731, 25755, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_63 :
    pcp078_odBoxOk 3
      ⟨25755, 26779, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_64 :
    pcp078_odBoxOk 3
      ⟨26779, 27803, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_65 :
    pcp078_odBoxOk 3
      ⟨27803, 28827, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_66 :
    pcp078_odBoxOk 3
      ⟨28827, 30875, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_67 :
    pcp078_odBoxOk 3
      ⟨30875, 32923, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_68 :
    pcp078_odBoxOk 3
      ⟨32923, 34971, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_69 :
    pcp078_odBoxOk 3
      ⟨34971, 37019, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_70 :
    pcp078_odBoxOk 3
      ⟨37019, 39067, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_71 :
    pcp078_odBoxOk 3
      ⟨39067, 41115, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_72 :
    pcp078_odBoxOk 3
      ⟨41115, 43163, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_73 :
    pcp078_odBoxOk 3
      ⟨43163, 45211, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_74 :
    pcp078_odBoxOk 3
      ⟨90422, 94363, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od3_s1_75 :
    pcp078_odBoxOk 3
      ⟨94363, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp078_od3_s1_boxes : List OddFastBox :=
  [⟨5021, 5023, 1024, 50, 13, 1, false⟩, ⟨5023, 5027, 1024, 50, 13, 1, false⟩,
   ⟨5027, 5035, 1024, 44, 12, 1, false⟩, ⟨5035, 5051, 1024, 44, 12, 1, false⟩,
   ⟨5051, 5083, 1024, 44, 13, 1, false⟩, ⟨5083, 5115, 1024, 44, 11, 1, false⟩,
   ⟨5115, 5147, 1024, 44, 11, 1, false⟩, ⟨5147, 5179, 1024, 43, 11, 1, false⟩,
   ⟨5179, 5211, 1024, 43, 10, 1, false⟩, ⟨5211, 5275, 1024, 43, 12, 1, false⟩,
   ⟨5275, 5339, 1024, 43, 11, 1, false⟩, ⟨5339, 5403, 1024, 43, 10, 1, false⟩,
   ⟨5403, 5467, 1024, 43, 10, 1, false⟩, ⟨5467, 5531, 1024, 43, 9, 1, false⟩,
   ⟨5531, 5595, 1024, 43, 9, 1, false⟩, ⟨5595, 5659, 1024, 43, 9, 1, false⟩,
   ⟨5659, 5723, 1024, 43, 9, 1, false⟩, ⟨5723, 5787, 1024, 43, 8, 1, false⟩,
   ⟨5787, 5915, 1024, 43, 11, 1, false⟩, ⟨5915, 6043, 1024, 43, 9, 1, false⟩,
   ⟨6043, 6171, 1024, 43, 9, 1, false⟩, ⟨6171, 6299, 1024, 42, 8, 1, false⟩,
   ⟨6299, 6427, 1024, 42, 8, 1, false⟩, ⟨6427, 6555, 1024, 42, 8, 1, false⟩,
   ⟨6555, 6683, 1024, 42, 7, 1, false⟩, ⟨6683, 6811, 1024, 42, 7, 1, false⟩,
   ⟨6811, 6939, 1024, 42, 7, 1, false⟩, ⟨6939, 7067, 1024, 42, 7, 1, false⟩,
   ⟨7067, 7195, 1024, 42, 7, 1, false⟩, ⟨7195, 7323, 1024, 41, 6, 1, false⟩,
   ⟨7323, 7579, 1024, 41, 9, 1, false⟩, ⟨7579, 7835, 1024, 41, 7, 1, false⟩,
   ⟨7835, 8091, 1024, 41, 7, 1, false⟩, ⟨8091, 8347, 1024, 41, 7, 1, false⟩,
   ⟨8347, 8603, 1024, 40, 6, 1, false⟩, ⟨8603, 8859, 1024, 40, 6, 1, false⟩,
   ⟨8859, 9115, 1024, 40, 6, 1, false⟩, ⟨9115, 9371, 1024, 40, 6, 1, false⟩,
   ⟨9371, 9627, 1024, 39, 5, 1, false⟩, ⟨9627, 9883, 1024, 39, 5, 1, false⟩,
   ⟨9883, 10139, 1024, 39, 5, 1, false⟩, ⟨10139, 10395, 1024, 39, 5, 1, false⟩,
   ⟨10395, 10907, 1024, 38, 8, 1, false⟩, ⟨10907, 11419, 1024, 38, 7, 1, false⟩,
   ⟨11419, 11931, 1024, 37, 6, 1, false⟩, ⟨11931, 12443, 1024, 37, 5, 1, false⟩,
   ⟨12443, 12955, 1024, 36, 5, 1, false⟩, ⟨12955, 13467, 1024, 36, 5, 1, false⟩,
   ⟨13467, 13979, 1024, 35, 5, 1, false⟩, ⟨13979, 14491, 1024, 35, 5, 1, false⟩,
   ⟨14491, 15003, 1024, 34, 5, 1, false⟩, ⟨15003, 15515, 1024, 34, 4, 1, false⟩,
   ⟨15515, 16027, 1024, 33, 6, 0, false⟩, ⟨16027, 16539, 1024, 33, 5, 0, false⟩,
   ⟨16539, 17563, 1024, 32, 7, 1, false⟩, ⟨17563, 18587, 1024, 31, 6, 1, false⟩,
   ⟨18587, 19611, 1024, 30, 8, 0, false⟩, ⟨19611, 20635, 1024, 29, 6, 0, false⟩,
   ⟨20635, 21659, 1024, 28, 5, 0, false⟩, ⟨21659, 22683, 1024, 27, 5, 0, false⟩,
   ⟨22683, 23707, 1024, 26, 5, 0, false⟩, ⟨23707, 24731, 1024, 25, 4, 0, false⟩,
   ⟨24731, 25755, 1024, 24, 4, 0, false⟩, ⟨25755, 26779, 1024, 23, 4, 0, false⟩,
   ⟨26779, 27803, 1024, 22, 4, 0, false⟩, ⟨27803, 28827, 1024, 21, 4, 0, false⟩,
   ⟨28827, 30875, 1024, 20, 7, 0, false⟩, ⟨30875, 32923, 1024, 18, 5, 0, false⟩,
   ⟨32923, 34971, 1024, 16, 5, 0, false⟩, ⟨34971, 37019, 1024, 14, 5, 0, false⟩,
   ⟨37019, 39067, 1024, 12, 4, 0, false⟩, ⟨39067, 41115, 1024, 10, 4, 0, false⟩,
   ⟨41115, 43163, 1024, 8, 4, 0, false⟩, ⟨43163, 45211, 1024, 6, 4, 0, false⟩,
   ⟨90422, 94363, 2048, 4, 3, 0, false⟩, ⟨94363, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp078_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 3 48 1 98304 2048 5021 1024 pcp078_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od3_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp078_od3_s1 :
    OnRect 1021 1024 2575 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 3
        5021 1024 98304 2048) :=
  pcp078_oddSeg 3 5021 1024 (by decide) 98304 2048 (by decide)
    pcp078_od3_s1_boxes rfl pcp078_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
