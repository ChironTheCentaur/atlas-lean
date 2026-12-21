/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP120Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[21/16,263/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp120_od4_s0_0 :
    pcp120_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_1 :
    pcp120_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_2 :
    pcp120_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_3 :
    pcp120_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_4 :
    pcp120_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_5 :
    pcp120_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_6 :
    pcp120_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_7 :
    pcp120_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_8 :
    pcp120_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_9 :
    pcp120_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_10 :
    pcp120_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_11 :
    pcp120_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_12 :
    pcp120_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_13 :
    pcp120_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_14 :
    pcp120_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_15 :
    pcp120_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_16 :
    pcp120_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_17 :
    pcp120_odBoxOk 4
      ⟨385, 386, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_18 :
    pcp120_odBoxOk 4
      ⟨772, 773, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_19 :
    pcp120_odBoxOk 4
      ⟨1546, 1547, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_20 :
    pcp120_odBoxOk 4
      ⟨3094, 3095, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s0_21 :
    pcp120_odBoxOk 4
      ⟨6190, 6191, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
def pcp120_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 9, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 9, 1, false⟩, ⟨187, 188, 32, 43, 9, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨382, 383, 64, 43, 11, 1, false⟩,
   ⟨383, 384, 64, 43, 11, 1, false⟩, ⟨384, 385, 64, 42, 12, 1, false⟩,
   ⟨385, 386, 64, 42, 14, 1, false⟩, ⟨772, 773, 128, 42, 13, 1, false⟩,
   ⟨1546, 1547, 256, 48, 14, 1, false⟩, ⟨3094, 3095, 512, 48, 14, 1, false⟩,
   ⟨6190, 6191, 1024, 48, 15, 1, false⟩]
theorem pcp120_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 4 48 1 6191 1024 40 8 pcp120_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp120_od4_s0 :
    OnRect 1027 1030 2625 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp120_alpha 48 1 4
        40 8 6191 1024) :=
  pcp120_oddSeg 4 40 8 (by decide) 6191 1024 (by decide)
    pcp120_od4_s0_boxes rfl pcp120_od4_s0_ok

theorem pcp120_od4_s1_0 :
    pcp120_odBoxOk 4
      ⟨6255, 6257, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_1 :
    pcp120_odBoxOk 4
      ⟨6257, 6261, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_2 :
    pcp120_odBoxOk 4
      ⟨6261, 6269, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_3 :
    pcp120_odBoxOk 4
      ⟨6269, 6285, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_4 :
    pcp120_odBoxOk 4
      ⟨6285, 6301, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_5 :
    pcp120_odBoxOk 4
      ⟨6301, 6333, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_6 :
    pcp120_odBoxOk 4
      ⟨6333, 6365, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_7 :
    pcp120_odBoxOk 4
      ⟨6365, 6397, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_8 :
    pcp120_odBoxOk 4
      ⟨6397, 6429, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_9 :
    pcp120_odBoxOk 4
      ⟨6429, 6461, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_10 :
    pcp120_odBoxOk 4
      ⟨6461, 6525, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_11 :
    pcp120_odBoxOk 4
      ⟨6525, 6589, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_12 :
    pcp120_odBoxOk 4
      ⟨6589, 6653, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_13 :
    pcp120_odBoxOk 4
      ⟨6653, 6717, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_14 :
    pcp120_odBoxOk 4
      ⟨6717, 6781, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_15 :
    pcp120_odBoxOk 4
      ⟨6781, 6845, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_16 :
    pcp120_odBoxOk 4
      ⟨6845, 6909, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_17 :
    pcp120_odBoxOk 4
      ⟨6909, 6973, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_18 :
    pcp120_odBoxOk 4
      ⟨6973, 7101, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_19 :
    pcp120_odBoxOk 4
      ⟨7101, 7229, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_20 :
    pcp120_odBoxOk 4
      ⟨7229, 7357, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_21 :
    pcp120_odBoxOk 4
      ⟨7357, 7485, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_22 :
    pcp120_odBoxOk 4
      ⟨7485, 7613, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_23 :
    pcp120_odBoxOk 4
      ⟨7613, 7741, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_24 :
    pcp120_odBoxOk 4
      ⟨7741, 7869, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_25 :
    pcp120_odBoxOk 4
      ⟨7869, 7997, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_26 :
    pcp120_odBoxOk 4
      ⟨7997, 8125, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_27 :
    pcp120_odBoxOk 4
      ⟨8125, 8253, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_28 :
    pcp120_odBoxOk 4
      ⟨8253, 8381, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_29 :
    pcp120_odBoxOk 4
      ⟨8381, 8509, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_30 :
    pcp120_odBoxOk 4
      ⟨8509, 8637, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_31 :
    pcp120_odBoxOk 4
      ⟨8637, 8765, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_32 :
    pcp120_odBoxOk 4
      ⟨8765, 8893, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_33 :
    pcp120_odBoxOk 4
      ⟨8893, 9021, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_34 :
    pcp120_odBoxOk 4
      ⟨9021, 9149, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_35 :
    pcp120_odBoxOk 4
      ⟨9149, 9277, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_36 :
    pcp120_odBoxOk 4
      ⟨9277, 9405, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_37 :
    pcp120_odBoxOk 4
      ⟨9405, 9533, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_38 :
    pcp120_odBoxOk 4
      ⟨9533, 9661, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_39 :
    pcp120_odBoxOk 4
      ⟨9661, 9789, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_40 :
    pcp120_odBoxOk 4
      ⟨9789, 9917, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_41 :
    pcp120_odBoxOk 4
      ⟨9917, 10045, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_42 :
    pcp120_odBoxOk 4
      ⟨10045, 10173, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_43 :
    pcp120_odBoxOk 4
      ⟨10173, 10301, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_44 :
    pcp120_odBoxOk 4
      ⟨10301, 10429, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_45 :
    pcp120_odBoxOk 4
      ⟨10429, 10557, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_46 :
    pcp120_odBoxOk 4
      ⟨10557, 10685, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_47 :
    pcp120_odBoxOk 4
      ⟨10685, 10813, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_48 :
    pcp120_odBoxOk 4
      ⟨10813, 11069, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_49 :
    pcp120_odBoxOk 4
      ⟨11069, 11325, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_50 :
    pcp120_odBoxOk 4
      ⟨11325, 11581, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_51 :
    pcp120_odBoxOk 4
      ⟨11581, 11837, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_52 :
    pcp120_odBoxOk 4
      ⟨11837, 12093, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_53 :
    pcp120_odBoxOk 4
      ⟨12093, 12349, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_54 :
    pcp120_odBoxOk 4
      ⟨12349, 12605, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_55 :
    pcp120_odBoxOk 4
      ⟨12605, 12861, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_56 :
    pcp120_odBoxOk 4
      ⟨12861, 13117, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_57 :
    pcp120_odBoxOk 4
      ⟨13117, 13373, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_58 :
    pcp120_odBoxOk 4
      ⟨13373, 13629, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_59 :
    pcp120_odBoxOk 4
      ⟨13629, 13885, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_60 :
    pcp120_odBoxOk 4
      ⟨13885, 14141, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_61 :
    pcp120_odBoxOk 4
      ⟨14141, 14397, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_62 :
    pcp120_odBoxOk 4
      ⟨14397, 14653, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_63 :
    pcp120_odBoxOk 4
      ⟨14653, 14909, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_64 :
    pcp120_odBoxOk 4
      ⟨14909, 15165, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_65 :
    pcp120_odBoxOk 4
      ⟨15165, 15677, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_66 :
    pcp120_odBoxOk 4
      ⟨15677, 16189, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_67 :
    pcp120_odBoxOk 4
      ⟨16189, 16701, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_68 :
    pcp120_odBoxOk 4
      ⟨16701, 17213, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_69 :
    pcp120_odBoxOk 4
      ⟨17213, 17725, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_70 :
    pcp120_odBoxOk 4
      ⟨17725, 18237, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_71 :
    pcp120_odBoxOk 4
      ⟨18237, 18749, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_72 :
    pcp120_odBoxOk 4
      ⟨18749, 19261, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_73 :
    pcp120_odBoxOk 4
      ⟨19261, 19773, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_74 :
    pcp120_odBoxOk 4
      ⟨19773, 20285, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_75 :
    pcp120_odBoxOk 4
      ⟨20285, 20797, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_76 :
    pcp120_odBoxOk 4
      ⟨20797, 21309, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_77 :
    pcp120_odBoxOk 4
      ⟨21309, 21821, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_78 :
    pcp120_odBoxOk 4
      ⟨21821, 22845, 1024, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_79 :
    pcp120_odBoxOk 4
      ⟨22845, 23869, 1024, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_80 :
    pcp120_odBoxOk 4
      ⟨23869, 24893, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_81 :
    pcp120_odBoxOk 4
      ⟨24893, 25917, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_82 :
    pcp120_odBoxOk 4
      ⟨25917, 26941, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_83 :
    pcp120_odBoxOk 4
      ⟨26941, 27965, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_84 :
    pcp120_odBoxOk 4
      ⟨27965, 28989, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_85 :
    pcp120_odBoxOk 4
      ⟨28989, 30013, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_86 :
    pcp120_odBoxOk 4
      ⟨30013, 31037, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_87 :
    pcp120_odBoxOk 4
      ⟨31037, 32061, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_88 :
    pcp120_odBoxOk 4
      ⟨32061, 33085, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_89 :
    pcp120_odBoxOk 4
      ⟨33085, 34109, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_90 :
    pcp120_odBoxOk 4
      ⟨34109, 36157, 1024, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_91 :
    pcp120_odBoxOk 4
      ⟨36157, 38205, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_92 :
    pcp120_odBoxOk 4
      ⟨38205, 40253, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_93 :
    pcp120_odBoxOk 4
      ⟨40253, 42301, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_94 :
    pcp120_odBoxOk 4
      ⟨42301, 44349, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_95 :
    pcp120_odBoxOk 4
      ⟨44349, 46397, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp120_od4_s1_96 :
    pcp120_odBoxOk 4
      ⟨46397, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp120_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6255, 6257, 1024, 48, 12, 1, false⟩, ⟨6257, 6261, 1024, 48, 12, 1, false⟩,
   ⟨6261, 6269, 1024, 42, 12, 1, false⟩, ⟨6269, 6285, 1024, 42, 12, 1, false⟩,
   ⟨6285, 6301, 1024, 42, 11, 1, false⟩, ⟨6301, 6333, 1024, 42, 13, 1, false⟩,
   ⟨6333, 6365, 1024, 42, 11, 1, false⟩, ⟨6365, 6397, 1024, 42, 10, 1, false⟩,
   ⟨6397, 6429, 1024, 42, 10, 1, false⟩, ⟨6429, 6461, 1024, 42, 9, 1, false⟩,
   ⟨6461, 6525, 1024, 42, 11, 1, false⟩, ⟨6525, 6589, 1024, 42, 10, 1, false⟩,
   ⟨6589, 6653, 1024, 42, 9, 1, false⟩, ⟨6653, 6717, 1024, 42, 9, 1, false⟩,
   ⟨6717, 6781, 1024, 42, 8, 1, false⟩, ⟨6781, 6845, 1024, 42, 8, 1, false⟩,
   ⟨6845, 6909, 1024, 42, 8, 1, false⟩, ⟨6909, 6973, 1024, 42, 7, 1, false⟩,
   ⟨6973, 7101, 1024, 42, 10, 1, false⟩, ⟨7101, 7229, 1024, 42, 9, 1, false⟩,
   ⟨7229, 7357, 1024, 41, 8, 1, false⟩, ⟨7357, 7485, 1024, 41, 8, 1, false⟩,
   ⟨7485, 7613, 1024, 41, 7, 1, false⟩, ⟨7613, 7741, 1024, 41, 7, 1, false⟩,
   ⟨7741, 7869, 1024, 41, 7, 1, false⟩, ⟨7869, 7997, 1024, 41, 7, 1, false⟩,
   ⟨7997, 8125, 1024, 41, 7, 1, false⟩, ⟨8125, 8253, 1024, 41, 7, 1, false⟩,
   ⟨8253, 8381, 1024, 40, 7, 1, false⟩, ⟨8381, 8509, 1024, 40, 7, 1, false⟩,
   ⟨8509, 8637, 1024, 40, 7, 1, false⟩, ⟨8637, 8765, 1024, 40, 7, 1, false⟩,
   ⟨8765, 8893, 1024, 40, 7, 1, false⟩, ⟨8893, 9021, 1024, 40, 7, 1, false⟩,
   ⟨9021, 9149, 1024, 40, 6, 1, false⟩, ⟨9149, 9277, 1024, 40, 6, 1, false⟩,
   ⟨9277, 9405, 1024, 39, 6, 1, false⟩, ⟨9405, 9533, 1024, 39, 6, 1, false⟩,
   ⟨9533, 9661, 1024, 39, 6, 1, false⟩, ⟨9661, 9789, 1024, 39, 6, 1, false⟩,
   ⟨9789, 9917, 1024, 39, 6, 1, false⟩, ⟨9917, 10045, 1024, 39, 6, 1, false⟩,
   ⟨10045, 10173, 1024, 39, 6, 1, false⟩, ⟨10173, 10301, 1024, 39, 6, 1, false⟩,
   ⟨10301, 10429, 1024, 38, 6, 1, false⟩, ⟨10429, 10557, 1024, 38, 6, 1, false⟩,
   ⟨10557, 10685, 1024, 38, 5, 1, false⟩, ⟨10685, 10813, 1024, 38, 5, 1, false⟩,
   ⟨10813, 11069, 1024, 38, 9, 1, false⟩, ⟨11069, 11325, 1024, 38, 8, 1, false⟩,
   ⟨11325, 11581, 1024, 37, 7, 1, false⟩, ⟨11581, 11837, 1024, 37, 7, 1, false⟩,
   ⟨11837, 12093, 1024, 37, 7, 1, false⟩, ⟨12093, 12349, 1024, 37, 7, 1, false⟩,
   ⟨12349, 12605, 1024, 36, 6, 1, false⟩, ⟨12605, 12861, 1024, 36, 6, 1, false⟩,
   ⟨12861, 13117, 1024, 36, 6, 1, false⟩, ⟨13117, 13373, 1024, 36, 5, 1, false⟩,
   ⟨13373, 13629, 1024, 35, 5, 1, false⟩, ⟨13629, 13885, 1024, 35, 5, 1, false⟩]
def pcp120_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨13885, 14141, 1024, 35, 5, 1, false⟩, ⟨14141, 14397, 1024, 35, 5, 1, false⟩,
   ⟨14397, 14653, 1024, 34, 5, 1, false⟩, ⟨14653, 14909, 1024, 34, 5, 1, false⟩,
   ⟨14909, 15165, 1024, 34, 5, 1, false⟩, ⟨15165, 15677, 1024, 34, 9, 1, false⟩,
   ⟨15677, 16189, 1024, 33, 6, 1, false⟩, ⟨16189, 16701, 1024, 33, 6, 1, false⟩,
   ⟨16701, 17213, 1024, 32, 5, 1, false⟩, ⟨17213, 17725, 1024, 32, 5, 1, false⟩,
   ⟨17725, 18237, 1024, 31, 5, 1, false⟩, ⟨18237, 18749, 1024, 31, 6, 0, false⟩,
   ⟨18749, 19261, 1024, 30, 5, 0, false⟩, ⟨19261, 19773, 1024, 30, 5, 0, false⟩,
   ⟨19773, 20285, 1024, 29, 5, 0, false⟩, ⟨20285, 20797, 1024, 29, 5, 0, false⟩,
   ⟨20797, 21309, 1024, 28, 5, 0, false⟩, ⟨21309, 21821, 1024, 28, 5, 0, false⟩,
   ⟨21821, 22845, 1024, 27, 7, 1, false⟩, ⟨22845, 23869, 1024, 26, 7, 0, false⟩,
   ⟨23869, 24893, 1024, 25, 5, 0, false⟩, ⟨24893, 25917, 1024, 24, 5, 0, false⟩,
   ⟨25917, 26941, 1024, 23, 5, 0, false⟩, ⟨26941, 27965, 1024, 22, 5, 0, false⟩,
   ⟨27965, 28989, 1024, 21, 5, 0, false⟩, ⟨28989, 30013, 1024, 20, 4, 0, false⟩,
   ⟨30013, 31037, 1024, 19, 4, 0, false⟩, ⟨31037, 32061, 1024, 18, 4, 0, false⟩,
   ⟨32061, 33085, 1024, 17, 4, 0, false⟩, ⟨33085, 34109, 1024, 16, 4, 0, false⟩,
   ⟨34109, 36157, 1024, 15, 7, 1, false⟩, ⟨36157, 38205, 1024, 13, 6, 0, false⟩,
   ⟨38205, 40253, 1024, 11, 5, 0, false⟩, ⟨40253, 42301, 1024, 9, 5, 0, false⟩,
   ⟨42301, 44349, 1024, 7, 5, 0, false⟩, ⟨44349, 46397, 1024, 5, 4, 0, false⟩,
   ⟨46397, 49152, 1024, 3, 3, 0, false⟩]
def pcp120_od4_s1_boxes : List OddFastBox :=
  pcp120_od4_s1_boxes_c0 ++ pcp120_od4_s1_boxes_c1
private theorem pcp120_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 4 48 1 49152 1024
      13885 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 4 48 1 49152 1024
      6255 1024 (pcp120_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_59 <|
  hr
private theorem pcp120_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 4 48 1 49152 1024
      13885 1024 pcp120_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp120_od4_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp120_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp120_pPos pcp120_pNeg pcp120_pPosCol pcp120_pNegCol
      1027 1030 2625 2630 2000 4 48 1 49152 1024
      6255 1024 pcp120_od4_s1_boxes = true :=
  pcp120_od4_s1_ok_s0 <|
  pcp120_od4_s1_ok_last

theorem pcp120_od4_s1 :
    OnRect 1027 1030 2625 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp120_alpha 48 1 4
        6255 1024 49152 1024) :=
  pcp120_oddSeg 4 6255 1024 (by decide) 49152 1024 (by decide)
    pcp120_od4_s1_boxes rfl pcp120_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
