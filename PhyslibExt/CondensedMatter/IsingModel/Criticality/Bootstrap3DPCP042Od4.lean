/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 4 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od4_s0_0 :
    pcp042_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_1 :
    pcp042_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_2 :
    pcp042_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_3 :
    pcp042_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_4 :
    pcp042_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_5 :
    pcp042_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_6 :
    pcp042_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_7 :
    pcp042_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_8 :
    pcp042_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_9 :
    pcp042_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_10 :
    pcp042_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_11 :
    pcp042_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_12 :
    pcp042_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_13 :
    pcp042_odBoxOk 4
      ⟨380, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_14 :
    pcp042_odBoxOk 4
      ⟨381, 382, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_15 :
    pcp042_odBoxOk 4
      ⟨764, 765, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s0_16 :
    pcp042_odBoxOk 4
      ⟨6120, 6121, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp042_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 11, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 12, 1, false⟩,
   ⟨380, 381, 64, 43, 12, 1, false⟩, ⟨381, 382, 64, 43, 13, 1, false⟩,
   ⟨764, 765, 128, 43, 15, 1, false⟩, ⟨6120, 6121, 1024, 49, 15, 1, false⟩]
theorem pcp042_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 4 48 1 6121 1024 40 8 pcp042_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od4_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 4
        40 8 6121 1024) :=
  pcp042_oddSeg 4 40 8 (by decide) 6121 1024 (by decide)
    pcp042_od4_s0_boxes rfl pcp042_od4_s0_ok

theorem pcp042_od4_s1_0 :
    pcp042_odBoxOk 4
      ⟨6361, 6363, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_1 :
    pcp042_odBoxOk 4
      ⟨6363, 6367, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_2 :
    pcp042_odBoxOk 4
      ⟨6367, 6375, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_3 :
    pcp042_odBoxOk 4
      ⟨6375, 6391, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_4 :
    pcp042_odBoxOk 4
      ⟨6391, 6423, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_5 :
    pcp042_odBoxOk 4
      ⟨6423, 6455, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_6 :
    pcp042_odBoxOk 4
      ⟨6455, 6487, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_7 :
    pcp042_odBoxOk 4
      ⟨6487, 6551, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_8 :
    pcp042_odBoxOk 4
      ⟨6551, 6615, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_9 :
    pcp042_odBoxOk 4
      ⟨6615, 6679, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_10 :
    pcp042_odBoxOk 4
      ⟨6679, 6743, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_11 :
    pcp042_odBoxOk 4
      ⟨6743, 6807, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_12 :
    pcp042_odBoxOk 4
      ⟨6807, 6871, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_13 :
    pcp042_odBoxOk 4
      ⟨6871, 6935, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_14 :
    pcp042_odBoxOk 4
      ⟨6935, 7063, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_15 :
    pcp042_odBoxOk 4
      ⟨7063, 7191, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_16 :
    pcp042_odBoxOk 4
      ⟨7191, 7319, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_17 :
    pcp042_odBoxOk 4
      ⟨7319, 7447, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_18 :
    pcp042_odBoxOk 4
      ⟨7447, 7575, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_19 :
    pcp042_odBoxOk 4
      ⟨7575, 7703, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_20 :
    pcp042_odBoxOk 4
      ⟨7703, 7831, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_21 :
    pcp042_odBoxOk 4
      ⟨7831, 7959, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_22 :
    pcp042_odBoxOk 4
      ⟨7959, 8087, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_23 :
    pcp042_odBoxOk 4
      ⟨8087, 8215, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_24 :
    pcp042_odBoxOk 4
      ⟨8215, 8343, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_25 :
    pcp042_odBoxOk 4
      ⟨8343, 8471, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_26 :
    pcp042_odBoxOk 4
      ⟨8471, 8599, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_27 :
    pcp042_odBoxOk 4
      ⟨8599, 8727, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_28 :
    pcp042_odBoxOk 4
      ⟨8727, 8855, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_29 :
    pcp042_odBoxOk 4
      ⟨8855, 8983, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_30 :
    pcp042_odBoxOk 4
      ⟨8983, 9111, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_31 :
    pcp042_odBoxOk 4
      ⟨9111, 9239, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_32 :
    pcp042_odBoxOk 4
      ⟨9239, 9367, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_33 :
    pcp042_odBoxOk 4
      ⟨9367, 9495, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_34 :
    pcp042_odBoxOk 4
      ⟨9495, 9623, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_35 :
    pcp042_odBoxOk 4
      ⟨9623, 9751, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_36 :
    pcp042_odBoxOk 4
      ⟨9751, 9879, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_37 :
    pcp042_odBoxOk 4
      ⟨9879, 10007, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_38 :
    pcp042_odBoxOk 4
      ⟨10007, 10135, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_39 :
    pcp042_odBoxOk 4
      ⟨10135, 10263, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_40 :
    pcp042_odBoxOk 4
      ⟨10263, 10391, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_41 :
    pcp042_odBoxOk 4
      ⟨10391, 10519, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_42 :
    pcp042_odBoxOk 4
      ⟨10519, 10647, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_43 :
    pcp042_odBoxOk 4
      ⟨10647, 10775, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_44 :
    pcp042_odBoxOk 4
      ⟨10775, 10903, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_45 :
    pcp042_odBoxOk 4
      ⟨10903, 11031, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_46 :
    pcp042_odBoxOk 4
      ⟨11031, 11159, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_47 :
    pcp042_odBoxOk 4
      ⟨11159, 11287, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_48 :
    pcp042_odBoxOk 4
      ⟨11287, 11415, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_49 :
    pcp042_odBoxOk 4
      ⟨11415, 11543, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_50 :
    pcp042_odBoxOk 4
      ⟨11543, 11671, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_51 :
    pcp042_odBoxOk 4
      ⟨11671, 11799, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_52 :
    pcp042_odBoxOk 4
      ⟨11799, 11927, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_53 :
    pcp042_odBoxOk 4
      ⟨11927, 12183, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_54 :
    pcp042_odBoxOk 4
      ⟨12183, 12439, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_55 :
    pcp042_odBoxOk 4
      ⟨12439, 12695, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_56 :
    pcp042_odBoxOk 4
      ⟨12695, 12951, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_57 :
    pcp042_odBoxOk 4
      ⟨12951, 13207, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_58 :
    pcp042_odBoxOk 4
      ⟨13207, 13463, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_59 :
    pcp042_odBoxOk 4
      ⟨13463, 13719, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_60 :
    pcp042_odBoxOk 4
      ⟨13719, 13975, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_61 :
    pcp042_odBoxOk 4
      ⟨13975, 14231, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_62 :
    pcp042_odBoxOk 4
      ⟨14231, 14487, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_63 :
    pcp042_odBoxOk 4
      ⟨14487, 14743, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_64 :
    pcp042_odBoxOk 4
      ⟨14743, 14999, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_65 :
    pcp042_odBoxOk 4
      ⟨14999, 15255, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_66 :
    pcp042_odBoxOk 4
      ⟨15255, 15767, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_67 :
    pcp042_odBoxOk 4
      ⟨15767, 16279, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_68 :
    pcp042_odBoxOk 4
      ⟨16279, 16791, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_69 :
    pcp042_odBoxOk 4
      ⟨16791, 17303, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_70 :
    pcp042_odBoxOk 4
      ⟨17303, 17815, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_71 :
    pcp042_odBoxOk 4
      ⟨17815, 18327, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_72 :
    pcp042_odBoxOk 4
      ⟨18327, 18839, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_73 :
    pcp042_odBoxOk 4
      ⟨18839, 19351, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_74 :
    pcp042_odBoxOk 4
      ⟨19351, 19863, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_75 :
    pcp042_odBoxOk 4
      ⟨19863, 20375, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_76 :
    pcp042_odBoxOk 4
      ⟨20375, 20887, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_77 :
    pcp042_odBoxOk 4
      ⟨20887, 21911, 1024, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_78 :
    pcp042_odBoxOk 4
      ⟨21911, 22935, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_79 :
    pcp042_odBoxOk 4
      ⟨22935, 23959, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_80 :
    pcp042_odBoxOk 4
      ⟨23959, 24983, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_81 :
    pcp042_odBoxOk 4
      ⟨24983, 26007, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_82 :
    pcp042_odBoxOk 4
      ⟨26007, 27031, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_83 :
    pcp042_odBoxOk 4
      ⟨27031, 28055, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_84 :
    pcp042_odBoxOk 4
      ⟨28055, 29079, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_85 :
    pcp042_odBoxOk 4
      ⟨29079, 30103, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_86 :
    pcp042_odBoxOk 4
      ⟨30103, 31127, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_87 :
    pcp042_odBoxOk 4
      ⟨31127, 32151, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_88 :
    pcp042_odBoxOk 4
      ⟨32151, 33175, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_89 :
    pcp042_odBoxOk 4
      ⟨33175, 35223, 1024, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_90 :
    pcp042_odBoxOk 4
      ⟨35223, 37271, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_91 :
    pcp042_odBoxOk 4
      ⟨37271, 39319, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_92 :
    pcp042_odBoxOk 4
      ⟨39319, 41367, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_93 :
    pcp042_odBoxOk 4
      ⟨41367, 43415, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_94 :
    pcp042_odBoxOk 4
      ⟨43415, 45463, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_95 :
    pcp042_odBoxOk 4
      ⟨90926, 94615, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od4_s1_96 :
    pcp042_odBoxOk 4
      ⟨94615, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6361, 6363, 1024, 48, 12, 1, false⟩, ⟨6363, 6367, 1024, 48, 12, 1, false⟩,
   ⟨6367, 6375, 1024, 42, 12, 1, false⟩, ⟨6375, 6391, 1024, 42, 11, 1, false⟩,
   ⟨6391, 6423, 1024, 42, 12, 1, false⟩, ⟨6423, 6455, 1024, 42, 11, 1, false⟩,
   ⟨6455, 6487, 1024, 42, 10, 1, false⟩, ⟨6487, 6551, 1024, 42, 12, 1, false⟩,
   ⟨6551, 6615, 1024, 42, 10, 1, false⟩, ⟨6615, 6679, 1024, 42, 9, 1, false⟩,
   ⟨6679, 6743, 1024, 42, 9, 1, false⟩, ⟨6743, 6807, 1024, 42, 9, 1, false⟩,
   ⟨6807, 6871, 1024, 42, 9, 1, false⟩, ⟨6871, 6935, 1024, 42, 8, 1, false⟩,
   ⟨6935, 7063, 1024, 42, 11, 1, false⟩, ⟨7063, 7191, 1024, 42, 9, 1, false⟩,
   ⟨7191, 7319, 1024, 41, 9, 1, false⟩, ⟨7319, 7447, 1024, 41, 8, 1, false⟩,
   ⟨7447, 7575, 1024, 41, 8, 1, false⟩, ⟨7575, 7703, 1024, 41, 7, 1, false⟩,
   ⟨7703, 7831, 1024, 41, 7, 1, false⟩, ⟨7831, 7959, 1024, 41, 7, 1, false⟩,
   ⟨7959, 8087, 1024, 41, 7, 1, false⟩, ⟨8087, 8215, 1024, 41, 7, 1, false⟩,
   ⟨8215, 8343, 1024, 40, 7, 1, false⟩, ⟨8343, 8471, 1024, 40, 7, 1, false⟩,
   ⟨8471, 8599, 1024, 40, 7, 1, false⟩, ⟨8599, 8727, 1024, 40, 7, 1, false⟩,
   ⟨8727, 8855, 1024, 40, 7, 1, false⟩, ⟨8855, 8983, 1024, 40, 7, 1, false⟩,
   ⟨8983, 9111, 1024, 40, 7, 1, false⟩, ⟨9111, 9239, 1024, 40, 7, 1, false⟩,
   ⟨9239, 9367, 1024, 39, 7, 1, false⟩, ⟨9367, 9495, 1024, 39, 7, 1, false⟩,
   ⟨9495, 9623, 1024, 39, 7, 1, false⟩, ⟨9623, 9751, 1024, 39, 7, 1, false⟩,
   ⟨9751, 9879, 1024, 39, 7, 1, false⟩, ⟨9879, 10007, 1024, 39, 7, 1, false⟩,
   ⟨10007, 10135, 1024, 39, 7, 1, false⟩, ⟨10135, 10263, 1024, 39, 7, 1, false⟩,
   ⟨10263, 10391, 1024, 38, 7, 1, false⟩, ⟨10391, 10519, 1024, 38, 7, 1, false⟩,
   ⟨10519, 10647, 1024, 38, 7, 1, false⟩, ⟨10647, 10775, 1024, 38, 7, 1, false⟩,
   ⟨10775, 10903, 1024, 38, 7, 1, false⟩, ⟨10903, 11031, 1024, 38, 7, 1, false⟩,
   ⟨11031, 11159, 1024, 38, 6, 1, false⟩, ⟨11159, 11287, 1024, 38, 6, 1, false⟩,
   ⟨11287, 11415, 1024, 37, 6, 1, false⟩, ⟨11415, 11543, 1024, 37, 6, 1, false⟩,
   ⟨11543, 11671, 1024, 37, 6, 1, false⟩, ⟨11671, 11799, 1024, 37, 6, 1, false⟩,
   ⟨11799, 11927, 1024, 37, 6, 1, false⟩, ⟨11927, 12183, 1024, 37, 9, 1, false⟩,
   ⟨12183, 12439, 1024, 37, 7, 1, false⟩, ⟨12439, 12695, 1024, 36, 7, 1, false⟩,
   ⟨12695, 12951, 1024, 36, 7, 1, false⟩, ⟨12951, 13207, 1024, 36, 6, 1, false⟩,
   ⟨13207, 13463, 1024, 36, 6, 1, false⟩, ⟨13463, 13719, 1024, 35, 6, 1, false⟩]
def pcp042_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨13719, 13975, 1024, 35, 5, 1, false⟩, ⟨13975, 14231, 1024, 35, 5, 1, false⟩,
   ⟨14231, 14487, 1024, 35, 5, 1, false⟩, ⟨14487, 14743, 1024, 34, 5, 1, false⟩,
   ⟨14743, 14999, 1024, 34, 5, 1, false⟩, ⟨14999, 15255, 1024, 34, 5, 1, false⟩,
   ⟨15255, 15767, 1024, 34, 8, 1, false⟩, ⟨15767, 16279, 1024, 33, 6, 1, false⟩,
   ⟨16279, 16791, 1024, 33, 5, 1, false⟩, ⟨16791, 17303, 1024, 32, 5, 1, false⟩,
   ⟨17303, 17815, 1024, 32, 5, 1, false⟩, ⟨17815, 18327, 1024, 31, 5, 1, false⟩,
   ⟨18327, 18839, 1024, 31, 5, 1, false⟩, ⟨18839, 19351, 1024, 30, 5, 1, false⟩,
   ⟨19351, 19863, 1024, 30, 5, 1, false⟩, ⟨19863, 20375, 1024, 29, 4, 1, false⟩,
   ⟨20375, 20887, 1024, 29, 4, 1, false⟩, ⟨20887, 21911, 1024, 28, 8, 1, false⟩,
   ⟨21911, 22935, 1024, 27, 5, 1, false⟩, ⟨22935, 23959, 1024, 26, 5, 1, false⟩,
   ⟨23959, 24983, 1024, 25, 5, 1, false⟩, ⟨24983, 26007, 1024, 24, 5, 0, false⟩,
   ⟨26007, 27031, 1024, 23, 5, 0, false⟩, ⟨27031, 28055, 1024, 22, 5, 0, false⟩,
   ⟨28055, 29079, 1024, 21, 5, 0, false⟩, ⟨29079, 30103, 1024, 20, 4, 0, false⟩,
   ⟨30103, 31127, 1024, 19, 4, 0, false⟩, ⟨31127, 32151, 1024, 18, 4, 0, false⟩,
   ⟨32151, 33175, 1024, 17, 4, 0, false⟩, ⟨33175, 35223, 1024, 16, 6, 1, false⟩,
   ⟨35223, 37271, 1024, 14, 5, 0, false⟩, ⟨37271, 39319, 1024, 12, 5, 0, false⟩,
   ⟨39319, 41367, 1024, 10, 5, 0, false⟩, ⟨41367, 43415, 1024, 8, 4, 0, false⟩,
   ⟨43415, 45463, 1024, 6, 4, 0, false⟩, ⟨90926, 94615, 2048, 4, 3, 0, false⟩,
   ⟨94615, 98304, 2048, 2, 2, 0, false⟩]
def pcp042_od4_s1_boxes : List OddFastBox :=
  pcp042_od4_s1_boxes_c0 ++ pcp042_od4_s1_boxes_c1
private theorem pcp042_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 4 48 1 98304 2048
      13719 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 4 48 1 98304 2048
      6361 1024 (pcp042_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_59 <|
  hr
private theorem pcp042_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 4 48 1 98304 2048
      13719 1024 pcp042_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od4_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp042_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 4 48 1 98304 2048
      6361 1024 pcp042_od4_s1_boxes = true :=
  pcp042_od4_s1_ok_s0 <|
  pcp042_od4_s1_ok_last

theorem pcp042_od4_s1 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 4
        6361 1024 98304 2048) :=
  pcp042_oddSeg 4 6361 1024 (by decide) 98304 2048 (by decide)
    pcp042_od4_s1_boxes rfl pcp042_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
