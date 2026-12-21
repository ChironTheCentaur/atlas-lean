/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP053Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[521/400,21/16]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp053_od4_s0_0 :
    pcp053_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_1 :
    pcp053_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_2 :
    pcp053_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_3 :
    pcp053_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_4 :
    pcp053_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_5 :
    pcp053_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_6 :
    pcp053_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_7 :
    pcp053_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_8 :
    pcp053_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_9 :
    pcp053_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_10 :
    pcp053_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_11 :
    pcp053_odBoxOk 4
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_12 :
    pcp053_odBoxOk 4
      ⟨376, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_13 :
    pcp053_odBoxOk 4
      ⟨754, 755, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_14 :
    pcp053_odBoxOk 4
      ⟨1510, 1511, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s0_15 :
    pcp053_odBoxOk 4
      ⟨6044, 6045, 1024, 49, 15, 2, false⟩ = true := by
  decide +kernel
def pcp053_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 9, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 11, 1, false⟩, ⟨187, 188, 32, 43, 12, 1, false⟩,
   ⟨376, 377, 64, 43, 12, 1, false⟩, ⟨754, 755, 128, 43, 13, 1, false⟩,
   ⟨1510, 1511, 256, 49, 14, 1, false⟩, ⟨6044, 6045, 1024, 49, 15, 2, false⟩]
theorem pcp053_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 4 48 1 6045 1024 40 8 pcp053_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp053_od4_s0 :
    OnRect 1027 1030 2605 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp053_alpha 48 1 4
        40 8 6045 1024) :=
  pcp053_oddSeg 4 40 8 (by decide) 6045 1024 (by decide)
    pcp053_od4_s0_boxes rfl pcp053_od4_s0_ok

theorem pcp053_od4_s1_0 :
    pcp053_odBoxOk 4
      ⟨6381, 6383, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_1 :
    pcp053_odBoxOk 4
      ⟨6383, 6387, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_2 :
    pcp053_odBoxOk 4
      ⟨6387, 6395, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_3 :
    pcp053_odBoxOk 4
      ⟨6395, 6411, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_4 :
    pcp053_odBoxOk 4
      ⟨6411, 6443, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_5 :
    pcp053_odBoxOk 4
      ⟨6443, 6475, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_6 :
    pcp053_odBoxOk 4
      ⟨6475, 6507, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_7 :
    pcp053_odBoxOk 4
      ⟨6507, 6571, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_8 :
    pcp053_odBoxOk 4
      ⟨6571, 6635, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_9 :
    pcp053_odBoxOk 4
      ⟨6635, 6699, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_10 :
    pcp053_odBoxOk 4
      ⟨6699, 6763, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_11 :
    pcp053_odBoxOk 4
      ⟨6763, 6827, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_12 :
    pcp053_odBoxOk 4
      ⟨6827, 6891, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_13 :
    pcp053_odBoxOk 4
      ⟨6891, 6955, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_14 :
    pcp053_odBoxOk 4
      ⟨6955, 7019, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_15 :
    pcp053_odBoxOk 4
      ⟨7019, 7147, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_16 :
    pcp053_odBoxOk 4
      ⟨7147, 7275, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_17 :
    pcp053_odBoxOk 4
      ⟨7275, 7403, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_18 :
    pcp053_odBoxOk 4
      ⟨7403, 7531, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_19 :
    pcp053_odBoxOk 4
      ⟨7531, 7659, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_20 :
    pcp053_odBoxOk 4
      ⟨7659, 7787, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_21 :
    pcp053_odBoxOk 4
      ⟨7787, 7915, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_22 :
    pcp053_odBoxOk 4
      ⟨7915, 8043, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_23 :
    pcp053_odBoxOk 4
      ⟨8043, 8171, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_24 :
    pcp053_odBoxOk 4
      ⟨8171, 8299, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_25 :
    pcp053_odBoxOk 4
      ⟨8299, 8427, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_26 :
    pcp053_odBoxOk 4
      ⟨8427, 8555, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_27 :
    pcp053_odBoxOk 4
      ⟨8555, 8683, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_28 :
    pcp053_odBoxOk 4
      ⟨8683, 8811, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_29 :
    pcp053_odBoxOk 4
      ⟨8811, 8939, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_30 :
    pcp053_odBoxOk 4
      ⟨8939, 9067, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_31 :
    pcp053_odBoxOk 4
      ⟨9067, 9195, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_32 :
    pcp053_odBoxOk 4
      ⟨9195, 9323, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_33 :
    pcp053_odBoxOk 4
      ⟨9323, 9451, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_34 :
    pcp053_odBoxOk 4
      ⟨9451, 9579, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_35 :
    pcp053_odBoxOk 4
      ⟨9579, 9707, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_36 :
    pcp053_odBoxOk 4
      ⟨9707, 9835, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_37 :
    pcp053_odBoxOk 4
      ⟨9835, 9963, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_38 :
    pcp053_odBoxOk 4
      ⟨9963, 10091, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_39 :
    pcp053_odBoxOk 4
      ⟨10091, 10219, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_40 :
    pcp053_odBoxOk 4
      ⟨10219, 10347, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_41 :
    pcp053_odBoxOk 4
      ⟨10347, 10475, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_42 :
    pcp053_odBoxOk 4
      ⟨10475, 10603, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_43 :
    pcp053_odBoxOk 4
      ⟨10603, 10731, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_44 :
    pcp053_odBoxOk 4
      ⟨10731, 10859, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_45 :
    pcp053_odBoxOk 4
      ⟨10859, 11115, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_46 :
    pcp053_odBoxOk 4
      ⟨11115, 11371, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_47 :
    pcp053_odBoxOk 4
      ⟨11371, 11627, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_48 :
    pcp053_odBoxOk 4
      ⟨11627, 11883, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_49 :
    pcp053_odBoxOk 4
      ⟨11883, 12139, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_50 :
    pcp053_odBoxOk 4
      ⟨12139, 12395, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_51 :
    pcp053_odBoxOk 4
      ⟨12395, 12651, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_52 :
    pcp053_odBoxOk 4
      ⟨12651, 12907, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_53 :
    pcp053_odBoxOk 4
      ⟨12907, 13163, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_54 :
    pcp053_odBoxOk 4
      ⟨13163, 13419, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_55 :
    pcp053_odBoxOk 4
      ⟨13419, 13675, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_56 :
    pcp053_odBoxOk 4
      ⟨13675, 13931, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_57 :
    pcp053_odBoxOk 4
      ⟨13931, 14187, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_58 :
    pcp053_odBoxOk 4
      ⟨14187, 14443, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_59 :
    pcp053_odBoxOk 4
      ⟨14443, 14699, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_60 :
    pcp053_odBoxOk 4
      ⟨14699, 14955, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_61 :
    pcp053_odBoxOk 4
      ⟨14955, 15211, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_62 :
    pcp053_odBoxOk 4
      ⟨15211, 15723, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_63 :
    pcp053_odBoxOk 4
      ⟨15723, 16235, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_64 :
    pcp053_odBoxOk 4
      ⟨16235, 16747, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_65 :
    pcp053_odBoxOk 4
      ⟨16747, 17259, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_66 :
    pcp053_odBoxOk 4
      ⟨17259, 17771, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_67 :
    pcp053_odBoxOk 4
      ⟨17771, 18283, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_68 :
    pcp053_odBoxOk 4
      ⟨18283, 18795, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_69 :
    pcp053_odBoxOk 4
      ⟨18795, 19307, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_70 :
    pcp053_odBoxOk 4
      ⟨19307, 19819, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_71 :
    pcp053_odBoxOk 4
      ⟨19819, 20331, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_72 :
    pcp053_odBoxOk 4
      ⟨20331, 20843, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_73 :
    pcp053_odBoxOk 4
      ⟨20843, 21355, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_74 :
    pcp053_odBoxOk 4
      ⟨21355, 21867, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_75 :
    pcp053_odBoxOk 4
      ⟨21867, 22891, 1024, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_76 :
    pcp053_odBoxOk 4
      ⟨22891, 23915, 1024, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_77 :
    pcp053_odBoxOk 4
      ⟨23915, 24939, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_78 :
    pcp053_odBoxOk 4
      ⟨24939, 25963, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_79 :
    pcp053_odBoxOk 4
      ⟨25963, 26987, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_80 :
    pcp053_odBoxOk 4
      ⟨26987, 28011, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_81 :
    pcp053_odBoxOk 4
      ⟨28011, 29035, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_82 :
    pcp053_odBoxOk 4
      ⟨29035, 30059, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_83 :
    pcp053_odBoxOk 4
      ⟨30059, 31083, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_84 :
    pcp053_odBoxOk 4
      ⟨31083, 32107, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_85 :
    pcp053_odBoxOk 4
      ⟨32107, 33131, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_86 :
    pcp053_odBoxOk 4
      ⟨33131, 34155, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_87 :
    pcp053_odBoxOk 4
      ⟨34155, 36203, 1024, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_88 :
    pcp053_odBoxOk 4
      ⟨36203, 38251, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_89 :
    pcp053_odBoxOk 4
      ⟨38251, 40299, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_90 :
    pcp053_odBoxOk 4
      ⟨40299, 42347, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_91 :
    pcp053_odBoxOk 4
      ⟨42347, 44395, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_92 :
    pcp053_odBoxOk 4
      ⟨44395, 46443, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od4_s1_93 :
    pcp053_odBoxOk 4
      ⟨46443, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp053_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6381, 6383, 1024, 48, 14, 1, false⟩, ⟨6383, 6387, 1024, 48, 13, 1, false⟩,
   ⟨6387, 6395, 1024, 42, 12, 1, false⟩, ⟨6395, 6411, 1024, 42, 11, 1, false⟩,
   ⟨6411, 6443, 1024, 42, 12, 1, false⟩, ⟨6443, 6475, 1024, 42, 10, 1, false⟩,
   ⟨6475, 6507, 1024, 42, 10, 1, false⟩, ⟨6507, 6571, 1024, 42, 12, 1, false⟩,
   ⟨6571, 6635, 1024, 42, 10, 1, false⟩, ⟨6635, 6699, 1024, 42, 9, 1, false⟩,
   ⟨6699, 6763, 1024, 42, 9, 1, false⟩, ⟨6763, 6827, 1024, 42, 8, 1, false⟩,
   ⟨6827, 6891, 1024, 42, 8, 1, false⟩, ⟨6891, 6955, 1024, 42, 8, 1, false⟩,
   ⟨6955, 7019, 1024, 42, 7, 1, false⟩, ⟨7019, 7147, 1024, 42, 10, 1, false⟩,
   ⟨7147, 7275, 1024, 42, 9, 1, false⟩, ⟨7275, 7403, 1024, 41, 8, 1, false⟩,
   ⟨7403, 7531, 1024, 41, 8, 1, false⟩, ⟨7531, 7659, 1024, 41, 7, 1, false⟩,
   ⟨7659, 7787, 1024, 41, 7, 1, false⟩, ⟨7787, 7915, 1024, 41, 7, 1, false⟩,
   ⟨7915, 8043, 1024, 41, 7, 1, false⟩, ⟨8043, 8171, 1024, 41, 7, 1, false⟩,
   ⟨8171, 8299, 1024, 41, 7, 1, false⟩, ⟨8299, 8427, 1024, 40, 7, 1, false⟩,
   ⟨8427, 8555, 1024, 40, 7, 1, false⟩, ⟨8555, 8683, 1024, 40, 7, 1, false⟩,
   ⟨8683, 8811, 1024, 40, 7, 1, false⟩, ⟨8811, 8939, 1024, 40, 7, 1, false⟩,
   ⟨8939, 9067, 1024, 40, 7, 1, false⟩, ⟨9067, 9195, 1024, 40, 7, 1, false⟩,
   ⟨9195, 9323, 1024, 40, 6, 1, false⟩, ⟨9323, 9451, 1024, 39, 6, 1, false⟩,
   ⟨9451, 9579, 1024, 39, 6, 1, false⟩, ⟨9579, 9707, 1024, 39, 6, 1, false⟩,
   ⟨9707, 9835, 1024, 39, 6, 1, false⟩, ⟨9835, 9963, 1024, 39, 6, 1, false⟩,
   ⟨9963, 10091, 1024, 39, 6, 1, false⟩, ⟨10091, 10219, 1024, 39, 6, 1, false⟩,
   ⟨10219, 10347, 1024, 39, 6, 1, false⟩, ⟨10347, 10475, 1024, 38, 6, 1, false⟩,
   ⟨10475, 10603, 1024, 38, 6, 1, false⟩, ⟨10603, 10731, 1024, 38, 6, 1, false⟩,
   ⟨10731, 10859, 1024, 38, 5, 1, false⟩, ⟨10859, 11115, 1024, 38, 9, 1, false⟩,
   ⟨11115, 11371, 1024, 38, 8, 1, false⟩, ⟨11371, 11627, 1024, 37, 7, 1, false⟩,
   ⟨11627, 11883, 1024, 37, 7, 1, false⟩, ⟨11883, 12139, 1024, 37, 7, 1, false⟩,
   ⟨12139, 12395, 1024, 37, 7, 1, false⟩, ⟨12395, 12651, 1024, 36, 6, 1, false⟩,
   ⟨12651, 12907, 1024, 36, 6, 1, false⟩, ⟨12907, 13163, 1024, 36, 6, 1, false⟩,
   ⟨13163, 13419, 1024, 36, 5, 1, false⟩, ⟨13419, 13675, 1024, 35, 5, 1, false⟩,
   ⟨13675, 13931, 1024, 35, 5, 1, false⟩, ⟨13931, 14187, 1024, 35, 5, 1, false⟩,
   ⟨14187, 14443, 1024, 35, 5, 1, false⟩, ⟨14443, 14699, 1024, 34, 5, 1, false⟩]
def pcp053_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨14699, 14955, 1024, 34, 5, 1, false⟩, ⟨14955, 15211, 1024, 34, 5, 1, false⟩,
   ⟨15211, 15723, 1024, 34, 8, 1, false⟩, ⟨15723, 16235, 1024, 33, 6, 1, false⟩,
   ⟨16235, 16747, 1024, 33, 6, 1, false⟩, ⟨16747, 17259, 1024, 32, 5, 1, false⟩,
   ⟨17259, 17771, 1024, 32, 5, 1, false⟩, ⟨17771, 18283, 1024, 31, 5, 1, false⟩,
   ⟨18283, 18795, 1024, 31, 5, 1, false⟩, ⟨18795, 19307, 1024, 30, 5, 1, false⟩,
   ⟨19307, 19819, 1024, 30, 5, 1, false⟩, ⟨19819, 20331, 1024, 29, 5, 1, false⟩,
   ⟨20331, 20843, 1024, 29, 4, 1, false⟩, ⟨20843, 21355, 1024, 28, 4, 1, false⟩,
   ⟨21355, 21867, 1024, 28, 6, 0, false⟩, ⟨21867, 22891, 1024, 27, 7, 1, false⟩,
   ⟨22891, 23915, 1024, 26, 6, 1, false⟩, ⟨23915, 24939, 1024, 25, 5, 1, false⟩,
   ⟨24939, 25963, 1024, 24, 6, 0, false⟩, ⟨25963, 26987, 1024, 23, 5, 0, false⟩,
   ⟨26987, 28011, 1024, 22, 5, 0, false⟩, ⟨28011, 29035, 1024, 21, 5, 0, false⟩,
   ⟨29035, 30059, 1024, 20, 5, 0, false⟩, ⟨30059, 31083, 1024, 19, 4, 0, false⟩,
   ⟨31083, 32107, 1024, 18, 4, 0, false⟩, ⟨32107, 33131, 1024, 17, 4, 0, false⟩,
   ⟨33131, 34155, 1024, 16, 4, 0, false⟩, ⟨34155, 36203, 1024, 15, 7, 1, false⟩,
   ⟨36203, 38251, 1024, 13, 6, 0, false⟩, ⟨38251, 40299, 1024, 11, 5, 0, false⟩,
   ⟨40299, 42347, 1024, 9, 5, 0, false⟩, ⟨42347, 44395, 1024, 7, 5, 0, false⟩,
   ⟨44395, 46443, 1024, 5, 4, 0, false⟩, ⟨46443, 49152, 1024, 3, 3, 0, false⟩]
def pcp053_od4_s1_boxes : List OddFastBox :=
  pcp053_od4_s1_boxes_c0 ++ pcp053_od4_s1_boxes_c1
private theorem pcp053_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 4 48 1 49152 1024
      14699 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 4 48 1 49152 1024
      6381 1024 (pcp053_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_59 <|
  hr
private theorem pcp053_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 4 48 1 49152 1024
      14699 1024 pcp053_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od4_s1_93 <|
  checkOddSegFast_nil (by decide)
theorem pcp053_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 4 48 1 49152 1024
      6381 1024 pcp053_od4_s1_boxes = true :=
  pcp053_od4_s1_ok_s0 <|
  pcp053_od4_s1_ok_last

theorem pcp053_od4_s1 :
    OnRect 1027 1030 2605 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp053_alpha 48 1 4
        6381 1024 49152 1024) :=
  pcp053_oddSeg 4 6381 1024 (by decide) 49152 1024 (by decide)
    pcp053_od4_s1_boxes rfl pcp053_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
