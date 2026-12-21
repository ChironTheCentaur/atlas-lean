/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP059Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,324/625]x[651/500,2619/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp059_od6_s0_0 :
    pcp059_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 5, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_1 :
    pcp059_odBoxOk 6
      ⟨113, 114, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_2 :
    pcp059_odBoxOk 6
      ⟨228, 229, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_3 :
    pcp059_odBoxOk 6
      ⟨229, 230, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_4 :
    pcp059_odBoxOk 6
      ⟨230, 231, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_5 :
    pcp059_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_6 :
    pcp059_odBoxOk 6
      ⟨232, 233, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_7 :
    pcp059_odBoxOk 6
      ⟨233, 234, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_8 :
    pcp059_odBoxOk 6
      ⟨468, 469, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_9 :
    pcp059_odBoxOk 6
      ⟨469, 470, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_10 :
    pcp059_odBoxOk 6
      ⟨470, 471, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_11 :
    pcp059_odBoxOk 6
      ⟨471, 472, 64, 41, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_12 :
    pcp059_odBoxOk 6
      ⟨472, 473, 64, 41, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_13 :
    pcp059_odBoxOk 6
      ⟨946, 947, 128, 41, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_14 :
    pcp059_odBoxOk 6
      ⟨1894, 1895, 256, 47, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_15 :
    pcp059_odBoxOk 6
      ⟨1895, 1896, 256, 47, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s0_16 :
    pcp059_odBoxOk 6
      ⟨7584, 7585, 1024, 47, 16, 5, true⟩ = true := by
  decide +kernel
def pcp059_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 13, 5, true⟩, ⟨113, 114, 16, 41, 13, 1, true⟩,
   ⟨228, 229, 32, 41, 10, 1, true⟩, ⟨229, 230, 32, 41, 11, 1, true⟩,
   ⟨230, 231, 32, 41, 11, 1, true⟩, ⟨231, 232, 32, 41, 11, 1, true⟩,
   ⟨232, 233, 32, 41, 12, 1, true⟩, ⟨233, 234, 32, 41, 13, 1, true⟩,
   ⟨468, 469, 64, 41, 12, 1, true⟩, ⟨469, 470, 64, 41, 12, 1, true⟩,
   ⟨470, 471, 64, 41, 13, 1, true⟩, ⟨471, 472, 64, 41, 15, 1, true⟩,
   ⟨472, 473, 64, 41, 15, 5, true⟩, ⟨946, 947, 128, 41, 15, 4, true⟩,
   ⟨1894, 1895, 256, 47, 15, 4, true⟩, ⟨1895, 1896, 256, 47, 15, 5, true⟩,
   ⟨7584, 7585, 1024, 47, 16, 5, true⟩]
theorem pcp059_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 6 48 1 7585 1024 112 16 pcp059_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp059_od6_s0 :
    OnRect 5170 5184 13020 13095 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 6
        112 16 7585 1024) :=
  pcp059_oddSeg 6 112 16 (by decide) 7585 1024 (by decide)
    pcp059_od6_s0_boxes rfl pcp059_od6_s0_ok

theorem pcp059_od6_s1_0 :
    pcp059_odBoxOk 6
      ⟨7617, 7619, 1024, 47, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_1 :
    pcp059_odBoxOk 6
      ⟨7619, 7623, 1024, 47, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_2 :
    pcp059_odBoxOk 6
      ⟨7623, 7631, 1024, 41, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_3 :
    pcp059_odBoxOk 6
      ⟨7631, 7639, 1024, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_4 :
    pcp059_odBoxOk 6
      ⟨7639, 7655, 1024, 41, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_5 :
    pcp059_odBoxOk 6
      ⟨7655, 7671, 1024, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_6 :
    pcp059_odBoxOk 6
      ⟨7671, 7687, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_7 :
    pcp059_odBoxOk 6
      ⟨7687, 7703, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_8 :
    pcp059_odBoxOk 6
      ⟨7703, 7719, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_9 :
    pcp059_odBoxOk 6
      ⟨7719, 7751, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_10 :
    pcp059_odBoxOk 6
      ⟨7751, 7783, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_11 :
    pcp059_odBoxOk 6
      ⟨7783, 7815, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_12 :
    pcp059_odBoxOk 6
      ⟨7815, 7847, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_13 :
    pcp059_odBoxOk 6
      ⟨7847, 7879, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_14 :
    pcp059_odBoxOk 6
      ⟨7879, 7943, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_15 :
    pcp059_odBoxOk 6
      ⟨7943, 8007, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_16 :
    pcp059_odBoxOk 6
      ⟨8007, 8071, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_17 :
    pcp059_odBoxOk 6
      ⟨8071, 8135, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_18 :
    pcp059_odBoxOk 6
      ⟨8135, 8199, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_19 :
    pcp059_odBoxOk 6
      ⟨8199, 8263, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_20 :
    pcp059_odBoxOk 6
      ⟨8263, 8327, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_21 :
    pcp059_odBoxOk 6
      ⟨8327, 8455, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_22 :
    pcp059_odBoxOk 6
      ⟨8455, 8583, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_23 :
    pcp059_odBoxOk 6
      ⟨8583, 8711, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_24 :
    pcp059_odBoxOk 6
      ⟨8711, 8839, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_25 :
    pcp059_odBoxOk 6
      ⟨8839, 8967, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_26 :
    pcp059_odBoxOk 6
      ⟨8967, 9095, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_27 :
    pcp059_odBoxOk 6
      ⟨9095, 9223, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_28 :
    pcp059_odBoxOk 6
      ⟨9223, 9351, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_29 :
    pcp059_odBoxOk 6
      ⟨9351, 9479, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_30 :
    pcp059_odBoxOk 6
      ⟨9479, 9607, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_31 :
    pcp059_odBoxOk 6
      ⟨9607, 9735, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_32 :
    pcp059_odBoxOk 6
      ⟨9735, 9863, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_33 :
    pcp059_odBoxOk 6
      ⟨9863, 10119, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_34 :
    pcp059_odBoxOk 6
      ⟨10119, 10375, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_35 :
    pcp059_odBoxOk 6
      ⟨10375, 10631, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_36 :
    pcp059_odBoxOk 6
      ⟨10631, 10887, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_37 :
    pcp059_odBoxOk 6
      ⟨10887, 11143, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_38 :
    pcp059_odBoxOk 6
      ⟨11143, 11399, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_39 :
    pcp059_odBoxOk 6
      ⟨11399, 11655, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_40 :
    pcp059_odBoxOk 6
      ⟨11655, 11911, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_41 :
    pcp059_odBoxOk 6
      ⟨11911, 12167, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_42 :
    pcp059_odBoxOk 6
      ⟨12167, 12423, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_43 :
    pcp059_odBoxOk 6
      ⟨12423, 12679, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_44 :
    pcp059_odBoxOk 6
      ⟨12679, 12935, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_45 :
    pcp059_odBoxOk 6
      ⟨12935, 13191, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_46 :
    pcp059_odBoxOk 6
      ⟨13191, 13703, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_47 :
    pcp059_odBoxOk 6
      ⟨13703, 14215, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_48 :
    pcp059_odBoxOk 6
      ⟨14215, 14727, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_49 :
    pcp059_odBoxOk 6
      ⟨14727, 15239, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_50 :
    pcp059_odBoxOk 6
      ⟨15239, 15751, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_51 :
    pcp059_odBoxOk 6
      ⟨15751, 16263, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_52 :
    pcp059_odBoxOk 6
      ⟨16263, 16775, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_53 :
    pcp059_odBoxOk 6
      ⟨16775, 17287, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_54 :
    pcp059_odBoxOk 6
      ⟨17287, 18311, 1024, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_55 :
    pcp059_odBoxOk 6
      ⟨18311, 19335, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_56 :
    pcp059_odBoxOk 6
      ⟨19335, 20359, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_57 :
    pcp059_odBoxOk 6
      ⟨20359, 21383, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_58 :
    pcp059_odBoxOk 6
      ⟨21383, 22407, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_59 :
    pcp059_odBoxOk 6
      ⟨22407, 23431, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_60 :
    pcp059_odBoxOk 6
      ⟨23431, 24455, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_61 :
    pcp059_odBoxOk 6
      ⟨24455, 25479, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_62 :
    pcp059_odBoxOk 6
      ⟨25479, 27527, 1024, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_63 :
    pcp059_odBoxOk 6
      ⟨27527, 29575, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_64 :
    pcp059_odBoxOk 6
      ⟨29575, 31623, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_65 :
    pcp059_odBoxOk 6
      ⟨31623, 33671, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_66 :
    pcp059_odBoxOk 6
      ⟨33671, 35719, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_67 :
    pcp059_odBoxOk 6
      ⟨35719, 37767, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_68 :
    pcp059_odBoxOk 6
      ⟨37767, 39815, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_69 :
    pcp059_odBoxOk 6
      ⟨39815, 41863, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_70 :
    pcp059_odBoxOk 6
      ⟨41863, 45959, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od6_s1_71 :
    pcp059_odBoxOk 6
      ⟨45959, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp059_od6_s1_boxes : List OddFastBox :=
  [⟨7617, 7619, 1024, 47, 15, 5, true⟩, ⟨7619, 7623, 1024, 47, 15, 5, true⟩,
   ⟨7623, 7631, 1024, 41, 14, 5, true⟩, ⟨7631, 7639, 1024, 41, 13, 4, true⟩,
   ⟨7639, 7655, 1024, 41, 15, 4, true⟩, ⟨7655, 7671, 1024, 41, 13, 1, true⟩,
   ⟨7671, 7687, 1024, 41, 12, 1, true⟩, ⟨7687, 7703, 1024, 41, 12, 1, false⟩,
   ⟨7703, 7719, 1024, 41, 11, 1, false⟩, ⟨7719, 7751, 1024, 41, 13, 1, false⟩,
   ⟨7751, 7783, 1024, 41, 11, 1, false⟩, ⟨7783, 7815, 1024, 41, 11, 1, false⟩,
   ⟨7815, 7847, 1024, 41, 10, 1, false⟩, ⟨7847, 7879, 1024, 41, 10, 1, false⟩,
   ⟨7879, 7943, 1024, 41, 11, 1, false⟩, ⟨7943, 8007, 1024, 41, 10, 1, false⟩,
   ⟨8007, 8071, 1024, 41, 9, 1, false⟩, ⟨8071, 8135, 1024, 41, 9, 1, false⟩,
   ⟨8135, 8199, 1024, 41, 9, 1, false⟩, ⟨8199, 8263, 1024, 40, 8, 1, false⟩,
   ⟨8263, 8327, 1024, 40, 8, 1, false⟩, ⟨8327, 8455, 1024, 40, 10, 1, false⟩,
   ⟨8455, 8583, 1024, 40, 9, 1, false⟩, ⟨8583, 8711, 1024, 40, 8, 1, false⟩,
   ⟨8711, 8839, 1024, 40, 8, 1, false⟩, ⟨8839, 8967, 1024, 40, 8, 1, false⟩,
   ⟨8967, 9095, 1024, 40, 7, 1, false⟩, ⟨9095, 9223, 1024, 40, 7, 1, false⟩,
   ⟨9223, 9351, 1024, 39, 7, 1, false⟩, ⟨9351, 9479, 1024, 39, 7, 1, false⟩,
   ⟨9479, 9607, 1024, 39, 7, 1, false⟩, ⟨9607, 9735, 1024, 39, 7, 1, false⟩,
   ⟨9735, 9863, 1024, 39, 7, 1, false⟩, ⟨9863, 10119, 1024, 39, 9, 1, false⟩,
   ⟨10119, 10375, 1024, 39, 8, 1, false⟩, ⟨10375, 10631, 1024, 38, 8, 1, false⟩,
   ⟨10631, 10887, 1024, 38, 7, 1, false⟩, ⟨10887, 11143, 1024, 38, 7, 1, false⟩,
   ⟨11143, 11399, 1024, 38, 7, 1, false⟩, ⟨11399, 11655, 1024, 37, 7, 1, false⟩,
   ⟨11655, 11911, 1024, 37, 6, 1, false⟩, ⟨11911, 12167, 1024, 37, 6, 1, false⟩,
   ⟨12167, 12423, 1024, 37, 6, 1, false⟩, ⟨12423, 12679, 1024, 36, 6, 1, false⟩,
   ⟨12679, 12935, 1024, 36, 6, 1, false⟩, ⟨12935, 13191, 1024, 36, 5, 1, false⟩,
   ⟨13191, 13703, 1024, 36, 8, 1, false⟩, ⟨13703, 14215, 1024, 35, 7, 1, false⟩,
   ⟨14215, 14727, 1024, 35, 6, 1, false⟩, ⟨14727, 15239, 1024, 34, 6, 1, false⟩,
   ⟨15239, 15751, 1024, 34, 5, 1, false⟩, ⟨15751, 16263, 1024, 33, 5, 1, false⟩,
   ⟨16263, 16775, 1024, 33, 5, 1, false⟩, ⟨16775, 17287, 1024, 32, 5, 1, false⟩,
   ⟨17287, 18311, 1024, 32, 8, 1, false⟩, ⟨18311, 19335, 1024, 31, 6, 1, false⟩,
   ⟨19335, 20359, 1024, 30, 6, 1, false⟩, ⟨20359, 21383, 1024, 29, 5, 1, false⟩,
   ⟨21383, 22407, 1024, 28, 6, 0, false⟩, ⟨22407, 23431, 1024, 27, 5, 0, false⟩,
   ⟨23431, 24455, 1024, 26, 5, 0, false⟩, ⟨24455, 25479, 1024, 25, 5, 0, false⟩,
   ⟨25479, 27527, 1024, 24, 6, 1, false⟩, ⟨27527, 29575, 1024, 22, 6, 0, false⟩,
   ⟨29575, 31623, 1024, 20, 5, 0, false⟩, ⟨31623, 33671, 1024, 18, 5, 0, false⟩,
   ⟨33671, 35719, 1024, 16, 5, 0, false⟩, ⟨35719, 37767, 1024, 14, 4, 0, false⟩,
   ⟨37767, 39815, 1024, 12, 4, 0, false⟩, ⟨39815, 41863, 1024, 10, 4, 0, false⟩,
   ⟨41863, 45959, 1024, 8, 6, 0, false⟩, ⟨45959, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp059_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 6 48 1 49152 1024 7617 1024 pcp059_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od6_s1_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp059_od6_s1 :
    OnRect 5170 5184 13020 13095 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 6
        7617 1024 49152 1024) :=
  pcp059_oddSeg 6 7617 1024 (by decide) 49152 1024 (by decide)
    pcp059_od6_s1_boxes rfl pcp059_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
