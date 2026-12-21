/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP027Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[2199/1600,69/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp027_od3_s0_0 :
    pcp027_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_1 :
    pcp027_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_2 :
    pcp027_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_3 :
    pcp027_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_4 :
    pcp027_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_5 :
    pcp027_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_6 :
    pcp027_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_7 :
    pcp027_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_8 :
    pcp027_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_9 :
    pcp027_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_10 :
    pcp027_odBoxOk 3
      ⟨277, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_11 :
    pcp027_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_12 :
    pcp027_odBoxOk 3
      ⟨280, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_13 :
    pcp027_odBoxOk 3
      ⟨281, 282, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_14 :
    pcp027_odBoxOk 3
      ⟨1128, 1129, 256, 50, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_15 :
    pcp027_odBoxOk 3
      ⟨2258, 2259, 512, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od3_s0_16 :
    pcp027_odBoxOk 3
      ⟨4518, 4519, 1024, 50, 21, 4, true⟩ = true := by
  decide +kernel
def pcp027_od3_s0_boxes : List OddFastBox :=
  [⟨257, 259, 64, 44, 15, 4, true⟩, ⟨259, 261, 64, 44, 13, 1, true⟩,
   ⟨261, 263, 64, 44, 13, 1, true⟩, ⟨263, 265, 64, 44, 12, 1, true⟩,
   ⟨265, 267, 64, 44, 12, 1, true⟩, ⟨267, 269, 64, 44, 12, 1, true⟩,
   ⟨269, 271, 64, 44, 12, 1, true⟩, ⟨271, 273, 64, 44, 12, 1, true⟩,
   ⟨273, 275, 64, 44, 13, 1, true⟩, ⟨275, 277, 64, 44, 13, 1, true⟩,
   ⟨277, 279, 64, 44, 15, 1, true⟩, ⟨279, 280, 64, 44, 14, 1, true⟩,
   ⟨280, 281, 64, 44, 15, 1, true⟩, ⟨281, 282, 64, 44, 15, 4, true⟩,
   ⟨1128, 1129, 256, 50, 14, 4, true⟩, ⟨2258, 2259, 512, 50, 16, 4, true⟩,
   ⟨4518, 4519, 1024, 50, 21, 4, true⟩]
theorem pcp027_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 3 48 1 4519 1024 257 64 pcp027_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od3_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 3
        257 64 4519 1024) :=
  pcp027_oddSeg 3 257 64 (by decide) 4519 1024 (by decide)
    pcp027_od3_s0_boxes rfl pcp027_od3_s0_ok

theorem pcp027_od3_s1_0 :
    pcp027_odBoxOk 3
      ⟨4903, 4905, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_1 :
    pcp027_odBoxOk 3
      ⟨4905, 4909, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_2 :
    pcp027_odBoxOk 3
      ⟨4909, 4917, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_3 :
    pcp027_odBoxOk 3
      ⟨4917, 4933, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_4 :
    pcp027_odBoxOk 3
      ⟨4933, 4949, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_5 :
    pcp027_odBoxOk 3
      ⟨4949, 4981, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_6 :
    pcp027_odBoxOk 3
      ⟨4981, 5013, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_7 :
    pcp027_odBoxOk 3
      ⟨5013, 5045, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_8 :
    pcp027_odBoxOk 3
      ⟨5045, 5077, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_9 :
    pcp027_odBoxOk 3
      ⟨5077, 5109, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_10 :
    pcp027_odBoxOk 3
      ⟨5109, 5141, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_11 :
    pcp027_odBoxOk 3
      ⟨5141, 5205, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_12 :
    pcp027_odBoxOk 3
      ⟨5205, 5269, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_13 :
    pcp027_odBoxOk 3
      ⟨5269, 5333, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_14 :
    pcp027_odBoxOk 3
      ⟨5333, 5397, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_15 :
    pcp027_odBoxOk 3
      ⟨5397, 5461, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_16 :
    pcp027_odBoxOk 3
      ⟨5461, 5525, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_17 :
    pcp027_odBoxOk 3
      ⟨5525, 5589, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_18 :
    pcp027_odBoxOk 3
      ⟨5589, 5653, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_19 :
    pcp027_odBoxOk 3
      ⟨5653, 5717, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_20 :
    pcp027_odBoxOk 3
      ⟨5717, 5845, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_21 :
    pcp027_odBoxOk 3
      ⟨5845, 5973, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_22 :
    pcp027_odBoxOk 3
      ⟨5973, 6101, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_23 :
    pcp027_odBoxOk 3
      ⟨6101, 6229, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_24 :
    pcp027_odBoxOk 3
      ⟨6229, 6357, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_25 :
    pcp027_odBoxOk 3
      ⟨6357, 6485, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_26 :
    pcp027_odBoxOk 3
      ⟨6485, 6613, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_27 :
    pcp027_odBoxOk 3
      ⟨6613, 6741, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_28 :
    pcp027_odBoxOk 3
      ⟨6741, 6869, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_29 :
    pcp027_odBoxOk 3
      ⟨6869, 6997, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_30 :
    pcp027_odBoxOk 3
      ⟨6997, 7125, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_31 :
    pcp027_odBoxOk 3
      ⟨7125, 7253, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_32 :
    pcp027_odBoxOk 3
      ⟨7253, 7381, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_33 :
    pcp027_odBoxOk 3
      ⟨7381, 7637, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_34 :
    pcp027_odBoxOk 3
      ⟨7637, 7893, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_35 :
    pcp027_odBoxOk 3
      ⟨7893, 8149, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_36 :
    pcp027_odBoxOk 3
      ⟨8149, 8405, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_37 :
    pcp027_odBoxOk 3
      ⟨8405, 8661, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_38 :
    pcp027_odBoxOk 3
      ⟨8661, 8917, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_39 :
    pcp027_odBoxOk 3
      ⟨8917, 9173, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_40 :
    pcp027_odBoxOk 3
      ⟨9173, 9429, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_41 :
    pcp027_odBoxOk 3
      ⟨9429, 9685, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_42 :
    pcp027_odBoxOk 3
      ⟨9685, 9941, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_43 :
    pcp027_odBoxOk 3
      ⟨9941, 10197, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_44 :
    pcp027_odBoxOk 3
      ⟨10197, 10453, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_45 :
    pcp027_odBoxOk 3
      ⟨10453, 10709, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_46 :
    pcp027_odBoxOk 3
      ⟨10709, 10965, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_47 :
    pcp027_odBoxOk 3
      ⟨10965, 11221, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_48 :
    pcp027_odBoxOk 3
      ⟨11221, 11733, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_49 :
    pcp027_odBoxOk 3
      ⟨11733, 12245, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_50 :
    pcp027_odBoxOk 3
      ⟨12245, 12757, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_51 :
    pcp027_odBoxOk 3
      ⟨12757, 13269, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_52 :
    pcp027_odBoxOk 3
      ⟨13269, 13781, 1024, 36, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_53 :
    pcp027_odBoxOk 3
      ⟨13781, 14293, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_54 :
    pcp027_odBoxOk 3
      ⟨14293, 14805, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_55 :
    pcp027_odBoxOk 3
      ⟨14805, 15317, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_56 :
    pcp027_odBoxOk 3
      ⟨15317, 15829, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_57 :
    pcp027_odBoxOk 3
      ⟨15829, 16341, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_58 :
    pcp027_odBoxOk 3
      ⟨16341, 16853, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_59 :
    pcp027_odBoxOk 3
      ⟨16853, 17365, 1024, 32, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_60 :
    pcp027_odBoxOk 3
      ⟨17365, 18389, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_61 :
    pcp027_odBoxOk 3
      ⟨18389, 19413, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_62 :
    pcp027_odBoxOk 3
      ⟨19413, 20437, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_63 :
    pcp027_odBoxOk 3
      ⟨20437, 21461, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_64 :
    pcp027_odBoxOk 3
      ⟨21461, 22485, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_65 :
    pcp027_odBoxOk 3
      ⟨22485, 23509, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_66 :
    pcp027_odBoxOk 3
      ⟨23509, 24533, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_67 :
    pcp027_odBoxOk 3
      ⟨24533, 25557, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_68 :
    pcp027_odBoxOk 3
      ⟨25557, 26581, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_69 :
    pcp027_odBoxOk 3
      ⟨26581, 27605, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_70 :
    pcp027_odBoxOk 3
      ⟨27605, 28629, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_71 :
    pcp027_odBoxOk 3
      ⟨28629, 30677, 1024, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_72 :
    pcp027_odBoxOk 3
      ⟨30677, 32725, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_73 :
    pcp027_odBoxOk 3
      ⟨32725, 34773, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_74 :
    pcp027_odBoxOk 3
      ⟨34773, 36821, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_75 :
    pcp027_odBoxOk 3
      ⟨36821, 38869, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_76 :
    pcp027_odBoxOk 3
      ⟨38869, 40917, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_77 :
    pcp027_odBoxOk 3
      ⟨40917, 42965, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_78 :
    pcp027_odBoxOk 3
      ⟨42965, 45013, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_79 :
    pcp027_odBoxOk 3
      ⟨45013, 47061, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od3_s1_80 :
    pcp027_odBoxOk 3
      ⟨47061, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp027_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨4903, 4905, 1024, 50, 14, 1, false⟩, ⟨4905, 4909, 1024, 50, 13, 1, false⟩,
   ⟨4909, 4917, 1024, 44, 13, 1, false⟩, ⟨4917, 4933, 1024, 44, 13, 1, false⟩,
   ⟨4933, 4949, 1024, 44, 12, 1, false⟩, ⟨4949, 4981, 1024, 44, 14, 1, false⟩,
   ⟨4981, 5013, 1024, 44, 12, 1, false⟩, ⟨5013, 5045, 1024, 44, 12, 1, false⟩,
   ⟨5045, 5077, 1024, 44, 11, 1, false⟩, ⟨5077, 5109, 1024, 44, 11, 1, false⟩,
   ⟨5109, 5141, 1024, 44, 10, 1, false⟩, ⟨5141, 5205, 1024, 43, 12, 1, false⟩,
   ⟨5205, 5269, 1024, 43, 11, 1, false⟩, ⟨5269, 5333, 1024, 43, 10, 1, false⟩,
   ⟨5333, 5397, 1024, 43, 10, 1, false⟩, ⟨5397, 5461, 1024, 43, 10, 1, false⟩,
   ⟨5461, 5525, 1024, 43, 9, 1, false⟩, ⟨5525, 5589, 1024, 43, 9, 1, false⟩,
   ⟨5589, 5653, 1024, 43, 9, 1, false⟩, ⟨5653, 5717, 1024, 43, 9, 1, false⟩,
   ⟨5717, 5845, 1024, 43, 11, 1, false⟩, ⟨5845, 5973, 1024, 43, 10, 1, false⟩,
   ⟨5973, 6101, 1024, 43, 9, 1, false⟩, ⟨6101, 6229, 1024, 43, 9, 1, false⟩,
   ⟨6229, 6357, 1024, 42, 8, 1, false⟩, ⟨6357, 6485, 1024, 42, 8, 1, false⟩,
   ⟨6485, 6613, 1024, 42, 8, 1, false⟩, ⟨6613, 6741, 1024, 42, 8, 1, false⟩,
   ⟨6741, 6869, 1024, 42, 7, 1, false⟩, ⟨6869, 6997, 1024, 42, 7, 1, false⟩,
   ⟨6997, 7125, 1024, 42, 7, 1, false⟩, ⟨7125, 7253, 1024, 42, 7, 1, false⟩,
   ⟨7253, 7381, 1024, 41, 7, 1, false⟩, ⟨7381, 7637, 1024, 41, 10, 1, false⟩,
   ⟨7637, 7893, 1024, 41, 8, 1, false⟩, ⟨7893, 8149, 1024, 41, 8, 1, false⟩,
   ⟨8149, 8405, 1024, 41, 7, 1, false⟩, ⟨8405, 8661, 1024, 40, 7, 1, false⟩,
   ⟨8661, 8917, 1024, 40, 6, 1, false⟩, ⟨8917, 9173, 1024, 40, 6, 1, false⟩,
   ⟨9173, 9429, 1024, 40, 6, 1, false⟩, ⟨9429, 9685, 1024, 39, 6, 1, false⟩,
   ⟨9685, 9941, 1024, 39, 6, 1, false⟩, ⟨9941, 10197, 1024, 39, 6, 1, false⟩,
   ⟨10197, 10453, 1024, 39, 5, 1, false⟩, ⟨10453, 10709, 1024, 38, 5, 1, false⟩,
   ⟨10709, 10965, 1024, 38, 5, 1, false⟩, ⟨10965, 11221, 1024, 38, 5, 1, false⟩,
   ⟨11221, 11733, 1024, 38, 8, 1, false⟩, ⟨11733, 12245, 1024, 37, 7, 1, false⟩,
   ⟨12245, 12757, 1024, 37, 6, 1, false⟩, ⟨12757, 13269, 1024, 36, 6, 1, false⟩,
   ⟨13269, 13781, 1024, 36, 7, 0, false⟩, ⟨13781, 14293, 1024, 35, 6, 0, false⟩,
   ⟨14293, 14805, 1024, 35, 6, 0, false⟩, ⟨14805, 15317, 1024, 34, 5, 0, false⟩,
   ⟨15317, 15829, 1024, 34, 5, 0, false⟩, ⟨15829, 16341, 1024, 33, 5, 0, false⟩,
   ⟨16341, 16853, 1024, 33, 5, 0, false⟩, ⟨16853, 17365, 1024, 32, 4, 0, false⟩]
def pcp027_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨17365, 18389, 1024, 32, 7, 1, false⟩, ⟨18389, 19413, 1024, 31, 6, 0, false⟩,
   ⟨19413, 20437, 1024, 30, 6, 0, false⟩, ⟨20437, 21461, 1024, 29, 5, 0, false⟩,
   ⟨21461, 22485, 1024, 28, 5, 0, false⟩, ⟨22485, 23509, 1024, 27, 5, 0, false⟩,
   ⟨23509, 24533, 1024, 26, 5, 0, false⟩, ⟨24533, 25557, 1024, 25, 4, 0, false⟩,
   ⟨25557, 26581, 1024, 24, 4, 0, false⟩, ⟨26581, 27605, 1024, 23, 4, 0, false⟩,
   ⟨27605, 28629, 1024, 22, 4, 0, false⟩, ⟨28629, 30677, 1024, 21, 7, 0, false⟩,
   ⟨30677, 32725, 1024, 19, 6, 0, false⟩, ⟨32725, 34773, 1024, 17, 5, 0, false⟩,
   ⟨34773, 36821, 1024, 15, 5, 0, false⟩, ⟨36821, 38869, 1024, 13, 5, 0, false⟩,
   ⟨38869, 40917, 1024, 11, 5, 0, false⟩, ⟨40917, 42965, 1024, 9, 4, 0, false⟩,
   ⟨42965, 45013, 1024, 7, 4, 0, false⟩, ⟨45013, 47061, 1024, 5, 4, 0, false⟩,
   ⟨47061, 49152, 1024, 3, 3, 0, false⟩]
def pcp027_od3_s1_boxes : List OddFastBox :=
  pcp027_od3_s1_boxes_c0 ++ pcp027_od3_s1_boxes_c1
private theorem pcp027_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 3 48 1 49152 1024
      17365 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 3 48 1 49152 1024
      4903 1024 (pcp027_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_59 <|
  hr
private theorem pcp027_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 3 48 1 49152 1024
      17365 1024 pcp027_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od3_s1_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp027_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 3 48 1 49152 1024
      4903 1024 pcp027_od3_s1_boxes = true :=
  pcp027_od3_s1_ok_s0 <|
  pcp027_od3_s1_ok_last

theorem pcp027_od3_s1 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 3
        4903 1024 49152 1024) :=
  pcp027_oddSeg 3 4903 1024 (by decide) 49152 1024 (by decide)
    pcp027_od3_s1_boxes rfl pcp027_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
