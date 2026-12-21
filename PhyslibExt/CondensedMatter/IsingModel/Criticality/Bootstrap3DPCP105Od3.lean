/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP105Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[123/100,31/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp105_od3_s0_0 :
    pcp105_odBoxOk 3
      ⟨1036, 1037, 256, 50, 18, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od3_s0_1 :
    pcp105_odBoxOk 3
      ⟨1037, 1039, 256, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od3_s0_2 :
    pcp105_odBoxOk 3
      ⟨1039, 1043, 256, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od3_s0_3 :
    pcp105_odBoxOk 3
      ⟨1043, 1047, 256, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od3_s0_4 :
    pcp105_odBoxOk 3
      ⟨1047, 1051, 256, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od3_s0_5 :
    pcp105_odBoxOk 3
      ⟨1051, 1053, 256, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od3_s0_6 :
    pcp105_odBoxOk 3
      ⟨1053, 1054, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od3_s0_7 :
    pcp105_odBoxOk 3
      ⟨2108, 2109, 512, 50, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od3_s0_8 :
    pcp105_odBoxOk 3
      ⟨4218, 4219, 1024, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp105_od3_s0_boxes : List OddFastBox :=
  [⟨1036, 1037, 256, 50, 18, 5, true⟩, ⟨1037, 1039, 256, 44, 15, 5, true⟩,
   ⟨1039, 1043, 256, 44, 15, 5, true⟩, ⟨1043, 1047, 256, 44, 14, 5, true⟩,
   ⟨1047, 1051, 256, 44, 15, 5, true⟩, ⟨1051, 1053, 256, 44, 15, 5, true⟩,
   ⟨1053, 1054, 256, 50, 16, 5, true⟩, ⟨2108, 2109, 512, 50, 16, 5, true⟩,
   ⟨4218, 4219, 1024, 50, 17, 5, true⟩]
theorem pcp105_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 3 48 1 4219 1024 1036 256 pcp105_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp105_od3_s0 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 3
        1036 256 4219 1024) :=
  pcp105_oddSeg 3 1036 256 (by decide) 4219 1024 (by decide)
    pcp105_od3_s0_boxes rfl pcp105_od3_s0_ok

theorem pcp105_od3_s1_0 :
    pcp105_odBoxOk 3
      ⟨5067, 5069, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_1 :
    pcp105_odBoxOk 3
      ⟨5069, 5073, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_2 :
    pcp105_odBoxOk 3
      ⟨5073, 5081, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_3 :
    pcp105_odBoxOk 3
      ⟨5081, 5097, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_4 :
    pcp105_odBoxOk 3
      ⟨5097, 5129, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_5 :
    pcp105_odBoxOk 3
      ⟨5129, 5161, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_6 :
    pcp105_odBoxOk 3
      ⟨5161, 5193, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_7 :
    pcp105_odBoxOk 3
      ⟨5193, 5225, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_8 :
    pcp105_odBoxOk 3
      ⟨5225, 5289, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_9 :
    pcp105_odBoxOk 3
      ⟨5289, 5353, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_10 :
    pcp105_odBoxOk 3
      ⟨5353, 5417, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_11 :
    pcp105_odBoxOk 3
      ⟨5417, 5481, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_12 :
    pcp105_odBoxOk 3
      ⟨5481, 5545, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_13 :
    pcp105_odBoxOk 3
      ⟨5545, 5609, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_14 :
    pcp105_odBoxOk 3
      ⟨5609, 5673, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_15 :
    pcp105_odBoxOk 3
      ⟨5673, 5737, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_16 :
    pcp105_odBoxOk 3
      ⟨5737, 5801, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_17 :
    pcp105_odBoxOk 3
      ⟨5801, 5865, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_18 :
    pcp105_odBoxOk 3
      ⟨5865, 5929, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_19 :
    pcp105_odBoxOk 3
      ⟨5929, 5993, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_20 :
    pcp105_odBoxOk 3
      ⟨5993, 6057, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_21 :
    pcp105_odBoxOk 3
      ⟨6057, 6121, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_22 :
    pcp105_odBoxOk 3
      ⟨6121, 6249, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_23 :
    pcp105_odBoxOk 3
      ⟨6249, 6377, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_24 :
    pcp105_odBoxOk 3
      ⟨6377, 6505, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_25 :
    pcp105_odBoxOk 3
      ⟨6505, 6633, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_26 :
    pcp105_odBoxOk 3
      ⟨6633, 6761, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_27 :
    pcp105_odBoxOk 3
      ⟨6761, 6889, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_28 :
    pcp105_odBoxOk 3
      ⟨6889, 7017, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_29 :
    pcp105_odBoxOk 3
      ⟨7017, 7145, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_30 :
    pcp105_odBoxOk 3
      ⟨7145, 7273, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_31 :
    pcp105_odBoxOk 3
      ⟨7273, 7401, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_32 :
    pcp105_odBoxOk 3
      ⟨7401, 7529, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_33 :
    pcp105_odBoxOk 3
      ⟨7529, 7593, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_34 :
    pcp105_odBoxOk 3
      ⟨7593, 7657, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_35 :
    pcp105_odBoxOk 3
      ⟨7657, 7721, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_36 :
    pcp105_odBoxOk 3
      ⟨7721, 7785, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_37 :
    pcp105_odBoxOk 3
      ⟨7785, 7849, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_38 :
    pcp105_odBoxOk 3
      ⟨7849, 7913, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_39 :
    pcp105_odBoxOk 3
      ⟨7913, 7977, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_40 :
    pcp105_odBoxOk 3
      ⟨7977, 8041, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_41 :
    pcp105_odBoxOk 3
      ⟨8041, 8105, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_42 :
    pcp105_odBoxOk 3
      ⟨8105, 8169, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_43 :
    pcp105_odBoxOk 3
      ⟨8169, 8233, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_44 :
    pcp105_odBoxOk 3
      ⟨8233, 8297, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_45 :
    pcp105_odBoxOk 3
      ⟨8297, 8361, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_46 :
    pcp105_odBoxOk 3
      ⟨8361, 8425, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_47 :
    pcp105_odBoxOk 3
      ⟨8425, 8489, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_48 :
    pcp105_odBoxOk 3
      ⟨8489, 8553, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_49 :
    pcp105_odBoxOk 3
      ⟨8553, 8617, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_50 :
    pcp105_odBoxOk 3
      ⟨8617, 8681, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_51 :
    pcp105_odBoxOk 3
      ⟨8681, 8745, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_52 :
    pcp105_odBoxOk 3
      ⟨8745, 8809, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_53 :
    pcp105_odBoxOk 3
      ⟨8809, 8937, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_54 :
    pcp105_odBoxOk 3
      ⟨8937, 9065, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_55 :
    pcp105_odBoxOk 3
      ⟨9065, 9193, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_56 :
    pcp105_odBoxOk 3
      ⟨9193, 9321, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_57 :
    pcp105_odBoxOk 3
      ⟨9321, 9449, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_58 :
    pcp105_odBoxOk 3
      ⟨9449, 9577, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_59 :
    pcp105_odBoxOk 3
      ⟨9577, 9705, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_60 :
    pcp105_odBoxOk 3
      ⟨9705, 9833, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_61 :
    pcp105_odBoxOk 3
      ⟨9833, 9961, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_62 :
    pcp105_odBoxOk 3
      ⟨9961, 10089, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_63 :
    pcp105_odBoxOk 3
      ⟨10089, 10217, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_64 :
    pcp105_odBoxOk 3
      ⟨10217, 10345, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_65 :
    pcp105_odBoxOk 3
      ⟨10345, 10473, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_66 :
    pcp105_odBoxOk 3
      ⟨10473, 10601, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_67 :
    pcp105_odBoxOk 3
      ⟨10601, 10729, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_68 :
    pcp105_odBoxOk 3
      ⟨10729, 10985, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_69 :
    pcp105_odBoxOk 3
      ⟨10985, 11241, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_70 :
    pcp105_odBoxOk 3
      ⟨11241, 11497, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_71 :
    pcp105_odBoxOk 3
      ⟨11497, 11753, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_72 :
    pcp105_odBoxOk 3
      ⟨11753, 12009, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_73 :
    pcp105_odBoxOk 3
      ⟨12009, 12265, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_74 :
    pcp105_odBoxOk 3
      ⟨12265, 12521, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_75 :
    pcp105_odBoxOk 3
      ⟨12521, 12777, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_76 :
    pcp105_odBoxOk 3
      ⟨12777, 13033, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_77 :
    pcp105_odBoxOk 3
      ⟨13033, 13289, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_78 :
    pcp105_odBoxOk 3
      ⟨13289, 13545, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_79 :
    pcp105_odBoxOk 3
      ⟨13545, 13801, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_80 :
    pcp105_odBoxOk 3
      ⟨13801, 14057, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_81 :
    pcp105_odBoxOk 3
      ⟨14057, 14569, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_82 :
    pcp105_odBoxOk 3
      ⟨14569, 15081, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_83 :
    pcp105_odBoxOk 3
      ⟨15081, 15593, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_84 :
    pcp105_odBoxOk 3
      ⟨15593, 16105, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_85 :
    pcp105_odBoxOk 3
      ⟨16105, 16617, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_86 :
    pcp105_odBoxOk 3
      ⟨16617, 17129, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_87 :
    pcp105_odBoxOk 3
      ⟨17129, 17641, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_88 :
    pcp105_odBoxOk 3
      ⟨17641, 18153, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_89 :
    pcp105_odBoxOk 3
      ⟨18153, 18665, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_90 :
    pcp105_odBoxOk 3
      ⟨18665, 19177, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_91 :
    pcp105_odBoxOk 3
      ⟨19177, 19689, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_92 :
    pcp105_odBoxOk 3
      ⟨19689, 20201, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_93 :
    pcp105_odBoxOk 3
      ⟨20201, 20713, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_94 :
    pcp105_odBoxOk 3
      ⟨20713, 21225, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_95 :
    pcp105_odBoxOk 3
      ⟨21225, 22249, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_96 :
    pcp105_odBoxOk 3
      ⟨22249, 23273, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_97 :
    pcp105_odBoxOk 3
      ⟨23273, 24297, 1024, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_98 :
    pcp105_odBoxOk 3
      ⟨24297, 25321, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_99 :
    pcp105_odBoxOk 3
      ⟨25321, 26345, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_100 :
    pcp105_odBoxOk 3
      ⟨26345, 27369, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_101 :
    pcp105_odBoxOk 3
      ⟨27369, 28393, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_102 :
    pcp105_odBoxOk 3
      ⟨28393, 29417, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_103 :
    pcp105_odBoxOk 3
      ⟨29417, 30441, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_104 :
    pcp105_odBoxOk 3
      ⟨30441, 31465, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_105 :
    pcp105_odBoxOk 3
      ⟨31465, 32489, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_106 :
    pcp105_odBoxOk 3
      ⟨32489, 33513, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_107 :
    pcp105_odBoxOk 3
      ⟨33513, 34537, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_108 :
    pcp105_odBoxOk 3
      ⟨34537, 35561, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_109 :
    pcp105_odBoxOk 3
      ⟨35561, 37609, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_110 :
    pcp105_odBoxOk 3
      ⟨37609, 39657, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_111 :
    pcp105_odBoxOk 3
      ⟨39657, 41705, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_112 :
    pcp105_odBoxOk 3
      ⟨41705, 43753, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_113 :
    pcp105_odBoxOk 3
      ⟨43753, 45801, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_114 :
    pcp105_odBoxOk 3
      ⟨91602, 94953, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od3_s1_115 :
    pcp105_odBoxOk 3
      ⟨94953, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp105_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5067, 5069, 1024, 50, 14, 1, false⟩, ⟨5069, 5073, 1024, 50, 14, 1, false⟩,
   ⟨5073, 5081, 1024, 44, 13, 1, false⟩, ⟨5081, 5097, 1024, 44, 13, 1, false⟩,
   ⟨5097, 5129, 1024, 44, 13, 1, false⟩, ⟨5129, 5161, 1024, 43, 12, 1, false⟩,
   ⟨5161, 5193, 1024, 43, 11, 1, false⟩, ⟨5193, 5225, 1024, 43, 11, 1, false⟩,
   ⟨5225, 5289, 1024, 43, 13, 1, false⟩, ⟨5289, 5353, 1024, 43, 11, 1, false⟩,
   ⟨5353, 5417, 1024, 43, 11, 1, false⟩, ⟨5417, 5481, 1024, 43, 10, 1, false⟩,
   ⟨5481, 5545, 1024, 43, 10, 1, false⟩, ⟨5545, 5609, 1024, 43, 9, 1, false⟩,
   ⟨5609, 5673, 1024, 43, 9, 1, false⟩, ⟨5673, 5737, 1024, 43, 9, 1, false⟩,
   ⟨5737, 5801, 1024, 43, 9, 1, false⟩, ⟨5801, 5865, 1024, 43, 9, 1, false⟩,
   ⟨5865, 5929, 1024, 43, 9, 1, false⟩, ⟨5929, 5993, 1024, 43, 9, 1, false⟩,
   ⟨5993, 6057, 1024, 43, 9, 1, false⟩, ⟨6057, 6121, 1024, 43, 8, 1, false⟩,
   ⟨6121, 6249, 1024, 43, 11, 1, false⟩, ⟨6249, 6377, 1024, 42, 11, 1, false⟩,
   ⟨6377, 6505, 1024, 42, 10, 1, false⟩, ⟨6505, 6633, 1024, 42, 10, 1, false⟩,
   ⟨6633, 6761, 1024, 42, 10, 1, false⟩, ⟨6761, 6889, 1024, 42, 10, 1, false⟩,
   ⟨6889, 7017, 1024, 42, 10, 1, false⟩, ⟨7017, 7145, 1024, 42, 10, 1, false⟩,
   ⟨7145, 7273, 1024, 42, 10, 1, false⟩, ⟨7273, 7401, 1024, 41, 10, 1, false⟩,
   ⟨7401, 7529, 1024, 41, 11, 1, false⟩, ⟨7529, 7593, 1024, 41, 8, 1, false⟩,
   ⟨7593, 7657, 1024, 41, 8, 1, false⟩, ⟨7657, 7721, 1024, 41, 8, 1, false⟩,
   ⟨7721, 7785, 1024, 41, 8, 1, false⟩, ⟨7785, 7849, 1024, 41, 8, 1, false⟩,
   ⟨7849, 7913, 1024, 41, 8, 1, false⟩, ⟨7913, 7977, 1024, 41, 8, 1, false⟩,
   ⟨7977, 8041, 1024, 41, 8, 1, false⟩, ⟨8041, 8105, 1024, 41, 8, 1, false⟩,
   ⟨8105, 8169, 1024, 41, 8, 1, false⟩, ⟨8169, 8233, 1024, 41, 8, 1, false⟩,
   ⟨8233, 8297, 1024, 40, 8, 1, false⟩, ⟨8297, 8361, 1024, 40, 8, 1, false⟩,
   ⟨8361, 8425, 1024, 40, 8, 1, false⟩, ⟨8425, 8489, 1024, 40, 8, 1, false⟩,
   ⟨8489, 8553, 1024, 40, 8, 1, false⟩, ⟨8553, 8617, 1024, 40, 7, 1, false⟩,
   ⟨8617, 8681, 1024, 40, 7, 1, false⟩, ⟨8681, 8745, 1024, 40, 7, 1, false⟩,
   ⟨8745, 8809, 1024, 40, 7, 1, false⟩, ⟨8809, 8937, 1024, 40, 11, 1, false⟩,
   ⟨8937, 9065, 1024, 40, 9, 1, false⟩, ⟨9065, 9193, 1024, 40, 9, 1, false⟩,
   ⟨9193, 9321, 1024, 40, 8, 1, false⟩, ⟨9321, 9449, 1024, 39, 8, 1, false⟩,
   ⟨9449, 9577, 1024, 39, 7, 1, false⟩, ⟨9577, 9705, 1024, 39, 7, 1, false⟩]
def pcp105_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨9705, 9833, 1024, 39, 7, 1, false⟩, ⟨9833, 9961, 1024, 39, 7, 1, false⟩,
   ⟨9961, 10089, 1024, 39, 7, 1, false⟩, ⟨10089, 10217, 1024, 39, 7, 1, false⟩,
   ⟨10217, 10345, 1024, 39, 6, 1, false⟩, ⟨10345, 10473, 1024, 38, 6, 1, false⟩,
   ⟨10473, 10601, 1024, 38, 6, 1, false⟩, ⟨10601, 10729, 1024, 38, 6, 1, false⟩,
   ⟨10729, 10985, 1024, 38, 9, 1, false⟩, ⟨10985, 11241, 1024, 38, 7, 1, false⟩,
   ⟨11241, 11497, 1024, 38, 7, 1, false⟩, ⟨11497, 11753, 1024, 37, 6, 1, false⟩,
   ⟨11753, 12009, 1024, 37, 6, 1, false⟩, ⟨12009, 12265, 1024, 37, 6, 1, false⟩,
   ⟨12265, 12521, 1024, 37, 5, 1, false⟩, ⟨12521, 12777, 1024, 36, 5, 1, false⟩,
   ⟨12777, 13033, 1024, 36, 5, 1, false⟩, ⟨13033, 13289, 1024, 36, 5, 1, false⟩,
   ⟨13289, 13545, 1024, 36, 5, 1, false⟩, ⟨13545, 13801, 1024, 35, 5, 1, false⟩,
   ⟨13801, 14057, 1024, 35, 5, 1, false⟩, ⟨14057, 14569, 1024, 35, 8, 1, false⟩,
   ⟨14569, 15081, 1024, 34, 6, 1, false⟩, ⟨15081, 15593, 1024, 34, 6, 1, false⟩,
   ⟨15593, 16105, 1024, 33, 5, 1, false⟩, ⟨16105, 16617, 1024, 33, 5, 1, false⟩,
   ⟨16617, 17129, 1024, 32, 5, 1, false⟩, ⟨17129, 17641, 1024, 32, 5, 1, false⟩,
   ⟨17641, 18153, 1024, 31, 5, 1, false⟩, ⟨18153, 18665, 1024, 31, 5, 1, false⟩,
   ⟨18665, 19177, 1024, 30, 4, 1, false⟩, ⟨19177, 19689, 1024, 30, 6, 0, false⟩,
   ⟨19689, 20201, 1024, 29, 5, 0, false⟩, ⟨20201, 20713, 1024, 29, 5, 0, false⟩,
   ⟨20713, 21225, 1024, 28, 5, 0, false⟩, ⟨21225, 22249, 1024, 28, 6, 1, false⟩,
   ⟨22249, 23273, 1024, 27, 5, 1, false⟩, ⟨23273, 24297, 1024, 26, 7, 0, false⟩,
   ⟨24297, 25321, 1024, 25, 5, 0, false⟩, ⟨25321, 26345, 1024, 24, 5, 0, false⟩,
   ⟨26345, 27369, 1024, 23, 5, 0, false⟩, ⟨27369, 28393, 1024, 22, 5, 0, false⟩,
   ⟨28393, 29417, 1024, 21, 5, 0, false⟩, ⟨29417, 30441, 1024, 20, 4, 0, false⟩,
   ⟨30441, 31465, 1024, 19, 4, 0, false⟩, ⟨31465, 32489, 1024, 18, 4, 0, false⟩,
   ⟨32489, 33513, 1024, 17, 4, 0, false⟩, ⟨33513, 34537, 1024, 16, 4, 0, false⟩,
   ⟨34537, 35561, 1024, 15, 4, 0, false⟩, ⟨35561, 37609, 1024, 14, 6, 1, false⟩,
   ⟨37609, 39657, 1024, 12, 6, 0, false⟩, ⟨39657, 41705, 1024, 10, 5, 0, false⟩,
   ⟨41705, 43753, 1024, 8, 5, 0, false⟩, ⟨43753, 45801, 1024, 6, 4, 0, false⟩,
   ⟨91602, 94953, 2048, 4, 3, 0, false⟩, ⟨94953, 98304, 2048, 2, 2, 0, false⟩]
def pcp105_od3_s1_boxes : List OddFastBox :=
  pcp105_od3_s1_boxes_c0 ++ pcp105_od3_s1_boxes_c1
private theorem pcp105_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 3 48 1 98304 2048
      9705 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 3 48 1 98304 2048
      5067 1024 (pcp105_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_59 <|
  hr
private theorem pcp105_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 3 48 1 98304 2048
      9705 1024 pcp105_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od3_s1_115 <|
  checkOddSegFast_nil (by decide)
theorem pcp105_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 3 48 1 98304 2048
      5067 1024 pcp105_od3_s1_boxes = true :=
  pcp105_od3_s1_ok_s0 <|
  pcp105_od3_s1_ok_last

theorem pcp105_od3_s1 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 3
        5067 1024 98304 2048) :=
  pcp105_oddSeg 3 5067 1024 (by decide) 98304 2048 (by decide)
    pcp105_od3_s1_boxes rfl pcp105_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
