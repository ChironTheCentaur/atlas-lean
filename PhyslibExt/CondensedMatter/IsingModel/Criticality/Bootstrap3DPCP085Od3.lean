/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP085Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[253/200,51/40]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp085_od3_s0_0 :
    pcp085_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od3_s0_1 :
    pcp085_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od3_s0_2 :
    pcp085_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od3_s0_3 :
    pcp085_odBoxOk 3
      ⟨131, 132, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp085_od3_s0_4 :
    pcp085_odBoxOk 3
      ⟨264, 265, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp085_od3_s0_5 :
    pcp085_odBoxOk 3
      ⟨265, 266, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp085_od3_s0_6 :
    pcp085_odBoxOk 3
      ⟨1064, 1065, 256, 50, 18, 4, true⟩ = true := by
  decide +kernel
theorem pcp085_od3_s0_7 :
    pcp085_odBoxOk 3
      ⟨4260, 4261, 1024, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp085_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 14, 4, true⟩,
   ⟨264, 265, 64, 44, 14, 4, true⟩, ⟨265, 266, 64, 44, 16, 4, true⟩,
   ⟨1064, 1065, 256, 50, 18, 4, true⟩, ⟨4260, 4261, 1024, 50, 17, 5, true⟩]
theorem pcp085_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 3 48 1 4261 1024 128 32 pcp085_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp085_od3_s0 :
    OnRect 1024 1027 2530 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp085_alpha 48 1 3
        128 32 4261 1024) :=
  pcp085_oddSeg 3 128 32 (by decide) 4261 1024 (by decide)
    pcp085_od3_s0_boxes rfl pcp085_od3_s0_ok

theorem pcp085_od3_s1_0 :
    pcp085_odBoxOk 3
      ⟨5045, 5047, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_1 :
    pcp085_odBoxOk 3
      ⟨5047, 5051, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_2 :
    pcp085_odBoxOk 3
      ⟨5051, 5059, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_3 :
    pcp085_odBoxOk 3
      ⟨5059, 5075, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_4 :
    pcp085_odBoxOk 3
      ⟨5075, 5091, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_5 :
    pcp085_odBoxOk 3
      ⟨5091, 5123, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_6 :
    pcp085_odBoxOk 3
      ⟨5123, 5155, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_7 :
    pcp085_odBoxOk 3
      ⟨5155, 5187, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_8 :
    pcp085_odBoxOk 3
      ⟨5187, 5219, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_9 :
    pcp085_odBoxOk 3
      ⟨5219, 5251, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_10 :
    pcp085_odBoxOk 3
      ⟨5251, 5283, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_11 :
    pcp085_odBoxOk 3
      ⟨5283, 5315, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_12 :
    pcp085_odBoxOk 3
      ⟨5315, 5347, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_13 :
    pcp085_odBoxOk 3
      ⟨5347, 5411, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_14 :
    pcp085_odBoxOk 3
      ⟨5411, 5475, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_15 :
    pcp085_odBoxOk 3
      ⟨5475, 5539, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_16 :
    pcp085_odBoxOk 3
      ⟨5539, 5603, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_17 :
    pcp085_odBoxOk 3
      ⟨5603, 5667, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_18 :
    pcp085_odBoxOk 3
      ⟨5667, 5731, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_19 :
    pcp085_odBoxOk 3
      ⟨5731, 5795, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_20 :
    pcp085_odBoxOk 3
      ⟨5795, 5859, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_21 :
    pcp085_odBoxOk 3
      ⟨5859, 5923, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_22 :
    pcp085_odBoxOk 3
      ⟨5923, 5987, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_23 :
    pcp085_odBoxOk 3
      ⟨5987, 6051, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_24 :
    pcp085_odBoxOk 3
      ⟨6051, 6115, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_25 :
    pcp085_odBoxOk 3
      ⟨6115, 6179, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_26 :
    pcp085_odBoxOk 3
      ⟨6179, 6243, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_27 :
    pcp085_odBoxOk 3
      ⟨6243, 6307, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_28 :
    pcp085_odBoxOk 3
      ⟨6307, 6371, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_29 :
    pcp085_odBoxOk 3
      ⟨6371, 6435, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_30 :
    pcp085_odBoxOk 3
      ⟨6435, 6499, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_31 :
    pcp085_odBoxOk 3
      ⟨6499, 6563, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_32 :
    pcp085_odBoxOk 3
      ⟨6563, 6627, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_33 :
    pcp085_odBoxOk 3
      ⟨6627, 6691, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_34 :
    pcp085_odBoxOk 3
      ⟨6691, 6755, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_35 :
    pcp085_odBoxOk 3
      ⟨6755, 6819, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_36 :
    pcp085_odBoxOk 3
      ⟨6819, 6883, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_37 :
    pcp085_odBoxOk 3
      ⟨6883, 6947, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_38 :
    pcp085_odBoxOk 3
      ⟨6947, 7011, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_39 :
    pcp085_odBoxOk 3
      ⟨7011, 7075, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_40 :
    pcp085_odBoxOk 3
      ⟨7075, 7139, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_41 :
    pcp085_odBoxOk 3
      ⟨7139, 7203, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_42 :
    pcp085_odBoxOk 3
      ⟨7203, 7267, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_43 :
    pcp085_odBoxOk 3
      ⟨7267, 7331, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_44 :
    pcp085_odBoxOk 3
      ⟨7331, 7395, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_45 :
    pcp085_odBoxOk 3
      ⟨7395, 7459, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_46 :
    pcp085_odBoxOk 3
      ⟨7459, 7523, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_47 :
    pcp085_odBoxOk 3
      ⟨7523, 7587, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_48 :
    pcp085_odBoxOk 3
      ⟨7587, 7651, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_49 :
    pcp085_odBoxOk 3
      ⟨7651, 7715, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_50 :
    pcp085_odBoxOk 3
      ⟨7715, 7779, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_51 :
    pcp085_odBoxOk 3
      ⟨7779, 7843, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_52 :
    pcp085_odBoxOk 3
      ⟨7843, 7907, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_53 :
    pcp085_odBoxOk 3
      ⟨7907, 7971, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_54 :
    pcp085_odBoxOk 3
      ⟨7971, 8035, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_55 :
    pcp085_odBoxOk 3
      ⟨8035, 8099, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_56 :
    pcp085_odBoxOk 3
      ⟨8099, 8163, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_57 :
    pcp085_odBoxOk 3
      ⟨8163, 8227, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_58 :
    pcp085_odBoxOk 3
      ⟨8227, 8291, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_59 :
    pcp085_odBoxOk 3
      ⟨8291, 8355, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_60 :
    pcp085_odBoxOk 3
      ⟨8355, 8419, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_61 :
    pcp085_odBoxOk 3
      ⟨8419, 8483, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_62 :
    pcp085_odBoxOk 3
      ⟨8483, 8547, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_63 :
    pcp085_odBoxOk 3
      ⟨8547, 8611, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_64 :
    pcp085_odBoxOk 3
      ⟨8611, 8675, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_65 :
    pcp085_odBoxOk 3
      ⟨8675, 8739, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_66 :
    pcp085_odBoxOk 3
      ⟨8739, 8803, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_67 :
    pcp085_odBoxOk 3
      ⟨8803, 8931, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_68 :
    pcp085_odBoxOk 3
      ⟨8931, 9059, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_69 :
    pcp085_odBoxOk 3
      ⟨9059, 9187, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_70 :
    pcp085_odBoxOk 3
      ⟨9187, 9315, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_71 :
    pcp085_odBoxOk 3
      ⟨9315, 9443, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_72 :
    pcp085_odBoxOk 3
      ⟨9443, 9571, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_73 :
    pcp085_odBoxOk 3
      ⟨9571, 9699, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_74 :
    pcp085_odBoxOk 3
      ⟨9699, 9827, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_75 :
    pcp085_odBoxOk 3
      ⟨9827, 9955, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_76 :
    pcp085_odBoxOk 3
      ⟨9955, 10083, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_77 :
    pcp085_odBoxOk 3
      ⟨10083, 10211, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_78 :
    pcp085_odBoxOk 3
      ⟨10211, 10339, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_79 :
    pcp085_odBoxOk 3
      ⟨10339, 10467, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_80 :
    pcp085_odBoxOk 3
      ⟨10467, 10595, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_81 :
    pcp085_odBoxOk 3
      ⟨10595, 10723, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_82 :
    pcp085_odBoxOk 3
      ⟨10723, 10979, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_83 :
    pcp085_odBoxOk 3
      ⟨10979, 11235, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_84 :
    pcp085_odBoxOk 3
      ⟨11235, 11491, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_85 :
    pcp085_odBoxOk 3
      ⟨11491, 11747, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_86 :
    pcp085_odBoxOk 3
      ⟨11747, 12003, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_87 :
    pcp085_odBoxOk 3
      ⟨12003, 12259, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_88 :
    pcp085_odBoxOk 3
      ⟨12259, 12515, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_89 :
    pcp085_odBoxOk 3
      ⟨12515, 12771, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_90 :
    pcp085_odBoxOk 3
      ⟨12771, 13027, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_91 :
    pcp085_odBoxOk 3
      ⟨13027, 13283, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_92 :
    pcp085_odBoxOk 3
      ⟨13283, 13539, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_93 :
    pcp085_odBoxOk 3
      ⟨13539, 13795, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_94 :
    pcp085_odBoxOk 3
      ⟨13795, 14051, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_95 :
    pcp085_odBoxOk 3
      ⟨14051, 14563, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_96 :
    pcp085_odBoxOk 3
      ⟨14563, 15075, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_97 :
    pcp085_odBoxOk 3
      ⟨15075, 15587, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_98 :
    pcp085_odBoxOk 3
      ⟨15587, 16099, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_99 :
    pcp085_odBoxOk 3
      ⟨16099, 16611, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_100 :
    pcp085_odBoxOk 3
      ⟨16611, 17123, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_101 :
    pcp085_odBoxOk 3
      ⟨17123, 17635, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_102 :
    pcp085_odBoxOk 3
      ⟨17635, 18147, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_103 :
    pcp085_odBoxOk 3
      ⟨18147, 18659, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_104 :
    pcp085_odBoxOk 3
      ⟨18659, 19171, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_105 :
    pcp085_odBoxOk 3
      ⟨19171, 19683, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_106 :
    pcp085_odBoxOk 3
      ⟨19683, 20195, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_107 :
    pcp085_odBoxOk 3
      ⟨20195, 21219, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_108 :
    pcp085_odBoxOk 3
      ⟨21219, 22243, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_109 :
    pcp085_odBoxOk 3
      ⟨22243, 23267, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_110 :
    pcp085_odBoxOk 3
      ⟨23267, 24291, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_111 :
    pcp085_odBoxOk 3
      ⟨24291, 25315, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_112 :
    pcp085_odBoxOk 3
      ⟨25315, 26339, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_113 :
    pcp085_odBoxOk 3
      ⟨26339, 27363, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_114 :
    pcp085_odBoxOk 3
      ⟨27363, 28387, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_115 :
    pcp085_odBoxOk 3
      ⟨28387, 29411, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_116 :
    pcp085_odBoxOk 3
      ⟨29411, 30435, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_117 :
    pcp085_odBoxOk 3
      ⟨30435, 31459, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_118 :
    pcp085_odBoxOk 3
      ⟨31459, 32483, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_119 :
    pcp085_odBoxOk 3
      ⟨32483, 33507, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_120 :
    pcp085_odBoxOk 3
      ⟨33507, 35555, 1024, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_121 :
    pcp085_odBoxOk 3
      ⟨35555, 37603, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_122 :
    pcp085_odBoxOk 3
      ⟨37603, 39651, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_123 :
    pcp085_odBoxOk 3
      ⟨39651, 41699, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_124 :
    pcp085_odBoxOk 3
      ⟨41699, 43747, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_125 :
    pcp085_odBoxOk 3
      ⟨43747, 45795, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_126 :
    pcp085_odBoxOk 3
      ⟨91590, 94947, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od3_s1_127 :
    pcp085_odBoxOk 3
      ⟨94947, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp085_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5045, 5047, 1024, 50, 14, 1, false⟩, ⟨5047, 5051, 1024, 50, 14, 1, false⟩,
   ⟨5051, 5059, 1024, 44, 14, 1, false⟩, ⟨5059, 5075, 1024, 44, 14, 1, false⟩,
   ⟨5075, 5091, 1024, 44, 13, 1, false⟩, ⟨5091, 5123, 1024, 44, 16, 1, false⟩,
   ⟨5123, 5155, 1024, 43, 13, 1, false⟩, ⟨5155, 5187, 1024, 43, 12, 1, false⟩,
   ⟨5187, 5219, 1024, 43, 12, 1, false⟩, ⟨5219, 5251, 1024, 43, 11, 1, false⟩,
   ⟨5251, 5283, 1024, 43, 11, 1, false⟩, ⟨5283, 5315, 1024, 43, 11, 1, false⟩,
   ⟨5315, 5347, 1024, 43, 11, 1, false⟩, ⟨5347, 5411, 1024, 43, 13, 1, false⟩,
   ⟨5411, 5475, 1024, 43, 12, 1, false⟩, ⟨5475, 5539, 1024, 43, 11, 1, false⟩,
   ⟨5539, 5603, 1024, 43, 11, 1, false⟩, ⟨5603, 5667, 1024, 43, 11, 1, false⟩,
   ⟨5667, 5731, 1024, 43, 10, 1, false⟩, ⟨5731, 5795, 1024, 43, 10, 1, false⟩,
   ⟨5795, 5859, 1024, 43, 10, 1, false⟩, ⟨5859, 5923, 1024, 43, 10, 1, false⟩,
   ⟨5923, 5987, 1024, 43, 10, 1, false⟩, ⟨5987, 6051, 1024, 43, 10, 1, false⟩,
   ⟨6051, 6115, 1024, 43, 10, 1, false⟩, ⟨6115, 6179, 1024, 43, 9, 1, false⟩,
   ⟨6179, 6243, 1024, 42, 9, 1, false⟩, ⟨6243, 6307, 1024, 42, 9, 1, false⟩,
   ⟨6307, 6371, 1024, 42, 9, 1, false⟩, ⟨6371, 6435, 1024, 42, 9, 1, false⟩,
   ⟨6435, 6499, 1024, 42, 9, 1, false⟩, ⟨6499, 6563, 1024, 42, 9, 1, false⟩,
   ⟨6563, 6627, 1024, 42, 9, 1, false⟩, ⟨6627, 6691, 1024, 42, 9, 1, false⟩,
   ⟨6691, 6755, 1024, 42, 9, 1, false⟩, ⟨6755, 6819, 1024, 42, 9, 1, false⟩,
   ⟨6819, 6883, 1024, 42, 9, 1, false⟩, ⟨6883, 6947, 1024, 42, 9, 1, false⟩,
   ⟨6947, 7011, 1024, 42, 9, 1, false⟩, ⟨7011, 7075, 1024, 42, 9, 1, false⟩,
   ⟨7075, 7139, 1024, 42, 9, 1, false⟩, ⟨7139, 7203, 1024, 42, 9, 1, false⟩,
   ⟨7203, 7267, 1024, 41, 9, 1, false⟩, ⟨7267, 7331, 1024, 41, 9, 1, false⟩,
   ⟨7331, 7395, 1024, 41, 9, 1, false⟩, ⟨7395, 7459, 1024, 41, 9, 1, false⟩,
   ⟨7459, 7523, 1024, 41, 9, 1, false⟩, ⟨7523, 7587, 1024, 41, 9, 1, false⟩,
   ⟨7587, 7651, 1024, 41, 9, 1, false⟩, ⟨7651, 7715, 1024, 41, 9, 1, false⟩,
   ⟨7715, 7779, 1024, 41, 9, 1, false⟩, ⟨7779, 7843, 1024, 41, 9, 1, false⟩,
   ⟨7843, 7907, 1024, 41, 9, 1, false⟩, ⟨7907, 7971, 1024, 41, 9, 1, false⟩,
   ⟨7971, 8035, 1024, 41, 9, 1, false⟩, ⟨8035, 8099, 1024, 41, 9, 1, false⟩,
   ⟨8099, 8163, 1024, 41, 9, 1, false⟩, ⟨8163, 8227, 1024, 41, 8, 1, false⟩,
   ⟨8227, 8291, 1024, 40, 8, 1, false⟩, ⟨8291, 8355, 1024, 40, 8, 1, false⟩]
def pcp085_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8355, 8419, 1024, 40, 8, 1, false⟩, ⟨8419, 8483, 1024, 40, 8, 1, false⟩,
   ⟨8483, 8547, 1024, 40, 8, 1, false⟩, ⟨8547, 8611, 1024, 40, 8, 1, false⟩,
   ⟨8611, 8675, 1024, 40, 8, 1, false⟩, ⟨8675, 8739, 1024, 40, 8, 1, false⟩,
   ⟨8739, 8803, 1024, 40, 8, 1, false⟩, ⟨8803, 8931, 1024, 40, 11, 1, false⟩,
   ⟨8931, 9059, 1024, 40, 9, 1, false⟩, ⟨9059, 9187, 1024, 40, 9, 1, false⟩,
   ⟨9187, 9315, 1024, 40, 8, 1, false⟩, ⟨9315, 9443, 1024, 39, 8, 1, false⟩,
   ⟨9443, 9571, 1024, 39, 8, 1, false⟩, ⟨9571, 9699, 1024, 39, 7, 1, false⟩,
   ⟨9699, 9827, 1024, 39, 7, 1, false⟩, ⟨9827, 9955, 1024, 39, 7, 1, false⟩,
   ⟨9955, 10083, 1024, 39, 7, 1, false⟩, ⟨10083, 10211, 1024, 39, 7, 1, false⟩,
   ⟨10211, 10339, 1024, 39, 7, 1, false⟩, ⟨10339, 10467, 1024, 38, 7, 1, false⟩,
   ⟨10467, 10595, 1024, 38, 6, 1, false⟩, ⟨10595, 10723, 1024, 38, 6, 1, false⟩,
   ⟨10723, 10979, 1024, 38, 9, 1, false⟩, ⟨10979, 11235, 1024, 38, 8, 1, false⟩,
   ⟨11235, 11491, 1024, 38, 7, 1, false⟩, ⟨11491, 11747, 1024, 37, 7, 1, false⟩,
   ⟨11747, 12003, 1024, 37, 6, 1, false⟩, ⟨12003, 12259, 1024, 37, 6, 1, false⟩,
   ⟨12259, 12515, 1024, 37, 6, 1, false⟩, ⟨12515, 12771, 1024, 36, 6, 1, false⟩,
   ⟨12771, 13027, 1024, 36, 5, 1, false⟩, ⟨13027, 13283, 1024, 36, 5, 1, false⟩,
   ⟨13283, 13539, 1024, 36, 5, 1, false⟩, ⟨13539, 13795, 1024, 35, 5, 1, false⟩,
   ⟨13795, 14051, 1024, 35, 5, 1, false⟩, ⟨14051, 14563, 1024, 35, 8, 1, false⟩,
   ⟨14563, 15075, 1024, 34, 6, 1, false⟩, ⟨15075, 15587, 1024, 34, 6, 1, false⟩,
   ⟨15587, 16099, 1024, 33, 6, 1, false⟩, ⟨16099, 16611, 1024, 33, 5, 1, false⟩,
   ⟨16611, 17123, 1024, 32, 5, 1, false⟩, ⟨17123, 17635, 1024, 32, 5, 1, false⟩,
   ⟨17635, 18147, 1024, 31, 5, 1, false⟩, ⟨18147, 18659, 1024, 31, 5, 1, false⟩,
   ⟨18659, 19171, 1024, 30, 5, 1, false⟩, ⟨19171, 19683, 1024, 30, 6, 0, false⟩,
   ⟨19683, 20195, 1024, 29, 5, 0, false⟩, ⟨20195, 21219, 1024, 29, 8, 1, false⟩,
   ⟨21219, 22243, 1024, 28, 6, 1, false⟩, ⟨22243, 23267, 1024, 27, 6, 1, false⟩,
   ⟨23267, 24291, 1024, 26, 6, 0, false⟩, ⟨24291, 25315, 1024, 25, 5, 0, false⟩,
   ⟨25315, 26339, 1024, 24, 5, 0, false⟩, ⟨26339, 27363, 1024, 23, 5, 0, false⟩,
   ⟨27363, 28387, 1024, 22, 5, 0, false⟩, ⟨28387, 29411, 1024, 21, 4, 0, false⟩,
   ⟨29411, 30435, 1024, 20, 4, 0, false⟩, ⟨30435, 31459, 1024, 19, 4, 0, false⟩,
   ⟨31459, 32483, 1024, 18, 4, 0, false⟩, ⟨32483, 33507, 1024, 17, 4, 0, false⟩]
def pcp085_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨33507, 35555, 1024, 16, 6, 1, false⟩, ⟨35555, 37603, 1024, 14, 6, 0, false⟩,
   ⟨37603, 39651, 1024, 12, 5, 0, false⟩, ⟨39651, 41699, 1024, 10, 5, 0, false⟩,
   ⟨41699, 43747, 1024, 8, 5, 0, false⟩, ⟨43747, 45795, 1024, 6, 4, 0, false⟩,
   ⟨91590, 94947, 2048, 4, 4, 0, false⟩, ⟨94947, 98304, 2048, 2, 2, 0, false⟩]
def pcp085_od3_s1_boxes : List OddFastBox :=
  pcp085_od3_s1_boxes_c0 ++ pcp085_od3_s1_boxes_c1 ++ pcp085_od3_s1_boxes_c2
private theorem pcp085_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 3 48 1 98304 2048
      8355 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 3 48 1 98304 2048
      5045 1024 (pcp085_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_59 <|
  hr
private theorem pcp085_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 3 48 1 98304 2048
      33507 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 3 48 1 98304 2048
      8355 1024 (pcp085_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_119 <|
  hr
private theorem pcp085_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 3 48 1 98304 2048
      33507 1024 pcp085_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od3_s1_127 <|
  checkOddSegFast_nil (by decide)
theorem pcp085_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 3 48 1 98304 2048
      5045 1024 pcp085_od3_s1_boxes = true :=
  pcp085_od3_s1_ok_s0 <|
  pcp085_od3_s1_ok_s1 <|
  pcp085_od3_s1_ok_last

theorem pcp085_od3_s1 :
    OnRect 1024 1027 2530 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp085_alpha 48 1 3
        5045 1024 98304 2048) :=
  pcp085_oddSeg 3 5045 1024 (by decide) 98304 2048 (by decide)
    pcp085_od3_s1_boxes rfl pcp085_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
