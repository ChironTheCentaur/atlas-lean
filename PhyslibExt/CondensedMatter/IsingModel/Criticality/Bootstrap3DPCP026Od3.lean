/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP026Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[51/40,257/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp026_od3_s0_0 :
    pcp026_odBoxOk 3
      ⟨128, 129, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od3_s0_1 :
    pcp026_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp026_od3_s0_2 :
    pcp026_odBoxOk 3
      ⟨130, 131, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp026_od3_s0_3 :
    pcp026_odBoxOk 3
      ⟨262, 263, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp026_od3_s0_4 :
    pcp026_odBoxOk 3
      ⟨526, 527, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp026_od3_s0_5 :
    pcp026_odBoxOk 3
      ⟨1054, 1055, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp026_od3_s0_6 :
    pcp026_odBoxOk 3
      ⟨4220, 4221, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp026_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 16, 1, true⟩, ⟨129, 130, 32, 44, 13, 4, true⟩,
   ⟨130, 131, 32, 44, 15, 4, true⟩, ⟨262, 263, 64, 44, 14, 4, true⟩,
   ⟨526, 527, 128, 44, 15, 4, true⟩, ⟨1054, 1055, 256, 50, 16, 4, true⟩,
   ⟨4220, 4221, 1024, 50, 16, 5, true⟩]
theorem pcp026_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 3 48 1 4221 1024 128 32 pcp026_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od3_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 3
        128 32 4221 1024) :=
  pcp026_oddSeg 3 128 32 (by decide) 4221 1024 (by decide)
    pcp026_od3_s0_boxes rfl pcp026_od3_s0_ok

theorem pcp026_od3_s1_0 :
    pcp026_odBoxOk 3
      ⟨5069, 5071, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_1 :
    pcp026_odBoxOk 3
      ⟨5071, 5075, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_2 :
    pcp026_odBoxOk 3
      ⟨5075, 5083, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_3 :
    pcp026_odBoxOk 3
      ⟨5083, 5099, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_4 :
    pcp026_odBoxOk 3
      ⟨5099, 5115, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_5 :
    pcp026_odBoxOk 3
      ⟨5115, 5147, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_6 :
    pcp026_odBoxOk 3
      ⟨5147, 5179, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_7 :
    pcp026_odBoxOk 3
      ⟨5179, 5211, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_8 :
    pcp026_odBoxOk 3
      ⟨5211, 5243, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_9 :
    pcp026_odBoxOk 3
      ⟨5243, 5275, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_10 :
    pcp026_odBoxOk 3
      ⟨5275, 5307, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_11 :
    pcp026_odBoxOk 3
      ⟨5307, 5339, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_12 :
    pcp026_odBoxOk 3
      ⟨5339, 5371, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_13 :
    pcp026_odBoxOk 3
      ⟨5371, 5435, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_14 :
    pcp026_odBoxOk 3
      ⟨5435, 5499, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_15 :
    pcp026_odBoxOk 3
      ⟨5499, 5563, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_16 :
    pcp026_odBoxOk 3
      ⟨5563, 5627, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_17 :
    pcp026_odBoxOk 3
      ⟨5627, 5691, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_18 :
    pcp026_odBoxOk 3
      ⟨5691, 5755, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_19 :
    pcp026_odBoxOk 3
      ⟨5755, 5819, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_20 :
    pcp026_odBoxOk 3
      ⟨5819, 5883, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_21 :
    pcp026_odBoxOk 3
      ⟨5883, 5947, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_22 :
    pcp026_odBoxOk 3
      ⟨5947, 6011, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_23 :
    pcp026_odBoxOk 3
      ⟨6011, 6075, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_24 :
    pcp026_odBoxOk 3
      ⟨6075, 6139, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_25 :
    pcp026_odBoxOk 3
      ⟨6139, 6203, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_26 :
    pcp026_odBoxOk 3
      ⟨6203, 6267, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_27 :
    pcp026_odBoxOk 3
      ⟨6267, 6331, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_28 :
    pcp026_odBoxOk 3
      ⟨6331, 6395, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_29 :
    pcp026_odBoxOk 3
      ⟨6395, 6459, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_30 :
    pcp026_odBoxOk 3
      ⟨6459, 6523, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_31 :
    pcp026_odBoxOk 3
      ⟨6523, 6587, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_32 :
    pcp026_odBoxOk 3
      ⟨6587, 6651, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_33 :
    pcp026_odBoxOk 3
      ⟨6651, 6715, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_34 :
    pcp026_odBoxOk 3
      ⟨6715, 6779, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_35 :
    pcp026_odBoxOk 3
      ⟨6779, 6843, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_36 :
    pcp026_odBoxOk 3
      ⟨6843, 6907, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_37 :
    pcp026_odBoxOk 3
      ⟨6907, 6971, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_38 :
    pcp026_odBoxOk 3
      ⟨6971, 7035, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_39 :
    pcp026_odBoxOk 3
      ⟨7035, 7099, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_40 :
    pcp026_odBoxOk 3
      ⟨7099, 7163, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_41 :
    pcp026_odBoxOk 3
      ⟨7163, 7227, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_42 :
    pcp026_odBoxOk 3
      ⟨7227, 7291, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_43 :
    pcp026_odBoxOk 3
      ⟨7291, 7355, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_44 :
    pcp026_odBoxOk 3
      ⟨7355, 7419, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_45 :
    pcp026_odBoxOk 3
      ⟨7419, 7483, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_46 :
    pcp026_odBoxOk 3
      ⟨7483, 7547, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_47 :
    pcp026_odBoxOk 3
      ⟨7547, 7611, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_48 :
    pcp026_odBoxOk 3
      ⟨7611, 7675, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_49 :
    pcp026_odBoxOk 3
      ⟨7675, 7739, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_50 :
    pcp026_odBoxOk 3
      ⟨7739, 7803, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_51 :
    pcp026_odBoxOk 3
      ⟨7803, 7867, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_52 :
    pcp026_odBoxOk 3
      ⟨7867, 7931, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_53 :
    pcp026_odBoxOk 3
      ⟨7931, 7995, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_54 :
    pcp026_odBoxOk 3
      ⟨7995, 8059, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_55 :
    pcp026_odBoxOk 3
      ⟨8059, 8123, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_56 :
    pcp026_odBoxOk 3
      ⟨8123, 8187, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_57 :
    pcp026_odBoxOk 3
      ⟨8187, 8251, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_58 :
    pcp026_odBoxOk 3
      ⟨8251, 8315, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_59 :
    pcp026_odBoxOk 3
      ⟨8315, 8379, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_60 :
    pcp026_odBoxOk 3
      ⟨8379, 8443, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_61 :
    pcp026_odBoxOk 3
      ⟨8443, 8507, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_62 :
    pcp026_odBoxOk 3
      ⟨8507, 8571, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_63 :
    pcp026_odBoxOk 3
      ⟨8571, 8635, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_64 :
    pcp026_odBoxOk 3
      ⟨8635, 8699, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_65 :
    pcp026_odBoxOk 3
      ⟨8699, 8763, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_66 :
    pcp026_odBoxOk 3
      ⟨8763, 8827, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_67 :
    pcp026_odBoxOk 3
      ⟨8827, 8955, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_68 :
    pcp026_odBoxOk 3
      ⟨8955, 9083, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_69 :
    pcp026_odBoxOk 3
      ⟨9083, 9211, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_70 :
    pcp026_odBoxOk 3
      ⟨9211, 9339, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_71 :
    pcp026_odBoxOk 3
      ⟨9339, 9467, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_72 :
    pcp026_odBoxOk 3
      ⟨9467, 9595, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_73 :
    pcp026_odBoxOk 3
      ⟨9595, 9723, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_74 :
    pcp026_odBoxOk 3
      ⟨9723, 9851, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_75 :
    pcp026_odBoxOk 3
      ⟨9851, 9979, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_76 :
    pcp026_odBoxOk 3
      ⟨9979, 10107, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_77 :
    pcp026_odBoxOk 3
      ⟨10107, 10235, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_78 :
    pcp026_odBoxOk 3
      ⟨10235, 10363, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_79 :
    pcp026_odBoxOk 3
      ⟨10363, 10491, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_80 :
    pcp026_odBoxOk 3
      ⟨10491, 10619, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_81 :
    pcp026_odBoxOk 3
      ⟨10619, 10747, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_82 :
    pcp026_odBoxOk 3
      ⟨10747, 11003, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_83 :
    pcp026_odBoxOk 3
      ⟨11003, 11259, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_84 :
    pcp026_odBoxOk 3
      ⟨11259, 11515, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_85 :
    pcp026_odBoxOk 3
      ⟨11515, 11771, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_86 :
    pcp026_odBoxOk 3
      ⟨11771, 12027, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_87 :
    pcp026_odBoxOk 3
      ⟨12027, 12283, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_88 :
    pcp026_odBoxOk 3
      ⟨12283, 12539, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_89 :
    pcp026_odBoxOk 3
      ⟨12539, 12795, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_90 :
    pcp026_odBoxOk 3
      ⟨12795, 13051, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_91 :
    pcp026_odBoxOk 3
      ⟨13051, 13307, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_92 :
    pcp026_odBoxOk 3
      ⟨13307, 13563, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_93 :
    pcp026_odBoxOk 3
      ⟨13563, 13819, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_94 :
    pcp026_odBoxOk 3
      ⟨13819, 14075, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_95 :
    pcp026_odBoxOk 3
      ⟨14075, 14587, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_96 :
    pcp026_odBoxOk 3
      ⟨14587, 15099, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_97 :
    pcp026_odBoxOk 3
      ⟨15099, 15611, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_98 :
    pcp026_odBoxOk 3
      ⟨15611, 16123, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_99 :
    pcp026_odBoxOk 3
      ⟨16123, 16635, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_100 :
    pcp026_odBoxOk 3
      ⟨16635, 17147, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_101 :
    pcp026_odBoxOk 3
      ⟨17147, 17659, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_102 :
    pcp026_odBoxOk 3
      ⟨17659, 18171, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_103 :
    pcp026_odBoxOk 3
      ⟨18171, 18683, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_104 :
    pcp026_odBoxOk 3
      ⟨18683, 19195, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_105 :
    pcp026_odBoxOk 3
      ⟨19195, 19707, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_106 :
    pcp026_odBoxOk 3
      ⟨19707, 20219, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_107 :
    pcp026_odBoxOk 3
      ⟨20219, 21243, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_108 :
    pcp026_odBoxOk 3
      ⟨21243, 22267, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_109 :
    pcp026_odBoxOk 3
      ⟨22267, 23291, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_110 :
    pcp026_odBoxOk 3
      ⟨23291, 24315, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_111 :
    pcp026_odBoxOk 3
      ⟨24315, 25339, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_112 :
    pcp026_odBoxOk 3
      ⟨25339, 26363, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_113 :
    pcp026_odBoxOk 3
      ⟨26363, 27387, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_114 :
    pcp026_odBoxOk 3
      ⟨27387, 28411, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_115 :
    pcp026_odBoxOk 3
      ⟨28411, 29435, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_116 :
    pcp026_odBoxOk 3
      ⟨29435, 30459, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_117 :
    pcp026_odBoxOk 3
      ⟨30459, 31483, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_118 :
    pcp026_odBoxOk 3
      ⟨31483, 32507, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_119 :
    pcp026_odBoxOk 3
      ⟨32507, 33531, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_120 :
    pcp026_odBoxOk 3
      ⟨33531, 35579, 1024, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_121 :
    pcp026_odBoxOk 3
      ⟨35579, 37627, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_122 :
    pcp026_odBoxOk 3
      ⟨37627, 39675, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_123 :
    pcp026_odBoxOk 3
      ⟨39675, 41723, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_124 :
    pcp026_odBoxOk 3
      ⟨41723, 43771, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_125 :
    pcp026_odBoxOk 3
      ⟨43771, 45819, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_126 :
    pcp026_odBoxOk 3
      ⟨91638, 94971, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od3_s1_127 :
    pcp026_odBoxOk 3
      ⟨94971, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp026_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5069, 5071, 1024, 50, 14, 1, false⟩, ⟨5071, 5075, 1024, 50, 14, 1, false⟩,
   ⟨5075, 5083, 1024, 44, 14, 1, false⟩, ⟨5083, 5099, 1024, 44, 14, 1, false⟩,
   ⟨5099, 5115, 1024, 44, 13, 1, false⟩, ⟨5115, 5147, 1024, 44, 14, 1, false⟩,
   ⟨5147, 5179, 1024, 43, 13, 1, false⟩, ⟨5179, 5211, 1024, 43, 12, 1, false⟩,
   ⟨5211, 5243, 1024, 43, 12, 1, false⟩, ⟨5243, 5275, 1024, 43, 11, 1, false⟩,
   ⟨5275, 5307, 1024, 43, 11, 1, false⟩, ⟨5307, 5339, 1024, 43, 11, 1, false⟩,
   ⟨5339, 5371, 1024, 43, 11, 1, false⟩, ⟨5371, 5435, 1024, 43, 13, 1, false⟩,
   ⟨5435, 5499, 1024, 43, 12, 1, false⟩, ⟨5499, 5563, 1024, 43, 11, 1, false⟩,
   ⟨5563, 5627, 1024, 43, 11, 1, false⟩, ⟨5627, 5691, 1024, 43, 11, 1, false⟩,
   ⟨5691, 5755, 1024, 43, 10, 1, false⟩, ⟨5755, 5819, 1024, 43, 10, 1, false⟩,
   ⟨5819, 5883, 1024, 43, 10, 1, false⟩, ⟨5883, 5947, 1024, 43, 10, 1, false⟩,
   ⟨5947, 6011, 1024, 43, 10, 1, false⟩, ⟨6011, 6075, 1024, 43, 10, 1, false⟩,
   ⟨6075, 6139, 1024, 43, 10, 1, false⟩, ⟨6139, 6203, 1024, 43, 9, 1, false⟩,
   ⟨6203, 6267, 1024, 42, 9, 1, false⟩, ⟨6267, 6331, 1024, 42, 9, 1, false⟩,
   ⟨6331, 6395, 1024, 42, 9, 1, false⟩, ⟨6395, 6459, 1024, 42, 9, 1, false⟩,
   ⟨6459, 6523, 1024, 42, 9, 1, false⟩, ⟨6523, 6587, 1024, 42, 9, 1, false⟩,
   ⟨6587, 6651, 1024, 42, 9, 1, false⟩, ⟨6651, 6715, 1024, 42, 9, 1, false⟩,
   ⟨6715, 6779, 1024, 42, 9, 1, false⟩, ⟨6779, 6843, 1024, 42, 9, 1, false⟩,
   ⟨6843, 6907, 1024, 42, 9, 1, false⟩, ⟨6907, 6971, 1024, 42, 9, 1, false⟩,
   ⟨6971, 7035, 1024, 42, 9, 1, false⟩, ⟨7035, 7099, 1024, 42, 9, 1, false⟩,
   ⟨7099, 7163, 1024, 42, 9, 1, false⟩, ⟨7163, 7227, 1024, 42, 9, 1, false⟩,
   ⟨7227, 7291, 1024, 41, 9, 1, false⟩, ⟨7291, 7355, 1024, 41, 9, 1, false⟩,
   ⟨7355, 7419, 1024, 41, 9, 1, false⟩, ⟨7419, 7483, 1024, 41, 9, 1, false⟩,
   ⟨7483, 7547, 1024, 41, 9, 1, false⟩, ⟨7547, 7611, 1024, 41, 9, 1, false⟩,
   ⟨7611, 7675, 1024, 41, 9, 1, false⟩, ⟨7675, 7739, 1024, 41, 9, 1, false⟩,
   ⟨7739, 7803, 1024, 41, 9, 1, false⟩, ⟨7803, 7867, 1024, 41, 9, 1, false⟩,
   ⟨7867, 7931, 1024, 41, 9, 1, false⟩, ⟨7931, 7995, 1024, 41, 9, 1, false⟩,
   ⟨7995, 8059, 1024, 41, 9, 1, false⟩, ⟨8059, 8123, 1024, 41, 9, 1, false⟩,
   ⟨8123, 8187, 1024, 41, 8, 1, false⟩, ⟨8187, 8251, 1024, 41, 8, 1, false⟩,
   ⟨8251, 8315, 1024, 40, 8, 1, false⟩, ⟨8315, 8379, 1024, 40, 8, 1, false⟩]
def pcp026_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8379, 8443, 1024, 40, 8, 1, false⟩, ⟨8443, 8507, 1024, 40, 8, 1, false⟩,
   ⟨8507, 8571, 1024, 40, 8, 1, false⟩, ⟨8571, 8635, 1024, 40, 8, 1, false⟩,
   ⟨8635, 8699, 1024, 40, 8, 1, false⟩, ⟨8699, 8763, 1024, 40, 8, 1, false⟩,
   ⟨8763, 8827, 1024, 40, 8, 1, false⟩, ⟨8827, 8955, 1024, 40, 10, 1, false⟩,
   ⟨8955, 9083, 1024, 40, 9, 1, false⟩, ⟨9083, 9211, 1024, 40, 9, 1, false⟩,
   ⟨9211, 9339, 1024, 40, 8, 1, false⟩, ⟨9339, 9467, 1024, 39, 8, 1, false⟩,
   ⟨9467, 9595, 1024, 39, 8, 1, false⟩, ⟨9595, 9723, 1024, 39, 7, 1, false⟩,
   ⟨9723, 9851, 1024, 39, 7, 1, false⟩, ⟨9851, 9979, 1024, 39, 7, 1, false⟩,
   ⟨9979, 10107, 1024, 39, 7, 1, false⟩, ⟨10107, 10235, 1024, 39, 7, 1, false⟩,
   ⟨10235, 10363, 1024, 39, 7, 1, false⟩, ⟨10363, 10491, 1024, 38, 7, 1, false⟩,
   ⟨10491, 10619, 1024, 38, 6, 1, false⟩, ⟨10619, 10747, 1024, 38, 6, 1, false⟩,
   ⟨10747, 11003, 1024, 38, 9, 1, false⟩, ⟨11003, 11259, 1024, 38, 8, 1, false⟩,
   ⟨11259, 11515, 1024, 38, 7, 1, false⟩, ⟨11515, 11771, 1024, 37, 7, 1, false⟩,
   ⟨11771, 12027, 1024, 37, 6, 1, false⟩, ⟨12027, 12283, 1024, 37, 6, 1, false⟩,
   ⟨12283, 12539, 1024, 37, 6, 1, false⟩, ⟨12539, 12795, 1024, 36, 6, 1, false⟩,
   ⟨12795, 13051, 1024, 36, 5, 1, false⟩, ⟨13051, 13307, 1024, 36, 5, 1, false⟩,
   ⟨13307, 13563, 1024, 36, 5, 1, false⟩, ⟨13563, 13819, 1024, 35, 5, 1, false⟩,
   ⟨13819, 14075, 1024, 35, 5, 1, false⟩, ⟨14075, 14587, 1024, 35, 8, 1, false⟩,
   ⟨14587, 15099, 1024, 34, 6, 1, false⟩, ⟨15099, 15611, 1024, 34, 6, 1, false⟩,
   ⟨15611, 16123, 1024, 33, 6, 1, false⟩, ⟨16123, 16635, 1024, 33, 5, 1, false⟩,
   ⟨16635, 17147, 1024, 32, 5, 1, false⟩, ⟨17147, 17659, 1024, 32, 5, 1, false⟩,
   ⟨17659, 18171, 1024, 31, 5, 1, false⟩, ⟨18171, 18683, 1024, 31, 5, 1, false⟩,
   ⟨18683, 19195, 1024, 30, 5, 1, false⟩, ⟨19195, 19707, 1024, 30, 6, 0, false⟩,
   ⟨19707, 20219, 1024, 29, 5, 0, false⟩, ⟨20219, 21243, 1024, 29, 8, 1, false⟩,
   ⟨21243, 22267, 1024, 28, 6, 1, false⟩, ⟨22267, 23291, 1024, 27, 6, 1, false⟩,
   ⟨23291, 24315, 1024, 26, 6, 0, false⟩, ⟨24315, 25339, 1024, 25, 5, 0, false⟩,
   ⟨25339, 26363, 1024, 24, 5, 0, false⟩, ⟨26363, 27387, 1024, 23, 5, 0, false⟩,
   ⟨27387, 28411, 1024, 22, 5, 0, false⟩, ⟨28411, 29435, 1024, 21, 4, 0, false⟩,
   ⟨29435, 30459, 1024, 20, 4, 0, false⟩, ⟨30459, 31483, 1024, 19, 4, 0, false⟩,
   ⟨31483, 32507, 1024, 18, 4, 0, false⟩, ⟨32507, 33531, 1024, 17, 4, 0, false⟩]
def pcp026_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨33531, 35579, 1024, 16, 6, 1, false⟩, ⟨35579, 37627, 1024, 14, 6, 0, false⟩,
   ⟨37627, 39675, 1024, 12, 5, 0, false⟩, ⟨39675, 41723, 1024, 10, 5, 0, false⟩,
   ⟨41723, 43771, 1024, 8, 5, 0, false⟩, ⟨43771, 45819, 1024, 6, 4, 0, false⟩,
   ⟨91638, 94971, 2048, 4, 4, 0, false⟩, ⟨94971, 98304, 2048, 2, 2, 0, false⟩]
def pcp026_od3_s1_boxes : List OddFastBox :=
  pcp026_od3_s1_boxes_c0 ++ pcp026_od3_s1_boxes_c1 ++ pcp026_od3_s1_boxes_c2
private theorem pcp026_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 3 48 1 98304 2048
      8379 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 3 48 1 98304 2048
      5069 1024 (pcp026_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_59 <|
  hr
private theorem pcp026_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 3 48 1 98304 2048
      33531 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 3 48 1 98304 2048
      8379 1024 (pcp026_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_119 <|
  hr
private theorem pcp026_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 3 48 1 98304 2048
      33531 1024 pcp026_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od3_s1_127 <|
  checkOddSegFast_nil (by decide)
theorem pcp026_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 3 48 1 98304 2048
      5069 1024 pcp026_od3_s1_boxes = true :=
  pcp026_od3_s1_ok_s0 <|
  pcp026_od3_s1_ok_s1 <|
  pcp026_od3_s1_ok_last

theorem pcp026_od3_s1 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 3
        5069 1024 98304 2048) :=
  pcp026_oddSeg 3 5069 1024 (by decide) 98304 2048 (by decide)
    pcp026_od3_s1_boxes rfl pcp026_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
