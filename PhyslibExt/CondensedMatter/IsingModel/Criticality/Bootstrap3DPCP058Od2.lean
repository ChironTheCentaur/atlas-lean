/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP058Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[131/100,33/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp058_od2_s0_0 :
    pcp058_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od2_s0_1 :
    pcp058_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od2_s0_2 :
    pcp058_odBoxOk 2
      ⟨50, 51, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp058_od2_s0_3 :
    pcp058_odBoxOk 2
      ⟨102, 103, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp058_od2_s0_4 :
    pcp058_odBoxOk 2
      ⟨824, 825, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp058_od2_s0_5 :
    pcp058_odBoxOk 2
      ⟨3300, 3301, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp058_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 15, 1, true⟩,
   ⟨102, 103, 32, 45, 14, 4, true⟩, ⟨824, 825, 256, 51, 14, 4, true⟩,
   ⟨3300, 3301, 1024, 51, 15, 4, true⟩]
theorem pcp058_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 2 48 1 3301 1024 48 16 pcp058_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp058_od2_s0 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 2
        48 16 3301 1024) :=
  pcp058_oddSeg 2 48 16 (by decide) 3301 1024 (by decide)
    pcp058_od2_s0_boxes rfl pcp058_od2_s0_ok

theorem pcp058_od2_s1_0 :
    pcp058_odBoxOk 2
      ⟨5669, 5671, 1024, 49, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_1 :
    pcp058_odBoxOk 2
      ⟨5671, 5675, 1024, 49, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_2 :
    pcp058_odBoxOk 2
      ⟨5675, 5683, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_3 :
    pcp058_odBoxOk 2
      ⟨5683, 5699, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_4 :
    pcp058_odBoxOk 2
      ⟨5699, 5715, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_5 :
    pcp058_odBoxOk 2
      ⟨5715, 5747, 1024, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_6 :
    pcp058_odBoxOk 2
      ⟨5747, 5779, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_7 :
    pcp058_odBoxOk 2
      ⟨5779, 5811, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_8 :
    pcp058_odBoxOk 2
      ⟨5811, 5843, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_9 :
    pcp058_odBoxOk 2
      ⟨5843, 5875, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_10 :
    pcp058_odBoxOk 2
      ⟨5875, 5907, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_11 :
    pcp058_odBoxOk 2
      ⟨5907, 5939, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_12 :
    pcp058_odBoxOk 2
      ⟨5939, 5971, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_13 :
    pcp058_odBoxOk 2
      ⟨5971, 6003, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_14 :
    pcp058_odBoxOk 2
      ⟨6003, 6035, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_15 :
    pcp058_odBoxOk 2
      ⟨6035, 6067, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_16 :
    pcp058_odBoxOk 2
      ⟨6067, 6099, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_17 :
    pcp058_odBoxOk 2
      ⟨6099, 6163, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_18 :
    pcp058_odBoxOk 2
      ⟨6163, 6227, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_19 :
    pcp058_odBoxOk 2
      ⟨6227, 6291, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_20 :
    pcp058_odBoxOk 2
      ⟨6291, 6355, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_21 :
    pcp058_odBoxOk 2
      ⟨6355, 6419, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_22 :
    pcp058_odBoxOk 2
      ⟨6419, 6483, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_23 :
    pcp058_odBoxOk 2
      ⟨6483, 6547, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_24 :
    pcp058_odBoxOk 2
      ⟨6547, 6611, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_25 :
    pcp058_odBoxOk 2
      ⟨6611, 6675, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_26 :
    pcp058_odBoxOk 2
      ⟨6675, 6739, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_27 :
    pcp058_odBoxOk 2
      ⟨6739, 6803, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_28 :
    pcp058_odBoxOk 2
      ⟨6803, 6867, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_29 :
    pcp058_odBoxOk 2
      ⟨6867, 6931, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_30 :
    pcp058_odBoxOk 2
      ⟨6931, 6995, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_31 :
    pcp058_odBoxOk 2
      ⟨6995, 7059, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_32 :
    pcp058_odBoxOk 2
      ⟨7059, 7123, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_33 :
    pcp058_odBoxOk 2
      ⟨7123, 7187, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_34 :
    pcp058_odBoxOk 2
      ⟨7187, 7251, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_35 :
    pcp058_odBoxOk 2
      ⟨7251, 7315, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_36 :
    pcp058_odBoxOk 2
      ⟨7315, 7379, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_37 :
    pcp058_odBoxOk 2
      ⟨7379, 7443, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_38 :
    pcp058_odBoxOk 2
      ⟨7443, 7507, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_39 :
    pcp058_odBoxOk 2
      ⟨7507, 7571, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_40 :
    pcp058_odBoxOk 2
      ⟨7571, 7635, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_41 :
    pcp058_odBoxOk 2
      ⟨7635, 7699, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_42 :
    pcp058_odBoxOk 2
      ⟨7699, 7763, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_43 :
    pcp058_odBoxOk 2
      ⟨7763, 7827, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_44 :
    pcp058_odBoxOk 2
      ⟨7827, 7891, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_45 :
    pcp058_odBoxOk 2
      ⟨7891, 7955, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_46 :
    pcp058_odBoxOk 2
      ⟨7955, 8019, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_47 :
    pcp058_odBoxOk 2
      ⟨8019, 8083, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_48 :
    pcp058_odBoxOk 2
      ⟨8083, 8147, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_49 :
    pcp058_odBoxOk 2
      ⟨8147, 8211, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_50 :
    pcp058_odBoxOk 2
      ⟨8211, 8275, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_51 :
    pcp058_odBoxOk 2
      ⟨8275, 8339, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_52 :
    pcp058_odBoxOk 2
      ⟨8339, 8403, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_53 :
    pcp058_odBoxOk 2
      ⟨8403, 8467, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_54 :
    pcp058_odBoxOk 2
      ⟨8467, 8531, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_55 :
    pcp058_odBoxOk 2
      ⟨8531, 8595, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_56 :
    pcp058_odBoxOk 2
      ⟨8595, 8659, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_57 :
    pcp058_odBoxOk 2
      ⟨8659, 8723, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_58 :
    pcp058_odBoxOk 2
      ⟨8723, 8787, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_59 :
    pcp058_odBoxOk 2
      ⟨8787, 8851, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_60 :
    pcp058_odBoxOk 2
      ⟨8851, 8915, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_61 :
    pcp058_odBoxOk 2
      ⟨8915, 9043, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_62 :
    pcp058_odBoxOk 2
      ⟨9043, 9171, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_63 :
    pcp058_odBoxOk 2
      ⟨9171, 9299, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_64 :
    pcp058_odBoxOk 2
      ⟨9299, 9427, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_65 :
    pcp058_odBoxOk 2
      ⟨9427, 9555, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_66 :
    pcp058_odBoxOk 2
      ⟨9555, 9683, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_67 :
    pcp058_odBoxOk 2
      ⟨9683, 9811, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_68 :
    pcp058_odBoxOk 2
      ⟨9811, 9939, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_69 :
    pcp058_odBoxOk 2
      ⟨9939, 10067, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_70 :
    pcp058_odBoxOk 2
      ⟨10067, 10195, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_71 :
    pcp058_odBoxOk 2
      ⟨10195, 10323, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_72 :
    pcp058_odBoxOk 2
      ⟨10323, 10451, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_73 :
    pcp058_odBoxOk 2
      ⟨10451, 10579, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_74 :
    pcp058_odBoxOk 2
      ⟨10579, 10707, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_75 :
    pcp058_odBoxOk 2
      ⟨10707, 10835, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_76 :
    pcp058_odBoxOk 2
      ⟨10835, 10963, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_77 :
    pcp058_odBoxOk 2
      ⟨10963, 11091, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_78 :
    pcp058_odBoxOk 2
      ⟨11091, 11219, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_79 :
    pcp058_odBoxOk 2
      ⟨11219, 11347, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_80 :
    pcp058_odBoxOk 2
      ⟨11347, 11475, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_81 :
    pcp058_odBoxOk 2
      ⟨11475, 11603, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_82 :
    pcp058_odBoxOk 2
      ⟨11603, 11731, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_83 :
    pcp058_odBoxOk 2
      ⟨11731, 11987, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_84 :
    pcp058_odBoxOk 2
      ⟨11987, 12243, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_85 :
    pcp058_odBoxOk 2
      ⟨12243, 12499, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_86 :
    pcp058_odBoxOk 2
      ⟨12499, 12755, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_87 :
    pcp058_odBoxOk 2
      ⟨12755, 13011, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_88 :
    pcp058_odBoxOk 2
      ⟨13011, 13267, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_89 :
    pcp058_odBoxOk 2
      ⟨13267, 13523, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_90 :
    pcp058_odBoxOk 2
      ⟨13523, 13779, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_91 :
    pcp058_odBoxOk 2
      ⟨13779, 14035, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_92 :
    pcp058_odBoxOk 2
      ⟨14035, 14291, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_93 :
    pcp058_odBoxOk 2
      ⟨14291, 14547, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_94 :
    pcp058_odBoxOk 2
      ⟨14547, 14803, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_95 :
    pcp058_odBoxOk 2
      ⟨14803, 15059, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_96 :
    pcp058_odBoxOk 2
      ⟨15059, 15315, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_97 :
    pcp058_odBoxOk 2
      ⟨15315, 15571, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_98 :
    pcp058_odBoxOk 2
      ⟨15571, 15827, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_99 :
    pcp058_odBoxOk 2
      ⟨15827, 16083, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_100 :
    pcp058_odBoxOk 2
      ⟨16083, 16595, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_101 :
    pcp058_odBoxOk 2
      ⟨16595, 17107, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_102 :
    pcp058_odBoxOk 2
      ⟨17107, 17619, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_103 :
    pcp058_odBoxOk 2
      ⟨17619, 18131, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_104 :
    pcp058_odBoxOk 2
      ⟨18131, 18643, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_105 :
    pcp058_odBoxOk 2
      ⟨18643, 19155, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_106 :
    pcp058_odBoxOk 2
      ⟨19155, 19667, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_107 :
    pcp058_odBoxOk 2
      ⟨19667, 20179, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_108 :
    pcp058_odBoxOk 2
      ⟨20179, 20691, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_109 :
    pcp058_odBoxOk 2
      ⟨20691, 21203, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_110 :
    pcp058_odBoxOk 2
      ⟨21203, 21715, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_111 :
    pcp058_odBoxOk 2
      ⟨21715, 22227, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_112 :
    pcp058_odBoxOk 2
      ⟨22227, 22739, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_113 :
    pcp058_odBoxOk 2
      ⟨22739, 23251, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_114 :
    pcp058_odBoxOk 2
      ⟨23251, 23763, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_115 :
    pcp058_odBoxOk 2
      ⟨23763, 24275, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_116 :
    pcp058_odBoxOk 2
      ⟨24275, 25299, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_117 :
    pcp058_odBoxOk 2
      ⟨25299, 26323, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_118 :
    pcp058_odBoxOk 2
      ⟨26323, 27347, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_119 :
    pcp058_odBoxOk 2
      ⟨27347, 28371, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_120 :
    pcp058_odBoxOk 2
      ⟨28371, 29395, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_121 :
    pcp058_odBoxOk 2
      ⟨29395, 30419, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_122 :
    pcp058_odBoxOk 2
      ⟨30419, 31443, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_123 :
    pcp058_odBoxOk 2
      ⟨31443, 32467, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_124 :
    pcp058_odBoxOk 2
      ⟨32467, 33491, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_125 :
    pcp058_odBoxOk 2
      ⟨33491, 34515, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_126 :
    pcp058_odBoxOk 2
      ⟨34515, 35539, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_127 :
    pcp058_odBoxOk 2
      ⟨35539, 36563, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_128 :
    pcp058_odBoxOk 2
      ⟨36563, 37587, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_129 :
    pcp058_odBoxOk 2
      ⟨37587, 38611, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_130 :
    pcp058_odBoxOk 2
      ⟨38611, 39635, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_131 :
    pcp058_odBoxOk 2
      ⟨39635, 41683, 1024, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_132 :
    pcp058_odBoxOk 2
      ⟨41683, 43731, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_133 :
    pcp058_odBoxOk 2
      ⟨43731, 45779, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_134 :
    pcp058_odBoxOk 2
      ⟨91558, 94931, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp058_od2_s1_135 :
    pcp058_odBoxOk 2
      ⟨94931, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp058_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5669, 5671, 1024, 49, 12, 1, false⟩, ⟨5671, 5675, 1024, 49, 12, 1, false⟩,
   ⟨5675, 5683, 1024, 43, 12, 1, false⟩, ⟨5683, 5699, 1024, 43, 13, 1, false⟩,
   ⟨5699, 5715, 1024, 43, 12, 1, false⟩, ⟨5715, 5747, 1024, 43, 13, 2, false⟩,
   ⟨5747, 5779, 1024, 43, 12, 1, false⟩, ⟨5779, 5811, 1024, 43, 11, 1, false⟩,
   ⟨5811, 5843, 1024, 43, 11, 1, false⟩, ⟨5843, 5875, 1024, 43, 11, 1, false⟩,
   ⟨5875, 5907, 1024, 43, 11, 1, false⟩, ⟨5907, 5939, 1024, 43, 11, 1, false⟩,
   ⟨5939, 5971, 1024, 43, 10, 1, false⟩, ⟨5971, 6003, 1024, 43, 10, 1, false⟩,
   ⟨6003, 6035, 1024, 43, 10, 1, false⟩, ⟨6035, 6067, 1024, 43, 9, 1, false⟩,
   ⟨6067, 6099, 1024, 43, 9, 1, false⟩, ⟨6099, 6163, 1024, 43, 13, 1, false⟩,
   ⟨6163, 6227, 1024, 42, 11, 1, false⟩, ⟨6227, 6291, 1024, 42, 11, 1, false⟩,
   ⟨6291, 6355, 1024, 42, 11, 1, false⟩, ⟨6355, 6419, 1024, 42, 10, 1, false⟩,
   ⟨6419, 6483, 1024, 42, 10, 1, false⟩, ⟨6483, 6547, 1024, 42, 9, 1, false⟩,
   ⟨6547, 6611, 1024, 42, 9, 1, false⟩, ⟨6611, 6675, 1024, 42, 9, 1, false⟩,
   ⟨6675, 6739, 1024, 42, 9, 1, false⟩, ⟨6739, 6803, 1024, 42, 9, 1, false⟩,
   ⟨6803, 6867, 1024, 42, 9, 1, false⟩, ⟨6867, 6931, 1024, 42, 9, 1, false⟩,
   ⟨6931, 6995, 1024, 42, 9, 1, false⟩, ⟨6995, 7059, 1024, 42, 9, 1, false⟩,
   ⟨7059, 7123, 1024, 42, 9, 1, false⟩, ⟨7123, 7187, 1024, 42, 9, 1, false⟩,
   ⟨7187, 7251, 1024, 41, 9, 1, false⟩, ⟨7251, 7315, 1024, 41, 9, 1, false⟩,
   ⟨7315, 7379, 1024, 41, 9, 1, false⟩, ⟨7379, 7443, 1024, 41, 9, 1, false⟩,
   ⟨7443, 7507, 1024, 41, 9, 1, false⟩, ⟨7507, 7571, 1024, 41, 9, 1, false⟩,
   ⟨7571, 7635, 1024, 41, 8, 1, false⟩, ⟨7635, 7699, 1024, 41, 8, 1, false⟩,
   ⟨7699, 7763, 1024, 41, 8, 1, false⟩, ⟨7763, 7827, 1024, 41, 8, 1, false⟩,
   ⟨7827, 7891, 1024, 41, 8, 1, false⟩, ⟨7891, 7955, 1024, 41, 8, 1, false⟩,
   ⟨7955, 8019, 1024, 41, 7, 1, false⟩, ⟨8019, 8083, 1024, 41, 7, 1, false⟩,
   ⟨8083, 8147, 1024, 41, 7, 1, false⟩, ⟨8147, 8211, 1024, 41, 7, 1, false⟩,
   ⟨8211, 8275, 1024, 40, 7, 1, false⟩, ⟨8275, 8339, 1024, 40, 7, 1, false⟩,
   ⟨8339, 8403, 1024, 40, 7, 1, false⟩, ⟨8403, 8467, 1024, 40, 7, 1, false⟩,
   ⟨8467, 8531, 1024, 40, 7, 1, false⟩, ⟨8531, 8595, 1024, 40, 7, 1, false⟩,
   ⟨8595, 8659, 1024, 40, 7, 1, false⟩, ⟨8659, 8723, 1024, 40, 7, 1, false⟩,
   ⟨8723, 8787, 1024, 40, 7, 1, false⟩, ⟨8787, 8851, 1024, 40, 7, 1, false⟩]
def pcp058_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨8851, 8915, 1024, 40, 7, 1, false⟩, ⟨8915, 9043, 1024, 40, 11, 1, false⟩,
   ⟨9043, 9171, 1024, 40, 9, 1, false⟩, ⟨9171, 9299, 1024, 40, 9, 1, false⟩,
   ⟨9299, 9427, 1024, 39, 8, 1, false⟩, ⟨9427, 9555, 1024, 39, 7, 1, false⟩,
   ⟨9555, 9683, 1024, 39, 7, 1, false⟩, ⟨9683, 9811, 1024, 39, 7, 1, false⟩,
   ⟨9811, 9939, 1024, 39, 7, 1, false⟩, ⟨9939, 10067, 1024, 39, 7, 1, false⟩,
   ⟨10067, 10195, 1024, 39, 7, 1, false⟩, ⟨10195, 10323, 1024, 39, 7, 1, false⟩,
   ⟨10323, 10451, 1024, 38, 7, 1, false⟩, ⟨10451, 10579, 1024, 38, 7, 1, false⟩,
   ⟨10579, 10707, 1024, 38, 7, 1, false⟩, ⟨10707, 10835, 1024, 38, 6, 1, false⟩,
   ⟨10835, 10963, 1024, 38, 6, 1, false⟩, ⟨10963, 11091, 1024, 38, 6, 1, false⟩,
   ⟨11091, 11219, 1024, 38, 5, 1, false⟩, ⟨11219, 11347, 1024, 38, 5, 1, false⟩,
   ⟨11347, 11475, 1024, 37, 5, 1, false⟩, ⟨11475, 11603, 1024, 37, 5, 1, false⟩,
   ⟨11603, 11731, 1024, 37, 5, 1, false⟩, ⟨11731, 11987, 1024, 37, 9, 1, false⟩,
   ⟨11987, 12243, 1024, 37, 7, 1, false⟩, ⟨12243, 12499, 1024, 37, 7, 1, false⟩,
   ⟨12499, 12755, 1024, 36, 7, 1, false⟩, ⟨12755, 13011, 1024, 36, 6, 1, false⟩,
   ⟨13011, 13267, 1024, 36, 5, 1, false⟩, ⟨13267, 13523, 1024, 36, 5, 1, false⟩,
   ⟨13523, 13779, 1024, 35, 5, 1, false⟩, ⟨13779, 14035, 1024, 35, 5, 1, false⟩,
   ⟨14035, 14291, 1024, 35, 5, 1, false⟩, ⟨14291, 14547, 1024, 35, 5, 1, false⟩,
   ⟨14547, 14803, 1024, 34, 5, 1, false⟩, ⟨14803, 15059, 1024, 34, 5, 1, false⟩,
   ⟨15059, 15315, 1024, 34, 5, 1, false⟩, ⟨15315, 15571, 1024, 34, 5, 1, false⟩,
   ⟨15571, 15827, 1024, 33, 5, 1, false⟩, ⟨15827, 16083, 1024, 33, 5, 1, false⟩,
   ⟨16083, 16595, 1024, 33, 7, 1, false⟩, ⟨16595, 17107, 1024, 32, 6, 1, false⟩,
   ⟨17107, 17619, 1024, 32, 5, 1, false⟩, ⟨17619, 18131, 1024, 31, 5, 1, false⟩,
   ⟨18131, 18643, 1024, 31, 5, 1, false⟩, ⟨18643, 19155, 1024, 30, 5, 1, false⟩,
   ⟨19155, 19667, 1024, 30, 5, 1, false⟩, ⟨19667, 20179, 1024, 29, 5, 1, false⟩,
   ⟨20179, 20691, 1024, 29, 5, 1, false⟩, ⟨20691, 21203, 1024, 28, 5, 1, false⟩,
   ⟨21203, 21715, 1024, 28, 4, 1, false⟩, ⟨21715, 22227, 1024, 27, 4, 1, false⟩,
   ⟨22227, 22739, 1024, 27, 4, 1, false⟩, ⟨22739, 23251, 1024, 26, 6, 0, false⟩,
   ⟨23251, 23763, 1024, 26, 5, 0, false⟩, ⟨23763, 24275, 1024, 25, 5, 0, false⟩,
   ⟨24275, 25299, 1024, 25, 6, 1, false⟩, ⟨25299, 26323, 1024, 24, 5, 1, false⟩,
   ⟨26323, 27347, 1024, 23, 5, 1, false⟩, ⟨27347, 28371, 1024, 22, 6, 0, false⟩]
def pcp058_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨28371, 29395, 1024, 21, 5, 0, false⟩, ⟨29395, 30419, 1024, 20, 5, 0, false⟩,
   ⟨30419, 31443, 1024, 19, 5, 0, false⟩, ⟨31443, 32467, 1024, 18, 5, 0, false⟩,
   ⟨32467, 33491, 1024, 17, 5, 0, false⟩, ⟨33491, 34515, 1024, 16, 4, 0, false⟩,
   ⟨34515, 35539, 1024, 15, 4, 0, false⟩, ⟨35539, 36563, 1024, 14, 4, 0, false⟩,
   ⟨36563, 37587, 1024, 13, 4, 0, false⟩, ⟨37587, 38611, 1024, 12, 4, 0, false⟩,
   ⟨38611, 39635, 1024, 11, 4, 0, false⟩, ⟨39635, 41683, 1024, 10, 6, 1, false⟩,
   ⟨41683, 43731, 1024, 8, 6, 0, false⟩, ⟨43731, 45779, 1024, 6, 5, 0, false⟩,
   ⟨91558, 94931, 2048, 4, 3, 0, false⟩, ⟨94931, 98304, 2048, 2, 2, 0, false⟩]
def pcp058_od2_s1_boxes : List OddFastBox :=
  pcp058_od2_s1_boxes_c0 ++ pcp058_od2_s1_boxes_c1 ++ pcp058_od2_s1_boxes_c2
private theorem pcp058_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 2 48 1 98304 2048
      8851 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 2 48 1 98304 2048
      5669 1024 (pcp058_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_59 <|
  hr
private theorem pcp058_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 2 48 1 98304 2048
      28371 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 2 48 1 98304 2048
      8851 1024 (pcp058_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_119 <|
  hr
private theorem pcp058_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 2 48 1 98304 2048
      28371 1024 pcp058_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp058_od2_s1_135 <|
  checkOddSegFast_nil (by decide)
theorem pcp058_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp058_pPos pcp058_pNeg pcp058_pPosCol pcp058_pNegCol
      515 517 1310 1320 1000 2 48 1 98304 2048
      5669 1024 pcp058_od2_s1_boxes = true :=
  pcp058_od2_s1_ok_s0 <|
  pcp058_od2_s1_ok_s1 <|
  pcp058_od2_s1_ok_last

theorem pcp058_od2_s1 :
    OnRect 515 517 1310 1320 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 2
        5669 1024 98304 2048) :=
  pcp058_oddSeg 2 5669 1024 (by decide) 98304 2048 (by decide)
    pcp058_od2_s1_boxes rfl pcp058_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
