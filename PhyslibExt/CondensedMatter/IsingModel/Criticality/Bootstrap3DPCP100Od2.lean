/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP100Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp100_od2_s0_0 :
    pcp100_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp100_od2_s0_1 :
    pcp100_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od2_s0_2 :
    pcp100_odBoxOk 2
      ⟨102, 103, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od2_s0_3 :
    pcp100_odBoxOk 2
      ⟨103, 104, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od2_s0_4 :
    pcp100_odBoxOk 2
      ⟨208, 209, 64, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od2_s0_5 :
    pcp100_odBoxOk 2
      ⟨418, 419, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od2_s0_6 :
    pcp100_odBoxOk 2
      ⟨838, 839, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp100_od2_s0_7 :
    pcp100_odBoxOk 2
      ⟨3356, 3357, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp100_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 12, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨102, 103, 32, 45, 11, 1, true⟩,
   ⟨103, 104, 32, 45, 12, 1, true⟩, ⟨208, 209, 64, 45, 12, 1, true⟩,
   ⟨418, 419, 128, 45, 13, 1, true⟩, ⟨838, 839, 256, 51, 14, 4, true⟩,
   ⟨3356, 3357, 1024, 51, 16, 4, true⟩]
theorem pcp100_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 2 48 1 3357 1024 24 8 pcp100_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp100_od2_s0 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 2
        24 8 3357 1024) :=
  pcp100_oddSeg 2 24 8 (by decide) 3357 1024 (by decide)
    pcp100_od2_s0_boxes rfl pcp100_od2_s0_ok

theorem pcp100_od2_s1_0 :
    pcp100_odBoxOk 2
      ⟨5197, 5199, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_1 :
    pcp100_odBoxOk 2
      ⟨5199, 5203, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_2 :
    pcp100_odBoxOk 2
      ⟨5203, 5211, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_3 :
    pcp100_odBoxOk 2
      ⟨5211, 5227, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_4 :
    pcp100_odBoxOk 2
      ⟨5227, 5259, 1024, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_5 :
    pcp100_odBoxOk 2
      ⟨5259, 5291, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_6 :
    pcp100_odBoxOk 2
      ⟨5291, 5323, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_7 :
    pcp100_odBoxOk 2
      ⟨5323, 5355, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_8 :
    pcp100_odBoxOk 2
      ⟨5355, 5387, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_9 :
    pcp100_odBoxOk 2
      ⟨5387, 5419, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_10 :
    pcp100_odBoxOk 2
      ⟨5419, 5451, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_11 :
    pcp100_odBoxOk 2
      ⟨5451, 5483, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_12 :
    pcp100_odBoxOk 2
      ⟨5483, 5547, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_13 :
    pcp100_odBoxOk 2
      ⟨5547, 5611, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_14 :
    pcp100_odBoxOk 2
      ⟨5611, 5675, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_15 :
    pcp100_odBoxOk 2
      ⟨5675, 5739, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_16 :
    pcp100_odBoxOk 2
      ⟨5739, 5803, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_17 :
    pcp100_odBoxOk 2
      ⟨5803, 5867, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_18 :
    pcp100_odBoxOk 2
      ⟨5867, 5931, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_19 :
    pcp100_odBoxOk 2
      ⟨5931, 5995, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_20 :
    pcp100_odBoxOk 2
      ⟨5995, 6059, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_21 :
    pcp100_odBoxOk 2
      ⟨6059, 6123, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_22 :
    pcp100_odBoxOk 2
      ⟨6123, 6187, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_23 :
    pcp100_odBoxOk 2
      ⟨6187, 6251, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_24 :
    pcp100_odBoxOk 2
      ⟨6251, 6315, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_25 :
    pcp100_odBoxOk 2
      ⟨6315, 6379, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_26 :
    pcp100_odBoxOk 2
      ⟨6379, 6443, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_27 :
    pcp100_odBoxOk 2
      ⟨6443, 6507, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_28 :
    pcp100_odBoxOk 2
      ⟨6507, 6571, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_29 :
    pcp100_odBoxOk 2
      ⟨6571, 6635, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_30 :
    pcp100_odBoxOk 2
      ⟨6635, 6699, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_31 :
    pcp100_odBoxOk 2
      ⟨6699, 6763, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_32 :
    pcp100_odBoxOk 2
      ⟨6763, 6827, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_33 :
    pcp100_odBoxOk 2
      ⟨6827, 6891, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_34 :
    pcp100_odBoxOk 2
      ⟨6891, 6955, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_35 :
    pcp100_odBoxOk 2
      ⟨6955, 7019, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_36 :
    pcp100_odBoxOk 2
      ⟨7019, 7083, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_37 :
    pcp100_odBoxOk 2
      ⟨7083, 7147, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_38 :
    pcp100_odBoxOk 2
      ⟨7147, 7211, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_39 :
    pcp100_odBoxOk 2
      ⟨7211, 7275, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_40 :
    pcp100_odBoxOk 2
      ⟨7275, 7339, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_41 :
    pcp100_odBoxOk 2
      ⟨7339, 7403, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_42 :
    pcp100_odBoxOk 2
      ⟨7403, 7467, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_43 :
    pcp100_odBoxOk 2
      ⟨7467, 7531, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_44 :
    pcp100_odBoxOk 2
      ⟨7531, 7595, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_45 :
    pcp100_odBoxOk 2
      ⟨7595, 7659, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_46 :
    pcp100_odBoxOk 2
      ⟨7659, 7723, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_47 :
    pcp100_odBoxOk 2
      ⟨7723, 7851, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_48 :
    pcp100_odBoxOk 2
      ⟨7851, 7979, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_49 :
    pcp100_odBoxOk 2
      ⟨7979, 8107, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_50 :
    pcp100_odBoxOk 2
      ⟨8107, 8235, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_51 :
    pcp100_odBoxOk 2
      ⟨8235, 8363, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_52 :
    pcp100_odBoxOk 2
      ⟨8363, 8491, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_53 :
    pcp100_odBoxOk 2
      ⟨8491, 8619, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_54 :
    pcp100_odBoxOk 2
      ⟨8619, 8747, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_55 :
    pcp100_odBoxOk 2
      ⟨8747, 8875, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_56 :
    pcp100_odBoxOk 2
      ⟨8875, 9003, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_57 :
    pcp100_odBoxOk 2
      ⟨9003, 9131, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_58 :
    pcp100_odBoxOk 2
      ⟨9131, 9259, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_59 :
    pcp100_odBoxOk 2
      ⟨9259, 9387, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_60 :
    pcp100_odBoxOk 2
      ⟨9387, 9515, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_61 :
    pcp100_odBoxOk 2
      ⟨9515, 9643, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_62 :
    pcp100_odBoxOk 2
      ⟨9643, 9771, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_63 :
    pcp100_odBoxOk 2
      ⟨9771, 9899, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_64 :
    pcp100_odBoxOk 2
      ⟨9899, 10027, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_65 :
    pcp100_odBoxOk 2
      ⟨10027, 10155, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_66 :
    pcp100_odBoxOk 2
      ⟨10155, 10283, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_67 :
    pcp100_odBoxOk 2
      ⟨10283, 10411, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_68 :
    pcp100_odBoxOk 2
      ⟨10411, 10667, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_69 :
    pcp100_odBoxOk 2
      ⟨10667, 10923, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_70 :
    pcp100_odBoxOk 2
      ⟨10923, 11179, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_71 :
    pcp100_odBoxOk 2
      ⟨11179, 11435, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_72 :
    pcp100_odBoxOk 2
      ⟨11435, 11691, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_73 :
    pcp100_odBoxOk 2
      ⟨11691, 11947, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_74 :
    pcp100_odBoxOk 2
      ⟨11947, 12203, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_75 :
    pcp100_odBoxOk 2
      ⟨12203, 12459, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_76 :
    pcp100_odBoxOk 2
      ⟨12459, 12715, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_77 :
    pcp100_odBoxOk 2
      ⟨12715, 12971, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_78 :
    pcp100_odBoxOk 2
      ⟨12971, 13227, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_79 :
    pcp100_odBoxOk 2
      ⟨13227, 13483, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_80 :
    pcp100_odBoxOk 2
      ⟨13483, 13739, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_81 :
    pcp100_odBoxOk 2
      ⟨13739, 13995, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_82 :
    pcp100_odBoxOk 2
      ⟨13995, 14507, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_83 :
    pcp100_odBoxOk 2
      ⟨14507, 15019, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_84 :
    pcp100_odBoxOk 2
      ⟨15019, 15531, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_85 :
    pcp100_odBoxOk 2
      ⟨15531, 16043, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_86 :
    pcp100_odBoxOk 2
      ⟨16043, 16555, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_87 :
    pcp100_odBoxOk 2
      ⟨16555, 17067, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_88 :
    pcp100_odBoxOk 2
      ⟨17067, 17579, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_89 :
    pcp100_odBoxOk 2
      ⟨17579, 18091, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_90 :
    pcp100_odBoxOk 2
      ⟨18091, 18603, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_91 :
    pcp100_odBoxOk 2
      ⟨18603, 19115, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_92 :
    pcp100_odBoxOk 2
      ⟨19115, 19627, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_93 :
    pcp100_odBoxOk 2
      ⟨19627, 20139, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_94 :
    pcp100_odBoxOk 2
      ⟨20139, 20651, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_95 :
    pcp100_odBoxOk 2
      ⟨20651, 21163, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_96 :
    pcp100_odBoxOk 2
      ⟨21163, 22187, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_97 :
    pcp100_odBoxOk 2
      ⟨22187, 23211, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_98 :
    pcp100_odBoxOk 2
      ⟨23211, 24235, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_99 :
    pcp100_odBoxOk 2
      ⟨24235, 25259, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_100 :
    pcp100_odBoxOk 2
      ⟨25259, 26283, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_101 :
    pcp100_odBoxOk 2
      ⟨26283, 27307, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_102 :
    pcp100_odBoxOk 2
      ⟨27307, 28331, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_103 :
    pcp100_odBoxOk 2
      ⟨28331, 29355, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_104 :
    pcp100_odBoxOk 2
      ⟨29355, 30379, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_105 :
    pcp100_odBoxOk 2
      ⟨30379, 31403, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_106 :
    pcp100_odBoxOk 2
      ⟨31403, 32427, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_107 :
    pcp100_odBoxOk 2
      ⟨32427, 33451, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_108 :
    pcp100_odBoxOk 2
      ⟨33451, 35499, 1024, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_109 :
    pcp100_odBoxOk 2
      ⟨35499, 37547, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_110 :
    pcp100_odBoxOk 2
      ⟨37547, 39595, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_111 :
    pcp100_odBoxOk 2
      ⟨39595, 41643, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_112 :
    pcp100_odBoxOk 2
      ⟨41643, 43691, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_113 :
    pcp100_odBoxOk 2
      ⟨43691, 45739, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_114 :
    pcp100_odBoxOk 2
      ⟨91478, 94891, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od2_s1_115 :
    pcp100_odBoxOk 2
      ⟨94891, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp100_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5197, 5199, 1024, 49, 13, 1, false⟩, ⟨5199, 5203, 1024, 49, 13, 1, false⟩,
   ⟨5203, 5211, 1024, 43, 13, 1, false⟩, ⟨5211, 5227, 1024, 43, 12, 1, false⟩,
   ⟨5227, 5259, 1024, 43, 13, 2, false⟩, ⟨5259, 5291, 1024, 43, 12, 1, false⟩,
   ⟨5291, 5323, 1024, 43, 11, 1, false⟩, ⟨5323, 5355, 1024, 43, 11, 1, false⟩,
   ⟨5355, 5387, 1024, 43, 11, 1, false⟩, ⟨5387, 5419, 1024, 43, 10, 1, false⟩,
   ⟨5419, 5451, 1024, 43, 10, 1, false⟩, ⟨5451, 5483, 1024, 43, 10, 1, false⟩,
   ⟨5483, 5547, 1024, 43, 13, 1, false⟩, ⟨5547, 5611, 1024, 43, 11, 1, false⟩,
   ⟨5611, 5675, 1024, 43, 11, 1, false⟩, ⟨5675, 5739, 1024, 43, 10, 1, false⟩,
   ⟨5739, 5803, 1024, 43, 10, 1, false⟩, ⟨5803, 5867, 1024, 43, 9, 1, false⟩,
   ⟨5867, 5931, 1024, 43, 9, 1, false⟩, ⟨5931, 5995, 1024, 43, 9, 1, false⟩,
   ⟨5995, 6059, 1024, 43, 9, 1, false⟩, ⟨6059, 6123, 1024, 43, 9, 1, false⟩,
   ⟨6123, 6187, 1024, 43, 9, 1, false⟩, ⟨6187, 6251, 1024, 42, 9, 1, false⟩,
   ⟨6251, 6315, 1024, 42, 9, 1, false⟩, ⟨6315, 6379, 1024, 42, 9, 1, false⟩,
   ⟨6379, 6443, 1024, 42, 9, 1, false⟩, ⟨6443, 6507, 1024, 42, 9, 1, false⟩,
   ⟨6507, 6571, 1024, 42, 9, 1, false⟩, ⟨6571, 6635, 1024, 42, 9, 1, false⟩,
   ⟨6635, 6699, 1024, 42, 9, 1, false⟩, ⟨6699, 6763, 1024, 42, 8, 1, false⟩,
   ⟨6763, 6827, 1024, 42, 8, 1, false⟩, ⟨6827, 6891, 1024, 42, 8, 1, false⟩,
   ⟨6891, 6955, 1024, 42, 8, 1, false⟩, ⟨6955, 7019, 1024, 42, 8, 1, false⟩,
   ⟨7019, 7083, 1024, 42, 8, 1, false⟩, ⟨7083, 7147, 1024, 42, 8, 1, false⟩,
   ⟨7147, 7211, 1024, 42, 8, 1, false⟩, ⟨7211, 7275, 1024, 41, 8, 1, false⟩,
   ⟨7275, 7339, 1024, 41, 7, 1, false⟩, ⟨7339, 7403, 1024, 41, 7, 1, false⟩,
   ⟨7403, 7467, 1024, 41, 7, 1, false⟩, ⟨7467, 7531, 1024, 41, 7, 1, false⟩,
   ⟨7531, 7595, 1024, 41, 7, 1, false⟩, ⟨7595, 7659, 1024, 41, 7, 1, false⟩,
   ⟨7659, 7723, 1024, 41, 7, 1, false⟩, ⟨7723, 7851, 1024, 41, 12, 1, false⟩,
   ⟨7851, 7979, 1024, 41, 10, 1, false⟩, ⟨7979, 8107, 1024, 41, 9, 1, false⟩,
   ⟨8107, 8235, 1024, 41, 9, 1, false⟩, ⟨8235, 8363, 1024, 40, 8, 1, false⟩,
   ⟨8363, 8491, 1024, 40, 8, 1, false⟩, ⟨8491, 8619, 1024, 40, 7, 1, false⟩,
   ⟨8619, 8747, 1024, 40, 7, 1, false⟩, ⟨8747, 8875, 1024, 40, 7, 1, false⟩,
   ⟨8875, 9003, 1024, 40, 7, 1, false⟩, ⟨9003, 9131, 1024, 40, 7, 1, false⟩,
   ⟨9131, 9259, 1024, 40, 7, 1, false⟩, ⟨9259, 9387, 1024, 39, 7, 1, false⟩]
def pcp100_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨9387, 9515, 1024, 39, 7, 1, false⟩, ⟨9515, 9643, 1024, 39, 7, 1, false⟩,
   ⟨9643, 9771, 1024, 39, 7, 1, false⟩, ⟨9771, 9899, 1024, 39, 6, 1, false⟩,
   ⟨9899, 10027, 1024, 39, 6, 1, false⟩, ⟨10027, 10155, 1024, 39, 6, 1, false⟩,
   ⟨10155, 10283, 1024, 39, 6, 1, false⟩, ⟨10283, 10411, 1024, 38, 5, 1, false⟩,
   ⟨10411, 10667, 1024, 38, 8, 1, false⟩, ⟨10667, 10923, 1024, 38, 7, 1, false⟩,
   ⟨10923, 11179, 1024, 38, 7, 1, false⟩, ⟨11179, 11435, 1024, 38, 7, 1, false⟩,
   ⟨11435, 11691, 1024, 37, 6, 1, false⟩, ⟨11691, 11947, 1024, 37, 6, 1, false⟩,
   ⟨11947, 12203, 1024, 37, 5, 1, false⟩, ⟨12203, 12459, 1024, 37, 5, 1, false⟩,
   ⟨12459, 12715, 1024, 36, 5, 1, false⟩, ⟨12715, 12971, 1024, 36, 5, 1, false⟩,
   ⟨12971, 13227, 1024, 36, 5, 1, false⟩, ⟨13227, 13483, 1024, 36, 5, 1, false⟩,
   ⟨13483, 13739, 1024, 35, 5, 1, false⟩, ⟨13739, 13995, 1024, 35, 5, 1, false⟩,
   ⟨13995, 14507, 1024, 35, 9, 1, false⟩, ⟨14507, 15019, 1024, 34, 7, 1, false⟩,
   ⟨15019, 15531, 1024, 34, 6, 1, false⟩, ⟨15531, 16043, 1024, 33, 5, 1, false⟩,
   ⟨16043, 16555, 1024, 33, 5, 1, false⟩, ⟨16555, 17067, 1024, 32, 5, 1, false⟩,
   ⟨17067, 17579, 1024, 32, 5, 1, false⟩, ⟨17579, 18091, 1024, 31, 5, 1, false⟩,
   ⟨18091, 18603, 1024, 31, 5, 1, false⟩, ⟨18603, 19115, 1024, 30, 5, 1, false⟩,
   ⟨19115, 19627, 1024, 30, 4, 1, false⟩, ⟨19627, 20139, 1024, 29, 4, 1, false⟩,
   ⟨20139, 20651, 1024, 29, 6, 0, false⟩, ⟨20651, 21163, 1024, 28, 5, 0, false⟩,
   ⟨21163, 22187, 1024, 28, 6, 1, false⟩, ⟨22187, 23211, 1024, 27, 5, 1, false⟩,
   ⟨23211, 24235, 1024, 26, 5, 1, false⟩, ⟨24235, 25259, 1024, 25, 6, 0, false⟩,
   ⟨25259, 26283, 1024, 24, 5, 0, false⟩, ⟨26283, 27307, 1024, 23, 5, 0, false⟩,
   ⟨27307, 28331, 1024, 22, 5, 0, false⟩, ⟨28331, 29355, 1024, 21, 5, 0, false⟩,
   ⟨29355, 30379, 1024, 20, 4, 0, false⟩, ⟨30379, 31403, 1024, 19, 4, 0, false⟩,
   ⟨31403, 32427, 1024, 18, 4, 0, false⟩, ⟨32427, 33451, 1024, 17, 4, 0, false⟩,
   ⟨33451, 35499, 1024, 16, 7, 1, false⟩, ⟨35499, 37547, 1024, 14, 6, 0, false⟩,
   ⟨37547, 39595, 1024, 12, 5, 0, false⟩, ⟨39595, 41643, 1024, 10, 5, 0, false⟩,
   ⟨41643, 43691, 1024, 8, 5, 0, false⟩, ⟨43691, 45739, 1024, 6, 4, 0, false⟩,
   ⟨91478, 94891, 2048, 4, 3, 0, false⟩, ⟨94891, 98304, 2048, 2, 2, 0, false⟩]
def pcp100_od2_s1_boxes : List OddFastBox :=
  pcp100_od2_s1_boxes_c0 ++ pcp100_od2_s1_boxes_c1
private theorem pcp100_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 2 48 1 98304 2048
      9387 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 2 48 1 98304 2048
      5197 1024 (pcp100_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_59 <|
  hr
private theorem pcp100_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 2 48 1 98304 2048
      9387 1024 pcp100_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od2_s1_115 <|
  checkOddSegFast_nil (by decide)
theorem pcp100_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 2 48 1 98304 2048
      5197 1024 pcp100_od2_s1_boxes = true :=
  pcp100_od2_s1_ok_s0 <|
  pcp100_od2_s1_ok_last

theorem pcp100_od2_s1 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 2
        5197 1024 98304 2048) :=
  pcp100_oddSeg 2 5197 1024 (by decide) 98304 2048 (by decide)
    pcp100_od2_s1_boxes rfl pcp100_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
