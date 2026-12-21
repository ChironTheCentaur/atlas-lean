/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP072Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[67/50,27/20]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp072_od2_s0_0 :
    pcp072_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od2_s0_1 :
    pcp072_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od2_s0_2 :
    pcp072_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od2_s0_3 :
    pcp072_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od2_s0_4 :
    pcp072_odBoxOk 2
      ⟨206, 207, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od2_s0_5 :
    pcp072_odBoxOk 2
      ⟨414, 415, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od2_s0_6 :
    pcp072_odBoxOk 2
      ⟨1660, 1661, 512, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp072_od2_s0_7 :
    pcp072_odBoxOk 2
      ⟨3322, 3323, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp072_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 13, 1, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 13, 1, true⟩,
   ⟨414, 415, 128, 45, 15, 1, true⟩, ⟨1660, 1661, 512, 51, 14, 4, true⟩,
   ⟨3322, 3323, 1024, 51, 15, 4, true⟩]
theorem pcp072_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 2 48 1 3323 1024 48 16 pcp072_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp072_od2_s0 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 2
        48 16 3323 1024) :=
  pcp072_oddSeg 2 48 16 (by decide) 3323 1024 (by decide)
    pcp072_od2_s0_boxes rfl pcp072_od2_s0_ok

theorem pcp072_od2_s1_0 :
    pcp072_odBoxOk 2
      ⟨5515, 5517, 1024, 49, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_1 :
    pcp072_odBoxOk 2
      ⟨5517, 5521, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_2 :
    pcp072_odBoxOk 2
      ⟨5521, 5529, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_3 :
    pcp072_odBoxOk 2
      ⟨5529, 5545, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_4 :
    pcp072_odBoxOk 2
      ⟨5545, 5561, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_5 :
    pcp072_odBoxOk 2
      ⟨5561, 5577, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_6 :
    pcp072_odBoxOk 2
      ⟨5577, 5609, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_7 :
    pcp072_odBoxOk 2
      ⟨5609, 5641, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_8 :
    pcp072_odBoxOk 2
      ⟨5641, 5673, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_9 :
    pcp072_odBoxOk 2
      ⟨5673, 5705, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_10 :
    pcp072_odBoxOk 2
      ⟨5705, 5737, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_11 :
    pcp072_odBoxOk 2
      ⟨5737, 5769, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_12 :
    pcp072_odBoxOk 2
      ⟨5769, 5801, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_13 :
    pcp072_odBoxOk 2
      ⟨5801, 5833, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_14 :
    pcp072_odBoxOk 2
      ⟨5833, 5865, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_15 :
    pcp072_odBoxOk 2
      ⟨5865, 5897, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_16 :
    pcp072_odBoxOk 2
      ⟨5897, 5929, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_17 :
    pcp072_odBoxOk 2
      ⟨5929, 5961, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_18 :
    pcp072_odBoxOk 2
      ⟨5961, 6025, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_19 :
    pcp072_odBoxOk 2
      ⟨6025, 6089, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_20 :
    pcp072_odBoxOk 2
      ⟨6089, 6153, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_21 :
    pcp072_odBoxOk 2
      ⟨6153, 6217, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_22 :
    pcp072_odBoxOk 2
      ⟨6217, 6281, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_23 :
    pcp072_odBoxOk 2
      ⟨6281, 6345, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_24 :
    pcp072_odBoxOk 2
      ⟨6345, 6409, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_25 :
    pcp072_odBoxOk 2
      ⟨6409, 6473, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_26 :
    pcp072_odBoxOk 2
      ⟨6473, 6537, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_27 :
    pcp072_odBoxOk 2
      ⟨6537, 6601, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_28 :
    pcp072_odBoxOk 2
      ⟨6601, 6665, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_29 :
    pcp072_odBoxOk 2
      ⟨6665, 6729, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_30 :
    pcp072_odBoxOk 2
      ⟨6729, 6793, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_31 :
    pcp072_odBoxOk 2
      ⟨6793, 6857, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_32 :
    pcp072_odBoxOk 2
      ⟨6857, 6921, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_33 :
    pcp072_odBoxOk 2
      ⟨6921, 6985, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_34 :
    pcp072_odBoxOk 2
      ⟨6985, 7049, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_35 :
    pcp072_odBoxOk 2
      ⟨7049, 7113, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_36 :
    pcp072_odBoxOk 2
      ⟨7113, 7177, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_37 :
    pcp072_odBoxOk 2
      ⟨7177, 7241, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_38 :
    pcp072_odBoxOk 2
      ⟨7241, 7305, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_39 :
    pcp072_odBoxOk 2
      ⟨7305, 7369, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_40 :
    pcp072_odBoxOk 2
      ⟨7369, 7433, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_41 :
    pcp072_odBoxOk 2
      ⟨7433, 7497, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_42 :
    pcp072_odBoxOk 2
      ⟨7497, 7561, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_43 :
    pcp072_odBoxOk 2
      ⟨7561, 7625, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_44 :
    pcp072_odBoxOk 2
      ⟨7625, 7689, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_45 :
    pcp072_odBoxOk 2
      ⟨7689, 7753, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_46 :
    pcp072_odBoxOk 2
      ⟨7753, 7817, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_47 :
    pcp072_odBoxOk 2
      ⟨7817, 7881, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_48 :
    pcp072_odBoxOk 2
      ⟨7881, 7945, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_49 :
    pcp072_odBoxOk 2
      ⟨7945, 8009, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_50 :
    pcp072_odBoxOk 2
      ⟨8009, 8073, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_51 :
    pcp072_odBoxOk 2
      ⟨8073, 8137, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_52 :
    pcp072_odBoxOk 2
      ⟨8137, 8201, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_53 :
    pcp072_odBoxOk 2
      ⟨8201, 8265, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_54 :
    pcp072_odBoxOk 2
      ⟨8265, 8329, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_55 :
    pcp072_odBoxOk 2
      ⟨8329, 8393, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_56 :
    pcp072_odBoxOk 2
      ⟨8393, 8457, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_57 :
    pcp072_odBoxOk 2
      ⟨8457, 8521, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_58 :
    pcp072_odBoxOk 2
      ⟨8521, 8585, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_59 :
    pcp072_odBoxOk 2
      ⟨8585, 8649, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_60 :
    pcp072_odBoxOk 2
      ⟨8649, 8713, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_61 :
    pcp072_odBoxOk 2
      ⟨8713, 8777, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_62 :
    pcp072_odBoxOk 2
      ⟨8777, 8841, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_63 :
    pcp072_odBoxOk 2
      ⟨8841, 8905, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_64 :
    pcp072_odBoxOk 2
      ⟨8905, 8969, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_65 :
    pcp072_odBoxOk 2
      ⟨8969, 9033, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_66 :
    pcp072_odBoxOk 2
      ⟨9033, 9097, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_67 :
    pcp072_odBoxOk 2
      ⟨9097, 9161, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_68 :
    pcp072_odBoxOk 2
      ⟨9161, 9225, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_69 :
    pcp072_odBoxOk 2
      ⟨9225, 9353, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_70 :
    pcp072_odBoxOk 2
      ⟨9353, 9481, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_71 :
    pcp072_odBoxOk 2
      ⟨9481, 9609, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_72 :
    pcp072_odBoxOk 2
      ⟨9609, 9737, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_73 :
    pcp072_odBoxOk 2
      ⟨9737, 9865, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_74 :
    pcp072_odBoxOk 2
      ⟨9865, 9993, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_75 :
    pcp072_odBoxOk 2
      ⟨9993, 10121, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_76 :
    pcp072_odBoxOk 2
      ⟨10121, 10249, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_77 :
    pcp072_odBoxOk 2
      ⟨10249, 10377, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_78 :
    pcp072_odBoxOk 2
      ⟨10377, 10505, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_79 :
    pcp072_odBoxOk 2
      ⟨10505, 10633, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_80 :
    pcp072_odBoxOk 2
      ⟨10633, 10761, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_81 :
    pcp072_odBoxOk 2
      ⟨10761, 10889, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_82 :
    pcp072_odBoxOk 2
      ⟨10889, 11017, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_83 :
    pcp072_odBoxOk 2
      ⟨11017, 11145, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_84 :
    pcp072_odBoxOk 2
      ⟨11145, 11273, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_85 :
    pcp072_odBoxOk 2
      ⟨11273, 11401, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_86 :
    pcp072_odBoxOk 2
      ⟨11401, 11529, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_87 :
    pcp072_odBoxOk 2
      ⟨11529, 11657, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_88 :
    pcp072_odBoxOk 2
      ⟨11657, 11785, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_89 :
    pcp072_odBoxOk 2
      ⟨11785, 11913, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_90 :
    pcp072_odBoxOk 2
      ⟨11913, 12169, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_91 :
    pcp072_odBoxOk 2
      ⟨12169, 12425, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_92 :
    pcp072_odBoxOk 2
      ⟨12425, 12681, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_93 :
    pcp072_odBoxOk 2
      ⟨12681, 12937, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_94 :
    pcp072_odBoxOk 2
      ⟨12937, 13193, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_95 :
    pcp072_odBoxOk 2
      ⟨13193, 13449, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_96 :
    pcp072_odBoxOk 2
      ⟨13449, 13705, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_97 :
    pcp072_odBoxOk 2
      ⟨13705, 13961, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_98 :
    pcp072_odBoxOk 2
      ⟨13961, 14217, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_99 :
    pcp072_odBoxOk 2
      ⟨14217, 14473, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_100 :
    pcp072_odBoxOk 2
      ⟨14473, 14729, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_101 :
    pcp072_odBoxOk 2
      ⟨14729, 14985, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_102 :
    pcp072_odBoxOk 2
      ⟨14985, 15241, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_103 :
    pcp072_odBoxOk 2
      ⟨15241, 15497, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_104 :
    pcp072_odBoxOk 2
      ⟨15497, 15753, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_105 :
    pcp072_odBoxOk 2
      ⟨15753, 16009, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_106 :
    pcp072_odBoxOk 2
      ⟨16009, 16265, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_107 :
    pcp072_odBoxOk 2
      ⟨16265, 16777, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_108 :
    pcp072_odBoxOk 2
      ⟨16777, 17289, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_109 :
    pcp072_odBoxOk 2
      ⟨17289, 17801, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_110 :
    pcp072_odBoxOk 2
      ⟨17801, 18313, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_111 :
    pcp072_odBoxOk 2
      ⟨18313, 18825, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_112 :
    pcp072_odBoxOk 2
      ⟨18825, 19337, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_113 :
    pcp072_odBoxOk 2
      ⟨19337, 19849, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_114 :
    pcp072_odBoxOk 2
      ⟨19849, 20361, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_115 :
    pcp072_odBoxOk 2
      ⟨20361, 20873, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_116 :
    pcp072_odBoxOk 2
      ⟨20873, 21385, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_117 :
    pcp072_odBoxOk 2
      ⟨21385, 21897, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_118 :
    pcp072_odBoxOk 2
      ⟨21897, 22409, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_119 :
    pcp072_odBoxOk 2
      ⟨22409, 22921, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_120 :
    pcp072_odBoxOk 2
      ⟨22921, 23433, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_121 :
    pcp072_odBoxOk 2
      ⟨23433, 23945, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_122 :
    pcp072_odBoxOk 2
      ⟨23945, 24969, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_123 :
    pcp072_odBoxOk 2
      ⟨24969, 25993, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_124 :
    pcp072_odBoxOk 2
      ⟨25993, 27017, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_125 :
    pcp072_odBoxOk 2
      ⟨27017, 28041, 1024, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_126 :
    pcp072_odBoxOk 2
      ⟨28041, 29065, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_127 :
    pcp072_odBoxOk 2
      ⟨29065, 30089, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_128 :
    pcp072_odBoxOk 2
      ⟨30089, 31113, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_129 :
    pcp072_odBoxOk 2
      ⟨31113, 32137, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_130 :
    pcp072_odBoxOk 2
      ⟨32137, 33161, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_131 :
    pcp072_odBoxOk 2
      ⟨33161, 34185, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_132 :
    pcp072_odBoxOk 2
      ⟨34185, 35209, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_133 :
    pcp072_odBoxOk 2
      ⟨35209, 36233, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_134 :
    pcp072_odBoxOk 2
      ⟨36233, 37257, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_135 :
    pcp072_odBoxOk 2
      ⟨37257, 38281, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_136 :
    pcp072_odBoxOk 2
      ⟨38281, 39305, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_137 :
    pcp072_odBoxOk 2
      ⟨39305, 41353, 1024, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_138 :
    pcp072_odBoxOk 2
      ⟨41353, 43401, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_139 :
    pcp072_odBoxOk 2
      ⟨43401, 45449, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_140 :
    pcp072_odBoxOk 2
      ⟨90898, 94601, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od2_s1_141 :
    pcp072_odBoxOk 2
      ⟨94601, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp072_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5515, 5517, 1024, 49, 18, 1, false⟩, ⟨5517, 5521, 1024, 49, 15, 1, false⟩,
   ⟨5521, 5529, 1024, 43, 14, 1, false⟩, ⟨5529, 5545, 1024, 43, 14, 1, false⟩,
   ⟨5545, 5561, 1024, 43, 13, 1, false⟩, ⟨5561, 5577, 1024, 43, 12, 1, false⟩,
   ⟨5577, 5609, 1024, 43, 14, 1, false⟩, ⟨5609, 5641, 1024, 43, 12, 1, false⟩,
   ⟨5641, 5673, 1024, 43, 11, 1, false⟩, ⟨5673, 5705, 1024, 43, 11, 1, false⟩,
   ⟨5705, 5737, 1024, 43, 11, 1, false⟩, ⟨5737, 5769, 1024, 43, 11, 1, false⟩,
   ⟨5769, 5801, 1024, 43, 11, 1, false⟩, ⟨5801, 5833, 1024, 43, 10, 1, false⟩,
   ⟨5833, 5865, 1024, 43, 10, 1, false⟩, ⟨5865, 5897, 1024, 43, 10, 1, false⟩,
   ⟨5897, 5929, 1024, 43, 10, 1, false⟩, ⟨5929, 5961, 1024, 43, 9, 1, false⟩,
   ⟨5961, 6025, 1024, 43, 13, 1, false⟩, ⟨6025, 6089, 1024, 43, 11, 1, false⟩,
   ⟨6089, 6153, 1024, 43, 11, 1, false⟩, ⟨6153, 6217, 1024, 42, 11, 1, false⟩,
   ⟨6217, 6281, 1024, 42, 11, 1, false⟩, ⟨6281, 6345, 1024, 42, 10, 1, false⟩,
   ⟨6345, 6409, 1024, 42, 10, 1, false⟩, ⟨6409, 6473, 1024, 42, 9, 1, false⟩,
   ⟨6473, 6537, 1024, 42, 9, 1, false⟩, ⟨6537, 6601, 1024, 42, 9, 1, false⟩,
   ⟨6601, 6665, 1024, 42, 9, 1, false⟩, ⟨6665, 6729, 1024, 42, 9, 1, false⟩,
   ⟨6729, 6793, 1024, 42, 9, 1, false⟩, ⟨6793, 6857, 1024, 42, 9, 1, false⟩,
   ⟨6857, 6921, 1024, 42, 9, 1, false⟩, ⟨6921, 6985, 1024, 42, 9, 1, false⟩,
   ⟨6985, 7049, 1024, 42, 9, 1, false⟩, ⟨7049, 7113, 1024, 42, 9, 1, false⟩,
   ⟨7113, 7177, 1024, 42, 9, 1, false⟩, ⟨7177, 7241, 1024, 41, 9, 1, false⟩,
   ⟨7241, 7305, 1024, 41, 9, 1, false⟩, ⟨7305, 7369, 1024, 41, 9, 1, false⟩,
   ⟨7369, 7433, 1024, 41, 9, 1, false⟩, ⟨7433, 7497, 1024, 41, 9, 1, false⟩,
   ⟨7497, 7561, 1024, 41, 9, 1, false⟩, ⟨7561, 7625, 1024, 41, 9, 1, false⟩,
   ⟨7625, 7689, 1024, 41, 9, 1, false⟩, ⟨7689, 7753, 1024, 41, 9, 1, false⟩,
   ⟨7753, 7817, 1024, 41, 9, 1, false⟩, ⟨7817, 7881, 1024, 41, 8, 1, false⟩,
   ⟨7881, 7945, 1024, 41, 8, 1, false⟩, ⟨7945, 8009, 1024, 41, 8, 1, false⟩,
   ⟨8009, 8073, 1024, 41, 8, 1, false⟩, ⟨8073, 8137, 1024, 41, 8, 1, false⟩,
   ⟨8137, 8201, 1024, 41, 8, 1, false⟩, ⟨8201, 8265, 1024, 40, 8, 1, false⟩,
   ⟨8265, 8329, 1024, 40, 7, 1, false⟩, ⟨8329, 8393, 1024, 40, 7, 1, false⟩,
   ⟨8393, 8457, 1024, 40, 7, 1, false⟩, ⟨8457, 8521, 1024, 40, 7, 1, false⟩,
   ⟨8521, 8585, 1024, 40, 7, 1, false⟩, ⟨8585, 8649, 1024, 40, 7, 1, false⟩]
def pcp072_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨8649, 8713, 1024, 40, 7, 1, false⟩, ⟨8713, 8777, 1024, 40, 7, 1, false⟩,
   ⟨8777, 8841, 1024, 40, 7, 1, false⟩, ⟨8841, 8905, 1024, 40, 7, 1, false⟩,
   ⟨8905, 8969, 1024, 40, 7, 1, false⟩, ⟨8969, 9033, 1024, 40, 7, 1, false⟩,
   ⟨9033, 9097, 1024, 40, 7, 1, false⟩, ⟨9097, 9161, 1024, 40, 7, 1, false⟩,
   ⟨9161, 9225, 1024, 40, 7, 1, false⟩, ⟨9225, 9353, 1024, 39, 10, 1, false⟩,
   ⟨9353, 9481, 1024, 39, 9, 1, false⟩, ⟨9481, 9609, 1024, 39, 9, 1, false⟩,
   ⟨9609, 9737, 1024, 39, 8, 1, false⟩, ⟨9737, 9865, 1024, 39, 7, 1, false⟩,
   ⟨9865, 9993, 1024, 39, 7, 1, false⟩, ⟨9993, 10121, 1024, 39, 7, 1, false⟩,
   ⟨10121, 10249, 1024, 39, 7, 1, false⟩, ⟨10249, 10377, 1024, 38, 7, 1, false⟩,
   ⟨10377, 10505, 1024, 38, 7, 1, false⟩, ⟨10505, 10633, 1024, 38, 7, 1, false⟩,
   ⟨10633, 10761, 1024, 38, 7, 1, false⟩, ⟨10761, 10889, 1024, 38, 7, 1, false⟩,
   ⟨10889, 11017, 1024, 38, 6, 1, false⟩, ⟨11017, 11145, 1024, 38, 6, 1, false⟩,
   ⟨11145, 11273, 1024, 38, 6, 1, false⟩, ⟨11273, 11401, 1024, 37, 5, 1, false⟩,
   ⟨11401, 11529, 1024, 37, 5, 1, false⟩, ⟨11529, 11657, 1024, 37, 5, 1, false⟩,
   ⟨11657, 11785, 1024, 37, 5, 1, false⟩, ⟨11785, 11913, 1024, 37, 5, 1, false⟩,
   ⟨11913, 12169, 1024, 37, 9, 1, false⟩, ⟨12169, 12425, 1024, 37, 7, 1, false⟩,
   ⟨12425, 12681, 1024, 36, 7, 1, false⟩, ⟨12681, 12937, 1024, 36, 6, 1, false⟩,
   ⟨12937, 13193, 1024, 36, 6, 1, false⟩, ⟨13193, 13449, 1024, 36, 5, 1, false⟩,
   ⟨13449, 13705, 1024, 35, 5, 1, false⟩, ⟨13705, 13961, 1024, 35, 5, 1, false⟩,
   ⟨13961, 14217, 1024, 35, 5, 1, false⟩, ⟨14217, 14473, 1024, 35, 5, 1, false⟩,
   ⟨14473, 14729, 1024, 34, 5, 1, false⟩, ⟨14729, 14985, 1024, 34, 5, 1, false⟩,
   ⟨14985, 15241, 1024, 34, 5, 1, false⟩, ⟨15241, 15497, 1024, 34, 5, 1, false⟩,
   ⟨15497, 15753, 1024, 33, 5, 1, false⟩, ⟨15753, 16009, 1024, 33, 5, 1, false⟩,
   ⟨16009, 16265, 1024, 33, 5, 1, false⟩, ⟨16265, 16777, 1024, 33, 7, 1, false⟩,
   ⟨16777, 17289, 1024, 32, 6, 1, false⟩, ⟨17289, 17801, 1024, 32, 5, 1, false⟩,
   ⟨17801, 18313, 1024, 31, 5, 1, false⟩, ⟨18313, 18825, 1024, 31, 5, 1, false⟩,
   ⟨18825, 19337, 1024, 30, 5, 1, false⟩, ⟨19337, 19849, 1024, 30, 5, 1, false⟩,
   ⟨19849, 20361, 1024, 29, 5, 1, false⟩, ⟨20361, 20873, 1024, 29, 5, 1, false⟩,
   ⟨20873, 21385, 1024, 28, 5, 1, false⟩, ⟨21385, 21897, 1024, 28, 4, 1, false⟩,
   ⟨21897, 22409, 1024, 27, 4, 1, false⟩, ⟨22409, 22921, 1024, 27, 4, 1, false⟩]
def pcp072_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨22921, 23433, 1024, 26, 5, 0, false⟩, ⟨23433, 23945, 1024, 26, 5, 0, false⟩,
   ⟨23945, 24969, 1024, 25, 7, 1, false⟩, ⟨24969, 25993, 1024, 24, 5, 1, false⟩,
   ⟨25993, 27017, 1024, 23, 5, 1, false⟩, ⟨27017, 28041, 1024, 22, 7, 0, false⟩,
   ⟨28041, 29065, 1024, 21, 5, 0, false⟩, ⟨29065, 30089, 1024, 20, 5, 0, false⟩,
   ⟨30089, 31113, 1024, 19, 5, 0, false⟩, ⟨31113, 32137, 1024, 18, 5, 0, false⟩,
   ⟨32137, 33161, 1024, 17, 5, 0, false⟩, ⟨33161, 34185, 1024, 16, 4, 0, false⟩,
   ⟨34185, 35209, 1024, 15, 4, 0, false⟩, ⟨35209, 36233, 1024, 14, 4, 0, false⟩,
   ⟨36233, 37257, 1024, 13, 4, 0, false⟩, ⟨37257, 38281, 1024, 12, 4, 0, false⟩,
   ⟨38281, 39305, 1024, 11, 4, 0, false⟩, ⟨39305, 41353, 1024, 10, 6, 1, false⟩,
   ⟨41353, 43401, 1024, 8, 5, 0, false⟩, ⟨43401, 45449, 1024, 6, 5, 0, false⟩,
   ⟨90898, 94601, 2048, 4, 3, 0, false⟩, ⟨94601, 98304, 2048, 2, 2, 0, false⟩]
def pcp072_od2_s1_boxes : List OddFastBox :=
  pcp072_od2_s1_boxes_c0 ++ pcp072_od2_s1_boxes_c1 ++ pcp072_od2_s1_boxes_c2
private theorem pcp072_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 2 48 1 98304 2048
      8649 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 2 48 1 98304 2048
      5515 1024 (pcp072_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_59 <|
  hr
private theorem pcp072_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 2 48 1 98304 2048
      22921 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 2 48 1 98304 2048
      8649 1024 (pcp072_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_119 <|
  hr
private theorem pcp072_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 2 48 1 98304 2048
      22921 1024 pcp072_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od2_s1_141 <|
  checkOddSegFast_nil (by decide)
theorem pcp072_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 2 48 1 98304 2048
      5515 1024 pcp072_od2_s1_boxes = true :=
  pcp072_od2_s1_ok_s0 <|
  pcp072_od2_s1_ok_s1 <|
  pcp072_od2_s1_ok_last

theorem pcp072_od2_s1 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 2
        5515 1024 98304 2048) :=
  pcp072_oddSeg 2 5515 1024 (by decide) 98304 2048 (by decide)
    pcp072_od2_s1_boxes rfl pcp072_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
