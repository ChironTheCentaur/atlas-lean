/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP004Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp004_od3_s0_0 :
    pcp004_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od3_s0_1 :
    pcp004_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od3_s0_2 :
    pcp004_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od3_s0_3 :
    pcp004_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od3_s0_4 :
    pcp004_odBoxOk 3
      ⟨268, 269, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od3_s0_5 :
    pcp004_odBoxOk 3
      ⟨269, 270, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od3_s0_6 :
    pcp004_odBoxOk 3
      ⟨540, 541, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od3_s0_7 :
    pcp004_odBoxOk 3
      ⟨2164, 2165, 512, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od3_s0_8 :
    pcp004_odBoxOk 3
      ⟨4330, 4331, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp004_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 12, 4, true⟩, ⟨65, 66, 16, 44, 14, 4, true⟩, ⟨132, 133, 32, 44, 13, 1, true⟩,
   ⟨133, 134, 32, 44, 14, 1, true⟩, ⟨268, 269, 64, 44, 14, 1, true⟩,
   ⟨269, 270, 64, 44, 14, 4, true⟩, ⟨540, 541, 128, 44, 14, 4, true⟩,
   ⟨2164, 2165, 512, 50, 16, 4, true⟩, ⟨4330, 4331, 1024, 50, 16, 5, true⟩]
theorem pcp004_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 3 48 1 4331 1024 64 16 pcp004_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp004_od3_s0 :
    OnRect 1027 1030 2420 2440 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp004_alpha 48 1 3
        64 16 4331 1024) :=
  pcp004_oddSeg 3 64 16 (by decide) 4331 1024 (by decide)
    pcp004_od3_s0_boxes rfl pcp004_od3_s0_ok

theorem pcp004_od3_s1_0 :
    pcp004_odBoxOk 3
      ⟨5115, 5117, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_1 :
    pcp004_odBoxOk 3
      ⟨5117, 5121, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_2 :
    pcp004_odBoxOk 3
      ⟨5121, 5129, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_3 :
    pcp004_odBoxOk 3
      ⟨5129, 5145, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_4 :
    pcp004_odBoxOk 3
      ⟨5145, 5161, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_5 :
    pcp004_odBoxOk 3
      ⟨5161, 5193, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_6 :
    pcp004_odBoxOk 3
      ⟨5193, 5225, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_7 :
    pcp004_odBoxOk 3
      ⟨5225, 5257, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_8 :
    pcp004_odBoxOk 3
      ⟨5257, 5289, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_9 :
    pcp004_odBoxOk 3
      ⟨5289, 5321, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_10 :
    pcp004_odBoxOk 3
      ⟨5321, 5353, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_11 :
    pcp004_odBoxOk 3
      ⟨5353, 5385, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_12 :
    pcp004_odBoxOk 3
      ⟨5385, 5417, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_13 :
    pcp004_odBoxOk 3
      ⟨5417, 5449, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_14 :
    pcp004_odBoxOk 3
      ⟨5449, 5513, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_15 :
    pcp004_odBoxOk 3
      ⟨5513, 5577, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_16 :
    pcp004_odBoxOk 3
      ⟨5577, 5641, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_17 :
    pcp004_odBoxOk 3
      ⟨5641, 5705, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_18 :
    pcp004_odBoxOk 3
      ⟨5705, 5769, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_19 :
    pcp004_odBoxOk 3
      ⟨5769, 5833, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_20 :
    pcp004_odBoxOk 3
      ⟨5833, 5897, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_21 :
    pcp004_odBoxOk 3
      ⟨5897, 5961, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_22 :
    pcp004_odBoxOk 3
      ⟨5961, 6025, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_23 :
    pcp004_odBoxOk 3
      ⟨6025, 6089, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_24 :
    pcp004_odBoxOk 3
      ⟨6089, 6153, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_25 :
    pcp004_odBoxOk 3
      ⟨6153, 6217, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_26 :
    pcp004_odBoxOk 3
      ⟨6217, 6281, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_27 :
    pcp004_odBoxOk 3
      ⟨6281, 6345, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_28 :
    pcp004_odBoxOk 3
      ⟨6345, 6409, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_29 :
    pcp004_odBoxOk 3
      ⟨6409, 6473, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_30 :
    pcp004_odBoxOk 3
      ⟨6473, 6537, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_31 :
    pcp004_odBoxOk 3
      ⟨6537, 6601, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_32 :
    pcp004_odBoxOk 3
      ⟨6601, 6665, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_33 :
    pcp004_odBoxOk 3
      ⟨6665, 6729, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_34 :
    pcp004_odBoxOk 3
      ⟨6729, 6793, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_35 :
    pcp004_odBoxOk 3
      ⟨6793, 6857, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_36 :
    pcp004_odBoxOk 3
      ⟨6857, 6921, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_37 :
    pcp004_odBoxOk 3
      ⟨6921, 6985, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_38 :
    pcp004_odBoxOk 3
      ⟨6985, 7049, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_39 :
    pcp004_odBoxOk 3
      ⟨7049, 7113, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_40 :
    pcp004_odBoxOk 3
      ⟨7113, 7177, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_41 :
    pcp004_odBoxOk 3
      ⟨7177, 7241, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_42 :
    pcp004_odBoxOk 3
      ⟨7241, 7305, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_43 :
    pcp004_odBoxOk 3
      ⟨7305, 7369, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_44 :
    pcp004_odBoxOk 3
      ⟨7369, 7433, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_45 :
    pcp004_odBoxOk 3
      ⟨7433, 7497, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_46 :
    pcp004_odBoxOk 3
      ⟨7497, 7561, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_47 :
    pcp004_odBoxOk 3
      ⟨7561, 7625, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_48 :
    pcp004_odBoxOk 3
      ⟨7625, 7689, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_49 :
    pcp004_odBoxOk 3
      ⟨7689, 7753, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_50 :
    pcp004_odBoxOk 3
      ⟨7753, 7817, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_51 :
    pcp004_odBoxOk 3
      ⟨7817, 7881, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_52 :
    pcp004_odBoxOk 3
      ⟨7881, 7945, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_53 :
    pcp004_odBoxOk 3
      ⟨7945, 8009, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_54 :
    pcp004_odBoxOk 3
      ⟨8009, 8073, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_55 :
    pcp004_odBoxOk 3
      ⟨8073, 8137, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_56 :
    pcp004_odBoxOk 3
      ⟨8137, 8201, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_57 :
    pcp004_odBoxOk 3
      ⟨8201, 8265, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_58 :
    pcp004_odBoxOk 3
      ⟨8265, 8329, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_59 :
    pcp004_odBoxOk 3
      ⟨8329, 8393, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_60 :
    pcp004_odBoxOk 3
      ⟨8393, 8457, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_61 :
    pcp004_odBoxOk 3
      ⟨8457, 8521, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_62 :
    pcp004_odBoxOk 3
      ⟨8521, 8585, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_63 :
    pcp004_odBoxOk 3
      ⟨8585, 8649, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_64 :
    pcp004_odBoxOk 3
      ⟨8649, 8713, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_65 :
    pcp004_odBoxOk 3
      ⟨8713, 8777, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_66 :
    pcp004_odBoxOk 3
      ⟨8777, 8841, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_67 :
    pcp004_odBoxOk 3
      ⟨8841, 8905, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_68 :
    pcp004_odBoxOk 3
      ⟨8905, 9033, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_69 :
    pcp004_odBoxOk 3
      ⟨9033, 9161, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_70 :
    pcp004_odBoxOk 3
      ⟨9161, 9289, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_71 :
    pcp004_odBoxOk 3
      ⟨9289, 9417, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_72 :
    pcp004_odBoxOk 3
      ⟨9417, 9545, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_73 :
    pcp004_odBoxOk 3
      ⟨9545, 9673, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_74 :
    pcp004_odBoxOk 3
      ⟨9673, 9801, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_75 :
    pcp004_odBoxOk 3
      ⟨9801, 9929, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_76 :
    pcp004_odBoxOk 3
      ⟨9929, 10057, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_77 :
    pcp004_odBoxOk 3
      ⟨10057, 10185, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_78 :
    pcp004_odBoxOk 3
      ⟨10185, 10313, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_79 :
    pcp004_odBoxOk 3
      ⟨10313, 10441, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_80 :
    pcp004_odBoxOk 3
      ⟨10441, 10569, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_81 :
    pcp004_odBoxOk 3
      ⟨10569, 10697, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_82 :
    pcp004_odBoxOk 3
      ⟨10697, 10953, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_83 :
    pcp004_odBoxOk 3
      ⟨10953, 11209, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_84 :
    pcp004_odBoxOk 3
      ⟨11209, 11465, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_85 :
    pcp004_odBoxOk 3
      ⟨11465, 11721, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_86 :
    pcp004_odBoxOk 3
      ⟨11721, 11977, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_87 :
    pcp004_odBoxOk 3
      ⟨11977, 12233, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_88 :
    pcp004_odBoxOk 3
      ⟨12233, 12489, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_89 :
    pcp004_odBoxOk 3
      ⟨12489, 12745, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_90 :
    pcp004_odBoxOk 3
      ⟨12745, 13001, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_91 :
    pcp004_odBoxOk 3
      ⟨13001, 13257, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_92 :
    pcp004_odBoxOk 3
      ⟨13257, 13513, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_93 :
    pcp004_odBoxOk 3
      ⟨13513, 13769, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_94 :
    pcp004_odBoxOk 3
      ⟨13769, 14025, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_95 :
    pcp004_odBoxOk 3
      ⟨14025, 14537, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_96 :
    pcp004_odBoxOk 3
      ⟨14537, 15049, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_97 :
    pcp004_odBoxOk 3
      ⟨15049, 15561, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_98 :
    pcp004_odBoxOk 3
      ⟨15561, 16073, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_99 :
    pcp004_odBoxOk 3
      ⟨16073, 16585, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_100 :
    pcp004_odBoxOk 3
      ⟨16585, 17097, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_101 :
    pcp004_odBoxOk 3
      ⟨17097, 17609, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_102 :
    pcp004_odBoxOk 3
      ⟨17609, 18121, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_103 :
    pcp004_odBoxOk 3
      ⟨18121, 18633, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_104 :
    pcp004_odBoxOk 3
      ⟨18633, 19145, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_105 :
    pcp004_odBoxOk 3
      ⟨19145, 19657, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_106 :
    pcp004_odBoxOk 3
      ⟨19657, 20169, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_107 :
    pcp004_odBoxOk 3
      ⟨20169, 21193, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_108 :
    pcp004_odBoxOk 3
      ⟨21193, 22217, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_109 :
    pcp004_odBoxOk 3
      ⟨22217, 23241, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_110 :
    pcp004_odBoxOk 3
      ⟨23241, 24265, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_111 :
    pcp004_odBoxOk 3
      ⟨24265, 25289, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_112 :
    pcp004_odBoxOk 3
      ⟨25289, 26313, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_113 :
    pcp004_odBoxOk 3
      ⟨26313, 27337, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_114 :
    pcp004_odBoxOk 3
      ⟨27337, 28361, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_115 :
    pcp004_odBoxOk 3
      ⟨28361, 29385, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_116 :
    pcp004_odBoxOk 3
      ⟨29385, 30409, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_117 :
    pcp004_odBoxOk 3
      ⟨30409, 31433, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_118 :
    pcp004_odBoxOk 3
      ⟨31433, 32457, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_119 :
    pcp004_odBoxOk 3
      ⟨32457, 34505, 1024, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_120 :
    pcp004_odBoxOk 3
      ⟨34505, 36553, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_121 :
    pcp004_odBoxOk 3
      ⟨36553, 38601, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_122 :
    pcp004_odBoxOk 3
      ⟨38601, 40649, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_123 :
    pcp004_odBoxOk 3
      ⟨40649, 42697, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_124 :
    pcp004_odBoxOk 3
      ⟨42697, 44745, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_125 :
    pcp004_odBoxOk 3
      ⟨44745, 46793, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od3_s1_126 :
    pcp004_odBoxOk 3
      ⟨46793, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp004_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5115, 5117, 1024, 50, 14, 1, false⟩, ⟨5117, 5121, 1024, 50, 14, 1, false⟩,
   ⟨5121, 5129, 1024, 43, 14, 1, false⟩, ⟨5129, 5145, 1024, 43, 14, 1, false⟩,
   ⟨5145, 5161, 1024, 43, 13, 1, false⟩, ⟨5161, 5193, 1024, 43, 14, 1, false⟩,
   ⟨5193, 5225, 1024, 43, 12, 1, false⟩, ⟨5225, 5257, 1024, 43, 12, 1, false⟩,
   ⟨5257, 5289, 1024, 43, 12, 1, false⟩, ⟨5289, 5321, 1024, 43, 11, 1, false⟩,
   ⟨5321, 5353, 1024, 43, 11, 1, false⟩, ⟨5353, 5385, 1024, 43, 11, 1, false⟩,
   ⟨5385, 5417, 1024, 43, 11, 1, false⟩, ⟨5417, 5449, 1024, 43, 10, 1, false⟩,
   ⟨5449, 5513, 1024, 43, 13, 1, false⟩, ⟨5513, 5577, 1024, 43, 12, 1, false⟩,
   ⟨5577, 5641, 1024, 43, 11, 1, false⟩, ⟨5641, 5705, 1024, 43, 11, 1, false⟩,
   ⟨5705, 5769, 1024, 43, 11, 1, false⟩, ⟨5769, 5833, 1024, 43, 10, 1, false⟩,
   ⟨5833, 5897, 1024, 43, 10, 1, false⟩, ⟨5897, 5961, 1024, 43, 10, 1, false⟩,
   ⟨5961, 6025, 1024, 43, 10, 1, false⟩, ⟨6025, 6089, 1024, 43, 10, 1, false⟩,
   ⟨6089, 6153, 1024, 43, 10, 1, false⟩, ⟨6153, 6217, 1024, 42, 10, 1, false⟩,
   ⟨6217, 6281, 1024, 42, 10, 1, false⟩, ⟨6281, 6345, 1024, 42, 10, 1, false⟩,
   ⟨6345, 6409, 1024, 42, 10, 1, false⟩, ⟨6409, 6473, 1024, 42, 10, 1, false⟩,
   ⟨6473, 6537, 1024, 42, 10, 1, false⟩, ⟨6537, 6601, 1024, 42, 10, 1, false⟩,
   ⟨6601, 6665, 1024, 42, 10, 1, false⟩, ⟨6665, 6729, 1024, 42, 10, 1, false⟩,
   ⟨6729, 6793, 1024, 42, 10, 1, false⟩, ⟨6793, 6857, 1024, 42, 10, 1, false⟩,
   ⟨6857, 6921, 1024, 42, 10, 1, false⟩, ⟨6921, 6985, 1024, 42, 10, 1, false⟩,
   ⟨6985, 7049, 1024, 42, 10, 1, false⟩, ⟨7049, 7113, 1024, 42, 10, 1, false⟩,
   ⟨7113, 7177, 1024, 42, 10, 1, false⟩, ⟨7177, 7241, 1024, 41, 10, 1, false⟩,
   ⟨7241, 7305, 1024, 41, 10, 1, false⟩, ⟨7305, 7369, 1024, 41, 10, 1, false⟩,
   ⟨7369, 7433, 1024, 41, 10, 1, false⟩, ⟨7433, 7497, 1024, 41, 10, 1, false⟩,
   ⟨7497, 7561, 1024, 41, 10, 1, false⟩, ⟨7561, 7625, 1024, 41, 10, 1, false⟩,
   ⟨7625, 7689, 1024, 41, 10, 1, false⟩, ⟨7689, 7753, 1024, 41, 10, 1, false⟩,
   ⟨7753, 7817, 1024, 41, 10, 1, false⟩, ⟨7817, 7881, 1024, 41, 10, 1, false⟩,
   ⟨7881, 7945, 1024, 41, 10, 1, false⟩, ⟨7945, 8009, 1024, 41, 10, 1, false⟩,
   ⟨8009, 8073, 1024, 41, 10, 1, false⟩, ⟨8073, 8137, 1024, 41, 9, 1, false⟩,
   ⟨8137, 8201, 1024, 41, 9, 1, false⟩, ⟨8201, 8265, 1024, 40, 9, 1, false⟩,
   ⟨8265, 8329, 1024, 40, 9, 1, false⟩, ⟨8329, 8393, 1024, 40, 9, 1, false⟩]
def pcp004_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8393, 8457, 1024, 40, 9, 1, false⟩, ⟨8457, 8521, 1024, 40, 9, 1, false⟩,
   ⟨8521, 8585, 1024, 40, 8, 1, false⟩, ⟨8585, 8649, 1024, 40, 8, 1, false⟩,
   ⟨8649, 8713, 1024, 40, 8, 1, false⟩, ⟨8713, 8777, 1024, 40, 8, 1, false⟩,
   ⟨8777, 8841, 1024, 40, 8, 1, false⟩, ⟨8841, 8905, 1024, 40, 8, 1, false⟩,
   ⟨8905, 9033, 1024, 40, 11, 1, false⟩, ⟨9033, 9161, 1024, 40, 9, 1, false⟩,
   ⟨9161, 9289, 1024, 40, 9, 1, false⟩, ⟨9289, 9417, 1024, 39, 8, 1, false⟩,
   ⟨9417, 9545, 1024, 39, 8, 1, false⟩, ⟨9545, 9673, 1024, 39, 7, 1, false⟩,
   ⟨9673, 9801, 1024, 39, 7, 1, false⟩, ⟨9801, 9929, 1024, 39, 7, 1, false⟩,
   ⟨9929, 10057, 1024, 39, 7, 1, false⟩, ⟨10057, 10185, 1024, 39, 7, 1, false⟩,
   ⟨10185, 10313, 1024, 39, 7, 1, false⟩, ⟨10313, 10441, 1024, 38, 6, 1, false⟩,
   ⟨10441, 10569, 1024, 38, 6, 1, false⟩, ⟨10569, 10697, 1024, 38, 6, 1, false⟩,
   ⟨10697, 10953, 1024, 38, 9, 1, false⟩, ⟨10953, 11209, 1024, 38, 7, 1, false⟩,
   ⟨11209, 11465, 1024, 38, 7, 1, false⟩, ⟨11465, 11721, 1024, 37, 7, 1, false⟩,
   ⟨11721, 11977, 1024, 37, 6, 1, false⟩, ⟨11977, 12233, 1024, 37, 6, 1, false⟩,
   ⟨12233, 12489, 1024, 37, 6, 1, false⟩, ⟨12489, 12745, 1024, 36, 6, 1, false⟩,
   ⟨12745, 13001, 1024, 36, 5, 1, false⟩, ⟨13001, 13257, 1024, 36, 5, 1, false⟩,
   ⟨13257, 13513, 1024, 36, 5, 1, false⟩, ⟨13513, 13769, 1024, 35, 5, 1, false⟩,
   ⟨13769, 14025, 1024, 35, 5, 1, false⟩, ⟨14025, 14537, 1024, 35, 7, 1, false⟩,
   ⟨14537, 15049, 1024, 34, 6, 1, false⟩, ⟨15049, 15561, 1024, 34, 6, 1, false⟩,
   ⟨15561, 16073, 1024, 33, 6, 1, false⟩, ⟨16073, 16585, 1024, 33, 5, 1, false⟩,
   ⟨16585, 17097, 1024, 32, 5, 1, false⟩, ⟨17097, 17609, 1024, 32, 5, 1, false⟩,
   ⟨17609, 18121, 1024, 31, 5, 1, false⟩, ⟨18121, 18633, 1024, 31, 5, 1, false⟩,
   ⟨18633, 19145, 1024, 30, 7, 0, false⟩, ⟨19145, 19657, 1024, 30, 6, 0, false⟩,
   ⟨19657, 20169, 1024, 29, 5, 0, false⟩, ⟨20169, 21193, 1024, 29, 7, 1, false⟩,
   ⟨21193, 22217, 1024, 28, 6, 1, false⟩, ⟨22217, 23241, 1024, 27, 5, 1, false⟩,
   ⟨23241, 24265, 1024, 26, 6, 0, false⟩, ⟨24265, 25289, 1024, 25, 5, 0, false⟩,
   ⟨25289, 26313, 1024, 24, 5, 0, false⟩, ⟨26313, 27337, 1024, 23, 5, 0, false⟩,
   ⟨27337, 28361, 1024, 22, 5, 0, false⟩, ⟨28361, 29385, 1024, 21, 4, 0, false⟩,
   ⟨29385, 30409, 1024, 20, 4, 0, false⟩, ⟨30409, 31433, 1024, 19, 4, 0, false⟩,
   ⟨31433, 32457, 1024, 18, 4, 0, false⟩, ⟨32457, 34505, 1024, 17, 7, 1, false⟩]
def pcp004_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨34505, 36553, 1024, 15, 6, 0, false⟩, ⟨36553, 38601, 1024, 13, 6, 0, false⟩,
   ⟨38601, 40649, 1024, 11, 5, 0, false⟩, ⟨40649, 42697, 1024, 9, 5, 0, false⟩,
   ⟨42697, 44745, 1024, 7, 5, 0, false⟩, ⟨44745, 46793, 1024, 5, 4, 0, false⟩,
   ⟨46793, 49152, 1024, 3, 3, 0, false⟩]
def pcp004_od3_s1_boxes : List OddFastBox :=
  pcp004_od3_s1_boxes_c0 ++ pcp004_od3_s1_boxes_c1 ++ pcp004_od3_s1_boxes_c2
private theorem pcp004_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 3 48 1 49152 1024
      8393 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 3 48 1 49152 1024
      5115 1024 (pcp004_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_59 <|
  hr
private theorem pcp004_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 3 48 1 49152 1024
      34505 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 3 48 1 49152 1024
      8393 1024 (pcp004_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_119 <|
  hr
private theorem pcp004_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 3 48 1 49152 1024
      34505 1024 pcp004_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od3_s1_126 <|
  checkOddSegFast_nil (by decide)
theorem pcp004_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 3 48 1 49152 1024
      5115 1024 pcp004_od3_s1_boxes = true :=
  pcp004_od3_s1_ok_s0 <|
  pcp004_od3_s1_ok_s1 <|
  pcp004_od3_s1_ok_last

theorem pcp004_od3_s1 :
    OnRect 1027 1030 2420 2440 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp004_alpha 48 1 3
        5115 1024 49152 1024) :=
  pcp004_oddSeg 3 5115 1024 (by decide) 49152 1024 (by decide)
    pcp004_od3_s1_boxes rfl pcp004_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
