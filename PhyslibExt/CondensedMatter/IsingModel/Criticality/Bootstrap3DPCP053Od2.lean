/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP053Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[521/400,21/16]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp053_od2_s0_0 :
    pcp053_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp053_od2_s0_1 :
    pcp053_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od2_s0_2 :
    pcp053_odBoxOk 2
      ⟨102, 103, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp053_od2_s0_3 :
    pcp053_odBoxOk 2
      ⟨103, 104, 32, 45, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp053_od2_s0_4 :
    pcp053_odBoxOk 2
      ⟨1664, 1665, 512, 51, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp053_od2_s0_5 :
    pcp053_odBoxOk 2
      ⟨3330, 3331, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp053_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 13, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨102, 103, 32, 45, 11, 1, true⟩,
   ⟨103, 104, 32, 45, 16, 4, true⟩, ⟨1664, 1665, 512, 51, 13, 4, true⟩,
   ⟨3330, 3331, 1024, 51, 15, 4, true⟩]
theorem pcp053_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 2 48 1 3331 1024 24 8 pcp053_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp053_od2_s0 :
    OnRect 1027 1030 2605 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp053_alpha 48 1 2
        24 8 3331 1024) :=
  pcp053_oddSeg 2 24 8 (by decide) 3331 1024 (by decide)
    pcp053_od2_s0_boxes rfl pcp053_od2_s0_ok

theorem pcp053_od2_s1_0 :
    pcp053_odBoxOk 2
      ⟨5203, 5205, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_1 :
    pcp053_odBoxOk 2
      ⟨5205, 5209, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_2 :
    pcp053_odBoxOk 2
      ⟨5209, 5217, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_3 :
    pcp053_odBoxOk 2
      ⟨5217, 5233, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_4 :
    pcp053_odBoxOk 2
      ⟨5233, 5249, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_5 :
    pcp053_odBoxOk 2
      ⟨5249, 5281, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_6 :
    pcp053_odBoxOk 2
      ⟨5281, 5313, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_7 :
    pcp053_odBoxOk 2
      ⟨5313, 5345, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_8 :
    pcp053_odBoxOk 2
      ⟨5345, 5377, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_9 :
    pcp053_odBoxOk 2
      ⟨5377, 5409, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_10 :
    pcp053_odBoxOk 2
      ⟨5409, 5441, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_11 :
    pcp053_odBoxOk 2
      ⟨5441, 5473, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_12 :
    pcp053_odBoxOk 2
      ⟨5473, 5537, 1024, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_13 :
    pcp053_odBoxOk 2
      ⟨5537, 5601, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_14 :
    pcp053_odBoxOk 2
      ⟨5601, 5665, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_15 :
    pcp053_odBoxOk 2
      ⟨5665, 5729, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_16 :
    pcp053_odBoxOk 2
      ⟨5729, 5793, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_17 :
    pcp053_odBoxOk 2
      ⟨5793, 5857, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_18 :
    pcp053_odBoxOk 2
      ⟨5857, 5921, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_19 :
    pcp053_odBoxOk 2
      ⟨5921, 5985, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_20 :
    pcp053_odBoxOk 2
      ⟨5985, 6049, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_21 :
    pcp053_odBoxOk 2
      ⟨6049, 6113, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_22 :
    pcp053_odBoxOk 2
      ⟨6113, 6177, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_23 :
    pcp053_odBoxOk 2
      ⟨6177, 6241, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_24 :
    pcp053_odBoxOk 2
      ⟨6241, 6305, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_25 :
    pcp053_odBoxOk 2
      ⟨6305, 6369, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_26 :
    pcp053_odBoxOk 2
      ⟨6369, 6433, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_27 :
    pcp053_odBoxOk 2
      ⟨6433, 6497, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_28 :
    pcp053_odBoxOk 2
      ⟨6497, 6561, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_29 :
    pcp053_odBoxOk 2
      ⟨6561, 6625, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_30 :
    pcp053_odBoxOk 2
      ⟨6625, 6689, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_31 :
    pcp053_odBoxOk 2
      ⟨6689, 6753, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_32 :
    pcp053_odBoxOk 2
      ⟨6753, 6817, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_33 :
    pcp053_odBoxOk 2
      ⟨6817, 6881, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_34 :
    pcp053_odBoxOk 2
      ⟨6881, 6945, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_35 :
    pcp053_odBoxOk 2
      ⟨6945, 7009, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_36 :
    pcp053_odBoxOk 2
      ⟨7009, 7073, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_37 :
    pcp053_odBoxOk 2
      ⟨7073, 7137, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_38 :
    pcp053_odBoxOk 2
      ⟨7137, 7201, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_39 :
    pcp053_odBoxOk 2
      ⟨7201, 7265, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_40 :
    pcp053_odBoxOk 2
      ⟨7265, 7329, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_41 :
    pcp053_odBoxOk 2
      ⟨7329, 7393, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_42 :
    pcp053_odBoxOk 2
      ⟨7393, 7457, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_43 :
    pcp053_odBoxOk 2
      ⟨7457, 7521, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_44 :
    pcp053_odBoxOk 2
      ⟨7521, 7585, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_45 :
    pcp053_odBoxOk 2
      ⟨7585, 7649, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_46 :
    pcp053_odBoxOk 2
      ⟨7649, 7713, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_47 :
    pcp053_odBoxOk 2
      ⟨7713, 7777, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_48 :
    pcp053_odBoxOk 2
      ⟨7777, 7905, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_49 :
    pcp053_odBoxOk 2
      ⟨7905, 8033, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_50 :
    pcp053_odBoxOk 2
      ⟨8033, 8161, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_51 :
    pcp053_odBoxOk 2
      ⟨8161, 8289, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_52 :
    pcp053_odBoxOk 2
      ⟨8289, 8417, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_53 :
    pcp053_odBoxOk 2
      ⟨8417, 8545, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_54 :
    pcp053_odBoxOk 2
      ⟨8545, 8673, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_55 :
    pcp053_odBoxOk 2
      ⟨8673, 8801, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_56 :
    pcp053_odBoxOk 2
      ⟨8801, 8929, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_57 :
    pcp053_odBoxOk 2
      ⟨8929, 9057, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_58 :
    pcp053_odBoxOk 2
      ⟨9057, 9185, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_59 :
    pcp053_odBoxOk 2
      ⟨9185, 9313, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_60 :
    pcp053_odBoxOk 2
      ⟨9313, 9441, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_61 :
    pcp053_odBoxOk 2
      ⟨9441, 9569, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_62 :
    pcp053_odBoxOk 2
      ⟨9569, 9697, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_63 :
    pcp053_odBoxOk 2
      ⟨9697, 9825, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_64 :
    pcp053_odBoxOk 2
      ⟨9825, 9953, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_65 :
    pcp053_odBoxOk 2
      ⟨9953, 10081, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_66 :
    pcp053_odBoxOk 2
      ⟨10081, 10209, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_67 :
    pcp053_odBoxOk 2
      ⟨10209, 10337, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_68 :
    pcp053_odBoxOk 2
      ⟨10337, 10593, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_69 :
    pcp053_odBoxOk 2
      ⟨10593, 10849, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_70 :
    pcp053_odBoxOk 2
      ⟨10849, 11105, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_71 :
    pcp053_odBoxOk 2
      ⟨11105, 11361, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_72 :
    pcp053_odBoxOk 2
      ⟨11361, 11617, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_73 :
    pcp053_odBoxOk 2
      ⟨11617, 11873, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_74 :
    pcp053_odBoxOk 2
      ⟨11873, 12129, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_75 :
    pcp053_odBoxOk 2
      ⟨12129, 12385, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_76 :
    pcp053_odBoxOk 2
      ⟨12385, 12641, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_77 :
    pcp053_odBoxOk 2
      ⟨12641, 12897, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_78 :
    pcp053_odBoxOk 2
      ⟨12897, 13153, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_79 :
    pcp053_odBoxOk 2
      ⟨13153, 13409, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_80 :
    pcp053_odBoxOk 2
      ⟨13409, 13665, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_81 :
    pcp053_odBoxOk 2
      ⟨13665, 13921, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_82 :
    pcp053_odBoxOk 2
      ⟨13921, 14177, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_83 :
    pcp053_odBoxOk 2
      ⟨14177, 14689, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_84 :
    pcp053_odBoxOk 2
      ⟨14689, 15201, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_85 :
    pcp053_odBoxOk 2
      ⟨15201, 15713, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_86 :
    pcp053_odBoxOk 2
      ⟨15713, 16225, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_87 :
    pcp053_odBoxOk 2
      ⟨16225, 16737, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_88 :
    pcp053_odBoxOk 2
      ⟨16737, 17249, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_89 :
    pcp053_odBoxOk 2
      ⟨17249, 17761, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_90 :
    pcp053_odBoxOk 2
      ⟨17761, 18273, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_91 :
    pcp053_odBoxOk 2
      ⟨18273, 18785, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_92 :
    pcp053_odBoxOk 2
      ⟨18785, 19297, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_93 :
    pcp053_odBoxOk 2
      ⟨19297, 19809, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_94 :
    pcp053_odBoxOk 2
      ⟨19809, 20321, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_95 :
    pcp053_odBoxOk 2
      ⟨20321, 20833, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_96 :
    pcp053_odBoxOk 2
      ⟨20833, 21857, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_97 :
    pcp053_odBoxOk 2
      ⟨21857, 22881, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_98 :
    pcp053_odBoxOk 2
      ⟨22881, 23905, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_99 :
    pcp053_odBoxOk 2
      ⟨23905, 24929, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_100 :
    pcp053_odBoxOk 2
      ⟨24929, 25953, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_101 :
    pcp053_odBoxOk 2
      ⟨25953, 26977, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_102 :
    pcp053_odBoxOk 2
      ⟨26977, 28001, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_103 :
    pcp053_odBoxOk 2
      ⟨28001, 29025, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_104 :
    pcp053_odBoxOk 2
      ⟨29025, 30049, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_105 :
    pcp053_odBoxOk 2
      ⟨30049, 31073, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_106 :
    pcp053_odBoxOk 2
      ⟨31073, 32097, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_107 :
    pcp053_odBoxOk 2
      ⟨32097, 33121, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_108 :
    pcp053_odBoxOk 2
      ⟨33121, 34145, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_109 :
    pcp053_odBoxOk 2
      ⟨34145, 36193, 1024, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_110 :
    pcp053_odBoxOk 2
      ⟨36193, 38241, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_111 :
    pcp053_odBoxOk 2
      ⟨38241, 40289, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_112 :
    pcp053_odBoxOk 2
      ⟨40289, 42337, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_113 :
    pcp053_odBoxOk 2
      ⟨42337, 44385, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_114 :
    pcp053_odBoxOk 2
      ⟨44385, 46433, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp053_od2_s1_115 :
    pcp053_odBoxOk 2
      ⟨46433, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp053_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5203, 5205, 1024, 49, 15, 1, false⟩, ⟨5205, 5209, 1024, 49, 14, 1, false⟩,
   ⟨5209, 5217, 1024, 43, 13, 1, false⟩, ⟨5217, 5233, 1024, 43, 13, 1, false⟩,
   ⟨5233, 5249, 1024, 43, 12, 1, false⟩, ⟨5249, 5281, 1024, 43, 13, 1, false⟩,
   ⟨5281, 5313, 1024, 43, 11, 1, false⟩, ⟨5313, 5345, 1024, 43, 11, 1, false⟩,
   ⟨5345, 5377, 1024, 43, 11, 1, false⟩, ⟨5377, 5409, 1024, 43, 10, 1, false⟩,
   ⟨5409, 5441, 1024, 43, 10, 1, false⟩, ⟨5441, 5473, 1024, 43, 10, 1, false⟩,
   ⟨5473, 5537, 1024, 43, 13, 2, false⟩, ⟨5537, 5601, 1024, 43, 11, 1, false⟩,
   ⟨5601, 5665, 1024, 43, 11, 1, false⟩, ⟨5665, 5729, 1024, 43, 10, 1, false⟩,
   ⟨5729, 5793, 1024, 43, 10, 1, false⟩, ⟨5793, 5857, 1024, 43, 9, 1, false⟩,
   ⟨5857, 5921, 1024, 43, 9, 1, false⟩, ⟨5921, 5985, 1024, 43, 9, 1, false⟩,
   ⟨5985, 6049, 1024, 43, 9, 1, false⟩, ⟨6049, 6113, 1024, 43, 9, 1, false⟩,
   ⟨6113, 6177, 1024, 43, 9, 1, false⟩, ⟨6177, 6241, 1024, 42, 9, 1, false⟩,
   ⟨6241, 6305, 1024, 42, 9, 1, false⟩, ⟨6305, 6369, 1024, 42, 9, 1, false⟩,
   ⟨6369, 6433, 1024, 42, 9, 1, false⟩, ⟨6433, 6497, 1024, 42, 9, 1, false⟩,
   ⟨6497, 6561, 1024, 42, 9, 1, false⟩, ⟨6561, 6625, 1024, 42, 9, 1, false⟩,
   ⟨6625, 6689, 1024, 42, 9, 1, false⟩, ⟨6689, 6753, 1024, 42, 8, 1, false⟩,
   ⟨6753, 6817, 1024, 42, 8, 1, false⟩, ⟨6817, 6881, 1024, 42, 8, 1, false⟩,
   ⟨6881, 6945, 1024, 42, 8, 1, false⟩, ⟨6945, 7009, 1024, 42, 8, 1, false⟩,
   ⟨7009, 7073, 1024, 42, 8, 1, false⟩, ⟨7073, 7137, 1024, 42, 8, 1, false⟩,
   ⟨7137, 7201, 1024, 42, 8, 1, false⟩, ⟨7201, 7265, 1024, 41, 8, 1, false⟩,
   ⟨7265, 7329, 1024, 41, 7, 1, false⟩, ⟨7329, 7393, 1024, 41, 7, 1, false⟩,
   ⟨7393, 7457, 1024, 41, 7, 1, false⟩, ⟨7457, 7521, 1024, 41, 7, 1, false⟩,
   ⟨7521, 7585, 1024, 41, 7, 1, false⟩, ⟨7585, 7649, 1024, 41, 7, 1, false⟩,
   ⟨7649, 7713, 1024, 41, 7, 1, false⟩, ⟨7713, 7777, 1024, 41, 7, 1, false⟩,
   ⟨7777, 7905, 1024, 41, 11, 1, false⟩, ⟨7905, 8033, 1024, 41, 9, 1, false⟩,
   ⟨8033, 8161, 1024, 41, 9, 1, false⟩, ⟨8161, 8289, 1024, 41, 9, 1, false⟩,
   ⟨8289, 8417, 1024, 40, 8, 1, false⟩, ⟨8417, 8545, 1024, 40, 8, 1, false⟩,
   ⟨8545, 8673, 1024, 40, 7, 1, false⟩, ⟨8673, 8801, 1024, 40, 7, 1, false⟩,
   ⟨8801, 8929, 1024, 40, 7, 1, false⟩, ⟨8929, 9057, 1024, 40, 7, 1, false⟩,
   ⟨9057, 9185, 1024, 40, 7, 1, false⟩, ⟨9185, 9313, 1024, 40, 7, 1, false⟩]
def pcp053_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨9313, 9441, 1024, 39, 7, 1, false⟩, ⟨9441, 9569, 1024, 39, 7, 1, false⟩,
   ⟨9569, 9697, 1024, 39, 7, 1, false⟩, ⟨9697, 9825, 1024, 39, 7, 1, false⟩,
   ⟨9825, 9953, 1024, 39, 6, 1, false⟩, ⟨9953, 10081, 1024, 39, 6, 1, false⟩,
   ⟨10081, 10209, 1024, 39, 6, 1, false⟩, ⟨10209, 10337, 1024, 39, 6, 1, false⟩,
   ⟨10337, 10593, 1024, 38, 9, 1, false⟩, ⟨10593, 10849, 1024, 38, 7, 1, false⟩,
   ⟨10849, 11105, 1024, 38, 7, 1, false⟩, ⟨11105, 11361, 1024, 38, 7, 1, false⟩,
   ⟨11361, 11617, 1024, 37, 6, 1, false⟩, ⟨11617, 11873, 1024, 37, 6, 1, false⟩,
   ⟨11873, 12129, 1024, 37, 6, 1, false⟩, ⟨12129, 12385, 1024, 37, 5, 1, false⟩,
   ⟨12385, 12641, 1024, 36, 5, 1, false⟩, ⟨12641, 12897, 1024, 36, 5, 1, false⟩,
   ⟨12897, 13153, 1024, 36, 5, 1, false⟩, ⟨13153, 13409, 1024, 36, 5, 1, false⟩,
   ⟨13409, 13665, 1024, 35, 5, 1, false⟩, ⟨13665, 13921, 1024, 35, 5, 1, false⟩,
   ⟨13921, 14177, 1024, 35, 5, 1, false⟩, ⟨14177, 14689, 1024, 35, 7, 1, false⟩,
   ⟨14689, 15201, 1024, 34, 6, 1, false⟩, ⟨15201, 15713, 1024, 34, 6, 1, false⟩,
   ⟨15713, 16225, 1024, 33, 5, 1, false⟩, ⟨16225, 16737, 1024, 33, 5, 1, false⟩,
   ⟨16737, 17249, 1024, 32, 5, 1, false⟩, ⟨17249, 17761, 1024, 32, 5, 1, false⟩,
   ⟨17761, 18273, 1024, 31, 5, 1, false⟩, ⟨18273, 18785, 1024, 31, 5, 1, false⟩,
   ⟨18785, 19297, 1024, 30, 5, 1, false⟩, ⟨19297, 19809, 1024, 30, 4, 1, false⟩,
   ⟨19809, 20321, 1024, 29, 4, 1, false⟩, ⟨20321, 20833, 1024, 29, 6, 0, false⟩,
   ⟨20833, 21857, 1024, 28, 7, 1, false⟩, ⟨21857, 22881, 1024, 27, 6, 1, false⟩,
   ⟨22881, 23905, 1024, 26, 5, 1, false⟩, ⟨23905, 24929, 1024, 25, 6, 0, false⟩,
   ⟨24929, 25953, 1024, 24, 5, 0, false⟩, ⟨25953, 26977, 1024, 23, 5, 0, false⟩,
   ⟨26977, 28001, 1024, 22, 5, 0, false⟩, ⟨28001, 29025, 1024, 21, 5, 0, false⟩,
   ⟨29025, 30049, 1024, 20, 4, 0, false⟩, ⟨30049, 31073, 1024, 19, 4, 0, false⟩,
   ⟨31073, 32097, 1024, 18, 4, 0, false⟩, ⟨32097, 33121, 1024, 17, 4, 0, false⟩,
   ⟨33121, 34145, 1024, 16, 4, 0, false⟩, ⟨34145, 36193, 1024, 15, 6, 1, false⟩,
   ⟨36193, 38241, 1024, 13, 6, 0, false⟩, ⟨38241, 40289, 1024, 11, 5, 0, false⟩,
   ⟨40289, 42337, 1024, 9, 5, 0, false⟩, ⟨42337, 44385, 1024, 7, 5, 0, false⟩,
   ⟨44385, 46433, 1024, 5, 4, 0, false⟩, ⟨46433, 49152, 1024, 3, 3, 0, false⟩]
def pcp053_od2_s1_boxes : List OddFastBox :=
  pcp053_od2_s1_boxes_c0 ++ pcp053_od2_s1_boxes_c1
private theorem pcp053_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 2 48 1 49152 1024
      9313 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 2 48 1 49152 1024
      5203 1024 (pcp053_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_59 <|
  hr
private theorem pcp053_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 2 48 1 49152 1024
      9313 1024 pcp053_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp053_od2_s1_115 <|
  checkOddSegFast_nil (by decide)
theorem pcp053_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp053_pPos pcp053_pNeg pcp053_pPosCol pcp053_pNegCol
      1027 1030 2605 2625 2000 2 48 1 49152 1024
      5203 1024 pcp053_od2_s1_boxes = true :=
  pcp053_od2_s1_ok_s0 <|
  pcp053_od2_s1_ok_last

theorem pcp053_od2_s1 :
    OnRect 1027 1030 2605 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp053_alpha 48 1 2
        5203 1024 49152 1024) :=
  pcp053_oddSeg 2 5203 1024 (by decide) 49152 1024 (by decide)
    pcp053_od2_s1_boxes rfl pcp053_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
