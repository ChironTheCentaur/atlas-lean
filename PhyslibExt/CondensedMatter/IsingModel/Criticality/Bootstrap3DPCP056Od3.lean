/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP056Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[61/50,123/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp056_od3_s0_0 :
    pcp056_odBoxOk 3
      ⟨257, 258, 64, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp056_od3_s0_1 :
    pcp056_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp056_od3_s0_2 :
    pcp056_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp056_od3_s0_3 :
    pcp056_odBoxOk 3
      ⟨131, 132, 32, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp056_od3_s0_4 :
    pcp056_odBoxOk 3
      ⟨264, 265, 64, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp056_od3_s0_5 :
    pcp056_odBoxOk 3
      ⟨530, 531, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp056_od3_s0_6 :
    pcp056_odBoxOk 3
      ⟨531, 532, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp056_od3_s0_7 :
    pcp056_odBoxOk 3
      ⟨4256, 4257, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp056_od3_s0_boxes : List OddFastBox :=
  [⟨257, 258, 64, 44, 14, 5, true⟩, ⟨129, 130, 32, 44, 14, 5, true⟩,
   ⟨130, 131, 32, 44, 14, 5, true⟩, ⟨131, 132, 32, 44, 15, 5, true⟩,
   ⟨264, 265, 64, 44, 14, 5, true⟩, ⟨530, 531, 128, 44, 15, 4, true⟩,
   ⟨531, 532, 128, 44, 16, 5, true⟩, ⟨4256, 4257, 1024, 50, 16, 5, true⟩]
theorem pcp056_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 3 48 1 4257 1024 257 64 pcp056_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp056_od3_s0 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 3
        257 64 4257 1024) :=
  pcp056_oddSeg 3 257 64 (by decide) 4257 1024 (by decide)
    pcp056_od3_s0_boxes rfl pcp056_od3_s0_ok

theorem pcp056_od3_s1_0 :
    pcp056_odBoxOk 3
      ⟨5057, 5059, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_1 :
    pcp056_odBoxOk 3
      ⟨5059, 5063, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_2 :
    pcp056_odBoxOk 3
      ⟨5063, 5071, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_3 :
    pcp056_odBoxOk 3
      ⟨5071, 5087, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_4 :
    pcp056_odBoxOk 3
      ⟨5087, 5119, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_5 :
    pcp056_odBoxOk 3
      ⟨5119, 5151, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_6 :
    pcp056_odBoxOk 3
      ⟨5151, 5183, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_7 :
    pcp056_odBoxOk 3
      ⟨5183, 5215, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_8 :
    pcp056_odBoxOk 3
      ⟨5215, 5279, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_9 :
    pcp056_odBoxOk 3
      ⟨5279, 5343, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_10 :
    pcp056_odBoxOk 3
      ⟨5343, 5407, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_11 :
    pcp056_odBoxOk 3
      ⟨5407, 5471, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_12 :
    pcp056_odBoxOk 3
      ⟨5471, 5535, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_13 :
    pcp056_odBoxOk 3
      ⟨5535, 5599, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_14 :
    pcp056_odBoxOk 3
      ⟨5599, 5663, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_15 :
    pcp056_odBoxOk 3
      ⟨5663, 5727, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_16 :
    pcp056_odBoxOk 3
      ⟨5727, 5791, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_17 :
    pcp056_odBoxOk 3
      ⟨5791, 5855, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_18 :
    pcp056_odBoxOk 3
      ⟨5855, 5919, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_19 :
    pcp056_odBoxOk 3
      ⟨5919, 5983, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_20 :
    pcp056_odBoxOk 3
      ⟨5983, 6047, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_21 :
    pcp056_odBoxOk 3
      ⟨6047, 6111, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_22 :
    pcp056_odBoxOk 3
      ⟨6111, 6239, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_23 :
    pcp056_odBoxOk 3
      ⟨6239, 6367, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_24 :
    pcp056_odBoxOk 3
      ⟨6367, 6495, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_25 :
    pcp056_odBoxOk 3
      ⟨6495, 6623, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_26 :
    pcp056_odBoxOk 3
      ⟨6623, 6751, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_27 :
    pcp056_odBoxOk 3
      ⟨6751, 6879, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_28 :
    pcp056_odBoxOk 3
      ⟨6879, 7007, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_29 :
    pcp056_odBoxOk 3
      ⟨7007, 7135, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_30 :
    pcp056_odBoxOk 3
      ⟨7135, 7263, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_31 :
    pcp056_odBoxOk 3
      ⟨7263, 7391, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_32 :
    pcp056_odBoxOk 3
      ⟨7391, 7519, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_33 :
    pcp056_odBoxOk 3
      ⟨7519, 7583, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_34 :
    pcp056_odBoxOk 3
      ⟨7583, 7647, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_35 :
    pcp056_odBoxOk 3
      ⟨7647, 7711, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_36 :
    pcp056_odBoxOk 3
      ⟨7711, 7775, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_37 :
    pcp056_odBoxOk 3
      ⟨7775, 7839, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_38 :
    pcp056_odBoxOk 3
      ⟨7839, 7903, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_39 :
    pcp056_odBoxOk 3
      ⟨7903, 7967, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_40 :
    pcp056_odBoxOk 3
      ⟨7967, 8031, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_41 :
    pcp056_odBoxOk 3
      ⟨8031, 8095, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_42 :
    pcp056_odBoxOk 3
      ⟨8095, 8159, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_43 :
    pcp056_odBoxOk 3
      ⟨8159, 8223, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_44 :
    pcp056_odBoxOk 3
      ⟨8223, 8287, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_45 :
    pcp056_odBoxOk 3
      ⟨8287, 8351, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_46 :
    pcp056_odBoxOk 3
      ⟨8351, 8415, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_47 :
    pcp056_odBoxOk 3
      ⟨8415, 8479, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_48 :
    pcp056_odBoxOk 3
      ⟨8479, 8543, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_49 :
    pcp056_odBoxOk 3
      ⟨8543, 8607, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_50 :
    pcp056_odBoxOk 3
      ⟨8607, 8671, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_51 :
    pcp056_odBoxOk 3
      ⟨8671, 8735, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_52 :
    pcp056_odBoxOk 3
      ⟨8735, 8799, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_53 :
    pcp056_odBoxOk 3
      ⟨8799, 8863, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_54 :
    pcp056_odBoxOk 3
      ⟨8863, 8991, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_55 :
    pcp056_odBoxOk 3
      ⟨8991, 9119, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_56 :
    pcp056_odBoxOk 3
      ⟨9119, 9247, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_57 :
    pcp056_odBoxOk 3
      ⟨9247, 9375, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_58 :
    pcp056_odBoxOk 3
      ⟨9375, 9503, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_59 :
    pcp056_odBoxOk 3
      ⟨9503, 9631, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_60 :
    pcp056_odBoxOk 3
      ⟨9631, 9759, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_61 :
    pcp056_odBoxOk 3
      ⟨9759, 9887, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_62 :
    pcp056_odBoxOk 3
      ⟨9887, 10015, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_63 :
    pcp056_odBoxOk 3
      ⟨10015, 10143, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_64 :
    pcp056_odBoxOk 3
      ⟨10143, 10271, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_65 :
    pcp056_odBoxOk 3
      ⟨10271, 10399, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_66 :
    pcp056_odBoxOk 3
      ⟨10399, 10527, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_67 :
    pcp056_odBoxOk 3
      ⟨10527, 10655, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_68 :
    pcp056_odBoxOk 3
      ⟨10655, 10911, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_69 :
    pcp056_odBoxOk 3
      ⟨10911, 11167, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_70 :
    pcp056_odBoxOk 3
      ⟨11167, 11423, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_71 :
    pcp056_odBoxOk 3
      ⟨11423, 11679, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_72 :
    pcp056_odBoxOk 3
      ⟨11679, 11935, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_73 :
    pcp056_odBoxOk 3
      ⟨11935, 12191, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_74 :
    pcp056_odBoxOk 3
      ⟨12191, 12447, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_75 :
    pcp056_odBoxOk 3
      ⟨12447, 12703, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_76 :
    pcp056_odBoxOk 3
      ⟨12703, 12959, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_77 :
    pcp056_odBoxOk 3
      ⟨12959, 13215, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_78 :
    pcp056_odBoxOk 3
      ⟨13215, 13471, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_79 :
    pcp056_odBoxOk 3
      ⟨13471, 13727, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_80 :
    pcp056_odBoxOk 3
      ⟨13727, 13983, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_81 :
    pcp056_odBoxOk 3
      ⟨13983, 14495, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_82 :
    pcp056_odBoxOk 3
      ⟨14495, 15007, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_83 :
    pcp056_odBoxOk 3
      ⟨15007, 15519, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_84 :
    pcp056_odBoxOk 3
      ⟨15519, 16031, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_85 :
    pcp056_odBoxOk 3
      ⟨16031, 16543, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_86 :
    pcp056_odBoxOk 3
      ⟨16543, 17055, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_87 :
    pcp056_odBoxOk 3
      ⟨17055, 17567, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_88 :
    pcp056_odBoxOk 3
      ⟨17567, 18079, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_89 :
    pcp056_odBoxOk 3
      ⟨18079, 18591, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_90 :
    pcp056_odBoxOk 3
      ⟨18591, 19103, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_91 :
    pcp056_odBoxOk 3
      ⟨19103, 19615, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_92 :
    pcp056_odBoxOk 3
      ⟨19615, 20127, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_93 :
    pcp056_odBoxOk 3
      ⟨20127, 20639, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_94 :
    pcp056_odBoxOk 3
      ⟨20639, 21151, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_95 :
    pcp056_odBoxOk 3
      ⟨21151, 22175, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_96 :
    pcp056_odBoxOk 3
      ⟨22175, 23199, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_97 :
    pcp056_odBoxOk 3
      ⟨23199, 24223, 1024, 26, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_98 :
    pcp056_odBoxOk 3
      ⟨24223, 25247, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_99 :
    pcp056_odBoxOk 3
      ⟨25247, 26271, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_100 :
    pcp056_odBoxOk 3
      ⟨26271, 27295, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_101 :
    pcp056_odBoxOk 3
      ⟨27295, 28319, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_102 :
    pcp056_odBoxOk 3
      ⟨28319, 29343, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_103 :
    pcp056_odBoxOk 3
      ⟨29343, 30367, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_104 :
    pcp056_odBoxOk 3
      ⟨30367, 31391, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_105 :
    pcp056_odBoxOk 3
      ⟨31391, 32415, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_106 :
    pcp056_odBoxOk 3
      ⟨32415, 33439, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_107 :
    pcp056_odBoxOk 3
      ⟨33439, 34463, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_108 :
    pcp056_odBoxOk 3
      ⟨34463, 35487, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_109 :
    pcp056_odBoxOk 3
      ⟨35487, 37535, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_110 :
    pcp056_odBoxOk 3
      ⟨37535, 39583, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_111 :
    pcp056_odBoxOk 3
      ⟨39583, 41631, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_112 :
    pcp056_odBoxOk 3
      ⟨41631, 43679, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_113 :
    pcp056_odBoxOk 3
      ⟨43679, 45727, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_114 :
    pcp056_odBoxOk 3
      ⟨91454, 94879, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od3_s1_115 :
    pcp056_odBoxOk 3
      ⟨94879, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp056_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5057, 5059, 1024, 50, 16, 1, false⟩, ⟨5059, 5063, 1024, 50, 14, 1, false⟩,
   ⟨5063, 5071, 1024, 44, 14, 1, false⟩, ⟨5071, 5087, 1024, 44, 13, 1, false⟩,
   ⟨5087, 5119, 1024, 44, 14, 1, false⟩, ⟨5119, 5151, 1024, 44, 12, 1, false⟩,
   ⟨5151, 5183, 1024, 43, 11, 1, false⟩, ⟨5183, 5215, 1024, 43, 11, 1, false⟩,
   ⟨5215, 5279, 1024, 43, 14, 1, false⟩, ⟨5279, 5343, 1024, 43, 11, 1, false⟩,
   ⟨5343, 5407, 1024, 43, 11, 1, false⟩, ⟨5407, 5471, 1024, 43, 10, 1, false⟩,
   ⟨5471, 5535, 1024, 43, 10, 1, false⟩, ⟨5535, 5599, 1024, 43, 9, 1, false⟩,
   ⟨5599, 5663, 1024, 43, 9, 1, false⟩, ⟨5663, 5727, 1024, 43, 9, 1, false⟩,
   ⟨5727, 5791, 1024, 43, 9, 1, false⟩, ⟨5791, 5855, 1024, 43, 9, 1, false⟩,
   ⟨5855, 5919, 1024, 43, 9, 1, false⟩, ⟨5919, 5983, 1024, 43, 9, 1, false⟩,
   ⟨5983, 6047, 1024, 43, 9, 1, false⟩, ⟨6047, 6111, 1024, 43, 8, 1, false⟩,
   ⟨6111, 6239, 1024, 43, 12, 1, false⟩, ⟨6239, 6367, 1024, 42, 11, 1, false⟩,
   ⟨6367, 6495, 1024, 42, 10, 1, false⟩, ⟨6495, 6623, 1024, 42, 10, 1, false⟩,
   ⟨6623, 6751, 1024, 42, 10, 1, false⟩, ⟨6751, 6879, 1024, 42, 10, 1, false⟩,
   ⟨6879, 7007, 1024, 42, 10, 1, false⟩, ⟨7007, 7135, 1024, 42, 10, 1, false⟩,
   ⟨7135, 7263, 1024, 42, 10, 1, false⟩, ⟨7263, 7391, 1024, 41, 11, 1, false⟩,
   ⟨7391, 7519, 1024, 41, 12, 1, false⟩, ⟨7519, 7583, 1024, 41, 8, 1, false⟩,
   ⟨7583, 7647, 1024, 41, 8, 1, false⟩, ⟨7647, 7711, 1024, 41, 8, 1, false⟩,
   ⟨7711, 7775, 1024, 41, 8, 1, false⟩, ⟨7775, 7839, 1024, 41, 8, 1, false⟩,
   ⟨7839, 7903, 1024, 41, 8, 1, false⟩, ⟨7903, 7967, 1024, 41, 8, 1, false⟩,
   ⟨7967, 8031, 1024, 41, 8, 1, false⟩, ⟨8031, 8095, 1024, 41, 8, 1, false⟩,
   ⟨8095, 8159, 1024, 41, 8, 1, false⟩, ⟨8159, 8223, 1024, 41, 8, 1, false⟩,
   ⟨8223, 8287, 1024, 40, 8, 1, false⟩, ⟨8287, 8351, 1024, 40, 8, 1, false⟩,
   ⟨8351, 8415, 1024, 40, 8, 1, false⟩, ⟨8415, 8479, 1024, 40, 8, 1, false⟩,
   ⟨8479, 8543, 1024, 40, 8, 1, false⟩, ⟨8543, 8607, 1024, 40, 8, 1, false⟩,
   ⟨8607, 8671, 1024, 40, 7, 1, false⟩, ⟨8671, 8735, 1024, 40, 7, 1, false⟩,
   ⟨8735, 8799, 1024, 40, 7, 1, false⟩, ⟨8799, 8863, 1024, 40, 7, 1, false⟩,
   ⟨8863, 8991, 1024, 40, 10, 1, false⟩, ⟨8991, 9119, 1024, 40, 9, 1, false⟩,
   ⟨9119, 9247, 1024, 40, 8, 1, false⟩, ⟨9247, 9375, 1024, 39, 8, 1, false⟩,
   ⟨9375, 9503, 1024, 39, 8, 1, false⟩, ⟨9503, 9631, 1024, 39, 7, 1, false⟩]
def pcp056_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨9631, 9759, 1024, 39, 7, 1, false⟩, ⟨9759, 9887, 1024, 39, 7, 1, false⟩,
   ⟨9887, 10015, 1024, 39, 7, 1, false⟩, ⟨10015, 10143, 1024, 39, 7, 1, false⟩,
   ⟨10143, 10271, 1024, 39, 7, 1, false⟩, ⟨10271, 10399, 1024, 38, 6, 1, false⟩,
   ⟨10399, 10527, 1024, 38, 6, 1, false⟩, ⟨10527, 10655, 1024, 38, 6, 1, false⟩,
   ⟨10655, 10911, 1024, 38, 10, 1, false⟩, ⟨10911, 11167, 1024, 38, 7, 1, false⟩,
   ⟨11167, 11423, 1024, 38, 7, 1, false⟩, ⟨11423, 11679, 1024, 37, 7, 1, false⟩,
   ⟨11679, 11935, 1024, 37, 6, 1, false⟩, ⟨11935, 12191, 1024, 37, 6, 1, false⟩,
   ⟨12191, 12447, 1024, 37, 5, 1, false⟩, ⟨12447, 12703, 1024, 36, 5, 1, false⟩,
   ⟨12703, 12959, 1024, 36, 5, 1, false⟩, ⟨12959, 13215, 1024, 36, 5, 1, false⟩,
   ⟨13215, 13471, 1024, 36, 5, 1, false⟩, ⟨13471, 13727, 1024, 35, 5, 1, false⟩,
   ⟨13727, 13983, 1024, 35, 5, 1, false⟩, ⟨13983, 14495, 1024, 35, 8, 1, false⟩,
   ⟨14495, 15007, 1024, 34, 6, 1, false⟩, ⟨15007, 15519, 1024, 34, 6, 1, false⟩,
   ⟨15519, 16031, 1024, 33, 5, 1, false⟩, ⟨16031, 16543, 1024, 33, 5, 1, false⟩,
   ⟨16543, 17055, 1024, 32, 5, 1, false⟩, ⟨17055, 17567, 1024, 32, 5, 1, false⟩,
   ⟨17567, 18079, 1024, 31, 5, 1, false⟩, ⟨18079, 18591, 1024, 31, 5, 1, false⟩,
   ⟨18591, 19103, 1024, 30, 4, 1, false⟩, ⟨19103, 19615, 1024, 30, 6, 0, false⟩,
   ⟨19615, 20127, 1024, 29, 5, 0, false⟩, ⟨20127, 20639, 1024, 29, 5, 0, false⟩,
   ⟨20639, 21151, 1024, 28, 5, 0, false⟩, ⟨21151, 22175, 1024, 28, 6, 1, false⟩,
   ⟨22175, 23199, 1024, 27, 5, 1, false⟩, ⟨23199, 24223, 1024, 26, 8, 0, false⟩,
   ⟨24223, 25247, 1024, 25, 6, 0, false⟩, ⟨25247, 26271, 1024, 24, 5, 0, false⟩,
   ⟨26271, 27295, 1024, 23, 5, 0, false⟩, ⟨27295, 28319, 1024, 22, 5, 0, false⟩,
   ⟨28319, 29343, 1024, 21, 5, 0, false⟩, ⟨29343, 30367, 1024, 20, 4, 0, false⟩,
   ⟨30367, 31391, 1024, 19, 4, 0, false⟩, ⟨31391, 32415, 1024, 18, 4, 0, false⟩,
   ⟨32415, 33439, 1024, 17, 4, 0, false⟩, ⟨33439, 34463, 1024, 16, 4, 0, false⟩,
   ⟨34463, 35487, 1024, 15, 4, 0, false⟩, ⟨35487, 37535, 1024, 14, 6, 1, false⟩,
   ⟨37535, 39583, 1024, 12, 6, 0, false⟩, ⟨39583, 41631, 1024, 10, 5, 0, false⟩,
   ⟨41631, 43679, 1024, 8, 5, 0, false⟩, ⟨43679, 45727, 1024, 6, 4, 0, false⟩,
   ⟨91454, 94879, 2048, 4, 3, 0, false⟩, ⟨94879, 98304, 2048, 2, 2, 0, false⟩]
def pcp056_od3_s1_boxes : List OddFastBox :=
  pcp056_od3_s1_boxes_c0 ++ pcp056_od3_s1_boxes_c1
private theorem pcp056_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 3 48 1 98304 2048
      9631 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 3 48 1 98304 2048
      5057 1024 (pcp056_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_59 <|
  hr
private theorem pcp056_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 3 48 1 98304 2048
      9631 1024 pcp056_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od3_s1_115 <|
  checkOddSegFast_nil (by decide)
theorem pcp056_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 3 48 1 98304 2048
      5057 1024 pcp056_od3_s1_boxes = true :=
  pcp056_od3_s1_ok_s0 <|
  pcp056_od3_s1_ok_last

theorem pcp056_od3_s1 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 3
        5057 1024 98304 2048) :=
  pcp056_oddSeg 3 5057 1024 (by decide) 98304 2048 (by decide)
    pcp056_od3_s1_boxes rfl pcp056_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
