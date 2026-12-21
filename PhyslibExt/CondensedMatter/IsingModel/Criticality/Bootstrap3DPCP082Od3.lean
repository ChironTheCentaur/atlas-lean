/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP082Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp082_od3_s0_0 :
    pcp082_odBoxOk 3
      ⟨64, 65, 16, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od3_s0_1 :
    pcp082_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp082_od3_s0_2 :
    pcp082_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od3_s0_3 :
    pcp082_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp082_od3_s0_4 :
    pcp082_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp082_od3_s0_5 :
    pcp082_odBoxOk 3
      ⟨270, 271, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp082_od3_s0_6 :
    pcp082_odBoxOk 3
      ⟨1084, 1085, 256, 50, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp082_od3_s0_7 :
    pcp082_odBoxOk 3
      ⟨2170, 2171, 512, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp082_od3_s0_8 :
    pcp082_odBoxOk 3
      ⟨4342, 4343, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp082_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 15, 1, true⟩, ⟨65, 66, 16, 44, 14, 4, true⟩, ⟨132, 133, 32, 44, 13, 1, true⟩,
   ⟨133, 134, 32, 44, 14, 1, true⟩, ⟨134, 135, 32, 44, 14, 4, true⟩,
   ⟨270, 271, 64, 44, 14, 4, true⟩, ⟨1084, 1085, 256, 50, 14, 4, true⟩,
   ⟨2170, 2171, 512, 50, 15, 4, true⟩, ⟨4342, 4343, 1024, 50, 16, 5, true⟩]
theorem pcp082_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 3 48 1 4343 1024 64 16 pcp082_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp082_od3_s0 :
    OnRect 1024 1027 2420 2440 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp082_alpha 48 1 3
        64 16 4343 1024) :=
  pcp082_oddSeg 3 64 16 (by decide) 4343 1024 (by decide)
    pcp082_od3_s0_boxes rfl pcp082_od3_s0_ok

theorem pcp082_od3_s1_0 :
    pcp082_odBoxOk 3
      ⟨5095, 5097, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_1 :
    pcp082_odBoxOk 3
      ⟨5097, 5101, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_2 :
    pcp082_odBoxOk 3
      ⟨5101, 5109, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_3 :
    pcp082_odBoxOk 3
      ⟨5109, 5125, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_4 :
    pcp082_odBoxOk 3
      ⟨5125, 5141, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_5 :
    pcp082_odBoxOk 3
      ⟨5141, 5173, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_6 :
    pcp082_odBoxOk 3
      ⟨5173, 5205, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_7 :
    pcp082_odBoxOk 3
      ⟨5205, 5237, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_8 :
    pcp082_odBoxOk 3
      ⟨5237, 5269, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_9 :
    pcp082_odBoxOk 3
      ⟨5269, 5301, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_10 :
    pcp082_odBoxOk 3
      ⟨5301, 5333, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_11 :
    pcp082_odBoxOk 3
      ⟨5333, 5365, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_12 :
    pcp082_odBoxOk 3
      ⟨5365, 5397, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_13 :
    pcp082_odBoxOk 3
      ⟨5397, 5429, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_14 :
    pcp082_odBoxOk 3
      ⟨5429, 5493, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_15 :
    pcp082_odBoxOk 3
      ⟨5493, 5557, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_16 :
    pcp082_odBoxOk 3
      ⟨5557, 5621, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_17 :
    pcp082_odBoxOk 3
      ⟨5621, 5685, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_18 :
    pcp082_odBoxOk 3
      ⟨5685, 5749, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_19 :
    pcp082_odBoxOk 3
      ⟨5749, 5813, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_20 :
    pcp082_odBoxOk 3
      ⟨5813, 5877, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_21 :
    pcp082_odBoxOk 3
      ⟨5877, 5941, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_22 :
    pcp082_odBoxOk 3
      ⟨5941, 6005, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_23 :
    pcp082_odBoxOk 3
      ⟨6005, 6069, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_24 :
    pcp082_odBoxOk 3
      ⟨6069, 6133, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_25 :
    pcp082_odBoxOk 3
      ⟨6133, 6197, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_26 :
    pcp082_odBoxOk 3
      ⟨6197, 6261, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_27 :
    pcp082_odBoxOk 3
      ⟨6261, 6325, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_28 :
    pcp082_odBoxOk 3
      ⟨6325, 6389, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_29 :
    pcp082_odBoxOk 3
      ⟨6389, 6453, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_30 :
    pcp082_odBoxOk 3
      ⟨6453, 6517, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_31 :
    pcp082_odBoxOk 3
      ⟨6517, 6581, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_32 :
    pcp082_odBoxOk 3
      ⟨6581, 6645, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_33 :
    pcp082_odBoxOk 3
      ⟨6645, 6709, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_34 :
    pcp082_odBoxOk 3
      ⟨6709, 6773, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_35 :
    pcp082_odBoxOk 3
      ⟨6773, 6837, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_36 :
    pcp082_odBoxOk 3
      ⟨6837, 6901, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_37 :
    pcp082_odBoxOk 3
      ⟨6901, 6965, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_38 :
    pcp082_odBoxOk 3
      ⟨6965, 7029, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_39 :
    pcp082_odBoxOk 3
      ⟨7029, 7093, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_40 :
    pcp082_odBoxOk 3
      ⟨7093, 7157, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_41 :
    pcp082_odBoxOk 3
      ⟨7157, 7221, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_42 :
    pcp082_odBoxOk 3
      ⟨7221, 7285, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_43 :
    pcp082_odBoxOk 3
      ⟨7285, 7349, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_44 :
    pcp082_odBoxOk 3
      ⟨7349, 7413, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_45 :
    pcp082_odBoxOk 3
      ⟨7413, 7477, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_46 :
    pcp082_odBoxOk 3
      ⟨7477, 7541, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_47 :
    pcp082_odBoxOk 3
      ⟨7541, 7605, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_48 :
    pcp082_odBoxOk 3
      ⟨7605, 7669, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_49 :
    pcp082_odBoxOk 3
      ⟨7669, 7733, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_50 :
    pcp082_odBoxOk 3
      ⟨7733, 7797, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_51 :
    pcp082_odBoxOk 3
      ⟨7797, 7861, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_52 :
    pcp082_odBoxOk 3
      ⟨7861, 7925, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_53 :
    pcp082_odBoxOk 3
      ⟨7925, 7989, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_54 :
    pcp082_odBoxOk 3
      ⟨7989, 8053, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_55 :
    pcp082_odBoxOk 3
      ⟨8053, 8117, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_56 :
    pcp082_odBoxOk 3
      ⟨8117, 8181, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_57 :
    pcp082_odBoxOk 3
      ⟨8181, 8245, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_58 :
    pcp082_odBoxOk 3
      ⟨8245, 8309, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_59 :
    pcp082_odBoxOk 3
      ⟨8309, 8373, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_60 :
    pcp082_odBoxOk 3
      ⟨8373, 8437, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_61 :
    pcp082_odBoxOk 3
      ⟨8437, 8501, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_62 :
    pcp082_odBoxOk 3
      ⟨8501, 8565, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_63 :
    pcp082_odBoxOk 3
      ⟨8565, 8629, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_64 :
    pcp082_odBoxOk 3
      ⟨8629, 8693, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_65 :
    pcp082_odBoxOk 3
      ⟨8693, 8757, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_66 :
    pcp082_odBoxOk 3
      ⟨8757, 8821, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_67 :
    pcp082_odBoxOk 3
      ⟨8821, 8885, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_68 :
    pcp082_odBoxOk 3
      ⟨8885, 9013, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_69 :
    pcp082_odBoxOk 3
      ⟨9013, 9141, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_70 :
    pcp082_odBoxOk 3
      ⟨9141, 9269, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_71 :
    pcp082_odBoxOk 3
      ⟨9269, 9397, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_72 :
    pcp082_odBoxOk 3
      ⟨9397, 9525, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_73 :
    pcp082_odBoxOk 3
      ⟨9525, 9653, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_74 :
    pcp082_odBoxOk 3
      ⟨9653, 9781, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_75 :
    pcp082_odBoxOk 3
      ⟨9781, 9909, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_76 :
    pcp082_odBoxOk 3
      ⟨9909, 10037, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_77 :
    pcp082_odBoxOk 3
      ⟨10037, 10165, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_78 :
    pcp082_odBoxOk 3
      ⟨10165, 10293, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_79 :
    pcp082_odBoxOk 3
      ⟨10293, 10421, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_80 :
    pcp082_odBoxOk 3
      ⟨10421, 10549, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_81 :
    pcp082_odBoxOk 3
      ⟨10549, 10677, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_82 :
    pcp082_odBoxOk 3
      ⟨10677, 10933, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_83 :
    pcp082_odBoxOk 3
      ⟨10933, 11189, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_84 :
    pcp082_odBoxOk 3
      ⟨11189, 11445, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_85 :
    pcp082_odBoxOk 3
      ⟨11445, 11701, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_86 :
    pcp082_odBoxOk 3
      ⟨11701, 11957, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_87 :
    pcp082_odBoxOk 3
      ⟨11957, 12213, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_88 :
    pcp082_odBoxOk 3
      ⟨12213, 12469, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_89 :
    pcp082_odBoxOk 3
      ⟨12469, 12725, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_90 :
    pcp082_odBoxOk 3
      ⟨12725, 12981, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_91 :
    pcp082_odBoxOk 3
      ⟨12981, 13237, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_92 :
    pcp082_odBoxOk 3
      ⟨13237, 13493, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_93 :
    pcp082_odBoxOk 3
      ⟨13493, 13749, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_94 :
    pcp082_odBoxOk 3
      ⟨13749, 14005, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_95 :
    pcp082_odBoxOk 3
      ⟨14005, 14517, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_96 :
    pcp082_odBoxOk 3
      ⟨14517, 15029, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_97 :
    pcp082_odBoxOk 3
      ⟨15029, 15541, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_98 :
    pcp082_odBoxOk 3
      ⟨15541, 16053, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_99 :
    pcp082_odBoxOk 3
      ⟨16053, 16565, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_100 :
    pcp082_odBoxOk 3
      ⟨16565, 17077, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_101 :
    pcp082_odBoxOk 3
      ⟨17077, 17589, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_102 :
    pcp082_odBoxOk 3
      ⟨17589, 18101, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_103 :
    pcp082_odBoxOk 3
      ⟨18101, 18613, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_104 :
    pcp082_odBoxOk 3
      ⟨18613, 19125, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_105 :
    pcp082_odBoxOk 3
      ⟨19125, 19637, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_106 :
    pcp082_odBoxOk 3
      ⟨19637, 20149, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_107 :
    pcp082_odBoxOk 3
      ⟨20149, 21173, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_108 :
    pcp082_odBoxOk 3
      ⟨21173, 22197, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_109 :
    pcp082_odBoxOk 3
      ⟨22197, 23221, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_110 :
    pcp082_odBoxOk 3
      ⟨23221, 24245, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_111 :
    pcp082_odBoxOk 3
      ⟨24245, 25269, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_112 :
    pcp082_odBoxOk 3
      ⟨25269, 26293, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_113 :
    pcp082_odBoxOk 3
      ⟨26293, 27317, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_114 :
    pcp082_odBoxOk 3
      ⟨27317, 28341, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_115 :
    pcp082_odBoxOk 3
      ⟨28341, 29365, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_116 :
    pcp082_odBoxOk 3
      ⟨29365, 30389, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_117 :
    pcp082_odBoxOk 3
      ⟨30389, 31413, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_118 :
    pcp082_odBoxOk 3
      ⟨31413, 32437, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_119 :
    pcp082_odBoxOk 3
      ⟨32437, 34485, 1024, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_120 :
    pcp082_odBoxOk 3
      ⟨34485, 36533, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_121 :
    pcp082_odBoxOk 3
      ⟨36533, 38581, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_122 :
    pcp082_odBoxOk 3
      ⟨38581, 40629, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_123 :
    pcp082_odBoxOk 3
      ⟨40629, 42677, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_124 :
    pcp082_odBoxOk 3
      ⟨42677, 44725, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_125 :
    pcp082_odBoxOk 3
      ⟨44725, 46773, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp082_od3_s1_126 :
    pcp082_odBoxOk 3
      ⟨46773, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp082_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5095, 5097, 1024, 50, 13, 1, false⟩, ⟨5097, 5101, 1024, 50, 13, 1, false⟩,
   ⟨5101, 5109, 1024, 44, 13, 1, false⟩, ⟨5109, 5125, 1024, 44, 13, 1, false⟩,
   ⟨5125, 5141, 1024, 43, 12, 1, false⟩, ⟨5141, 5173, 1024, 43, 14, 1, false⟩,
   ⟨5173, 5205, 1024, 43, 12, 1, false⟩, ⟨5205, 5237, 1024, 43, 12, 1, false⟩,
   ⟨5237, 5269, 1024, 43, 12, 1, false⟩, ⟨5269, 5301, 1024, 43, 11, 1, false⟩,
   ⟨5301, 5333, 1024, 43, 11, 1, false⟩, ⟨5333, 5365, 1024, 43, 11, 1, false⟩,
   ⟨5365, 5397, 1024, 43, 11, 1, false⟩, ⟨5397, 5429, 1024, 43, 10, 1, false⟩,
   ⟨5429, 5493, 1024, 43, 13, 1, false⟩, ⟨5493, 5557, 1024, 43, 12, 1, false⟩,
   ⟨5557, 5621, 1024, 43, 11, 1, false⟩, ⟨5621, 5685, 1024, 43, 11, 1, false⟩,
   ⟨5685, 5749, 1024, 43, 11, 1, false⟩, ⟨5749, 5813, 1024, 43, 10, 1, false⟩,
   ⟨5813, 5877, 1024, 43, 10, 1, false⟩, ⟨5877, 5941, 1024, 43, 10, 1, false⟩,
   ⟨5941, 6005, 1024, 43, 10, 1, false⟩, ⟨6005, 6069, 1024, 43, 10, 1, false⟩,
   ⟨6069, 6133, 1024, 43, 10, 1, false⟩, ⟨6133, 6197, 1024, 43, 10, 1, false⟩,
   ⟨6197, 6261, 1024, 42, 10, 1, false⟩, ⟨6261, 6325, 1024, 42, 10, 1, false⟩,
   ⟨6325, 6389, 1024, 42, 10, 1, false⟩, ⟨6389, 6453, 1024, 42, 10, 1, false⟩,
   ⟨6453, 6517, 1024, 42, 10, 1, false⟩, ⟨6517, 6581, 1024, 42, 10, 1, false⟩,
   ⟨6581, 6645, 1024, 42, 10, 1, false⟩, ⟨6645, 6709, 1024, 42, 10, 1, false⟩,
   ⟨6709, 6773, 1024, 42, 10, 1, false⟩, ⟨6773, 6837, 1024, 42, 10, 1, false⟩,
   ⟨6837, 6901, 1024, 42, 10, 1, false⟩, ⟨6901, 6965, 1024, 42, 10, 1, false⟩,
   ⟨6965, 7029, 1024, 42, 10, 1, false⟩, ⟨7029, 7093, 1024, 42, 10, 1, false⟩,
   ⟨7093, 7157, 1024, 42, 10, 1, false⟩, ⟨7157, 7221, 1024, 42, 10, 1, false⟩,
   ⟨7221, 7285, 1024, 41, 10, 1, false⟩, ⟨7285, 7349, 1024, 41, 10, 1, false⟩,
   ⟨7349, 7413, 1024, 41, 10, 1, false⟩, ⟨7413, 7477, 1024, 41, 10, 1, false⟩,
   ⟨7477, 7541, 1024, 41, 10, 1, false⟩, ⟨7541, 7605, 1024, 41, 10, 1, false⟩,
   ⟨7605, 7669, 1024, 41, 10, 1, false⟩, ⟨7669, 7733, 1024, 41, 10, 1, false⟩,
   ⟨7733, 7797, 1024, 41, 10, 1, false⟩, ⟨7797, 7861, 1024, 41, 10, 1, false⟩,
   ⟨7861, 7925, 1024, 41, 10, 1, false⟩, ⟨7925, 7989, 1024, 41, 10, 1, false⟩,
   ⟨7989, 8053, 1024, 41, 10, 1, false⟩, ⟨8053, 8117, 1024, 41, 9, 1, false⟩,
   ⟨8117, 8181, 1024, 41, 9, 1, false⟩, ⟨8181, 8245, 1024, 41, 9, 1, false⟩,
   ⟨8245, 8309, 1024, 40, 9, 1, false⟩, ⟨8309, 8373, 1024, 40, 9, 1, false⟩]
def pcp082_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8373, 8437, 1024, 40, 9, 1, false⟩, ⟨8437, 8501, 1024, 40, 8, 1, false⟩,
   ⟨8501, 8565, 1024, 40, 8, 1, false⟩, ⟨8565, 8629, 1024, 40, 8, 1, false⟩,
   ⟨8629, 8693, 1024, 40, 8, 1, false⟩, ⟨8693, 8757, 1024, 40, 8, 1, false⟩,
   ⟨8757, 8821, 1024, 40, 8, 1, false⟩, ⟨8821, 8885, 1024, 40, 8, 1, false⟩,
   ⟨8885, 9013, 1024, 40, 11, 1, false⟩, ⟨9013, 9141, 1024, 40, 9, 1, false⟩,
   ⟨9141, 9269, 1024, 40, 9, 1, false⟩, ⟨9269, 9397, 1024, 39, 8, 1, false⟩,
   ⟨9397, 9525, 1024, 39, 8, 1, false⟩, ⟨9525, 9653, 1024, 39, 7, 1, false⟩,
   ⟨9653, 9781, 1024, 39, 7, 1, false⟩, ⟨9781, 9909, 1024, 39, 7, 1, false⟩,
   ⟨9909, 10037, 1024, 39, 7, 1, false⟩, ⟨10037, 10165, 1024, 39, 7, 1, false⟩,
   ⟨10165, 10293, 1024, 39, 7, 1, false⟩, ⟨10293, 10421, 1024, 38, 6, 1, false⟩,
   ⟨10421, 10549, 1024, 38, 6, 1, false⟩, ⟨10549, 10677, 1024, 38, 6, 1, false⟩,
   ⟨10677, 10933, 1024, 38, 9, 1, false⟩, ⟨10933, 11189, 1024, 38, 7, 1, false⟩,
   ⟨11189, 11445, 1024, 38, 7, 1, false⟩, ⟨11445, 11701, 1024, 37, 7, 1, false⟩,
   ⟨11701, 11957, 1024, 37, 6, 1, false⟩, ⟨11957, 12213, 1024, 37, 6, 1, false⟩,
   ⟨12213, 12469, 1024, 37, 6, 1, false⟩, ⟨12469, 12725, 1024, 36, 6, 1, false⟩,
   ⟨12725, 12981, 1024, 36, 5, 1, false⟩, ⟨12981, 13237, 1024, 36, 5, 1, false⟩,
   ⟨13237, 13493, 1024, 36, 5, 1, false⟩, ⟨13493, 13749, 1024, 35, 5, 1, false⟩,
   ⟨13749, 14005, 1024, 35, 5, 1, false⟩, ⟨14005, 14517, 1024, 35, 7, 1, false⟩,
   ⟨14517, 15029, 1024, 34, 6, 1, false⟩, ⟨15029, 15541, 1024, 34, 6, 1, false⟩,
   ⟨15541, 16053, 1024, 33, 6, 1, false⟩, ⟨16053, 16565, 1024, 33, 5, 1, false⟩,
   ⟨16565, 17077, 1024, 32, 5, 1, false⟩, ⟨17077, 17589, 1024, 32, 5, 1, false⟩,
   ⟨17589, 18101, 1024, 31, 5, 1, false⟩, ⟨18101, 18613, 1024, 31, 5, 1, false⟩,
   ⟨18613, 19125, 1024, 30, 7, 0, false⟩, ⟨19125, 19637, 1024, 30, 6, 0, false⟩,
   ⟨19637, 20149, 1024, 29, 5, 0, false⟩, ⟨20149, 21173, 1024, 29, 7, 1, false⟩,
   ⟨21173, 22197, 1024, 28, 6, 1, false⟩, ⟨22197, 23221, 1024, 27, 5, 1, false⟩,
   ⟨23221, 24245, 1024, 26, 6, 0, false⟩, ⟨24245, 25269, 1024, 25, 5, 0, false⟩,
   ⟨25269, 26293, 1024, 24, 5, 0, false⟩, ⟨26293, 27317, 1024, 23, 5, 0, false⟩,
   ⟨27317, 28341, 1024, 22, 5, 0, false⟩, ⟨28341, 29365, 1024, 21, 4, 0, false⟩,
   ⟨29365, 30389, 1024, 20, 4, 0, false⟩, ⟨30389, 31413, 1024, 19, 4, 0, false⟩,
   ⟨31413, 32437, 1024, 18, 4, 0, false⟩, ⟨32437, 34485, 1024, 17, 7, 1, false⟩]
def pcp082_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨34485, 36533, 1024, 15, 6, 0, false⟩, ⟨36533, 38581, 1024, 13, 6, 0, false⟩,
   ⟨38581, 40629, 1024, 11, 5, 0, false⟩, ⟨40629, 42677, 1024, 9, 5, 0, false⟩,
   ⟨42677, 44725, 1024, 7, 5, 0, false⟩, ⟨44725, 46773, 1024, 5, 4, 0, false⟩,
   ⟨46773, 49152, 1024, 3, 3, 0, false⟩]
def pcp082_od3_s1_boxes : List OddFastBox :=
  pcp082_od3_s1_boxes_c0 ++ pcp082_od3_s1_boxes_c1 ++ pcp082_od3_s1_boxes_c2
private theorem pcp082_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 3 48 1 49152 1024
      8373 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 3 48 1 49152 1024
      5095 1024 (pcp082_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_59 <|
  hr
private theorem pcp082_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 3 48 1 49152 1024
      34485 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 3 48 1 49152 1024
      8373 1024 (pcp082_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_119 <|
  hr
private theorem pcp082_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 3 48 1 49152 1024
      34485 1024 pcp082_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp082_od3_s1_126 <|
  checkOddSegFast_nil (by decide)
theorem pcp082_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp082_pPos pcp082_pNeg pcp082_pPosCol pcp082_pNegCol
      1024 1027 2420 2440 2000 3 48 1 49152 1024
      5095 1024 pcp082_od3_s1_boxes = true :=
  pcp082_od3_s1_ok_s0 <|
  pcp082_od3_s1_ok_s1 <|
  pcp082_od3_s1_ok_last

theorem pcp082_od3_s1 :
    OnRect 1024 1027 2420 2440 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp082_alpha 48 1 3
        5095 1024 49152 1024) :=
  pcp082_oddSeg 3 5095 1024 (by decide) 49152 1024 (by decide)
    pcp082_od3_s1_boxes rfl pcp082_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
