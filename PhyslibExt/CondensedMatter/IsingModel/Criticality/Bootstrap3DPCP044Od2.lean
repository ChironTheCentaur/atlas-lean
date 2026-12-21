/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP044Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[537/400,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp044_od2_s0_0 :
    pcp044_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od2_s0_1 :
    pcp044_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od2_s0_2 :
    pcp044_odBoxOk 2
      ⟨50, 51, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od2_s0_3 :
    pcp044_odBoxOk 2
      ⟨102, 103, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp044_od2_s0_4 :
    pcp044_odBoxOk 2
      ⟨824, 825, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp044_od2_s0_5 :
    pcp044_odBoxOk 2
      ⟨3300, 3301, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp044_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 14, 1, true⟩,
   ⟨102, 103, 32, 45, 14, 4, true⟩, ⟨824, 825, 256, 51, 14, 4, true⟩,
   ⟨3300, 3301, 1024, 51, 15, 4, true⟩]
theorem pcp044_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 2 48 1 3301 1024 48 16 pcp044_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od2_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 2
        48 16 3301 1024) :=
  pcp044_oddSeg 2 48 16 (by decide) 3301 1024 (by decide)
    pcp044_od2_s0_boxes rfl pcp044_od2_s0_ok

theorem pcp044_od2_s1_0 :
    pcp044_odBoxOk 2
      ⟨5781, 5783, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_1 :
    pcp044_odBoxOk 2
      ⟨5783, 5787, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_2 :
    pcp044_odBoxOk 2
      ⟨5787, 5795, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_3 :
    pcp044_odBoxOk 2
      ⟨5795, 5811, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_4 :
    pcp044_odBoxOk 2
      ⟨5811, 5827, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_5 :
    pcp044_odBoxOk 2
      ⟨5827, 5859, 1024, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_6 :
    pcp044_odBoxOk 2
      ⟨5859, 5891, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_7 :
    pcp044_odBoxOk 2
      ⟨5891, 5923, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_8 :
    pcp044_odBoxOk 2
      ⟨5923, 5955, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_9 :
    pcp044_odBoxOk 2
      ⟨5955, 5987, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_10 :
    pcp044_odBoxOk 2
      ⟨5987, 6019, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_11 :
    pcp044_odBoxOk 2
      ⟨6019, 6051, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_12 :
    pcp044_odBoxOk 2
      ⟨6051, 6083, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_13 :
    pcp044_odBoxOk 2
      ⟨6083, 6115, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_14 :
    pcp044_odBoxOk 2
      ⟨6115, 6147, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_15 :
    pcp044_odBoxOk 2
      ⟨6147, 6179, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_16 :
    pcp044_odBoxOk 2
      ⟨6179, 6211, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_17 :
    pcp044_odBoxOk 2
      ⟨6211, 6275, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_18 :
    pcp044_odBoxOk 2
      ⟨6275, 6339, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_19 :
    pcp044_odBoxOk 2
      ⟨6339, 6403, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_20 :
    pcp044_odBoxOk 2
      ⟨6403, 6467, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_21 :
    pcp044_odBoxOk 2
      ⟨6467, 6531, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_22 :
    pcp044_odBoxOk 2
      ⟨6531, 6595, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_23 :
    pcp044_odBoxOk 2
      ⟨6595, 6659, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_24 :
    pcp044_odBoxOk 2
      ⟨6659, 6723, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_25 :
    pcp044_odBoxOk 2
      ⟨6723, 6787, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_26 :
    pcp044_odBoxOk 2
      ⟨6787, 6851, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_27 :
    pcp044_odBoxOk 2
      ⟨6851, 6915, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_28 :
    pcp044_odBoxOk 2
      ⟨6915, 6979, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_29 :
    pcp044_odBoxOk 2
      ⟨6979, 7043, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_30 :
    pcp044_odBoxOk 2
      ⟨7043, 7107, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_31 :
    pcp044_odBoxOk 2
      ⟨7107, 7171, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_32 :
    pcp044_odBoxOk 2
      ⟨7171, 7235, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_33 :
    pcp044_odBoxOk 2
      ⟨7235, 7299, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_34 :
    pcp044_odBoxOk 2
      ⟨7299, 7363, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_35 :
    pcp044_odBoxOk 2
      ⟨7363, 7427, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_36 :
    pcp044_odBoxOk 2
      ⟨7427, 7491, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_37 :
    pcp044_odBoxOk 2
      ⟨7491, 7555, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_38 :
    pcp044_odBoxOk 2
      ⟨7555, 7619, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_39 :
    pcp044_odBoxOk 2
      ⟨7619, 7683, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_40 :
    pcp044_odBoxOk 2
      ⟨7683, 7747, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_41 :
    pcp044_odBoxOk 2
      ⟨7747, 7811, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_42 :
    pcp044_odBoxOk 2
      ⟨7811, 7875, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_43 :
    pcp044_odBoxOk 2
      ⟨7875, 7939, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_44 :
    pcp044_odBoxOk 2
      ⟨7939, 8003, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_45 :
    pcp044_odBoxOk 2
      ⟨8003, 8067, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_46 :
    pcp044_odBoxOk 2
      ⟨8067, 8131, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_47 :
    pcp044_odBoxOk 2
      ⟨8131, 8195, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_48 :
    pcp044_odBoxOk 2
      ⟨8195, 8259, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_49 :
    pcp044_odBoxOk 2
      ⟨8259, 8323, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_50 :
    pcp044_odBoxOk 2
      ⟨8323, 8387, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_51 :
    pcp044_odBoxOk 2
      ⟨8387, 8451, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_52 :
    pcp044_odBoxOk 2
      ⟨8451, 8515, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_53 :
    pcp044_odBoxOk 2
      ⟨8515, 8579, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_54 :
    pcp044_odBoxOk 2
      ⟨8579, 8643, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_55 :
    pcp044_odBoxOk 2
      ⟨8643, 8707, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_56 :
    pcp044_odBoxOk 2
      ⟨8707, 8771, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_57 :
    pcp044_odBoxOk 2
      ⟨8771, 8835, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_58 :
    pcp044_odBoxOk 2
      ⟨8835, 8899, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_59 :
    pcp044_odBoxOk 2
      ⟨8899, 8963, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_60 :
    pcp044_odBoxOk 2
      ⟨8963, 9027, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_61 :
    pcp044_odBoxOk 2
      ⟨9027, 9155, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_62 :
    pcp044_odBoxOk 2
      ⟨9155, 9283, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_63 :
    pcp044_odBoxOk 2
      ⟨9283, 9411, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_64 :
    pcp044_odBoxOk 2
      ⟨9411, 9539, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_65 :
    pcp044_odBoxOk 2
      ⟨9539, 9667, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_66 :
    pcp044_odBoxOk 2
      ⟨9667, 9795, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_67 :
    pcp044_odBoxOk 2
      ⟨9795, 9923, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_68 :
    pcp044_odBoxOk 2
      ⟨9923, 10051, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_69 :
    pcp044_odBoxOk 2
      ⟨10051, 10179, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_70 :
    pcp044_odBoxOk 2
      ⟨10179, 10307, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_71 :
    pcp044_odBoxOk 2
      ⟨10307, 10435, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_72 :
    pcp044_odBoxOk 2
      ⟨10435, 10563, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_73 :
    pcp044_odBoxOk 2
      ⟨10563, 10691, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_74 :
    pcp044_odBoxOk 2
      ⟨10691, 10819, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_75 :
    pcp044_odBoxOk 2
      ⟨10819, 10947, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_76 :
    pcp044_odBoxOk 2
      ⟨10947, 11075, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_77 :
    pcp044_odBoxOk 2
      ⟨11075, 11203, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_78 :
    pcp044_odBoxOk 2
      ⟨11203, 11331, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_79 :
    pcp044_odBoxOk 2
      ⟨11331, 11459, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_80 :
    pcp044_odBoxOk 2
      ⟨11459, 11587, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_81 :
    pcp044_odBoxOk 2
      ⟨11587, 11715, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_82 :
    pcp044_odBoxOk 2
      ⟨11715, 11843, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_83 :
    pcp044_odBoxOk 2
      ⟨11843, 12099, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_84 :
    pcp044_odBoxOk 2
      ⟨12099, 12355, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_85 :
    pcp044_odBoxOk 2
      ⟨12355, 12611, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_86 :
    pcp044_odBoxOk 2
      ⟨12611, 12867, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_87 :
    pcp044_odBoxOk 2
      ⟨12867, 13123, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_88 :
    pcp044_odBoxOk 2
      ⟨13123, 13379, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_89 :
    pcp044_odBoxOk 2
      ⟨13379, 13635, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_90 :
    pcp044_odBoxOk 2
      ⟨13635, 13891, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_91 :
    pcp044_odBoxOk 2
      ⟨13891, 14147, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_92 :
    pcp044_odBoxOk 2
      ⟨14147, 14403, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_93 :
    pcp044_odBoxOk 2
      ⟨14403, 14659, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_94 :
    pcp044_odBoxOk 2
      ⟨14659, 14915, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_95 :
    pcp044_odBoxOk 2
      ⟨14915, 15171, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_96 :
    pcp044_odBoxOk 2
      ⟨15171, 15427, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_97 :
    pcp044_odBoxOk 2
      ⟨15427, 15683, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_98 :
    pcp044_odBoxOk 2
      ⟨15683, 15939, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_99 :
    pcp044_odBoxOk 2
      ⟨15939, 16195, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_100 :
    pcp044_odBoxOk 2
      ⟨16195, 16707, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_101 :
    pcp044_odBoxOk 2
      ⟨16707, 17219, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_102 :
    pcp044_odBoxOk 2
      ⟨17219, 17731, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_103 :
    pcp044_odBoxOk 2
      ⟨17731, 18243, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_104 :
    pcp044_odBoxOk 2
      ⟨18243, 18755, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_105 :
    pcp044_odBoxOk 2
      ⟨18755, 19267, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_106 :
    pcp044_odBoxOk 2
      ⟨19267, 19779, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_107 :
    pcp044_odBoxOk 2
      ⟨19779, 20291, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_108 :
    pcp044_odBoxOk 2
      ⟨20291, 20803, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_109 :
    pcp044_odBoxOk 2
      ⟨20803, 21315, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_110 :
    pcp044_odBoxOk 2
      ⟨21315, 21827, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_111 :
    pcp044_odBoxOk 2
      ⟨21827, 22339, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_112 :
    pcp044_odBoxOk 2
      ⟨22339, 22851, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_113 :
    pcp044_odBoxOk 2
      ⟨22851, 23363, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_114 :
    pcp044_odBoxOk 2
      ⟨23363, 23875, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_115 :
    pcp044_odBoxOk 2
      ⟨23875, 24387, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_116 :
    pcp044_odBoxOk 2
      ⟨24387, 25411, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_117 :
    pcp044_odBoxOk 2
      ⟨25411, 26435, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_118 :
    pcp044_odBoxOk 2
      ⟨26435, 27459, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_119 :
    pcp044_odBoxOk 2
      ⟨27459, 28483, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_120 :
    pcp044_odBoxOk 2
      ⟨28483, 29507, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_121 :
    pcp044_odBoxOk 2
      ⟨29507, 30531, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_122 :
    pcp044_odBoxOk 2
      ⟨30531, 31555, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_123 :
    pcp044_odBoxOk 2
      ⟨31555, 32579, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_124 :
    pcp044_odBoxOk 2
      ⟨32579, 33603, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_125 :
    pcp044_odBoxOk 2
      ⟨33603, 34627, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_126 :
    pcp044_odBoxOk 2
      ⟨34627, 35651, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_127 :
    pcp044_odBoxOk 2
      ⟨35651, 36675, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_128 :
    pcp044_odBoxOk 2
      ⟨36675, 37699, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_129 :
    pcp044_odBoxOk 2
      ⟨37699, 38723, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_130 :
    pcp044_odBoxOk 2
      ⟨38723, 39747, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_131 :
    pcp044_odBoxOk 2
      ⟨39747, 41795, 1024, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_132 :
    pcp044_odBoxOk 2
      ⟨41795, 43843, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_133 :
    pcp044_odBoxOk 2
      ⟨43843, 45891, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_134 :
    pcp044_odBoxOk 2
      ⟨91782, 95043, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od2_s1_135 :
    pcp044_odBoxOk 2
      ⟨95043, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp044_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5781, 5783, 1024, 49, 13, 1, false⟩, ⟨5783, 5787, 1024, 49, 13, 1, false⟩,
   ⟨5787, 5795, 1024, 43, 13, 1, false⟩, ⟨5795, 5811, 1024, 43, 13, 1, false⟩,
   ⟨5811, 5827, 1024, 43, 12, 1, false⟩, ⟨5827, 5859, 1024, 43, 13, 2, false⟩,
   ⟨5859, 5891, 1024, 43, 12, 1, false⟩, ⟨5891, 5923, 1024, 43, 11, 1, false⟩,
   ⟨5923, 5955, 1024, 43, 11, 1, false⟩, ⟨5955, 5987, 1024, 43, 11, 1, false⟩,
   ⟨5987, 6019, 1024, 43, 11, 1, false⟩, ⟨6019, 6051, 1024, 43, 11, 1, false⟩,
   ⟨6051, 6083, 1024, 43, 10, 1, false⟩, ⟨6083, 6115, 1024, 43, 10, 1, false⟩,
   ⟨6115, 6147, 1024, 43, 10, 1, false⟩, ⟨6147, 6179, 1024, 42, 9, 1, false⟩,
   ⟨6179, 6211, 1024, 42, 9, 1, false⟩, ⟨6211, 6275, 1024, 42, 13, 1, false⟩,
   ⟨6275, 6339, 1024, 42, 11, 1, false⟩, ⟨6339, 6403, 1024, 42, 11, 1, false⟩,
   ⟨6403, 6467, 1024, 42, 11, 1, false⟩, ⟨6467, 6531, 1024, 42, 10, 1, false⟩,
   ⟨6531, 6595, 1024, 42, 10, 1, false⟩, ⟨6595, 6659, 1024, 42, 9, 1, false⟩,
   ⟨6659, 6723, 1024, 42, 9, 1, false⟩, ⟨6723, 6787, 1024, 42, 9, 1, false⟩,
   ⟨6787, 6851, 1024, 42, 9, 1, false⟩, ⟨6851, 6915, 1024, 42, 9, 1, false⟩,
   ⟨6915, 6979, 1024, 42, 9, 1, false⟩, ⟨6979, 7043, 1024, 42, 9, 1, false⟩,
   ⟨7043, 7107, 1024, 42, 9, 1, false⟩, ⟨7107, 7171, 1024, 42, 9, 1, false⟩,
   ⟨7171, 7235, 1024, 41, 9, 1, false⟩, ⟨7235, 7299, 1024, 41, 9, 1, false⟩,
   ⟨7299, 7363, 1024, 41, 9, 1, false⟩, ⟨7363, 7427, 1024, 41, 9, 1, false⟩,
   ⟨7427, 7491, 1024, 41, 9, 1, false⟩, ⟨7491, 7555, 1024, 41, 9, 1, false⟩,
   ⟨7555, 7619, 1024, 41, 9, 1, false⟩, ⟨7619, 7683, 1024, 41, 9, 1, false⟩,
   ⟨7683, 7747, 1024, 41, 8, 1, false⟩, ⟨7747, 7811, 1024, 41, 8, 1, false⟩,
   ⟨7811, 7875, 1024, 41, 8, 1, false⟩, ⟨7875, 7939, 1024, 41, 8, 1, false⟩,
   ⟨7939, 8003, 1024, 41, 8, 1, false⟩, ⟨8003, 8067, 1024, 41, 8, 1, false⟩,
   ⟨8067, 8131, 1024, 41, 7, 1, false⟩, ⟨8131, 8195, 1024, 41, 7, 1, false⟩,
   ⟨8195, 8259, 1024, 40, 7, 1, false⟩, ⟨8259, 8323, 1024, 40, 7, 1, false⟩,
   ⟨8323, 8387, 1024, 40, 7, 1, false⟩, ⟨8387, 8451, 1024, 40, 7, 1, false⟩,
   ⟨8451, 8515, 1024, 40, 7, 1, false⟩, ⟨8515, 8579, 1024, 40, 7, 1, false⟩,
   ⟨8579, 8643, 1024, 40, 7, 1, false⟩, ⟨8643, 8707, 1024, 40, 7, 1, false⟩,
   ⟨8707, 8771, 1024, 40, 7, 1, false⟩, ⟨8771, 8835, 1024, 40, 7, 1, false⟩,
   ⟨8835, 8899, 1024, 40, 7, 1, false⟩, ⟨8899, 8963, 1024, 40, 7, 1, false⟩]
def pcp044_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨8963, 9027, 1024, 40, 7, 1, false⟩, ⟨9027, 9155, 1024, 40, 11, 1, false⟩,
   ⟨9155, 9283, 1024, 40, 9, 1, false⟩, ⟨9283, 9411, 1024, 39, 9, 1, false⟩,
   ⟨9411, 9539, 1024, 39, 8, 1, false⟩, ⟨9539, 9667, 1024, 39, 7, 1, false⟩,
   ⟨9667, 9795, 1024, 39, 7, 1, false⟩, ⟨9795, 9923, 1024, 39, 7, 1, false⟩,
   ⟨9923, 10051, 1024, 39, 7, 1, false⟩, ⟨10051, 10179, 1024, 39, 7, 1, false⟩,
   ⟨10179, 10307, 1024, 39, 7, 1, false⟩, ⟨10307, 10435, 1024, 38, 7, 1, false⟩,
   ⟨10435, 10563, 1024, 38, 7, 1, false⟩, ⟨10563, 10691, 1024, 38, 7, 1, false⟩,
   ⟨10691, 10819, 1024, 38, 7, 1, false⟩, ⟨10819, 10947, 1024, 38, 6, 1, false⟩,
   ⟨10947, 11075, 1024, 38, 6, 1, false⟩, ⟨11075, 11203, 1024, 38, 6, 1, false⟩,
   ⟨11203, 11331, 1024, 38, 5, 1, false⟩, ⟨11331, 11459, 1024, 37, 5, 1, false⟩,
   ⟨11459, 11587, 1024, 37, 5, 1, false⟩, ⟨11587, 11715, 1024, 37, 5, 1, false⟩,
   ⟨11715, 11843, 1024, 37, 5, 1, false⟩, ⟨11843, 12099, 1024, 37, 9, 1, false⟩,
   ⟨12099, 12355, 1024, 37, 7, 1, false⟩, ⟨12355, 12611, 1024, 36, 7, 1, false⟩,
   ⟨12611, 12867, 1024, 36, 7, 1, false⟩, ⟨12867, 13123, 1024, 36, 6, 1, false⟩,
   ⟨13123, 13379, 1024, 36, 5, 1, false⟩, ⟨13379, 13635, 1024, 35, 5, 1, false⟩,
   ⟨13635, 13891, 1024, 35, 5, 1, false⟩, ⟨13891, 14147, 1024, 35, 5, 1, false⟩,
   ⟨14147, 14403, 1024, 35, 5, 1, false⟩, ⟨14403, 14659, 1024, 34, 5, 1, false⟩,
   ⟨14659, 14915, 1024, 34, 5, 1, false⟩, ⟨14915, 15171, 1024, 34, 5, 1, false⟩,
   ⟨15171, 15427, 1024, 34, 5, 1, false⟩, ⟨15427, 15683, 1024, 33, 5, 1, false⟩,
   ⟨15683, 15939, 1024, 33, 5, 1, false⟩, ⟨15939, 16195, 1024, 33, 5, 1, false⟩,
   ⟨16195, 16707, 1024, 33, 7, 1, false⟩, ⟨16707, 17219, 1024, 32, 6, 1, false⟩,
   ⟨17219, 17731, 1024, 32, 5, 1, false⟩, ⟨17731, 18243, 1024, 31, 5, 1, false⟩,
   ⟨18243, 18755, 1024, 31, 5, 1, false⟩, ⟨18755, 19267, 1024, 30, 5, 1, false⟩,
   ⟨19267, 19779, 1024, 30, 5, 1, false⟩, ⟨19779, 20291, 1024, 29, 5, 1, false⟩,
   ⟨20291, 20803, 1024, 29, 5, 1, false⟩, ⟨20803, 21315, 1024, 28, 5, 1, false⟩,
   ⟨21315, 21827, 1024, 28, 4, 1, false⟩, ⟨21827, 22339, 1024, 27, 4, 1, false⟩,
   ⟨22339, 22851, 1024, 27, 4, 1, false⟩, ⟨22851, 23363, 1024, 26, 6, 0, false⟩,
   ⟨23363, 23875, 1024, 26, 5, 0, false⟩, ⟨23875, 24387, 1024, 25, 5, 0, false⟩,
   ⟨24387, 25411, 1024, 25, 6, 1, false⟩, ⟨25411, 26435, 1024, 24, 5, 1, false⟩,
   ⟨26435, 27459, 1024, 23, 5, 1, false⟩, ⟨27459, 28483, 1024, 22, 6, 0, false⟩]
def pcp044_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨28483, 29507, 1024, 21, 5, 0, false⟩, ⟨29507, 30531, 1024, 20, 5, 0, false⟩,
   ⟨30531, 31555, 1024, 19, 5, 0, false⟩, ⟨31555, 32579, 1024, 18, 5, 0, false⟩,
   ⟨32579, 33603, 1024, 17, 5, 0, false⟩, ⟨33603, 34627, 1024, 16, 4, 0, false⟩,
   ⟨34627, 35651, 1024, 15, 4, 0, false⟩, ⟨35651, 36675, 1024, 14, 4, 0, false⟩,
   ⟨36675, 37699, 1024, 13, 4, 0, false⟩, ⟨37699, 38723, 1024, 12, 4, 0, false⟩,
   ⟨38723, 39747, 1024, 11, 4, 0, false⟩, ⟨39747, 41795, 1024, 10, 6, 1, false⟩,
   ⟨41795, 43843, 1024, 8, 6, 0, false⟩, ⟨43843, 45891, 1024, 6, 5, 0, false⟩,
   ⟨91782, 95043, 2048, 4, 3, 0, false⟩, ⟨95043, 98304, 2048, 2, 2, 0, false⟩]
def pcp044_od2_s1_boxes : List OddFastBox :=
  pcp044_od2_s1_boxes_c0 ++ pcp044_od2_s1_boxes_c1 ++ pcp044_od2_s1_boxes_c2
private theorem pcp044_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 2 48 1 98304 2048
      8963 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 2 48 1 98304 2048
      5781 1024 (pcp044_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_59 <|
  hr
private theorem pcp044_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 2 48 1 98304 2048
      28483 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 2 48 1 98304 2048
      8963 1024 (pcp044_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_119 <|
  hr
private theorem pcp044_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 2 48 1 98304 2048
      28483 1024 pcp044_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od2_s1_135 <|
  checkOddSegFast_nil (by decide)
theorem pcp044_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 2 48 1 98304 2048
      5781 1024 pcp044_od2_s1_boxes = true :=
  pcp044_od2_s1_ok_s0 <|
  pcp044_od2_s1_ok_s1 <|
  pcp044_od2_s1_ok_last

theorem pcp044_od2_s1 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 2
        5781 1024 98304 2048) :=
  pcp044_oddSeg 2 5781 1024 (by decide) 98304 2048 (by decide)
    pcp044_od2_s1_boxes rfl pcp044_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
