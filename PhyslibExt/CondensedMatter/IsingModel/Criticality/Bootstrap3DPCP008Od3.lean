/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP008Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp008_od3_s0_0 :
    pcp008_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp008_od3_s0_1 :
    pcp008_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp008_od3_s0_2 :
    pcp008_odBoxOk 3
      ⟨131, 132, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp008_od3_s0_3 :
    pcp008_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp008_od3_s0_4 :
    pcp008_odBoxOk 3
      ⟨266, 267, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp008_od3_s0_5 :
    pcp008_odBoxOk 3
      ⟨267, 268, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp008_od3_s0_6 :
    pcp008_odBoxOk 3
      ⟨1072, 1073, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp008_od3_s0_7 :
    pcp008_odBoxOk 3
      ⟨4292, 4293, 1024, 50, 17, 4, true⟩ = true := by
  decide +kernel
def pcp008_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 14, 4, true⟩, ⟨130, 131, 32, 44, 13, 1, true⟩,
   ⟨131, 132, 32, 44, 14, 1, true⟩, ⟨132, 133, 32, 44, 13, 4, true⟩,
   ⟨266, 267, 64, 44, 13, 4, true⟩, ⟨267, 268, 64, 44, 15, 4, true⟩,
   ⟨1072, 1073, 256, 50, 16, 4, true⟩, ⟨4292, 4293, 1024, 50, 17, 4, true⟩]
theorem pcp008_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp008_pPos pcp008_pNeg pcp008_pPosCol pcp008_pNegCol
      1027 1030 2480 2500 2000 3 48 1 4293 1024 64 16 pcp008_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp008_od3_s0 :
    OnRect 1027 1030 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp008_alpha 48 1 3
        64 16 4293 1024) :=
  pcp008_oddSeg 3 64 16 (by decide) 4293 1024 (by decide)
    pcp008_od3_s0_boxes rfl pcp008_od3_s0_ok

theorem pcp008_od3_s1_0 :
    pcp008_odBoxOk 3
      ⟨5077, 5079, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_1 :
    pcp008_odBoxOk 3
      ⟨5079, 5083, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_2 :
    pcp008_odBoxOk 3
      ⟨5083, 5091, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_3 :
    pcp008_odBoxOk 3
      ⟨5091, 5107, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_4 :
    pcp008_odBoxOk 3
      ⟨5107, 5123, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_5 :
    pcp008_odBoxOk 3
      ⟨5123, 5155, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_6 :
    pcp008_odBoxOk 3
      ⟨5155, 5187, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_7 :
    pcp008_odBoxOk 3
      ⟨5187, 5219, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_8 :
    pcp008_odBoxOk 3
      ⟨5219, 5251, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_9 :
    pcp008_odBoxOk 3
      ⟨5251, 5283, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_10 :
    pcp008_odBoxOk 3
      ⟨5283, 5315, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_11 :
    pcp008_odBoxOk 3
      ⟨5315, 5347, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_12 :
    pcp008_odBoxOk 3
      ⟨5347, 5379, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_13 :
    pcp008_odBoxOk 3
      ⟨5379, 5443, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_14 :
    pcp008_odBoxOk 3
      ⟨5443, 5507, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_15 :
    pcp008_odBoxOk 3
      ⟨5507, 5571, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_16 :
    pcp008_odBoxOk 3
      ⟨5571, 5635, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_17 :
    pcp008_odBoxOk 3
      ⟨5635, 5699, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_18 :
    pcp008_odBoxOk 3
      ⟨5699, 5763, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_19 :
    pcp008_odBoxOk 3
      ⟨5763, 5827, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_20 :
    pcp008_odBoxOk 3
      ⟨5827, 5891, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_21 :
    pcp008_odBoxOk 3
      ⟨5891, 5955, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_22 :
    pcp008_odBoxOk 3
      ⟨5955, 6019, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_23 :
    pcp008_odBoxOk 3
      ⟨6019, 6083, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_24 :
    pcp008_odBoxOk 3
      ⟨6083, 6147, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_25 :
    pcp008_odBoxOk 3
      ⟨6147, 6211, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_26 :
    pcp008_odBoxOk 3
      ⟨6211, 6275, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_27 :
    pcp008_odBoxOk 3
      ⟨6275, 6339, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_28 :
    pcp008_odBoxOk 3
      ⟨6339, 6403, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_29 :
    pcp008_odBoxOk 3
      ⟨6403, 6467, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_30 :
    pcp008_odBoxOk 3
      ⟨6467, 6531, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_31 :
    pcp008_odBoxOk 3
      ⟨6531, 6595, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_32 :
    pcp008_odBoxOk 3
      ⟨6595, 6659, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_33 :
    pcp008_odBoxOk 3
      ⟨6659, 6723, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_34 :
    pcp008_odBoxOk 3
      ⟨6723, 6787, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_35 :
    pcp008_odBoxOk 3
      ⟨6787, 6851, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_36 :
    pcp008_odBoxOk 3
      ⟨6851, 6915, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_37 :
    pcp008_odBoxOk 3
      ⟨6915, 6979, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_38 :
    pcp008_odBoxOk 3
      ⟨6979, 7043, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_39 :
    pcp008_odBoxOk 3
      ⟨7043, 7107, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_40 :
    pcp008_odBoxOk 3
      ⟨7107, 7171, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_41 :
    pcp008_odBoxOk 3
      ⟨7171, 7235, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_42 :
    pcp008_odBoxOk 3
      ⟨7235, 7299, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_43 :
    pcp008_odBoxOk 3
      ⟨7299, 7363, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_44 :
    pcp008_odBoxOk 3
      ⟨7363, 7427, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_45 :
    pcp008_odBoxOk 3
      ⟨7427, 7491, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_46 :
    pcp008_odBoxOk 3
      ⟨7491, 7555, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_47 :
    pcp008_odBoxOk 3
      ⟨7555, 7619, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_48 :
    pcp008_odBoxOk 3
      ⟨7619, 7683, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_49 :
    pcp008_odBoxOk 3
      ⟨7683, 7747, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_50 :
    pcp008_odBoxOk 3
      ⟨7747, 7811, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_51 :
    pcp008_odBoxOk 3
      ⟨7811, 7875, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_52 :
    pcp008_odBoxOk 3
      ⟨7875, 7939, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_53 :
    pcp008_odBoxOk 3
      ⟨7939, 8003, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_54 :
    pcp008_odBoxOk 3
      ⟨8003, 8067, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_55 :
    pcp008_odBoxOk 3
      ⟨8067, 8131, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_56 :
    pcp008_odBoxOk 3
      ⟨8131, 8195, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_57 :
    pcp008_odBoxOk 3
      ⟨8195, 8259, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_58 :
    pcp008_odBoxOk 3
      ⟨8259, 8323, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_59 :
    pcp008_odBoxOk 3
      ⟨8323, 8387, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_60 :
    pcp008_odBoxOk 3
      ⟨8387, 8451, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_61 :
    pcp008_odBoxOk 3
      ⟨8451, 8515, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_62 :
    pcp008_odBoxOk 3
      ⟨8515, 8579, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_63 :
    pcp008_odBoxOk 3
      ⟨8579, 8643, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_64 :
    pcp008_odBoxOk 3
      ⟨8643, 8707, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_65 :
    pcp008_odBoxOk 3
      ⟨8707, 8771, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_66 :
    pcp008_odBoxOk 3
      ⟨8771, 8835, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_67 :
    pcp008_odBoxOk 3
      ⟨8835, 8899, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_68 :
    pcp008_odBoxOk 3
      ⟨8899, 9027, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_69 :
    pcp008_odBoxOk 3
      ⟨9027, 9155, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_70 :
    pcp008_odBoxOk 3
      ⟨9155, 9283, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_71 :
    pcp008_odBoxOk 3
      ⟨9283, 9411, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_72 :
    pcp008_odBoxOk 3
      ⟨9411, 9539, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_73 :
    pcp008_odBoxOk 3
      ⟨9539, 9667, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_74 :
    pcp008_odBoxOk 3
      ⟨9667, 9795, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_75 :
    pcp008_odBoxOk 3
      ⟨9795, 9923, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_76 :
    pcp008_odBoxOk 3
      ⟨9923, 10051, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_77 :
    pcp008_odBoxOk 3
      ⟨10051, 10179, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_78 :
    pcp008_odBoxOk 3
      ⟨10179, 10307, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_79 :
    pcp008_odBoxOk 3
      ⟨10307, 10435, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_80 :
    pcp008_odBoxOk 3
      ⟨10435, 10563, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_81 :
    pcp008_odBoxOk 3
      ⟨10563, 10691, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_82 :
    pcp008_odBoxOk 3
      ⟨10691, 10947, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_83 :
    pcp008_odBoxOk 3
      ⟨10947, 11203, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_84 :
    pcp008_odBoxOk 3
      ⟨11203, 11459, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_85 :
    pcp008_odBoxOk 3
      ⟨11459, 11715, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_86 :
    pcp008_odBoxOk 3
      ⟨11715, 11971, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_87 :
    pcp008_odBoxOk 3
      ⟨11971, 12227, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_88 :
    pcp008_odBoxOk 3
      ⟨12227, 12483, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_89 :
    pcp008_odBoxOk 3
      ⟨12483, 12739, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_90 :
    pcp008_odBoxOk 3
      ⟨12739, 12995, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_91 :
    pcp008_odBoxOk 3
      ⟨12995, 13251, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_92 :
    pcp008_odBoxOk 3
      ⟨13251, 13507, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_93 :
    pcp008_odBoxOk 3
      ⟨13507, 13763, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_94 :
    pcp008_odBoxOk 3
      ⟨13763, 14019, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_95 :
    pcp008_odBoxOk 3
      ⟨14019, 14531, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_96 :
    pcp008_odBoxOk 3
      ⟨14531, 15043, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_97 :
    pcp008_odBoxOk 3
      ⟨15043, 15555, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_98 :
    pcp008_odBoxOk 3
      ⟨15555, 16067, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_99 :
    pcp008_odBoxOk 3
      ⟨16067, 16579, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_100 :
    pcp008_odBoxOk 3
      ⟨16579, 17091, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_101 :
    pcp008_odBoxOk 3
      ⟨17091, 17603, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_102 :
    pcp008_odBoxOk 3
      ⟨17603, 18115, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_103 :
    pcp008_odBoxOk 3
      ⟨18115, 18627, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_104 :
    pcp008_odBoxOk 3
      ⟨18627, 19139, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_105 :
    pcp008_odBoxOk 3
      ⟨19139, 19651, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_106 :
    pcp008_odBoxOk 3
      ⟨19651, 20163, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_107 :
    pcp008_odBoxOk 3
      ⟨20163, 21187, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_108 :
    pcp008_odBoxOk 3
      ⟨21187, 22211, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_109 :
    pcp008_odBoxOk 3
      ⟨22211, 23235, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_110 :
    pcp008_odBoxOk 3
      ⟨23235, 24259, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_111 :
    pcp008_odBoxOk 3
      ⟨24259, 25283, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_112 :
    pcp008_odBoxOk 3
      ⟨25283, 26307, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_113 :
    pcp008_odBoxOk 3
      ⟨26307, 27331, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_114 :
    pcp008_odBoxOk 3
      ⟨27331, 28355, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_115 :
    pcp008_odBoxOk 3
      ⟨28355, 29379, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_116 :
    pcp008_odBoxOk 3
      ⟨29379, 30403, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_117 :
    pcp008_odBoxOk 3
      ⟨30403, 31427, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_118 :
    pcp008_odBoxOk 3
      ⟨31427, 32451, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_119 :
    pcp008_odBoxOk 3
      ⟨32451, 33475, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_120 :
    pcp008_odBoxOk 3
      ⟨33475, 35523, 1024, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_121 :
    pcp008_odBoxOk 3
      ⟨35523, 37571, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_122 :
    pcp008_odBoxOk 3
      ⟨37571, 39619, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_123 :
    pcp008_odBoxOk 3
      ⟨39619, 41667, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_124 :
    pcp008_odBoxOk 3
      ⟨41667, 43715, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_125 :
    pcp008_odBoxOk 3
      ⟨43715, 45763, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_126 :
    pcp008_odBoxOk 3
      ⟨91526, 94915, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od3_s1_127 :
    pcp008_odBoxOk 3
      ⟨94915, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp008_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5077, 5079, 1024, 50, 14, 1, false⟩, ⟨5079, 5083, 1024, 50, 14, 1, false⟩,
   ⟨5083, 5091, 1024, 44, 14, 1, false⟩, ⟨5091, 5107, 1024, 44, 14, 1, false⟩,
   ⟨5107, 5123, 1024, 44, 13, 1, false⟩, ⟨5123, 5155, 1024, 43, 15, 1, false⟩,
   ⟨5155, 5187, 1024, 43, 13, 1, false⟩, ⟨5187, 5219, 1024, 43, 12, 1, false⟩,
   ⟨5219, 5251, 1024, 43, 12, 1, false⟩, ⟨5251, 5283, 1024, 43, 11, 1, false⟩,
   ⟨5283, 5315, 1024, 43, 11, 1, false⟩, ⟨5315, 5347, 1024, 43, 11, 1, false⟩,
   ⟨5347, 5379, 1024, 43, 11, 1, false⟩, ⟨5379, 5443, 1024, 43, 13, 1, false⟩,
   ⟨5443, 5507, 1024, 43, 12, 1, false⟩, ⟨5507, 5571, 1024, 43, 11, 1, false⟩,
   ⟨5571, 5635, 1024, 43, 11, 1, false⟩, ⟨5635, 5699, 1024, 43, 11, 1, false⟩,
   ⟨5699, 5763, 1024, 43, 10, 1, false⟩, ⟨5763, 5827, 1024, 43, 10, 1, false⟩,
   ⟨5827, 5891, 1024, 43, 10, 1, false⟩, ⟨5891, 5955, 1024, 43, 10, 1, false⟩,
   ⟨5955, 6019, 1024, 43, 10, 1, false⟩, ⟨6019, 6083, 1024, 43, 10, 1, false⟩,
   ⟨6083, 6147, 1024, 43, 10, 1, false⟩, ⟨6147, 6211, 1024, 42, 10, 1, false⟩,
   ⟨6211, 6275, 1024, 42, 10, 1, false⟩, ⟨6275, 6339, 1024, 42, 9, 1, false⟩,
   ⟨6339, 6403, 1024, 42, 9, 1, false⟩, ⟨6403, 6467, 1024, 42, 9, 1, false⟩,
   ⟨6467, 6531, 1024, 42, 9, 1, false⟩, ⟨6531, 6595, 1024, 42, 9, 1, false⟩,
   ⟨6595, 6659, 1024, 42, 9, 1, false⟩, ⟨6659, 6723, 1024, 42, 9, 1, false⟩,
   ⟨6723, 6787, 1024, 42, 9, 1, false⟩, ⟨6787, 6851, 1024, 42, 9, 1, false⟩,
   ⟨6851, 6915, 1024, 42, 9, 1, false⟩, ⟨6915, 6979, 1024, 42, 9, 1, false⟩,
   ⟨6979, 7043, 1024, 42, 9, 1, false⟩, ⟨7043, 7107, 1024, 42, 9, 1, false⟩,
   ⟨7107, 7171, 1024, 42, 9, 1, false⟩, ⟨7171, 7235, 1024, 41, 9, 1, false⟩,
   ⟨7235, 7299, 1024, 41, 9, 1, false⟩, ⟨7299, 7363, 1024, 41, 9, 1, false⟩,
   ⟨7363, 7427, 1024, 41, 9, 1, false⟩, ⟨7427, 7491, 1024, 41, 9, 1, false⟩,
   ⟨7491, 7555, 1024, 41, 9, 1, false⟩, ⟨7555, 7619, 1024, 41, 9, 1, false⟩,
   ⟨7619, 7683, 1024, 41, 9, 1, false⟩, ⟨7683, 7747, 1024, 41, 9, 1, false⟩,
   ⟨7747, 7811, 1024, 41, 9, 1, false⟩, ⟨7811, 7875, 1024, 41, 9, 1, false⟩,
   ⟨7875, 7939, 1024, 41, 9, 1, false⟩, ⟨7939, 8003, 1024, 41, 9, 1, false⟩,
   ⟨8003, 8067, 1024, 41, 9, 1, false⟩, ⟨8067, 8131, 1024, 41, 9, 1, false⟩,
   ⟨8131, 8195, 1024, 41, 9, 1, false⟩, ⟨8195, 8259, 1024, 40, 9, 1, false⟩,
   ⟨8259, 8323, 1024, 40, 9, 1, false⟩, ⟨8323, 8387, 1024, 40, 9, 1, false⟩]
def pcp008_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8387, 8451, 1024, 40, 8, 1, false⟩, ⟨8451, 8515, 1024, 40, 8, 1, false⟩,
   ⟨8515, 8579, 1024, 40, 8, 1, false⟩, ⟨8579, 8643, 1024, 40, 8, 1, false⟩,
   ⟨8643, 8707, 1024, 40, 8, 1, false⟩, ⟨8707, 8771, 1024, 40, 8, 1, false⟩,
   ⟨8771, 8835, 1024, 40, 8, 1, false⟩, ⟨8835, 8899, 1024, 40, 8, 1, false⟩,
   ⟨8899, 9027, 1024, 40, 10, 1, false⟩, ⟨9027, 9155, 1024, 40, 9, 1, false⟩,
   ⟨9155, 9283, 1024, 40, 9, 1, false⟩, ⟨9283, 9411, 1024, 39, 8, 1, false⟩,
   ⟨9411, 9539, 1024, 39, 8, 1, false⟩, ⟨9539, 9667, 1024, 39, 7, 1, false⟩,
   ⟨9667, 9795, 1024, 39, 7, 1, false⟩, ⟨9795, 9923, 1024, 39, 7, 1, false⟩,
   ⟨9923, 10051, 1024, 39, 7, 1, false⟩, ⟨10051, 10179, 1024, 39, 7, 1, false⟩,
   ⟨10179, 10307, 1024, 39, 7, 1, false⟩, ⟨10307, 10435, 1024, 38, 7, 1, false⟩,
   ⟨10435, 10563, 1024, 38, 6, 1, false⟩, ⟨10563, 10691, 1024, 38, 6, 1, false⟩,
   ⟨10691, 10947, 1024, 38, 9, 1, false⟩, ⟨10947, 11203, 1024, 38, 8, 1, false⟩,
   ⟨11203, 11459, 1024, 38, 7, 1, false⟩, ⟨11459, 11715, 1024, 37, 7, 1, false⟩,
   ⟨11715, 11971, 1024, 37, 6, 1, false⟩, ⟨11971, 12227, 1024, 37, 6, 1, false⟩,
   ⟨12227, 12483, 1024, 37, 6, 1, false⟩, ⟨12483, 12739, 1024, 36, 6, 1, false⟩,
   ⟨12739, 12995, 1024, 36, 5, 1, false⟩, ⟨12995, 13251, 1024, 36, 5, 1, false⟩,
   ⟨13251, 13507, 1024, 36, 5, 1, false⟩, ⟨13507, 13763, 1024, 35, 5, 1, false⟩,
   ⟨13763, 14019, 1024, 35, 5, 1, false⟩, ⟨14019, 14531, 1024, 35, 8, 1, false⟩,
   ⟨14531, 15043, 1024, 34, 6, 1, false⟩, ⟨15043, 15555, 1024, 34, 6, 1, false⟩,
   ⟨15555, 16067, 1024, 33, 6, 1, false⟩, ⟨16067, 16579, 1024, 33, 5, 1, false⟩,
   ⟨16579, 17091, 1024, 32, 5, 1, false⟩, ⟨17091, 17603, 1024, 32, 5, 1, false⟩,
   ⟨17603, 18115, 1024, 31, 5, 1, false⟩, ⟨18115, 18627, 1024, 31, 5, 1, false⟩,
   ⟨18627, 19139, 1024, 30, 8, 0, false⟩, ⟨19139, 19651, 1024, 30, 6, 0, false⟩,
   ⟨19651, 20163, 1024, 29, 5, 0, false⟩, ⟨20163, 21187, 1024, 29, 7, 1, false⟩,
   ⟨21187, 22211, 1024, 28, 6, 1, false⟩, ⟨22211, 23235, 1024, 27, 6, 1, false⟩,
   ⟨23235, 24259, 1024, 26, 6, 0, false⟩, ⟨24259, 25283, 1024, 25, 5, 0, false⟩,
   ⟨25283, 26307, 1024, 24, 5, 0, false⟩, ⟨26307, 27331, 1024, 23, 5, 0, false⟩,
   ⟨27331, 28355, 1024, 22, 5, 0, false⟩, ⟨28355, 29379, 1024, 21, 4, 0, false⟩,
   ⟨29379, 30403, 1024, 20, 4, 0, false⟩, ⟨30403, 31427, 1024, 19, 4, 0, false⟩,
   ⟨31427, 32451, 1024, 18, 4, 0, false⟩, ⟨32451, 33475, 1024, 17, 4, 0, false⟩]
def pcp008_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨33475, 35523, 1024, 16, 6, 1, false⟩, ⟨35523, 37571, 1024, 14, 6, 0, false⟩,
   ⟨37571, 39619, 1024, 12, 5, 0, false⟩, ⟨39619, 41667, 1024, 10, 5, 0, false⟩,
   ⟨41667, 43715, 1024, 8, 5, 0, false⟩, ⟨43715, 45763, 1024, 6, 4, 0, false⟩,
   ⟨91526, 94915, 2048, 4, 4, 0, false⟩, ⟨94915, 98304, 2048, 2, 2, 0, false⟩]
def pcp008_od3_s1_boxes : List OddFastBox :=
  pcp008_od3_s1_boxes_c0 ++ pcp008_od3_s1_boxes_c1 ++ pcp008_od3_s1_boxes_c2
private theorem pcp008_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp008_pPos pcp008_pNeg pcp008_pPosCol pcp008_pNegCol
      1027 1030 2480 2500 2000 3 48 1 98304 2048
      8387 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp008_pPos pcp008_pNeg pcp008_pPosCol pcp008_pNegCol
      1027 1030 2480 2500 2000 3 48 1 98304 2048
      5077 1024 (pcp008_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_59 <|
  hr
private theorem pcp008_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp008_pPos pcp008_pNeg pcp008_pPosCol pcp008_pNegCol
      1027 1030 2480 2500 2000 3 48 1 98304 2048
      33475 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp008_pPos pcp008_pNeg pcp008_pPosCol pcp008_pNegCol
      1027 1030 2480 2500 2000 3 48 1 98304 2048
      8387 1024 (pcp008_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_119 <|
  hr
private theorem pcp008_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp008_pPos pcp008_pNeg pcp008_pPosCol pcp008_pNegCol
      1027 1030 2480 2500 2000 3 48 1 98304 2048
      33475 1024 pcp008_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od3_s1_127 <|
  checkOddSegFast_nil (by decide)
theorem pcp008_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp008_pPos pcp008_pNeg pcp008_pPosCol pcp008_pNegCol
      1027 1030 2480 2500 2000 3 48 1 98304 2048
      5077 1024 pcp008_od3_s1_boxes = true :=
  pcp008_od3_s1_ok_s0 <|
  pcp008_od3_s1_ok_s1 <|
  pcp008_od3_s1_ok_last

theorem pcp008_od3_s1 :
    OnRect 1027 1030 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp008_alpha 48 1 3
        5077 1024 98304 2048) :=
  pcp008_oddSeg 3 5077 1024 (by decide) 98304 2048 (by decide)
    pcp008_od3_s1_boxes rfl pcp008_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
