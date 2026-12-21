/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP059Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[651/500,2619/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp059_od3_s0_0 :
    pcp059_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od3_s0_1 :
    pcp059_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od3_s0_2 :
    pcp059_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od3_s0_3 :
    pcp059_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od3_s0_4 :
    pcp059_odBoxOk 3
      ⟨132, 133, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od3_s0_5 :
    pcp059_odBoxOk 3
      ⟨266, 267, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od3_s0_6 :
    pcp059_odBoxOk 3
      ⟨267, 268, 64, 44, 23, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od3_s0_7 :
    pcp059_odBoxOk 3
      ⟨1072, 1073, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od3_s0_8 :
    pcp059_odBoxOk 3
      ⟨4292, 4293, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp059_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 13, 4, true⟩,
   ⟨132, 133, 32, 44, 16, 4, true⟩, ⟨266, 267, 64, 44, 14, 4, true⟩,
   ⟨267, 268, 64, 44, 23, 4, true⟩, ⟨1072, 1073, 256, 50, 16, 4, true⟩,
   ⟨4292, 4293, 1024, 50, 16, 5, true⟩]
theorem pcp059_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 3 48 1 4293 1024 128 32 pcp059_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp059_od3_s0 :
    OnRect 5170 5184 13020 13095 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 3
        128 32 4293 1024) :=
  pcp059_oddSeg 3 128 32 (by decide) 4293 1024 (by decide)
    pcp059_od3_s0_boxes rfl pcp059_od3_s0_ok

theorem pcp059_od3_s1_0 :
    pcp059_odBoxOk 3
      ⟨5141, 5143, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_1 :
    pcp059_odBoxOk 3
      ⟨5143, 5147, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_2 :
    pcp059_odBoxOk 3
      ⟨5147, 5155, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_3 :
    pcp059_odBoxOk 3
      ⟨5155, 5171, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_4 :
    pcp059_odBoxOk 3
      ⟨5171, 5187, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_5 :
    pcp059_odBoxOk 3
      ⟨5187, 5203, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_6 :
    pcp059_odBoxOk 3
      ⟨5203, 5219, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_7 :
    pcp059_odBoxOk 3
      ⟨5219, 5251, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_8 :
    pcp059_odBoxOk 3
      ⟨5251, 5283, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_9 :
    pcp059_odBoxOk 3
      ⟨5283, 5315, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_10 :
    pcp059_odBoxOk 3
      ⟨5315, 5347, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_11 :
    pcp059_odBoxOk 3
      ⟨5347, 5379, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_12 :
    pcp059_odBoxOk 3
      ⟨5379, 5411, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_13 :
    pcp059_odBoxOk 3
      ⟨5411, 5443, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_14 :
    pcp059_odBoxOk 3
      ⟨5443, 5475, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_15 :
    pcp059_odBoxOk 3
      ⟨5475, 5507, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_16 :
    pcp059_odBoxOk 3
      ⟨5507, 5539, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_17 :
    pcp059_odBoxOk 3
      ⟨5539, 5571, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_18 :
    pcp059_odBoxOk 3
      ⟨5571, 5603, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_19 :
    pcp059_odBoxOk 3
      ⟨5603, 5635, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_20 :
    pcp059_odBoxOk 3
      ⟨5635, 5667, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_21 :
    pcp059_odBoxOk 3
      ⟨5667, 5699, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_22 :
    pcp059_odBoxOk 3
      ⟨5699, 5763, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_23 :
    pcp059_odBoxOk 3
      ⟨5763, 5827, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_24 :
    pcp059_odBoxOk 3
      ⟨5827, 5891, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_25 :
    pcp059_odBoxOk 3
      ⟨5891, 5955, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_26 :
    pcp059_odBoxOk 3
      ⟨5955, 6019, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_27 :
    pcp059_odBoxOk 3
      ⟨6019, 6083, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_28 :
    pcp059_odBoxOk 3
      ⟨6083, 6147, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_29 :
    pcp059_odBoxOk 3
      ⟨6147, 6211, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_30 :
    pcp059_odBoxOk 3
      ⟨6211, 6275, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_31 :
    pcp059_odBoxOk 3
      ⟨6275, 6339, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_32 :
    pcp059_odBoxOk 3
      ⟨6339, 6403, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_33 :
    pcp059_odBoxOk 3
      ⟨6403, 6467, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_34 :
    pcp059_odBoxOk 3
      ⟨6467, 6531, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_35 :
    pcp059_odBoxOk 3
      ⟨6531, 6595, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_36 :
    pcp059_odBoxOk 3
      ⟨6595, 6659, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_37 :
    pcp059_odBoxOk 3
      ⟨6659, 6723, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_38 :
    pcp059_odBoxOk 3
      ⟨6723, 6787, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_39 :
    pcp059_odBoxOk 3
      ⟨6787, 6851, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_40 :
    pcp059_odBoxOk 3
      ⟨6851, 6915, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_41 :
    pcp059_odBoxOk 3
      ⟨6915, 6979, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_42 :
    pcp059_odBoxOk 3
      ⟨6979, 7043, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_43 :
    pcp059_odBoxOk 3
      ⟨7043, 7107, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_44 :
    pcp059_odBoxOk 3
      ⟨7107, 7171, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_45 :
    pcp059_odBoxOk 3
      ⟨7171, 7235, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_46 :
    pcp059_odBoxOk 3
      ⟨7235, 7299, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_47 :
    pcp059_odBoxOk 3
      ⟨7299, 7363, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_48 :
    pcp059_odBoxOk 3
      ⟨7363, 7427, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_49 :
    pcp059_odBoxOk 3
      ⟨7427, 7491, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_50 :
    pcp059_odBoxOk 3
      ⟨7491, 7555, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_51 :
    pcp059_odBoxOk 3
      ⟨7555, 7619, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_52 :
    pcp059_odBoxOk 3
      ⟨7619, 7683, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_53 :
    pcp059_odBoxOk 3
      ⟨7683, 7747, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_54 :
    pcp059_odBoxOk 3
      ⟨7747, 7811, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_55 :
    pcp059_odBoxOk 3
      ⟨7811, 7875, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_56 :
    pcp059_odBoxOk 3
      ⟨7875, 7939, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_57 :
    pcp059_odBoxOk 3
      ⟨7939, 8003, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_58 :
    pcp059_odBoxOk 3
      ⟨8003, 8067, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_59 :
    pcp059_odBoxOk 3
      ⟨8067, 8131, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_60 :
    pcp059_odBoxOk 3
      ⟨8131, 8195, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_61 :
    pcp059_odBoxOk 3
      ⟨8195, 8259, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_62 :
    pcp059_odBoxOk 3
      ⟨8259, 8323, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_63 :
    pcp059_odBoxOk 3
      ⟨8323, 8387, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_64 :
    pcp059_odBoxOk 3
      ⟨8387, 8515, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_65 :
    pcp059_odBoxOk 3
      ⟨8515, 8643, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_66 :
    pcp059_odBoxOk 3
      ⟨8643, 8771, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_67 :
    pcp059_odBoxOk 3
      ⟨8771, 8899, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_68 :
    pcp059_odBoxOk 3
      ⟨8899, 9027, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_69 :
    pcp059_odBoxOk 3
      ⟨9027, 9155, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_70 :
    pcp059_odBoxOk 3
      ⟨9155, 9283, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_71 :
    pcp059_odBoxOk 3
      ⟨9283, 9411, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_72 :
    pcp059_odBoxOk 3
      ⟨9411, 9539, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_73 :
    pcp059_odBoxOk 3
      ⟨9539, 9667, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_74 :
    pcp059_odBoxOk 3
      ⟨9667, 9795, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_75 :
    pcp059_odBoxOk 3
      ⟨9795, 9923, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_76 :
    pcp059_odBoxOk 3
      ⟨9923, 10051, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_77 :
    pcp059_odBoxOk 3
      ⟨10051, 10179, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_78 :
    pcp059_odBoxOk 3
      ⟨10179, 10307, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_79 :
    pcp059_odBoxOk 3
      ⟨10307, 10435, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_80 :
    pcp059_odBoxOk 3
      ⟨10435, 10563, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_81 :
    pcp059_odBoxOk 3
      ⟨10563, 10691, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_82 :
    pcp059_odBoxOk 3
      ⟨10691, 10947, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_83 :
    pcp059_odBoxOk 3
      ⟨10947, 11203, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_84 :
    pcp059_odBoxOk 3
      ⟨11203, 11459, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_85 :
    pcp059_odBoxOk 3
      ⟨11459, 11715, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_86 :
    pcp059_odBoxOk 3
      ⟨11715, 11971, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_87 :
    pcp059_odBoxOk 3
      ⟨11971, 12227, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_88 :
    pcp059_odBoxOk 3
      ⟨12227, 12483, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_89 :
    pcp059_odBoxOk 3
      ⟨12483, 12739, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_90 :
    pcp059_odBoxOk 3
      ⟨12739, 12995, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_91 :
    pcp059_odBoxOk 3
      ⟨12995, 13251, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_92 :
    pcp059_odBoxOk 3
      ⟨13251, 13507, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_93 :
    pcp059_odBoxOk 3
      ⟨13507, 13763, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_94 :
    pcp059_odBoxOk 3
      ⟨13763, 14019, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_95 :
    pcp059_odBoxOk 3
      ⟨14019, 14275, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_96 :
    pcp059_odBoxOk 3
      ⟨14275, 14787, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_97 :
    pcp059_odBoxOk 3
      ⟨14787, 15299, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_98 :
    pcp059_odBoxOk 3
      ⟨15299, 15811, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_99 :
    pcp059_odBoxOk 3
      ⟨15811, 16323, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_100 :
    pcp059_odBoxOk 3
      ⟨16323, 16835, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_101 :
    pcp059_odBoxOk 3
      ⟨16835, 17347, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_102 :
    pcp059_odBoxOk 3
      ⟨17347, 17859, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_103 :
    pcp059_odBoxOk 3
      ⟨17859, 18371, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_104 :
    pcp059_odBoxOk 3
      ⟨18371, 18883, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_105 :
    pcp059_odBoxOk 3
      ⟨18883, 19395, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_106 :
    pcp059_odBoxOk 3
      ⟨19395, 19907, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_107 :
    pcp059_odBoxOk 3
      ⟨19907, 20419, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_108 :
    pcp059_odBoxOk 3
      ⟨20419, 20931, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_109 :
    pcp059_odBoxOk 3
      ⟨20931, 21443, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_110 :
    pcp059_odBoxOk 3
      ⟨21443, 22467, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_111 :
    pcp059_odBoxOk 3
      ⟨22467, 23491, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_112 :
    pcp059_odBoxOk 3
      ⟨23491, 24515, 1024, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_113 :
    pcp059_odBoxOk 3
      ⟨24515, 25539, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_114 :
    pcp059_odBoxOk 3
      ⟨25539, 26563, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_115 :
    pcp059_odBoxOk 3
      ⟨26563, 27587, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_116 :
    pcp059_odBoxOk 3
      ⟨27587, 28611, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_117 :
    pcp059_odBoxOk 3
      ⟨28611, 29635, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_118 :
    pcp059_odBoxOk 3
      ⟨29635, 30659, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_119 :
    pcp059_odBoxOk 3
      ⟨30659, 31683, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_120 :
    pcp059_odBoxOk 3
      ⟨31683, 32707, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_121 :
    pcp059_odBoxOk 3
      ⟨32707, 33731, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_122 :
    pcp059_odBoxOk 3
      ⟨33731, 34755, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_123 :
    pcp059_odBoxOk 3
      ⟨34755, 36803, 1024, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_124 :
    pcp059_odBoxOk 3
      ⟨36803, 38851, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_125 :
    pcp059_odBoxOk 3
      ⟨38851, 40899, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_126 :
    pcp059_odBoxOk 3
      ⟨40899, 42947, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_127 :
    pcp059_odBoxOk 3
      ⟨42947, 44995, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_128 :
    pcp059_odBoxOk 3
      ⟨44995, 47043, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od3_s1_129 :
    pcp059_odBoxOk 3
      ⟨47043, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp059_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5141, 5143, 1024, 49, 15, 1, false⟩, ⟨5143, 5147, 1024, 49, 14, 1, false⟩,
   ⟨5147, 5155, 1024, 43, 14, 1, false⟩, ⟨5155, 5171, 1024, 43, 15, 1, false⟩,
   ⟨5171, 5187, 1024, 43, 13, 1, false⟩, ⟨5187, 5203, 1024, 43, 13, 1, false⟩,
   ⟨5203, 5219, 1024, 43, 12, 1, false⟩, ⟨5219, 5251, 1024, 43, 15, 1, false⟩,
   ⟨5251, 5283, 1024, 43, 13, 1, false⟩, ⟨5283, 5315, 1024, 43, 12, 1, false⟩,
   ⟨5315, 5347, 1024, 43, 12, 1, false⟩, ⟨5347, 5379, 1024, 43, 12, 1, false⟩,
   ⟨5379, 5411, 1024, 43, 11, 1, false⟩, ⟨5411, 5443, 1024, 43, 11, 1, false⟩,
   ⟨5443, 5475, 1024, 43, 11, 1, false⟩, ⟨5475, 5507, 1024, 43, 11, 1, false⟩,
   ⟨5507, 5539, 1024, 43, 11, 1, false⟩, ⟨5539, 5571, 1024, 43, 11, 1, false⟩,
   ⟨5571, 5603, 1024, 43, 10, 1, false⟩, ⟨5603, 5635, 1024, 43, 10, 1, false⟩,
   ⟨5635, 5667, 1024, 43, 10, 1, false⟩, ⟨5667, 5699, 1024, 43, 10, 1, false⟩,
   ⟨5699, 5763, 1024, 43, 13, 1, false⟩, ⟨5763, 5827, 1024, 43, 12, 1, false⟩,
   ⟨5827, 5891, 1024, 43, 12, 1, false⟩, ⟨5891, 5955, 1024, 43, 11, 1, false⟩,
   ⟨5955, 6019, 1024, 43, 11, 1, false⟩, ⟨6019, 6083, 1024, 43, 11, 1, false⟩,
   ⟨6083, 6147, 1024, 43, 11, 1, false⟩, ⟨6147, 6211, 1024, 42, 11, 1, false⟩,
   ⟨6211, 6275, 1024, 42, 11, 1, false⟩, ⟨6275, 6339, 1024, 42, 10, 1, false⟩,
   ⟨6339, 6403, 1024, 42, 10, 1, false⟩, ⟨6403, 6467, 1024, 42, 10, 1, false⟩,
   ⟨6467, 6531, 1024, 42, 10, 1, false⟩, ⟨6531, 6595, 1024, 42, 10, 1, false⟩,
   ⟨6595, 6659, 1024, 42, 10, 1, false⟩, ⟨6659, 6723, 1024, 42, 10, 1, false⟩,
   ⟨6723, 6787, 1024, 42, 10, 1, false⟩, ⟨6787, 6851, 1024, 42, 10, 1, false⟩,
   ⟨6851, 6915, 1024, 42, 10, 1, false⟩, ⟨6915, 6979, 1024, 42, 10, 1, false⟩,
   ⟨6979, 7043, 1024, 42, 10, 1, false⟩, ⟨7043, 7107, 1024, 42, 9, 1, false⟩,
   ⟨7107, 7171, 1024, 42, 9, 1, false⟩, ⟨7171, 7235, 1024, 41, 9, 1, false⟩,
   ⟨7235, 7299, 1024, 41, 9, 1, false⟩, ⟨7299, 7363, 1024, 41, 9, 1, false⟩,
   ⟨7363, 7427, 1024, 41, 9, 1, false⟩, ⟨7427, 7491, 1024, 41, 9, 1, false⟩,
   ⟨7491, 7555, 1024, 41, 9, 1, false⟩, ⟨7555, 7619, 1024, 41, 9, 1, false⟩,
   ⟨7619, 7683, 1024, 41, 9, 1, false⟩, ⟨7683, 7747, 1024, 41, 9, 1, false⟩,
   ⟨7747, 7811, 1024, 41, 9, 1, false⟩, ⟨7811, 7875, 1024, 41, 8, 1, false⟩,
   ⟨7875, 7939, 1024, 41, 8, 1, false⟩, ⟨7939, 8003, 1024, 41, 8, 1, false⟩,
   ⟨8003, 8067, 1024, 41, 8, 1, false⟩, ⟨8067, 8131, 1024, 41, 8, 1, false⟩]
def pcp059_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8131, 8195, 1024, 41, 8, 1, false⟩, ⟨8195, 8259, 1024, 40, 8, 1, false⟩,
   ⟨8259, 8323, 1024, 40, 8, 1, false⟩, ⟨8323, 8387, 1024, 40, 8, 1, false⟩,
   ⟨8387, 8515, 1024, 40, 11, 1, false⟩, ⟨8515, 8643, 1024, 40, 9, 1, false⟩,
   ⟨8643, 8771, 1024, 40, 9, 1, false⟩, ⟨8771, 8899, 1024, 40, 8, 1, false⟩,
   ⟨8899, 9027, 1024, 40, 8, 1, false⟩, ⟨9027, 9155, 1024, 40, 8, 1, false⟩,
   ⟨9155, 9283, 1024, 40, 7, 1, false⟩, ⟨9283, 9411, 1024, 39, 7, 1, false⟩,
   ⟨9411, 9539, 1024, 39, 7, 1, false⟩, ⟨9539, 9667, 1024, 39, 7, 1, false⟩,
   ⟨9667, 9795, 1024, 39, 7, 1, false⟩, ⟨9795, 9923, 1024, 39, 7, 1, false⟩,
   ⟨9923, 10051, 1024, 39, 7, 1, false⟩, ⟨10051, 10179, 1024, 39, 7, 1, false⟩,
   ⟨10179, 10307, 1024, 39, 6, 1, false⟩, ⟨10307, 10435, 1024, 38, 6, 1, false⟩,
   ⟨10435, 10563, 1024, 38, 6, 1, false⟩, ⟨10563, 10691, 1024, 38, 6, 1, false⟩,
   ⟨10691, 10947, 1024, 38, 8, 1, false⟩, ⟨10947, 11203, 1024, 38, 7, 1, false⟩,
   ⟨11203, 11459, 1024, 38, 7, 1, false⟩, ⟨11459, 11715, 1024, 37, 7, 1, false⟩,
   ⟨11715, 11971, 1024, 37, 6, 1, false⟩, ⟨11971, 12227, 1024, 37, 6, 1, false⟩,
   ⟨12227, 12483, 1024, 37, 6, 1, false⟩, ⟨12483, 12739, 1024, 36, 6, 1, false⟩,
   ⟨12739, 12995, 1024, 36, 5, 1, false⟩, ⟨12995, 13251, 1024, 36, 5, 1, false⟩,
   ⟨13251, 13507, 1024, 36, 5, 1, false⟩, ⟨13507, 13763, 1024, 35, 5, 1, false⟩,
   ⟨13763, 14019, 1024, 35, 5, 1, false⟩, ⟨14019, 14275, 1024, 35, 5, 1, false⟩,
   ⟨14275, 14787, 1024, 35, 8, 1, false⟩, ⟨14787, 15299, 1024, 34, 7, 1, false⟩,
   ⟨15299, 15811, 1024, 34, 6, 1, false⟩, ⟨15811, 16323, 1024, 33, 6, 1, false⟩,
   ⟨16323, 16835, 1024, 33, 5, 1, false⟩, ⟨16835, 17347, 1024, 32, 5, 1, false⟩,
   ⟨17347, 17859, 1024, 32, 5, 1, false⟩, ⟨17859, 18371, 1024, 31, 5, 1, false⟩,
   ⟨18371, 18883, 1024, 31, 5, 1, false⟩, ⟨18883, 19395, 1024, 30, 5, 1, false⟩,
   ⟨19395, 19907, 1024, 30, 6, 0, false⟩, ⟨19907, 20419, 1024, 29, 5, 0, false⟩,
   ⟨20419, 20931, 1024, 29, 5, 0, false⟩, ⟨20931, 21443, 1024, 28, 5, 0, false⟩,
   ⟨21443, 22467, 1024, 28, 6, 1, false⟩, ⟨22467, 23491, 1024, 27, 6, 1, false⟩,
   ⟨23491, 24515, 1024, 26, 7, 0, false⟩, ⟨24515, 25539, 1024, 25, 6, 0, false⟩,
   ⟨25539, 26563, 1024, 24, 5, 0, false⟩, ⟨26563, 27587, 1024, 23, 5, 0, false⟩,
   ⟨27587, 28611, 1024, 22, 5, 0, false⟩, ⟨28611, 29635, 1024, 21, 5, 0, false⟩,
   ⟨29635, 30659, 1024, 20, 4, 0, false⟩, ⟨30659, 31683, 1024, 19, 4, 0, false⟩]
def pcp059_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨31683, 32707, 1024, 18, 4, 0, false⟩, ⟨32707, 33731, 1024, 17, 4, 0, false⟩,
   ⟨33731, 34755, 1024, 16, 4, 0, false⟩, ⟨34755, 36803, 1024, 15, 6, 1, false⟩,
   ⟨36803, 38851, 1024, 13, 6, 0, false⟩, ⟨38851, 40899, 1024, 11, 5, 0, false⟩,
   ⟨40899, 42947, 1024, 9, 5, 0, false⟩, ⟨42947, 44995, 1024, 7, 5, 0, false⟩,
   ⟨44995, 47043, 1024, 5, 4, 0, false⟩, ⟨47043, 49152, 1024, 3, 3, 0, false⟩]
def pcp059_od3_s1_boxes : List OddFastBox :=
  pcp059_od3_s1_boxes_c0 ++ pcp059_od3_s1_boxes_c1 ++ pcp059_od3_s1_boxes_c2
private theorem pcp059_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 3 48 1 49152 1024
      8131 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 3 48 1 49152 1024
      5141 1024 (pcp059_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_59 <|
  hr
private theorem pcp059_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 3 48 1 49152 1024
      31683 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 3 48 1 49152 1024
      8131 1024 (pcp059_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_119 <|
  hr
private theorem pcp059_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 3 48 1 49152 1024
      31683 1024 pcp059_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od3_s1_129 <|
  checkOddSegFast_nil (by decide)
theorem pcp059_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 3 48 1 49152 1024
      5141 1024 pcp059_od3_s1_boxes = true :=
  pcp059_od3_s1_ok_s0 <|
  pcp059_od3_s1_ok_s1 <|
  pcp059_od3_s1_ok_last

theorem pcp059_od3_s1 :
    OnRect 5170 5184 13020 13095 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 3
        5141 1024 49152 1024) :=
  pcp059_oddSeg 3 5141 1024 (by decide) 49152 1024 (by decide)
    pcp059_od3_s1_boxes rfl pcp059_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
