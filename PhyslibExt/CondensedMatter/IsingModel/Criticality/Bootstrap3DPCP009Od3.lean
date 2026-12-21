/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP009Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[5/4,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp009_od3_s0_0 :
    pcp009_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp009_od3_s0_1 :
    pcp009_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp009_od3_s0_2 :
    pcp009_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp009_od3_s0_3 :
    pcp009_odBoxOk 3
      ⟨131, 132, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp009_od3_s0_4 :
    pcp009_odBoxOk 3
      ⟨132, 133, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp009_od3_s0_5 :
    pcp009_odBoxOk 3
      ⟨266, 267, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp009_od3_s0_6 :
    pcp009_odBoxOk 3
      ⟨1068, 1069, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp009_od3_s0_7 :
    pcp009_odBoxOk 3
      ⟨4276, 4277, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp009_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 15, 1, true⟩,
   ⟨132, 133, 32, 44, 15, 4, true⟩, ⟨266, 267, 64, 44, 15, 4, true⟩,
   ⟨1068, 1069, 256, 50, 16, 4, true⟩, ⟨4276, 4277, 1024, 50, 16, 5, true⟩]
theorem pcp009_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp009_pPos pcp009_pNeg pcp009_pPosCol pcp009_pNegCol
      1027 1030 2500 2520 2000 3 48 1 4277 1024 128 32 pcp009_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp009_od3_s0 :
    OnRect 1027 1030 2500 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp009_alpha 48 1 3
        128 32 4277 1024) :=
  pcp009_oddSeg 3 128 32 (by decide) 4277 1024 (by decide)
    pcp009_od3_s0_boxes rfl pcp009_od3_s0_ok

theorem pcp009_od3_s1_0 :
    pcp009_odBoxOk 3
      ⟨5077, 5079, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_1 :
    pcp009_odBoxOk 3
      ⟨5079, 5083, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_2 :
    pcp009_odBoxOk 3
      ⟨5083, 5091, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_3 :
    pcp009_odBoxOk 3
      ⟨5091, 5107, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_4 :
    pcp009_odBoxOk 3
      ⟨5107, 5123, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_5 :
    pcp009_odBoxOk 3
      ⟨5123, 5155, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_6 :
    pcp009_odBoxOk 3
      ⟨5155, 5187, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_7 :
    pcp009_odBoxOk 3
      ⟨5187, 5219, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_8 :
    pcp009_odBoxOk 3
      ⟨5219, 5251, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_9 :
    pcp009_odBoxOk 3
      ⟨5251, 5283, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_10 :
    pcp009_odBoxOk 3
      ⟨5283, 5315, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_11 :
    pcp009_odBoxOk 3
      ⟨5315, 5347, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_12 :
    pcp009_odBoxOk 3
      ⟨5347, 5379, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_13 :
    pcp009_odBoxOk 3
      ⟨5379, 5443, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_14 :
    pcp009_odBoxOk 3
      ⟨5443, 5507, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_15 :
    pcp009_odBoxOk 3
      ⟨5507, 5571, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_16 :
    pcp009_odBoxOk 3
      ⟨5571, 5635, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_17 :
    pcp009_odBoxOk 3
      ⟨5635, 5699, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_18 :
    pcp009_odBoxOk 3
      ⟨5699, 5763, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_19 :
    pcp009_odBoxOk 3
      ⟨5763, 5827, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_20 :
    pcp009_odBoxOk 3
      ⟨5827, 5891, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_21 :
    pcp009_odBoxOk 3
      ⟨5891, 5955, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_22 :
    pcp009_odBoxOk 3
      ⟨5955, 6019, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_23 :
    pcp009_odBoxOk 3
      ⟨6019, 6083, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_24 :
    pcp009_odBoxOk 3
      ⟨6083, 6147, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_25 :
    pcp009_odBoxOk 3
      ⟨6147, 6211, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_26 :
    pcp009_odBoxOk 3
      ⟨6211, 6275, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_27 :
    pcp009_odBoxOk 3
      ⟨6275, 6339, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_28 :
    pcp009_odBoxOk 3
      ⟨6339, 6403, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_29 :
    pcp009_odBoxOk 3
      ⟨6403, 6467, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_30 :
    pcp009_odBoxOk 3
      ⟨6467, 6531, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_31 :
    pcp009_odBoxOk 3
      ⟨6531, 6595, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_32 :
    pcp009_odBoxOk 3
      ⟨6595, 6659, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_33 :
    pcp009_odBoxOk 3
      ⟨6659, 6723, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_34 :
    pcp009_odBoxOk 3
      ⟨6723, 6787, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_35 :
    pcp009_odBoxOk 3
      ⟨6787, 6851, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_36 :
    pcp009_odBoxOk 3
      ⟨6851, 6915, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_37 :
    pcp009_odBoxOk 3
      ⟨6915, 6979, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_38 :
    pcp009_odBoxOk 3
      ⟨6979, 7043, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_39 :
    pcp009_odBoxOk 3
      ⟨7043, 7107, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_40 :
    pcp009_odBoxOk 3
      ⟨7107, 7171, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_41 :
    pcp009_odBoxOk 3
      ⟨7171, 7235, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_42 :
    pcp009_odBoxOk 3
      ⟨7235, 7299, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_43 :
    pcp009_odBoxOk 3
      ⟨7299, 7363, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_44 :
    pcp009_odBoxOk 3
      ⟨7363, 7427, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_45 :
    pcp009_odBoxOk 3
      ⟨7427, 7491, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_46 :
    pcp009_odBoxOk 3
      ⟨7491, 7555, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_47 :
    pcp009_odBoxOk 3
      ⟨7555, 7619, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_48 :
    pcp009_odBoxOk 3
      ⟨7619, 7683, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_49 :
    pcp009_odBoxOk 3
      ⟨7683, 7747, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_50 :
    pcp009_odBoxOk 3
      ⟨7747, 7811, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_51 :
    pcp009_odBoxOk 3
      ⟨7811, 7875, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_52 :
    pcp009_odBoxOk 3
      ⟨7875, 7939, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_53 :
    pcp009_odBoxOk 3
      ⟨7939, 8003, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_54 :
    pcp009_odBoxOk 3
      ⟨8003, 8067, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_55 :
    pcp009_odBoxOk 3
      ⟨8067, 8131, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_56 :
    pcp009_odBoxOk 3
      ⟨8131, 8195, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_57 :
    pcp009_odBoxOk 3
      ⟨8195, 8259, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_58 :
    pcp009_odBoxOk 3
      ⟨8259, 8323, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_59 :
    pcp009_odBoxOk 3
      ⟨8323, 8387, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_60 :
    pcp009_odBoxOk 3
      ⟨8387, 8451, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_61 :
    pcp009_odBoxOk 3
      ⟨8451, 8515, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_62 :
    pcp009_odBoxOk 3
      ⟨8515, 8579, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_63 :
    pcp009_odBoxOk 3
      ⟨8579, 8643, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_64 :
    pcp009_odBoxOk 3
      ⟨8643, 8707, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_65 :
    pcp009_odBoxOk 3
      ⟨8707, 8771, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_66 :
    pcp009_odBoxOk 3
      ⟨8771, 8835, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_67 :
    pcp009_odBoxOk 3
      ⟨8835, 8963, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_68 :
    pcp009_odBoxOk 3
      ⟨8963, 9091, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_69 :
    pcp009_odBoxOk 3
      ⟨9091, 9219, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_70 :
    pcp009_odBoxOk 3
      ⟨9219, 9347, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_71 :
    pcp009_odBoxOk 3
      ⟨9347, 9475, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_72 :
    pcp009_odBoxOk 3
      ⟨9475, 9603, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_73 :
    pcp009_odBoxOk 3
      ⟨9603, 9731, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_74 :
    pcp009_odBoxOk 3
      ⟨9731, 9859, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_75 :
    pcp009_odBoxOk 3
      ⟨9859, 9987, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_76 :
    pcp009_odBoxOk 3
      ⟨9987, 10115, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_77 :
    pcp009_odBoxOk 3
      ⟨10115, 10243, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_78 :
    pcp009_odBoxOk 3
      ⟨10243, 10371, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_79 :
    pcp009_odBoxOk 3
      ⟨10371, 10499, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_80 :
    pcp009_odBoxOk 3
      ⟨10499, 10627, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_81 :
    pcp009_odBoxOk 3
      ⟨10627, 10755, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_82 :
    pcp009_odBoxOk 3
      ⟨10755, 11011, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_83 :
    pcp009_odBoxOk 3
      ⟨11011, 11267, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_84 :
    pcp009_odBoxOk 3
      ⟨11267, 11523, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_85 :
    pcp009_odBoxOk 3
      ⟨11523, 11779, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_86 :
    pcp009_odBoxOk 3
      ⟨11779, 12035, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_87 :
    pcp009_odBoxOk 3
      ⟨12035, 12291, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_88 :
    pcp009_odBoxOk 3
      ⟨12291, 12547, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_89 :
    pcp009_odBoxOk 3
      ⟨12547, 12803, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_90 :
    pcp009_odBoxOk 3
      ⟨12803, 13059, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_91 :
    pcp009_odBoxOk 3
      ⟨13059, 13315, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_92 :
    pcp009_odBoxOk 3
      ⟨13315, 13571, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_93 :
    pcp009_odBoxOk 3
      ⟨13571, 13827, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_94 :
    pcp009_odBoxOk 3
      ⟨13827, 14083, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_95 :
    pcp009_odBoxOk 3
      ⟨14083, 14595, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_96 :
    pcp009_odBoxOk 3
      ⟨14595, 15107, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_97 :
    pcp009_odBoxOk 3
      ⟨15107, 15619, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_98 :
    pcp009_odBoxOk 3
      ⟨15619, 16131, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_99 :
    pcp009_odBoxOk 3
      ⟨16131, 16643, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_100 :
    pcp009_odBoxOk 3
      ⟨16643, 17155, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_101 :
    pcp009_odBoxOk 3
      ⟨17155, 17667, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_102 :
    pcp009_odBoxOk 3
      ⟨17667, 18179, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_103 :
    pcp009_odBoxOk 3
      ⟨18179, 18691, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_104 :
    pcp009_odBoxOk 3
      ⟨18691, 19203, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_105 :
    pcp009_odBoxOk 3
      ⟨19203, 19715, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_106 :
    pcp009_odBoxOk 3
      ⟨19715, 20227, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_107 :
    pcp009_odBoxOk 3
      ⟨20227, 21251, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_108 :
    pcp009_odBoxOk 3
      ⟨21251, 22275, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_109 :
    pcp009_odBoxOk 3
      ⟨22275, 23299, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_110 :
    pcp009_odBoxOk 3
      ⟨23299, 24323, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_111 :
    pcp009_odBoxOk 3
      ⟨24323, 25347, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_112 :
    pcp009_odBoxOk 3
      ⟨25347, 26371, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_113 :
    pcp009_odBoxOk 3
      ⟨26371, 27395, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_114 :
    pcp009_odBoxOk 3
      ⟨27395, 28419, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_115 :
    pcp009_odBoxOk 3
      ⟨28419, 29443, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_116 :
    pcp009_odBoxOk 3
      ⟨29443, 30467, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_117 :
    pcp009_odBoxOk 3
      ⟨30467, 31491, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_118 :
    pcp009_odBoxOk 3
      ⟨31491, 32515, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_119 :
    pcp009_odBoxOk 3
      ⟨32515, 33539, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_120 :
    pcp009_odBoxOk 3
      ⟨33539, 35587, 1024, 16, 12, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_121 :
    pcp009_odBoxOk 3
      ⟨35587, 37635, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_122 :
    pcp009_odBoxOk 3
      ⟨37635, 39683, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_123 :
    pcp009_odBoxOk 3
      ⟨39683, 41731, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_124 :
    pcp009_odBoxOk 3
      ⟨41731, 43779, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_125 :
    pcp009_odBoxOk 3
      ⟨43779, 45827, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_126 :
    pcp009_odBoxOk 3
      ⟨91654, 94979, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od3_s1_127 :
    pcp009_odBoxOk 3
      ⟨94979, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp009_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5077, 5079, 1024, 50, 14, 1, false⟩, ⟨5079, 5083, 1024, 50, 14, 1, false⟩,
   ⟨5083, 5091, 1024, 44, 13, 1, false⟩, ⟨5091, 5107, 1024, 44, 13, 1, false⟩,
   ⟨5107, 5123, 1024, 44, 13, 1, false⟩, ⟨5123, 5155, 1024, 43, 14, 1, false⟩,
   ⟨5155, 5187, 1024, 43, 12, 1, false⟩, ⟨5187, 5219, 1024, 43, 12, 1, false⟩,
   ⟨5219, 5251, 1024, 43, 12, 1, false⟩, ⟨5251, 5283, 1024, 43, 11, 1, false⟩,
   ⟨5283, 5315, 1024, 43, 11, 1, false⟩, ⟨5315, 5347, 1024, 43, 11, 1, false⟩,
   ⟨5347, 5379, 1024, 43, 11, 1, false⟩, ⟨5379, 5443, 1024, 43, 13, 1, false⟩,
   ⟨5443, 5507, 1024, 43, 12, 1, false⟩, ⟨5507, 5571, 1024, 43, 11, 1, false⟩,
   ⟨5571, 5635, 1024, 43, 11, 1, false⟩, ⟨5635, 5699, 1024, 43, 11, 1, false⟩,
   ⟨5699, 5763, 1024, 43, 10, 1, false⟩, ⟨5763, 5827, 1024, 43, 10, 1, false⟩,
   ⟨5827, 5891, 1024, 43, 10, 1, false⟩, ⟨5891, 5955, 1024, 43, 10, 1, false⟩,
   ⟨5955, 6019, 1024, 43, 10, 1, false⟩, ⟨6019, 6083, 1024, 43, 10, 1, false⟩,
   ⟨6083, 6147, 1024, 43, 10, 1, false⟩, ⟨6147, 6211, 1024, 42, 10, 1, false⟩,
   ⟨6211, 6275, 1024, 42, 9, 1, false⟩, ⟨6275, 6339, 1024, 42, 9, 1, false⟩,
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
   ⟨8259, 8323, 1024, 40, 9, 1, false⟩, ⟨8323, 8387, 1024, 40, 8, 1, false⟩]
def pcp009_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8387, 8451, 1024, 40, 8, 1, false⟩, ⟨8451, 8515, 1024, 40, 8, 1, false⟩,
   ⟨8515, 8579, 1024, 40, 8, 1, false⟩, ⟨8579, 8643, 1024, 40, 8, 1, false⟩,
   ⟨8643, 8707, 1024, 40, 8, 1, false⟩, ⟨8707, 8771, 1024, 40, 8, 1, false⟩,
   ⟨8771, 8835, 1024, 40, 8, 1, false⟩, ⟨8835, 8963, 1024, 40, 12, 1, false⟩,
   ⟨8963, 9091, 1024, 40, 9, 1, false⟩, ⟨9091, 9219, 1024, 40, 9, 1, false⟩,
   ⟨9219, 9347, 1024, 39, 8, 1, false⟩, ⟨9347, 9475, 1024, 39, 8, 1, false⟩,
   ⟨9475, 9603, 1024, 39, 8, 1, false⟩, ⟨9603, 9731, 1024, 39, 7, 1, false⟩,
   ⟨9731, 9859, 1024, 39, 7, 1, false⟩, ⟨9859, 9987, 1024, 39, 7, 1, false⟩,
   ⟨9987, 10115, 1024, 39, 7, 1, false⟩, ⟨10115, 10243, 1024, 39, 7, 1, false⟩,
   ⟨10243, 10371, 1024, 38, 7, 1, false⟩, ⟨10371, 10499, 1024, 38, 6, 1, false⟩,
   ⟨10499, 10627, 1024, 38, 6, 1, false⟩, ⟨10627, 10755, 1024, 38, 6, 1, false⟩,
   ⟨10755, 11011, 1024, 38, 9, 1, false⟩, ⟨11011, 11267, 1024, 38, 7, 1, false⟩,
   ⟨11267, 11523, 1024, 37, 7, 1, false⟩, ⟨11523, 11779, 1024, 37, 7, 1, false⟩,
   ⟨11779, 12035, 1024, 37, 6, 1, false⟩, ⟨12035, 12291, 1024, 37, 6, 1, false⟩,
   ⟨12291, 12547, 1024, 36, 6, 1, false⟩, ⟨12547, 12803, 1024, 36, 6, 1, false⟩,
   ⟨12803, 13059, 1024, 36, 5, 1, false⟩, ⟨13059, 13315, 1024, 36, 5, 1, false⟩,
   ⟨13315, 13571, 1024, 35, 5, 1, false⟩, ⟨13571, 13827, 1024, 35, 5, 1, false⟩,
   ⟨13827, 14083, 1024, 35, 5, 1, false⟩, ⟨14083, 14595, 1024, 35, 7, 1, false⟩,
   ⟨14595, 15107, 1024, 34, 6, 1, false⟩, ⟨15107, 15619, 1024, 34, 6, 1, false⟩,
   ⟨15619, 16131, 1024, 33, 6, 1, false⟩, ⟨16131, 16643, 1024, 33, 5, 1, false⟩,
   ⟨16643, 17155, 1024, 32, 5, 1, false⟩, ⟨17155, 17667, 1024, 32, 5, 1, false⟩,
   ⟨17667, 18179, 1024, 31, 5, 1, false⟩, ⟨18179, 18691, 1024, 31, 5, 1, false⟩,
   ⟨18691, 19203, 1024, 30, 7, 0, false⟩, ⟨19203, 19715, 1024, 30, 6, 0, false⟩,
   ⟨19715, 20227, 1024, 29, 5, 0, false⟩, ⟨20227, 21251, 1024, 29, 7, 1, false⟩,
   ⟨21251, 22275, 1024, 28, 6, 1, false⟩, ⟨22275, 23299, 1024, 27, 5, 1, false⟩,
   ⟨23299, 24323, 1024, 26, 6, 0, false⟩, ⟨24323, 25347, 1024, 25, 5, 0, false⟩,
   ⟨25347, 26371, 1024, 24, 5, 0, false⟩, ⟨26371, 27395, 1024, 23, 5, 0, false⟩,
   ⟨27395, 28419, 1024, 22, 5, 0, false⟩, ⟨28419, 29443, 1024, 21, 4, 0, false⟩,
   ⟨29443, 30467, 1024, 20, 4, 0, false⟩, ⟨30467, 31491, 1024, 19, 4, 0, false⟩,
   ⟨31491, 32515, 1024, 18, 4, 0, false⟩, ⟨32515, 33539, 1024, 17, 4, 0, false⟩]
def pcp009_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨33539, 35587, 1024, 16, 12, 0, false⟩, ⟨35587, 37635, 1024, 14, 6, 0, false⟩,
   ⟨37635, 39683, 1024, 12, 5, 0, false⟩, ⟨39683, 41731, 1024, 10, 5, 0, false⟩,
   ⟨41731, 43779, 1024, 8, 5, 0, false⟩, ⟨43779, 45827, 1024, 6, 4, 0, false⟩,
   ⟨91654, 94979, 2048, 4, 4, 0, false⟩, ⟨94979, 98304, 2048, 2, 2, 0, false⟩]
def pcp009_od3_s1_boxes : List OddFastBox :=
  pcp009_od3_s1_boxes_c0 ++ pcp009_od3_s1_boxes_c1 ++ pcp009_od3_s1_boxes_c2
private theorem pcp009_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp009_pPos pcp009_pNeg pcp009_pPosCol pcp009_pNegCol
      1027 1030 2500 2520 2000 3 48 1 98304 2048
      8387 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp009_pPos pcp009_pNeg pcp009_pPosCol pcp009_pNegCol
      1027 1030 2500 2520 2000 3 48 1 98304 2048
      5077 1024 (pcp009_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_59 <|
  hr
private theorem pcp009_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp009_pPos pcp009_pNeg pcp009_pPosCol pcp009_pNegCol
      1027 1030 2500 2520 2000 3 48 1 98304 2048
      33539 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp009_pPos pcp009_pNeg pcp009_pPosCol pcp009_pNegCol
      1027 1030 2500 2520 2000 3 48 1 98304 2048
      8387 1024 (pcp009_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_119 <|
  hr
private theorem pcp009_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp009_pPos pcp009_pNeg pcp009_pPosCol pcp009_pNegCol
      1027 1030 2500 2520 2000 3 48 1 98304 2048
      33539 1024 pcp009_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od3_s1_127 <|
  checkOddSegFast_nil (by decide)
theorem pcp009_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp009_pPos pcp009_pNeg pcp009_pPosCol pcp009_pNegCol
      1027 1030 2500 2520 2000 3 48 1 98304 2048
      5077 1024 pcp009_od3_s1_boxes = true :=
  pcp009_od3_s1_ok_s0 <|
  pcp009_od3_s1_ok_s1 <|
  pcp009_od3_s1_ok_last

theorem pcp009_od3_s1 :
    OnRect 1027 1030 2500 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp009_alpha 48 1 3
        5077 1024 98304 2048) :=
  pcp009_oddSeg 3 5077 1024 (by decide) 98304 2048 (by decide)
    pcp009_od3_s1_boxes rfl pcp009_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
