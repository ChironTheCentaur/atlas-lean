/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP099Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[51/40,257/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp099_od3_s0_0 :
    pcp099_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od3_s0_1 :
    pcp099_odBoxOk 3
      ⟨129, 130, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od3_s0_2 :
    pcp099_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp099_od3_s0_3 :
    pcp099_odBoxOk 3
      ⟨262, 263, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp099_od3_s0_4 :
    pcp099_odBoxOk 3
      ⟨263, 264, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp099_od3_s0_5 :
    pcp099_odBoxOk 3
      ⟨528, 529, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp099_od3_s0_6 :
    pcp099_odBoxOk 3
      ⟨1058, 1059, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp099_od3_s0_7 :
    pcp099_odBoxOk 3
      ⟨4236, 4237, 1024, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp099_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 16, 1, true⟩,
   ⟨130, 131, 32, 44, 14, 4, true⟩, ⟨262, 263, 64, 44, 13, 4, true⟩,
   ⟨263, 264, 64, 44, 14, 4, true⟩, ⟨528, 529, 128, 44, 15, 4, true⟩,
   ⟨1058, 1059, 256, 50, 16, 5, true⟩, ⟨4236, 4237, 1024, 50, 18, 5, true⟩]
theorem pcp099_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 3 48 1 4237 1024 128 32 pcp099_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp099_od3_s0 :
    OnRect 1024 1027 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp099_alpha 48 1 3
        128 32 4237 1024) :=
  pcp099_oddSeg 3 128 32 (by decide) 4237 1024 (by decide)
    pcp099_od3_s0_boxes rfl pcp099_od3_s0_ok

theorem pcp099_od3_s1_0 :
    pcp099_odBoxOk 3
      ⟨5053, 5055, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_1 :
    pcp099_odBoxOk 3
      ⟨5055, 5059, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_2 :
    pcp099_odBoxOk 3
      ⟨5059, 5067, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_3 :
    pcp099_odBoxOk 3
      ⟨5067, 5083, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_4 :
    pcp099_odBoxOk 3
      ⟨5083, 5099, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_5 :
    pcp099_odBoxOk 3
      ⟨5099, 5131, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_6 :
    pcp099_odBoxOk 3
      ⟨5131, 5163, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_7 :
    pcp099_odBoxOk 3
      ⟨5163, 5195, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_8 :
    pcp099_odBoxOk 3
      ⟨5195, 5227, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_9 :
    pcp099_odBoxOk 3
      ⟨5227, 5259, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_10 :
    pcp099_odBoxOk 3
      ⟨5259, 5291, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_11 :
    pcp099_odBoxOk 3
      ⟨5291, 5323, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_12 :
    pcp099_odBoxOk 3
      ⟨5323, 5355, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_13 :
    pcp099_odBoxOk 3
      ⟨5355, 5419, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_14 :
    pcp099_odBoxOk 3
      ⟨5419, 5483, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_15 :
    pcp099_odBoxOk 3
      ⟨5483, 5547, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_16 :
    pcp099_odBoxOk 3
      ⟨5547, 5611, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_17 :
    pcp099_odBoxOk 3
      ⟨5611, 5675, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_18 :
    pcp099_odBoxOk 3
      ⟨5675, 5739, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_19 :
    pcp099_odBoxOk 3
      ⟨5739, 5803, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_20 :
    pcp099_odBoxOk 3
      ⟨5803, 5867, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_21 :
    pcp099_odBoxOk 3
      ⟨5867, 5931, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_22 :
    pcp099_odBoxOk 3
      ⟨5931, 5995, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_23 :
    pcp099_odBoxOk 3
      ⟨5995, 6059, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_24 :
    pcp099_odBoxOk 3
      ⟨6059, 6123, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_25 :
    pcp099_odBoxOk 3
      ⟨6123, 6187, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_26 :
    pcp099_odBoxOk 3
      ⟨6187, 6251, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_27 :
    pcp099_odBoxOk 3
      ⟨6251, 6315, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_28 :
    pcp099_odBoxOk 3
      ⟨6315, 6379, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_29 :
    pcp099_odBoxOk 3
      ⟨6379, 6443, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_30 :
    pcp099_odBoxOk 3
      ⟨6443, 6507, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_31 :
    pcp099_odBoxOk 3
      ⟨6507, 6571, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_32 :
    pcp099_odBoxOk 3
      ⟨6571, 6635, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_33 :
    pcp099_odBoxOk 3
      ⟨6635, 6699, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_34 :
    pcp099_odBoxOk 3
      ⟨6699, 6763, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_35 :
    pcp099_odBoxOk 3
      ⟨6763, 6827, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_36 :
    pcp099_odBoxOk 3
      ⟨6827, 6891, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_37 :
    pcp099_odBoxOk 3
      ⟨6891, 6955, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_38 :
    pcp099_odBoxOk 3
      ⟨6955, 7019, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_39 :
    pcp099_odBoxOk 3
      ⟨7019, 7083, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_40 :
    pcp099_odBoxOk 3
      ⟨7083, 7147, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_41 :
    pcp099_odBoxOk 3
      ⟨7147, 7211, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_42 :
    pcp099_odBoxOk 3
      ⟨7211, 7275, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_43 :
    pcp099_odBoxOk 3
      ⟨7275, 7339, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_44 :
    pcp099_odBoxOk 3
      ⟨7339, 7403, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_45 :
    pcp099_odBoxOk 3
      ⟨7403, 7467, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_46 :
    pcp099_odBoxOk 3
      ⟨7467, 7531, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_47 :
    pcp099_odBoxOk 3
      ⟨7531, 7595, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_48 :
    pcp099_odBoxOk 3
      ⟨7595, 7659, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_49 :
    pcp099_odBoxOk 3
      ⟨7659, 7723, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_50 :
    pcp099_odBoxOk 3
      ⟨7723, 7787, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_51 :
    pcp099_odBoxOk 3
      ⟨7787, 7851, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_52 :
    pcp099_odBoxOk 3
      ⟨7851, 7915, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_53 :
    pcp099_odBoxOk 3
      ⟨7915, 7979, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_54 :
    pcp099_odBoxOk 3
      ⟨7979, 8043, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_55 :
    pcp099_odBoxOk 3
      ⟨8043, 8107, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_56 :
    pcp099_odBoxOk 3
      ⟨8107, 8171, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_57 :
    pcp099_odBoxOk 3
      ⟨8171, 8235, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_58 :
    pcp099_odBoxOk 3
      ⟨8235, 8299, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_59 :
    pcp099_odBoxOk 3
      ⟨8299, 8363, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_60 :
    pcp099_odBoxOk 3
      ⟨8363, 8427, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_61 :
    pcp099_odBoxOk 3
      ⟨8427, 8491, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_62 :
    pcp099_odBoxOk 3
      ⟨8491, 8555, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_63 :
    pcp099_odBoxOk 3
      ⟨8555, 8619, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_64 :
    pcp099_odBoxOk 3
      ⟨8619, 8683, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_65 :
    pcp099_odBoxOk 3
      ⟨8683, 8747, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_66 :
    pcp099_odBoxOk 3
      ⟨8747, 8811, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_67 :
    pcp099_odBoxOk 3
      ⟨8811, 8939, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_68 :
    pcp099_odBoxOk 3
      ⟨8939, 9067, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_69 :
    pcp099_odBoxOk 3
      ⟨9067, 9195, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_70 :
    pcp099_odBoxOk 3
      ⟨9195, 9323, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_71 :
    pcp099_odBoxOk 3
      ⟨9323, 9451, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_72 :
    pcp099_odBoxOk 3
      ⟨9451, 9579, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_73 :
    pcp099_odBoxOk 3
      ⟨9579, 9707, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_74 :
    pcp099_odBoxOk 3
      ⟨9707, 9835, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_75 :
    pcp099_odBoxOk 3
      ⟨9835, 9963, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_76 :
    pcp099_odBoxOk 3
      ⟨9963, 10091, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_77 :
    pcp099_odBoxOk 3
      ⟨10091, 10219, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_78 :
    pcp099_odBoxOk 3
      ⟨10219, 10347, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_79 :
    pcp099_odBoxOk 3
      ⟨10347, 10475, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_80 :
    pcp099_odBoxOk 3
      ⟨10475, 10603, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_81 :
    pcp099_odBoxOk 3
      ⟨10603, 10731, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_82 :
    pcp099_odBoxOk 3
      ⟨10731, 10987, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_83 :
    pcp099_odBoxOk 3
      ⟨10987, 11243, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_84 :
    pcp099_odBoxOk 3
      ⟨11243, 11499, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_85 :
    pcp099_odBoxOk 3
      ⟨11499, 11755, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_86 :
    pcp099_odBoxOk 3
      ⟨11755, 12011, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_87 :
    pcp099_odBoxOk 3
      ⟨12011, 12267, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_88 :
    pcp099_odBoxOk 3
      ⟨12267, 12523, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_89 :
    pcp099_odBoxOk 3
      ⟨12523, 12779, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_90 :
    pcp099_odBoxOk 3
      ⟨12779, 13035, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_91 :
    pcp099_odBoxOk 3
      ⟨13035, 13291, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_92 :
    pcp099_odBoxOk 3
      ⟨13291, 13547, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_93 :
    pcp099_odBoxOk 3
      ⟨13547, 13803, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_94 :
    pcp099_odBoxOk 3
      ⟨13803, 14059, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_95 :
    pcp099_odBoxOk 3
      ⟨14059, 14571, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_96 :
    pcp099_odBoxOk 3
      ⟨14571, 15083, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_97 :
    pcp099_odBoxOk 3
      ⟨15083, 15595, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_98 :
    pcp099_odBoxOk 3
      ⟨15595, 16107, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_99 :
    pcp099_odBoxOk 3
      ⟨16107, 16619, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_100 :
    pcp099_odBoxOk 3
      ⟨16619, 17131, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_101 :
    pcp099_odBoxOk 3
      ⟨17131, 17643, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_102 :
    pcp099_odBoxOk 3
      ⟨17643, 18155, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_103 :
    pcp099_odBoxOk 3
      ⟨18155, 18667, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_104 :
    pcp099_odBoxOk 3
      ⟨18667, 19179, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_105 :
    pcp099_odBoxOk 3
      ⟨19179, 19691, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_106 :
    pcp099_odBoxOk 3
      ⟨19691, 20203, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_107 :
    pcp099_odBoxOk 3
      ⟨20203, 21227, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_108 :
    pcp099_odBoxOk 3
      ⟨21227, 22251, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_109 :
    pcp099_odBoxOk 3
      ⟨22251, 23275, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_110 :
    pcp099_odBoxOk 3
      ⟨23275, 24299, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_111 :
    pcp099_odBoxOk 3
      ⟨24299, 25323, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_112 :
    pcp099_odBoxOk 3
      ⟨25323, 26347, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_113 :
    pcp099_odBoxOk 3
      ⟨26347, 27371, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_114 :
    pcp099_odBoxOk 3
      ⟨27371, 28395, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_115 :
    pcp099_odBoxOk 3
      ⟨28395, 29419, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_116 :
    pcp099_odBoxOk 3
      ⟨29419, 30443, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_117 :
    pcp099_odBoxOk 3
      ⟨30443, 31467, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_118 :
    pcp099_odBoxOk 3
      ⟨31467, 32491, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_119 :
    pcp099_odBoxOk 3
      ⟨32491, 33515, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_120 :
    pcp099_odBoxOk 3
      ⟨33515, 35563, 1024, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_121 :
    pcp099_odBoxOk 3
      ⟨35563, 37611, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_122 :
    pcp099_odBoxOk 3
      ⟨37611, 39659, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_123 :
    pcp099_odBoxOk 3
      ⟨39659, 41707, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_124 :
    pcp099_odBoxOk 3
      ⟨41707, 43755, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_125 :
    pcp099_odBoxOk 3
      ⟨43755, 45803, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_126 :
    pcp099_odBoxOk 3
      ⟨91606, 94955, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od3_s1_127 :
    pcp099_odBoxOk 3
      ⟨94955, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp099_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5053, 5055, 1024, 50, 14, 1, false⟩, ⟨5055, 5059, 1024, 50, 14, 1, false⟩,
   ⟨5059, 5067, 1024, 44, 14, 1, false⟩, ⟨5067, 5083, 1024, 44, 14, 1, false⟩,
   ⟨5083, 5099, 1024, 44, 13, 1, false⟩, ⟨5099, 5131, 1024, 44, 14, 1, false⟩,
   ⟨5131, 5163, 1024, 43, 12, 1, false⟩, ⟨5163, 5195, 1024, 43, 12, 1, false⟩,
   ⟨5195, 5227, 1024, 43, 12, 1, false⟩, ⟨5227, 5259, 1024, 43, 11, 1, false⟩,
   ⟨5259, 5291, 1024, 43, 11, 1, false⟩, ⟨5291, 5323, 1024, 43, 11, 1, false⟩,
   ⟨5323, 5355, 1024, 43, 11, 1, false⟩, ⟨5355, 5419, 1024, 43, 13, 1, false⟩,
   ⟨5419, 5483, 1024, 43, 12, 1, false⟩, ⟨5483, 5547, 1024, 43, 11, 1, false⟩,
   ⟨5547, 5611, 1024, 43, 11, 1, false⟩, ⟨5611, 5675, 1024, 43, 11, 1, false⟩,
   ⟨5675, 5739, 1024, 43, 10, 1, false⟩, ⟨5739, 5803, 1024, 43, 10, 1, false⟩,
   ⟨5803, 5867, 1024, 43, 10, 1, false⟩, ⟨5867, 5931, 1024, 43, 10, 1, false⟩,
   ⟨5931, 5995, 1024, 43, 10, 1, false⟩, ⟨5995, 6059, 1024, 43, 10, 1, false⟩,
   ⟨6059, 6123, 1024, 43, 10, 1, false⟩, ⟨6123, 6187, 1024, 43, 9, 1, false⟩,
   ⟨6187, 6251, 1024, 42, 9, 1, false⟩, ⟨6251, 6315, 1024, 42, 9, 1, false⟩,
   ⟨6315, 6379, 1024, 42, 9, 1, false⟩, ⟨6379, 6443, 1024, 42, 9, 1, false⟩,
   ⟨6443, 6507, 1024, 42, 9, 1, false⟩, ⟨6507, 6571, 1024, 42, 9, 1, false⟩,
   ⟨6571, 6635, 1024, 42, 9, 1, false⟩, ⟨6635, 6699, 1024, 42, 9, 1, false⟩,
   ⟨6699, 6763, 1024, 42, 9, 1, false⟩, ⟨6763, 6827, 1024, 42, 9, 1, false⟩,
   ⟨6827, 6891, 1024, 42, 9, 1, false⟩, ⟨6891, 6955, 1024, 42, 9, 1, false⟩,
   ⟨6955, 7019, 1024, 42, 9, 1, false⟩, ⟨7019, 7083, 1024, 42, 9, 1, false⟩,
   ⟨7083, 7147, 1024, 42, 9, 1, false⟩, ⟨7147, 7211, 1024, 42, 9, 1, false⟩,
   ⟨7211, 7275, 1024, 41, 9, 1, false⟩, ⟨7275, 7339, 1024, 41, 9, 1, false⟩,
   ⟨7339, 7403, 1024, 41, 9, 1, false⟩, ⟨7403, 7467, 1024, 41, 9, 1, false⟩,
   ⟨7467, 7531, 1024, 41, 9, 1, false⟩, ⟨7531, 7595, 1024, 41, 9, 1, false⟩,
   ⟨7595, 7659, 1024, 41, 9, 1, false⟩, ⟨7659, 7723, 1024, 41, 9, 1, false⟩,
   ⟨7723, 7787, 1024, 41, 9, 1, false⟩, ⟨7787, 7851, 1024, 41, 9, 1, false⟩,
   ⟨7851, 7915, 1024, 41, 9, 1, false⟩, ⟨7915, 7979, 1024, 41, 9, 1, false⟩,
   ⟨7979, 8043, 1024, 41, 9, 1, false⟩, ⟨8043, 8107, 1024, 41, 9, 1, false⟩,
   ⟨8107, 8171, 1024, 41, 8, 1, false⟩, ⟨8171, 8235, 1024, 41, 8, 1, false⟩,
   ⟨8235, 8299, 1024, 40, 8, 1, false⟩, ⟨8299, 8363, 1024, 40, 8, 1, false⟩]
def pcp099_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8363, 8427, 1024, 40, 8, 1, false⟩, ⟨8427, 8491, 1024, 40, 8, 1, false⟩,
   ⟨8491, 8555, 1024, 40, 8, 1, false⟩, ⟨8555, 8619, 1024, 40, 8, 1, false⟩,
   ⟨8619, 8683, 1024, 40, 8, 1, false⟩, ⟨8683, 8747, 1024, 40, 8, 1, false⟩,
   ⟨8747, 8811, 1024, 40, 8, 1, false⟩, ⟨8811, 8939, 1024, 40, 10, 1, false⟩,
   ⟨8939, 9067, 1024, 40, 9, 1, false⟩, ⟨9067, 9195, 1024, 40, 9, 1, false⟩,
   ⟨9195, 9323, 1024, 40, 8, 1, false⟩, ⟨9323, 9451, 1024, 39, 8, 1, false⟩,
   ⟨9451, 9579, 1024, 39, 8, 1, false⟩, ⟨9579, 9707, 1024, 39, 7, 1, false⟩,
   ⟨9707, 9835, 1024, 39, 7, 1, false⟩, ⟨9835, 9963, 1024, 39, 7, 1, false⟩,
   ⟨9963, 10091, 1024, 39, 7, 1, false⟩, ⟨10091, 10219, 1024, 39, 7, 1, false⟩,
   ⟨10219, 10347, 1024, 39, 7, 1, false⟩, ⟨10347, 10475, 1024, 38, 7, 1, false⟩,
   ⟨10475, 10603, 1024, 38, 6, 1, false⟩, ⟨10603, 10731, 1024, 38, 6, 1, false⟩,
   ⟨10731, 10987, 1024, 38, 9, 1, false⟩, ⟨10987, 11243, 1024, 38, 8, 1, false⟩,
   ⟨11243, 11499, 1024, 38, 7, 1, false⟩, ⟨11499, 11755, 1024, 37, 7, 1, false⟩,
   ⟨11755, 12011, 1024, 37, 6, 1, false⟩, ⟨12011, 12267, 1024, 37, 6, 1, false⟩,
   ⟨12267, 12523, 1024, 37, 6, 1, false⟩, ⟨12523, 12779, 1024, 36, 6, 1, false⟩,
   ⟨12779, 13035, 1024, 36, 5, 1, false⟩, ⟨13035, 13291, 1024, 36, 5, 1, false⟩,
   ⟨13291, 13547, 1024, 36, 5, 1, false⟩, ⟨13547, 13803, 1024, 35, 5, 1, false⟩,
   ⟨13803, 14059, 1024, 35, 5, 1, false⟩, ⟨14059, 14571, 1024, 35, 8, 1, false⟩,
   ⟨14571, 15083, 1024, 34, 7, 1, false⟩, ⟨15083, 15595, 1024, 34, 6, 1, false⟩,
   ⟨15595, 16107, 1024, 33, 6, 1, false⟩, ⟨16107, 16619, 1024, 33, 5, 1, false⟩,
   ⟨16619, 17131, 1024, 32, 5, 1, false⟩, ⟨17131, 17643, 1024, 32, 5, 1, false⟩,
   ⟨17643, 18155, 1024, 31, 5, 1, false⟩, ⟨18155, 18667, 1024, 31, 5, 1, false⟩,
   ⟨18667, 19179, 1024, 30, 5, 1, false⟩, ⟨19179, 19691, 1024, 30, 6, 0, false⟩,
   ⟨19691, 20203, 1024, 29, 5, 0, false⟩, ⟨20203, 21227, 1024, 29, 8, 1, false⟩,
   ⟨21227, 22251, 1024, 28, 6, 1, false⟩, ⟨22251, 23275, 1024, 27, 6, 1, false⟩,
   ⟨23275, 24299, 1024, 26, 6, 0, false⟩, ⟨24299, 25323, 1024, 25, 5, 0, false⟩,
   ⟨25323, 26347, 1024, 24, 5, 0, false⟩, ⟨26347, 27371, 1024, 23, 5, 0, false⟩,
   ⟨27371, 28395, 1024, 22, 5, 0, false⟩, ⟨28395, 29419, 1024, 21, 4, 0, false⟩,
   ⟨29419, 30443, 1024, 20, 4, 0, false⟩, ⟨30443, 31467, 1024, 19, 4, 0, false⟩,
   ⟨31467, 32491, 1024, 18, 4, 0, false⟩, ⟨32491, 33515, 1024, 17, 4, 0, false⟩]
def pcp099_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨33515, 35563, 1024, 16, 6, 1, false⟩, ⟨35563, 37611, 1024, 14, 6, 0, false⟩,
   ⟨37611, 39659, 1024, 12, 5, 0, false⟩, ⟨39659, 41707, 1024, 10, 5, 0, false⟩,
   ⟨41707, 43755, 1024, 8, 5, 0, false⟩, ⟨43755, 45803, 1024, 6, 4, 0, false⟩,
   ⟨91606, 94955, 2048, 4, 4, 0, false⟩, ⟨94955, 98304, 2048, 2, 2, 0, false⟩]
def pcp099_od3_s1_boxes : List OddFastBox :=
  pcp099_od3_s1_boxes_c0 ++ pcp099_od3_s1_boxes_c1 ++ pcp099_od3_s1_boxes_c2
private theorem pcp099_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 3 48 1 98304 2048
      8363 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 3 48 1 98304 2048
      5053 1024 (pcp099_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_59 <|
  hr
private theorem pcp099_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 3 48 1 98304 2048
      33515 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 3 48 1 98304 2048
      8363 1024 (pcp099_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_119 <|
  hr
private theorem pcp099_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 3 48 1 98304 2048
      33515 1024 pcp099_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od3_s1_127 <|
  checkOddSegFast_nil (by decide)
theorem pcp099_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 3 48 1 98304 2048
      5053 1024 pcp099_od3_s1_boxes = true :=
  pcp099_od3_s1_ok_s0 <|
  pcp099_od3_s1_ok_s1 <|
  pcp099_od3_s1_ok_last

theorem pcp099_od3_s1 :
    OnRect 1024 1027 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp099_alpha 48 1 3
        5053 1024 98304 2048) :=
  pcp099_oddSeg 3 5053 1024 (by decide) 98304 2048 (by decide)
    pcp099_od3_s1_boxes rfl pcp099_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
