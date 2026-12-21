/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP022Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[11/8,2767/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp022_od2_s0_0 :
    pcp022_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od2_s0_1 :
    pcp022_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od2_s0_2 :
    pcp022_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od2_s0_3 :
    pcp022_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od2_s0_4 :
    pcp022_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od2_s0_5 :
    pcp022_odBoxOk 2
      ⟨214, 215, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od2_s0_6 :
    pcp022_odBoxOk 2
      ⟨430, 431, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp022_od2_s0_7 :
    pcp022_odBoxOk 2
      ⟨3448, 3449, 1024, 51, 18, 5, true⟩ = true := by
  decide +kernel
def pcp022_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 13, 1, true⟩, ⟨106, 107, 32, 45, 12, 1, true⟩,
   ⟨214, 215, 64, 45, 13, 1, true⟩, ⟨430, 431, 128, 45, 15, 4, true⟩,
   ⟨3448, 3449, 1024, 51, 18, 5, true⟩]
theorem pcp022_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 2 48 1 3449 1024 24 8 pcp022_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od2_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 2
        24 8 3449 1024) :=
  pcp022_oddSeg 2 24 8 (by decide) 3449 1024 (by decide)
    pcp022_od2_s0_boxes rfl pcp022_od2_s0_ok

theorem pcp022_od2_s1_0 :
    pcp022_odBoxOk 2
      ⟨6137, 6139, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_1 :
    pcp022_odBoxOk 2
      ⟨6139, 6143, 1024, 49, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_2 :
    pcp022_odBoxOk 2
      ⟨6143, 6151, 1024, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_3 :
    pcp022_odBoxOk 2
      ⟨6151, 6159, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_4 :
    pcp022_odBoxOk 2
      ⟨6159, 6167, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_5 :
    pcp022_odBoxOk 2
      ⟨6167, 6175, 1024, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_6 :
    pcp022_odBoxOk 2
      ⟨6175, 6183, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_7 :
    pcp022_odBoxOk 2
      ⟨6183, 6191, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_8 :
    pcp022_odBoxOk 2
      ⟨6191, 6199, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_9 :
    pcp022_odBoxOk 2
      ⟨6199, 6207, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_10 :
    pcp022_odBoxOk 2
      ⟨6207, 6215, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_11 :
    pcp022_odBoxOk 2
      ⟨6215, 6223, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_12 :
    pcp022_odBoxOk 2
      ⟨6223, 6231, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_13 :
    pcp022_odBoxOk 2
      ⟨6231, 6239, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_14 :
    pcp022_odBoxOk 2
      ⟨6239, 6247, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_15 :
    pcp022_odBoxOk 2
      ⟨6247, 6255, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_16 :
    pcp022_odBoxOk 2
      ⟨6255, 6263, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_17 :
    pcp022_odBoxOk 2
      ⟨6263, 6271, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_18 :
    pcp022_odBoxOk 2
      ⟨6271, 6279, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_19 :
    pcp022_odBoxOk 2
      ⟨6279, 6287, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_20 :
    pcp022_odBoxOk 2
      ⟨6287, 6295, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_21 :
    pcp022_odBoxOk 2
      ⟨6295, 6303, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_22 :
    pcp022_odBoxOk 2
      ⟨6303, 6319, 1024, 42, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_23 :
    pcp022_odBoxOk 2
      ⟨6319, 6335, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_24 :
    pcp022_odBoxOk 2
      ⟨6335, 6351, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_25 :
    pcp022_odBoxOk 2
      ⟨6351, 6367, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_26 :
    pcp022_odBoxOk 2
      ⟨6367, 6383, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_27 :
    pcp022_odBoxOk 2
      ⟨6383, 6399, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_28 :
    pcp022_odBoxOk 2
      ⟨6399, 6415, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_29 :
    pcp022_odBoxOk 2
      ⟨6415, 6431, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_30 :
    pcp022_odBoxOk 2
      ⟨6431, 6447, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_31 :
    pcp022_odBoxOk 2
      ⟨6447, 6463, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_32 :
    pcp022_odBoxOk 2
      ⟨6463, 6479, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_33 :
    pcp022_odBoxOk 2
      ⟨6479, 6495, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_34 :
    pcp022_odBoxOk 2
      ⟨6495, 6511, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_35 :
    pcp022_odBoxOk 2
      ⟨6511, 6527, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_36 :
    pcp022_odBoxOk 2
      ⟨6527, 6543, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_37 :
    pcp022_odBoxOk 2
      ⟨6543, 6559, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_38 :
    pcp022_odBoxOk 2
      ⟨6559, 6575, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_39 :
    pcp022_odBoxOk 2
      ⟨6575, 6591, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_40 :
    pcp022_odBoxOk 2
      ⟨6591, 6607, 1024, 42, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_41 :
    pcp022_odBoxOk 2
      ⟨6607, 6623, 1024, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_42 :
    pcp022_odBoxOk 2
      ⟨6623, 6639, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_43 :
    pcp022_odBoxOk 2
      ⟨6639, 6655, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_44 :
    pcp022_odBoxOk 2
      ⟨6655, 6671, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_45 :
    pcp022_odBoxOk 2
      ⟨6671, 6687, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_46 :
    pcp022_odBoxOk 2
      ⟨6687, 6703, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_47 :
    pcp022_odBoxOk 2
      ⟨6703, 6719, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_48 :
    pcp022_odBoxOk 2
      ⟨6719, 6735, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_49 :
    pcp022_odBoxOk 2
      ⟨6735, 6751, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_50 :
    pcp022_odBoxOk 2
      ⟨6751, 6767, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_51 :
    pcp022_odBoxOk 2
      ⟨6767, 6783, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_52 :
    pcp022_odBoxOk 2
      ⟨6783, 6799, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_53 :
    pcp022_odBoxOk 2
      ⟨6799, 6815, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_54 :
    pcp022_odBoxOk 2
      ⟨6815, 6831, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_55 :
    pcp022_odBoxOk 2
      ⟨6831, 6847, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_56 :
    pcp022_odBoxOk 2
      ⟨6847, 6863, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_57 :
    pcp022_odBoxOk 2
      ⟨6863, 6879, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_58 :
    pcp022_odBoxOk 2
      ⟨6879, 6895, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_59 :
    pcp022_odBoxOk 2
      ⟨6895, 6911, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_60 :
    pcp022_odBoxOk 2
      ⟨6911, 6927, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_61 :
    pcp022_odBoxOk 2
      ⟨6927, 6943, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_62 :
    pcp022_odBoxOk 2
      ⟨6943, 6959, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_63 :
    pcp022_odBoxOk 2
      ⟨6959, 6975, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_64 :
    pcp022_odBoxOk 2
      ⟨6975, 6991, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_65 :
    pcp022_odBoxOk 2
      ⟨6991, 7007, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_66 :
    pcp022_odBoxOk 2
      ⟨7007, 7039, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_67 :
    pcp022_odBoxOk 2
      ⟨7039, 7071, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_68 :
    pcp022_odBoxOk 2
      ⟨7071, 7103, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_69 :
    pcp022_odBoxOk 2
      ⟨7103, 7135, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_70 :
    pcp022_odBoxOk 2
      ⟨7135, 7167, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_71 :
    pcp022_odBoxOk 2
      ⟨7167, 7199, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_72 :
    pcp022_odBoxOk 2
      ⟨7199, 7231, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_73 :
    pcp022_odBoxOk 2
      ⟨7231, 7263, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_74 :
    pcp022_odBoxOk 2
      ⟨7263, 7295, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_75 :
    pcp022_odBoxOk 2
      ⟨7295, 7327, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_76 :
    pcp022_odBoxOk 2
      ⟨7327, 7359, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_77 :
    pcp022_odBoxOk 2
      ⟨7359, 7391, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_78 :
    pcp022_odBoxOk 2
      ⟨7391, 7423, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_79 :
    pcp022_odBoxOk 2
      ⟨7423, 7455, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_80 :
    pcp022_odBoxOk 2
      ⟨7455, 7487, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_81 :
    pcp022_odBoxOk 2
      ⟨7487, 7519, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_82 :
    pcp022_odBoxOk 2
      ⟨7519, 7551, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_83 :
    pcp022_odBoxOk 2
      ⟨7551, 7583, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_84 :
    pcp022_odBoxOk 2
      ⟨7583, 7615, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_85 :
    pcp022_odBoxOk 2
      ⟨7615, 7679, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_86 :
    pcp022_odBoxOk 2
      ⟨7679, 7743, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_87 :
    pcp022_odBoxOk 2
      ⟨7743, 7807, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_88 :
    pcp022_odBoxOk 2
      ⟨7807, 7871, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_89 :
    pcp022_odBoxOk 2
      ⟨7871, 7935, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_90 :
    pcp022_odBoxOk 2
      ⟨7935, 7999, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_91 :
    pcp022_odBoxOk 2
      ⟨7999, 8063, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_92 :
    pcp022_odBoxOk 2
      ⟨8063, 8127, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_93 :
    pcp022_odBoxOk 2
      ⟨8127, 8191, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_94 :
    pcp022_odBoxOk 2
      ⟨8191, 8255, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_95 :
    pcp022_odBoxOk 2
      ⟨8255, 8319, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_96 :
    pcp022_odBoxOk 2
      ⟨8319, 8383, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_97 :
    pcp022_odBoxOk 2
      ⟨8383, 8447, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_98 :
    pcp022_odBoxOk 2
      ⟨8447, 8511, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_99 :
    pcp022_odBoxOk 2
      ⟨8511, 8575, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_100 :
    pcp022_odBoxOk 2
      ⟨8575, 8639, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_101 :
    pcp022_odBoxOk 2
      ⟨8639, 8703, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_102 :
    pcp022_odBoxOk 2
      ⟨8703, 8767, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_103 :
    pcp022_odBoxOk 2
      ⟨8767, 8895, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_104 :
    pcp022_odBoxOk 2
      ⟨8895, 9023, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_105 :
    pcp022_odBoxOk 2
      ⟨9023, 9151, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_106 :
    pcp022_odBoxOk 2
      ⟨9151, 9279, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_107 :
    pcp022_odBoxOk 2
      ⟨9279, 9407, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_108 :
    pcp022_odBoxOk 2
      ⟨9407, 9535, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_109 :
    pcp022_odBoxOk 2
      ⟨9535, 9663, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_110 :
    pcp022_odBoxOk 2
      ⟨9663, 9791, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_111 :
    pcp022_odBoxOk 2
      ⟨9791, 9919, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_112 :
    pcp022_odBoxOk 2
      ⟨9919, 10047, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_113 :
    pcp022_odBoxOk 2
      ⟨10047, 10175, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_114 :
    pcp022_odBoxOk 2
      ⟨10175, 10303, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_115 :
    pcp022_odBoxOk 2
      ⟨10303, 10431, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_116 :
    pcp022_odBoxOk 2
      ⟨10431, 10559, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_117 :
    pcp022_odBoxOk 2
      ⟨10559, 10687, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_118 :
    pcp022_odBoxOk 2
      ⟨10687, 10815, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_119 :
    pcp022_odBoxOk 2
      ⟨10815, 10943, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_120 :
    pcp022_odBoxOk 2
      ⟨10943, 11071, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_121 :
    pcp022_odBoxOk 2
      ⟨11071, 11199, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_122 :
    pcp022_odBoxOk 2
      ⟨11199, 11455, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_123 :
    pcp022_odBoxOk 2
      ⟨11455, 11711, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_124 :
    pcp022_odBoxOk 2
      ⟨11711, 11967, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_125 :
    pcp022_odBoxOk 2
      ⟨11967, 12223, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_126 :
    pcp022_odBoxOk 2
      ⟨12223, 12479, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_127 :
    pcp022_odBoxOk 2
      ⟨12479, 12735, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_128 :
    pcp022_odBoxOk 2
      ⟨12735, 12991, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_129 :
    pcp022_odBoxOk 2
      ⟨12991, 13247, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_130 :
    pcp022_odBoxOk 2
      ⟨13247, 13503, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_131 :
    pcp022_odBoxOk 2
      ⟨13503, 13759, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_132 :
    pcp022_odBoxOk 2
      ⟨13759, 14015, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_133 :
    pcp022_odBoxOk 2
      ⟨14015, 14271, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_134 :
    pcp022_odBoxOk 2
      ⟨14271, 14527, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_135 :
    pcp022_odBoxOk 2
      ⟨14527, 14783, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_136 :
    pcp022_odBoxOk 2
      ⟨14783, 15039, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_137 :
    pcp022_odBoxOk 2
      ⟨15039, 15295, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_138 :
    pcp022_odBoxOk 2
      ⟨15295, 15551, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_139 :
    pcp022_odBoxOk 2
      ⟨15551, 15807, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_140 :
    pcp022_odBoxOk 2
      ⟨15807, 16063, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_141 :
    pcp022_odBoxOk 2
      ⟨16063, 16575, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_142 :
    pcp022_odBoxOk 2
      ⟨16575, 17087, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_143 :
    pcp022_odBoxOk 2
      ⟨17087, 17599, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_144 :
    pcp022_odBoxOk 2
      ⟨17599, 18111, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_145 :
    pcp022_odBoxOk 2
      ⟨18111, 18623, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_146 :
    pcp022_odBoxOk 2
      ⟨18623, 19135, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_147 :
    pcp022_odBoxOk 2
      ⟨19135, 19647, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_148 :
    pcp022_odBoxOk 2
      ⟨19647, 20159, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_149 :
    pcp022_odBoxOk 2
      ⟨20159, 20671, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_150 :
    pcp022_odBoxOk 2
      ⟨20671, 21183, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_151 :
    pcp022_odBoxOk 2
      ⟨21183, 21695, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_152 :
    pcp022_odBoxOk 2
      ⟨21695, 22207, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_153 :
    pcp022_odBoxOk 2
      ⟨22207, 22719, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_154 :
    pcp022_odBoxOk 2
      ⟨22719, 23231, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_155 :
    pcp022_odBoxOk 2
      ⟨23231, 23743, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_156 :
    pcp022_odBoxOk 2
      ⟨23743, 24255, 1024, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_157 :
    pcp022_odBoxOk 2
      ⟨24255, 24767, 1024, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_158 :
    pcp022_odBoxOk 2
      ⟨24767, 25279, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_159 :
    pcp022_odBoxOk 2
      ⟨25279, 26303, 1024, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_160 :
    pcp022_odBoxOk 2
      ⟨26303, 27327, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_161 :
    pcp022_odBoxOk 2
      ⟨27327, 28351, 1024, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_162 :
    pcp022_odBoxOk 2
      ⟨28351, 29375, 1024, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_163 :
    pcp022_odBoxOk 2
      ⟨29375, 30399, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_164 :
    pcp022_odBoxOk 2
      ⟨30399, 31423, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_165 :
    pcp022_odBoxOk 2
      ⟨31423, 32447, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_166 :
    pcp022_odBoxOk 2
      ⟨32447, 33471, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_167 :
    pcp022_odBoxOk 2
      ⟨33471, 34495, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_168 :
    pcp022_odBoxOk 2
      ⟨34495, 35519, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_169 :
    pcp022_odBoxOk 2
      ⟨35519, 36543, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_170 :
    pcp022_odBoxOk 2
      ⟨36543, 37567, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_171 :
    pcp022_odBoxOk 2
      ⟨37567, 38591, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_172 :
    pcp022_odBoxOk 2
      ⟨38591, 39615, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_173 :
    pcp022_odBoxOk 2
      ⟨39615, 40639, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_174 :
    pcp022_odBoxOk 2
      ⟨40639, 41663, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_175 :
    pcp022_odBoxOk 2
      ⟨41663, 42687, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_176 :
    pcp022_odBoxOk 2
      ⟨42687, 44735, 1024, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_177 :
    pcp022_odBoxOk 2
      ⟨44735, 46783, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_178 :
    pcp022_odBoxOk 2
      ⟨93566, 95935, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od2_s1_179 :
    pcp022_odBoxOk 2
      ⟨95935, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp022_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨6137, 6139, 1024, 49, 16, 1, false⟩, ⟨6139, 6143, 1024, 49, 15, 2, false⟩,
   ⟨6143, 6151, 1024, 43, 16, 2, false⟩, ⟨6151, 6159, 1024, 42, 15, 2, false⟩,
   ⟨6159, 6167, 1024, 42, 14, 2, false⟩, ⟨6167, 6175, 1024, 42, 17, 1, false⟩,
   ⟨6175, 6183, 1024, 42, 15, 1, false⟩, ⟨6183, 6191, 1024, 42, 15, 1, false⟩,
   ⟨6191, 6199, 1024, 42, 14, 1, false⟩, ⟨6199, 6207, 1024, 42, 14, 1, false⟩,
   ⟨6207, 6215, 1024, 42, 14, 1, false⟩, ⟨6215, 6223, 1024, 42, 14, 1, false⟩,
   ⟨6223, 6231, 1024, 42, 13, 1, false⟩, ⟨6231, 6239, 1024, 42, 13, 1, false⟩,
   ⟨6239, 6247, 1024, 42, 13, 1, false⟩, ⟨6247, 6255, 1024, 42, 13, 1, false⟩,
   ⟨6255, 6263, 1024, 42, 13, 1, false⟩, ⟨6263, 6271, 1024, 42, 13, 1, false⟩,
   ⟨6271, 6279, 1024, 42, 13, 1, false⟩, ⟨6279, 6287, 1024, 42, 13, 1, false⟩,
   ⟨6287, 6295, 1024, 42, 13, 1, false⟩, ⟨6295, 6303, 1024, 42, 13, 1, false⟩,
   ⟨6303, 6319, 1024, 42, 17, 2, false⟩, ⟨6319, 6335, 1024, 42, 15, 2, false⟩,
   ⟨6335, 6351, 1024, 42, 15, 2, false⟩, ⟨6351, 6367, 1024, 42, 15, 2, false⟩,
   ⟨6367, 6383, 1024, 42, 15, 2, false⟩, ⟨6383, 6399, 1024, 42, 15, 2, false⟩,
   ⟨6399, 6415, 1024, 42, 15, 2, false⟩, ⟨6415, 6431, 1024, 42, 15, 2, false⟩,
   ⟨6431, 6447, 1024, 42, 15, 2, false⟩, ⟨6447, 6463, 1024, 42, 15, 2, false⟩,
   ⟨6463, 6479, 1024, 42, 15, 2, false⟩, ⟨6479, 6495, 1024, 42, 14, 2, false⟩,
   ⟨6495, 6511, 1024, 42, 14, 2, false⟩, ⟨6511, 6527, 1024, 42, 14, 2, false⟩,
   ⟨6527, 6543, 1024, 42, 14, 2, false⟩, ⟨6543, 6559, 1024, 42, 14, 2, false⟩,
   ⟨6559, 6575, 1024, 42, 14, 2, false⟩, ⟨6575, 6591, 1024, 42, 14, 2, false⟩,
   ⟨6591, 6607, 1024, 42, 13, 2, false⟩, ⟨6607, 6623, 1024, 42, 17, 1, false⟩,
   ⟨6623, 6639, 1024, 42, 15, 1, false⟩, ⟨6639, 6655, 1024, 42, 15, 1, false⟩,
   ⟨6655, 6671, 1024, 42, 14, 1, false⟩, ⟨6671, 6687, 1024, 42, 13, 1, false⟩,
   ⟨6687, 6703, 1024, 42, 13, 1, false⟩, ⟨6703, 6719, 1024, 42, 13, 1, false⟩,
   ⟨6719, 6735, 1024, 42, 13, 1, false⟩, ⟨6735, 6751, 1024, 42, 13, 1, false⟩,
   ⟨6751, 6767, 1024, 42, 13, 1, false⟩, ⟨6767, 6783, 1024, 42, 13, 1, false⟩,
   ⟨6783, 6799, 1024, 42, 12, 1, false⟩, ⟨6799, 6815, 1024, 42, 12, 1, false⟩,
   ⟨6815, 6831, 1024, 42, 12, 1, false⟩, ⟨6831, 6847, 1024, 42, 12, 1, false⟩,
   ⟨6847, 6863, 1024, 42, 11, 1, false⟩, ⟨6863, 6879, 1024, 42, 11, 1, false⟩,
   ⟨6879, 6895, 1024, 42, 11, 1, false⟩, ⟨6895, 6911, 1024, 42, 11, 1, false⟩]
def pcp022_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨6911, 6927, 1024, 42, 11, 1, false⟩, ⟨6927, 6943, 1024, 42, 11, 1, false⟩,
   ⟨6943, 6959, 1024, 42, 11, 1, false⟩, ⟨6959, 6975, 1024, 42, 11, 1, false⟩,
   ⟨6975, 6991, 1024, 42, 11, 1, false⟩, ⟨6991, 7007, 1024, 42, 11, 1, false⟩,
   ⟨7007, 7039, 1024, 42, 14, 2, false⟩, ⟨7039, 7071, 1024, 42, 13, 1, false⟩,
   ⟨7071, 7103, 1024, 42, 12, 1, false⟩, ⟨7103, 7135, 1024, 42, 11, 1, false⟩,
   ⟨7135, 7167, 1024, 42, 11, 1, false⟩, ⟨7167, 7199, 1024, 42, 11, 1, false⟩,
   ⟨7199, 7231, 1024, 41, 11, 1, false⟩, ⟨7231, 7263, 1024, 41, 11, 1, false⟩,
   ⟨7263, 7295, 1024, 41, 10, 1, false⟩, ⟨7295, 7327, 1024, 41, 10, 1, false⟩,
   ⟨7327, 7359, 1024, 41, 9, 1, false⟩, ⟨7359, 7391, 1024, 41, 9, 1, false⟩,
   ⟨7391, 7423, 1024, 41, 9, 1, false⟩, ⟨7423, 7455, 1024, 41, 9, 1, false⟩,
   ⟨7455, 7487, 1024, 41, 9, 1, false⟩, ⟨7487, 7519, 1024, 41, 9, 1, false⟩,
   ⟨7519, 7551, 1024, 41, 9, 1, false⟩, ⟨7551, 7583, 1024, 41, 9, 1, false⟩,
   ⟨7583, 7615, 1024, 41, 9, 1, false⟩, ⟨7615, 7679, 1024, 41, 12, 1, false⟩,
   ⟨7679, 7743, 1024, 41, 11, 1, false⟩, ⟨7743, 7807, 1024, 41, 9, 1, false⟩,
   ⟨7807, 7871, 1024, 41, 9, 1, false⟩, ⟨7871, 7935, 1024, 41, 9, 1, false⟩,
   ⟨7935, 7999, 1024, 41, 9, 1, false⟩, ⟨7999, 8063, 1024, 41, 9, 1, false⟩,
   ⟨8063, 8127, 1024, 41, 9, 1, false⟩, ⟨8127, 8191, 1024, 41, 8, 1, false⟩,
   ⟨8191, 8255, 1024, 41, 8, 1, false⟩, ⟨8255, 8319, 1024, 40, 7, 1, false⟩,
   ⟨8319, 8383, 1024, 40, 7, 1, false⟩, ⟨8383, 8447, 1024, 40, 7, 1, false⟩,
   ⟨8447, 8511, 1024, 40, 7, 1, false⟩, ⟨8511, 8575, 1024, 40, 7, 1, false⟩,
   ⟨8575, 8639, 1024, 40, 7, 1, false⟩, ⟨8639, 8703, 1024, 40, 7, 1, false⟩,
   ⟨8703, 8767, 1024, 40, 7, 1, false⟩, ⟨8767, 8895, 1024, 40, 11, 1, false⟩,
   ⟨8895, 9023, 1024, 40, 9, 1, false⟩, ⟨9023, 9151, 1024, 40, 8, 1, false⟩,
   ⟨9151, 9279, 1024, 40, 7, 1, false⟩, ⟨9279, 9407, 1024, 39, 7, 1, false⟩,
   ⟨9407, 9535, 1024, 39, 7, 1, false⟩, ⟨9535, 9663, 1024, 39, 7, 1, false⟩,
   ⟨9663, 9791, 1024, 39, 7, 1, false⟩, ⟨9791, 9919, 1024, 39, 7, 1, false⟩,
   ⟨9919, 10047, 1024, 39, 7, 1, false⟩, ⟨10047, 10175, 1024, 39, 7, 1, false⟩,
   ⟨10175, 10303, 1024, 39, 7, 1, false⟩, ⟨10303, 10431, 1024, 38, 6, 1, false⟩,
   ⟨10431, 10559, 1024, 38, 6, 1, false⟩, ⟨10559, 10687, 1024, 38, 6, 1, false⟩,
   ⟨10687, 10815, 1024, 38, 5, 1, false⟩, ⟨10815, 10943, 1024, 38, 5, 1, false⟩]
def pcp022_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨10943, 11071, 1024, 38, 5, 1, false⟩, ⟨11071, 11199, 1024, 38, 5, 1, false⟩,
   ⟨11199, 11455, 1024, 38, 9, 1, false⟩, ⟨11455, 11711, 1024, 37, 7, 1, false⟩,
   ⟨11711, 11967, 1024, 37, 7, 1, false⟩, ⟨11967, 12223, 1024, 37, 7, 1, false⟩,
   ⟨12223, 12479, 1024, 37, 6, 1, false⟩, ⟨12479, 12735, 1024, 36, 6, 1, false⟩,
   ⟨12735, 12991, 1024, 36, 5, 1, false⟩, ⟨12991, 13247, 1024, 36, 5, 1, false⟩,
   ⟨13247, 13503, 1024, 36, 5, 1, false⟩, ⟨13503, 13759, 1024, 35, 5, 1, false⟩,
   ⟨13759, 14015, 1024, 35, 5, 1, false⟩, ⟨14015, 14271, 1024, 35, 5, 1, false⟩,
   ⟨14271, 14527, 1024, 35, 5, 1, false⟩, ⟨14527, 14783, 1024, 34, 5, 1, false⟩,
   ⟨14783, 15039, 1024, 34, 5, 1, false⟩, ⟨15039, 15295, 1024, 34, 5, 1, false⟩,
   ⟨15295, 15551, 1024, 34, 5, 1, false⟩, ⟨15551, 15807, 1024, 33, 5, 1, false⟩,
   ⟨15807, 16063, 1024, 33, 5, 1, false⟩, ⟨16063, 16575, 1024, 33, 7, 1, false⟩,
   ⟨16575, 17087, 1024, 32, 6, 1, false⟩, ⟨17087, 17599, 1024, 32, 5, 1, false⟩,
   ⟨17599, 18111, 1024, 31, 5, 1, false⟩, ⟨18111, 18623, 1024, 31, 5, 1, false⟩,
   ⟨18623, 19135, 1024, 30, 5, 1, false⟩, ⟨19135, 19647, 1024, 30, 5, 1, false⟩,
   ⟨19647, 20159, 1024, 29, 5, 1, false⟩, ⟨20159, 20671, 1024, 29, 5, 1, false⟩,
   ⟨20671, 21183, 1024, 28, 5, 1, false⟩, ⟨21183, 21695, 1024, 28, 5, 1, false⟩,
   ⟨21695, 22207, 1024, 27, 5, 1, false⟩, ⟨22207, 22719, 1024, 27, 4, 1, false⟩,
   ⟨22719, 23231, 1024, 26, 4, 1, false⟩, ⟨23231, 23743, 1024, 26, 4, 1, false⟩,
   ⟨23743, 24255, 1024, 25, 4, 1, false⟩, ⟨24255, 24767, 1024, 25, 7, 0, false⟩,
   ⟨24767, 25279, 1024, 24, 5, 0, false⟩, ⟨25279, 26303, 1024, 24, 7, 1, false⟩,
   ⟨26303, 27327, 1024, 23, 5, 1, false⟩, ⟨27327, 28351, 1024, 22, 5, 1, false⟩,
   ⟨28351, 29375, 1024, 21, 5, 1, false⟩, ⟨29375, 30399, 1024, 20, 7, 0, false⟩,
   ⟨30399, 31423, 1024, 19, 5, 0, false⟩, ⟨31423, 32447, 1024, 18, 5, 0, false⟩,
   ⟨32447, 33471, 1024, 17, 5, 0, false⟩, ⟨33471, 34495, 1024, 16, 5, 0, false⟩,
   ⟨34495, 35519, 1024, 15, 5, 0, false⟩, ⟨35519, 36543, 1024, 14, 5, 0, false⟩,
   ⟨36543, 37567, 1024, 13, 5, 0, false⟩, ⟨37567, 38591, 1024, 12, 4, 0, false⟩,
   ⟨38591, 39615, 1024, 11, 4, 0, false⟩, ⟨39615, 40639, 1024, 10, 4, 0, false⟩,
   ⟨40639, 41663, 1024, 9, 4, 0, false⟩, ⟨41663, 42687, 1024, 8, 4, 0, false⟩,
   ⟨42687, 44735, 1024, 7, 7, 1, false⟩, ⟨44735, 46783, 1024, 5, 5, 0, false⟩,
   ⟨93566, 95935, 2048, 3, 3, 0, false⟩, ⟨95935, 98304, 2048, 2, 2, 0, false⟩]
def pcp022_od2_s1_boxes : List OddFastBox :=
  pcp022_od2_s1_boxes_c0 ++ pcp022_od2_s1_boxes_c1 ++ pcp022_od2_s1_boxes_c2
private theorem pcp022_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 2 48 1 98304 2048
      6911 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 2 48 1 98304 2048
      6137 1024 (pcp022_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_59 <|
  hr
private theorem pcp022_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 2 48 1 98304 2048
      10943 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 2 48 1 98304 2048
      6911 1024 (pcp022_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_119 <|
  hr
private theorem pcp022_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 2 48 1 98304 2048
      10943 1024 pcp022_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_171 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_172 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_173 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_174 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_175 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_176 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_177 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_178 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od2_s1_179 <|
  checkOddSegFast_nil (by decide)
theorem pcp022_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 2 48 1 98304 2048
      6137 1024 pcp022_od2_s1_boxes = true :=
  pcp022_od2_s1_ok_s0 <|
  pcp022_od2_s1_ok_s1 <|
  pcp022_od2_s1_ok_last

theorem pcp022_od2_s1 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 2
        6137 1024 98304 2048) :=
  pcp022_oddSeg 2 6137 1024 (by decide) 98304 2048 (by decide)
    pcp022_od2_s1_boxes rfl pcp022_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
